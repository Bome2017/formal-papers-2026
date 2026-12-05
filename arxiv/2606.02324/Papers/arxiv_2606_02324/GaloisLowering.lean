module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Cao Minh, Nguyen Vu Hoang Minh, Dung
   Nguyen, Tung T. Nguyen, Nguyen Duy Tan, Duong Tran, "Cyclotomic factors of rational necklace
   functions", arXiv:2606.02324 (v1), https://arxiv.org/abs/2606.02324. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2606_02324.CongruenceCriteria
public import Papers.arxiv_2606_02324.NecklaceFekete
public import Papers.arxiv_2606_02324.SignedCongruence

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Galois Lowering Criteria and Cyclotomic Factors of Rational Necklace Functions

This module formalizes Section 4 of `arXiv:2606.02324v1` (lines 1169–1471):

1. **Galois–evaluation compatibility and Lemma 4.2**: compatibility of
   `Complex.cyclotomicRingHom d u` with `isDefinedAt` and `evalComplex` at $d$-th roots of unity,
   membership of `evalComplex F z` in `Complex.cyclotomicIntermediateField d`, and closure of
   pole-freeness at $\zeta_d^a$ under coprime multiplication $a \mapsto a t$ and coprime division
   $a \mapsto a / q$.
2. **General Galois lowering theorem (Theorem 4.5)**: part (a) (lowering from $\mathbb{Q}(\zeta_d)$
   to $\mathbb{Q}(\zeta_{d_1})$ via anti-inversion congruence on $H = \ker((\mathbb{Z}/d)^\times
   \to (\mathbb{Z}/d_1)^\times)$) and part (b) (further halving to $\mathbb{Q}(\zeta_{d_1/2})$
   when $4 \mid d_1$, $d / d_1$ is odd, and $(\alpha_1 g)(\zeta_d) = 0$ for $g(x) = f(x) - f(-x)$).
3. **Motivating Fekete examples (Proposition 4.1)**: explicit evaluation formulas
   $\tilde{F}_{21}(\zeta_{24}) = \zeta_{24}^6$ and
   $\tilde{F}_{15}(\zeta_{20}) = \zeta_{20}^2 - \zeta_{20}^{-2}$, yielding
   $\Phi_{24} \mid \tilde{F}_{3 \cdot 7 \cdot p}$ for primes $p \equiv 1 \pmod 4$ and
   $\Phi_{20} \mid \tilde{F}_{3 \cdot 5 \cdot p}$ for primes $p \equiv 1 \pmod 5$.
4. **Toy Galois criterion, Remark 4.4, Example 4.6, and sharpness counterexamples**: Proposition
   4.3(a) and repaired Proposition 4.3(b), explicit verification of Example 4.6 ($d = 24, d_1 = 8$),
   Remark 4.4 ($\Phi_{24} \mid M_{105}((1 - x)/(1 + x))$), and counterexamples at $p = 1, 9, 209$
   showing primality of $p$ is necessary in Proposition 4.3(b).

## Main declarations

- `Papers.«arxiv-2606.02324».isDefinedAt_pow_unit_iff`,
  `Papers.«arxiv-2606.02324».cyclotomicRingHom_evalComplex_of_pow_eq_one`,
  `Papers.«arxiv-2606.02324».evalComplex_mem_cyclotomicIntermediateField`,
  `Papers.«arxiv-2606.02324».isDefinedAt_zetaComplex_zpow_mul`,
  `Papers.«arxiv-2606.02324».isDefinedAt_zetaComplex_zpow_div`
- `Papers.«arxiv-2606.02324».isCyclotomicFactor_galois_part_a`,
  `Papers.«arxiv-2606.02324».isCyclotomicFactor_galois_part_b`
- `Papers.«arxiv-2606.02324».evalComplex_modifiedFekete_21_zetaComplex_24`,
  `Papers.«arxiv-2606.02324».evalComplex_modifiedFekete_15_zetaComplex_20`,
  `Papers.«arxiv-2606.02324».isCyclotomicFactor_24_modifiedFekete_21_mul_prime`,
  `Papers.«arxiv-2606.02324».isCyclotomicFactor_20_modifiedFekete_15_mul_prime`
- `Papers.«arxiv-2606.02324».example46_ker_unitsMap_24_8`,
  `Papers.«arxiv-2606.02324».example46_mahlerModHom_17_sub_1_psi21`,
  `Papers.«arxiv-2606.02324».isCyclotomicFactor_24_necklaceRatFunc_21_mul_prime_mod8`,
  `Papers.«arxiv-2606.02324».isCyclotomicFactor_24_necklaceRatFunc_21_mul_prime_mod4`,
  `Papers.«arxiv-2606.02324».remark44_isCyclotomicFactor_24_necklaceRatFunc_105`,
  `Papers.«arxiv-2606.02324».not_isCyclotomicFactor_24_necklaceRatFunc_fekete_counterexamples`

## Source correspondence

- `REU2025_arxiv.tex` (`arXiv:2606.02324v1`):
  - Proposition 4.1 (`\label{prop:example-new-factors}`, lines 1174–1210):
    `evalComplex_modifiedFekete_21_zetaComplex_24`,
    `evalComplex_modifiedFekete_15_zetaComplex_20`,
    `isCyclotomicFactor_24_modifiedFekete_21_mul_prime`,
    `isCyclotomicFactor_20_modifiedFekete_15_mul_prime`.
  - Lemma 4.2 (`\label{lem-defined}`, lines 1214–1237) & Galois–Mahler compatibility (line 1375):
    `isDefinedAt_pow_unit_iff`, `cyclotomicRingHom_evalComplex_of_pow_eq_one`,
    `evalComplex_mahlerAction_single_eq_cyclotomicRingHom`,
    `isDefinedAt_zetaComplex_zpow_mul`, `isDefinedAt_zetaComplex_zpow_div`.
  - Proposition 4.3 (`\label{prop:Galois-toy-example}`, lines 1239–1271):
    `isCyclotomicFactor_24_necklaceRatFunc_21_mul_prime_mod8`,
    `isCyclotomicFactor_24_necklaceRatFunc_21_mul_prime_mod4`,
    `not_isCyclotomicFactor_24_necklaceRatFunc_fekete_counterexamples`.
  - Remark 4.4 (lines 1277–1345): `evalComplex_necklaceRatFunc_21_odd_seed_zetaComplex_24`,
    `remark44_isCyclotomicFactor_24_necklaceRatFunc_105`.
  - Theorem 4.5 (`\label{thm:Galois}`, lines 1348–1445): `isCyclotomicFactor_galois_part_a`,
    `isCyclotomicFactor_galois_part_b`.
  - Example 4.6 (lines 1448–1471): `example46_ker_unitsMap_24_8`,
    `example46_mahlerModHom_17_sub_1_psi21`, `example46_isCyclotomicFactor_24`.
-/

public section

namespace Papers.arxiv_2606_02324

open Polynomial
open scoped ArithmeticFunction.Moebius nonZeroDivisors

/-! ### Section 4.1: Galois–Evaluation Compatibility and Lemma 4.2 -/

private lemma ringHom_aeval_rat {σ : ℂ →+* ℂ} (z : ℂ) (p : ℚ[X]) :
    σ (Polynomial.aeval z p) = Polynomial.aeval (σ z) p := by
  induction p using Polynomial.induction_on' with
  | add g h hg hh => rw [map_add, map_add, map_add, hg, hh]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow]
    have hq : (algebraMap ℚ ℂ) c = (c : ℂ) := rfl
    rw [hq, map_ratCast]

private lemma aeval_mem_cyclotomicIntermediateField {d : ℕ} [NeZero d] {z : ℂ} (hz : z ^ d = 1)
    (p : ℚ[X]) :
    Polynomial.aeval z p ∈ Complex.cyclotomicIntermediateField d := by
  induction p using Polynomial.induction_on' with
  | add g h hg hh => rw [map_add]; exact add_mem hg hh
  | monomial k c =>
    rw [Polynomial.aeval_monomial]
    exact mul_mem (algebraMap_mem _ c)
      (pow_mem (Complex.mem_cyclotomicIntermediateField_of_pow_eq_one hz) k)

/-- If $z^d = 1$ in $\mathbb{C}$ ($d \neq 0$), then $F(z)$ lies in the $d$-th cyclotomic
intermediate field $\mathbb{Q}(\zeta_d) \subseteq \mathbb{C}$. -/
theorem evalComplex_mem_cyclotomicIntermediateField {d : ℕ} [NeZero d] {z : ℂ} (hz : z ^ d = 1)
    (F : RatFunc ℚ) :
    evalComplex F z ∈ Complex.cyclotomicIntermediateField d := by
  rw [evalComplex_eq_num_div_denom]
  exact div_mem (aeval_mem_cyclotomicIntermediateField hz F.num)
    (aeval_mem_cyclotomicIntermediateField hz F.denom)

private lemma cyclotomicRingHom_mul_of_mem {d : ℕ} [NeZero d] (u v : (ZMod d)ˣ) {x : ℂ}
    (hx : x ∈ Complex.cyclotomicIntermediateField d) :
    Complex.cyclotomicRingHom d (u * v) x =
      Complex.cyclotomicRingHom d u (Complex.cyclotomicRingHom d v x) := by
  let x' : Complex.cyclotomicIntermediateField d := ⟨x, hx⟩
  change Complex.cyclotomicRingEquiv d (u * v) x' =
    Complex.cyclotomicRingEquiv d u (Complex.cyclotomicRingEquiv d v x')
  rw [Complex.cyclotomicRingEquiv_coe, Complex.cyclotomicRingEquiv_coe,
    Complex.cyclotomicRingEquiv_coe, Complex.cyclotomicSubfieldAut_def,
    Complex.cyclotomicSubfieldAut_def, Complex.cyclotomicSubfieldAut_def, map_mul]
  rfl

private lemma cyclotomicRingHom_one_of_mem {d : ℕ} [NeZero d] {x : ℂ}
    (hx : x ∈ Complex.cyclotomicIntermediateField d) :
    Complex.cyclotomicRingHom d 1 x = x := by
  let x' : Complex.cyclotomicIntermediateField d := ⟨x, hx⟩
  change Complex.cyclotomicRingEquiv d 1 x' = x'
  rw [Complex.cyclotomicRingEquiv_coe, Complex.cyclotomicSubfieldAut_def, map_one]
  rfl

/-- Pole-freeness invariance under cyclotomic Galois automorphisms: for $z^d = 1$ and
$u \in (\mathbb{Z}/d\mathbb{Z})^\times$, $F$ is defined at $z^u$ iff $F$ is defined at $z$. -/
theorem isDefinedAt_pow_unit_iff {d : ℕ} [NeZero d] (u : (ZMod d)ˣ) {z : ℂ} (hz : z ^ d = 1)
    (F : RatFunc ℚ) :
    isDefinedAt F (z ^ (u : ZMod d).val) ↔ isDefinedAt F z := by
  have hσz : (Complex.cyclotomicRingEquiv d u).toRingHom z = z ^ (u : ZMod d).val :=
    Complex.cyclotomicRingEquiv_apply_of_pow_eq_one u hz
  rw [isDefinedAt_iff, isDefinedAt_iff, ← hσz,
    ← ringHom_aeval_rat (σ := (Complex.cyclotomicRingEquiv d u).toRingHom)]
  exact (Complex.cyclotomicRingEquiv d u).map_ne_zero_iff

/-- Galois–evaluation compatibility at $d$-th roots of unity: for $z^d = 1$ and
$u \in (\mathbb{Z}/d\mathbb{Z})^\times$, $\sigma_u(F(z)) = F(z^u)$. -/
theorem cyclotomicRingHom_evalComplex_of_pow_eq_one {d : ℕ} [NeZero d] (u : (ZMod d)ˣ)
    {z : ℂ} (hz : z ^ d = 1) (F : RatFunc ℚ) :
    Complex.cyclotomicRingHom d u (evalComplex F z) =
      evalComplex F (z ^ (u : ZMod d).val) := by
  have hσz : Complex.cyclotomicRingHom d u z = z ^ (u : ZMod d).val :=
    Complex.cyclotomicRingHom_apply_of_pow_eq_one u hz
  rw [evalComplex_eq_num_div_denom, evalComplex_eq_num_div_denom, map_div₀,
    ringHom_aeval_rat, ringHom_aeval_rat, hσz]

private def intUnitOfGcdEqOne {d : ℕ} (t : ℤ) (ht : Int.gcd t d = 1) : (ZMod d)ˣ :=
  have hmul : (t : ZMod d) * (Int.gcdA t (d : ℤ) : ZMod d) = 1 := by
    have hbez := Int.gcd_eq_gcd_ab t (d : ℤ)
    have h1 : (1 : ℤ) = t * Int.gcdA t (d : ℤ) + (d : ℤ) * Int.gcdB t (d : ℤ) := by
      rw [← hbez, ht]; rfl
    have hcast := congrArg (Int.cast (R := ZMod d)) h1
    simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, add_zero] at hcast
    exact hcast.symm
  ⟨(t : ZMod d), (Int.gcdA t (d : ℤ) : ZMod d), hmul, by rw [mul_comm]; exact hmul⟩

private lemma coe_intUnitOfGcdEqOne {d : ℕ} (t : ℤ) (ht : Int.gcd t d = 1) :
    ((intUnitOfGcdEqOne t ht : (ZMod d)ˣ) : ZMod d) = (t : ZMod d) := rfl

private lemma zetaComplex_zpow_pow_d {d : ℕ} (hd : 0 < d) (a : ℤ) :
    (zetaComplex d ^ a) ^ d = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    (isPrimitiveRoot_zetaComplex hd).pow_eq_one, one_zpow]

/-- Compatibility between the Mahler action $[a] \cdot F$ and the cyclotomic Galois action
$\sigma_{\bar{a}}$ at $\zeta_d$ when $\gcd(a, d) = 1$. -/
theorem evalComplex_mahlerAction_single_eq_cyclotomicRingHom {d : ℕ} [NeZero d]
    {a : ℤ⁰} {u : (ZMod d)ˣ} (hu : (u : ZMod d) = ((a : ℤ) : ZMod d)) {F : RatFunc ℚ}
    (hF : isDefinedAt F (zetaComplex d)) :
    isDefinedAt (mahlerAction (MonoidAlgebra.single a 1) F) (zetaComplex d) ∧
      evalComplex (mahlerAction (MonoidAlgebra.single a 1) F) (zetaComplex d) =
        Complex.cyclotomicRingHom d u (evalComplex F (zetaComplex d)) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hζd : zetaComplex d ^ d = 1 := (isPrimitiveRoot_zetaComplex hd).pow_eq_one
  have hpow : zetaComplex d ^ (a : ℤ) = zetaComplex d ^ (u : ZMod d).val := by
    rw [← zpow_natCast]
    apply zetaComplex_zpow_eq_of_zmod_eq hd
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, hu]
  have hFa : isDefinedAt F (zetaComplex d ^ (a : ℤ)) := by
    rw [hpow]
    exact (isDefinedAt_pow_unit_iff u hζd F).mpr hF
  obtain ⟨hd1, he1⟩ := isDefinedAt_substZPow_and_evalComplex (m := a)
    (fun _ ↦ zetaComplex_ne_zero d) hFa
  rw [mahlerAction_single, one_zsmul]
  refine ⟨hd1, he1.trans ?_⟩
  rw [hpow, cyclotomicRingHom_evalComplex_of_pow_eq_one u hζd F]

/-- If $d > 1$, $f$ is defined at $\zeta_d^a$, and $\gcd(t, d) = 1$, then $f$ is defined at
$\zeta_d^{a t}$. -/
theorem isDefinedAt_zetaComplex_zpow_mul {d : ℕ} (hd : 1 < d) {f : RatFunc ℚ} {a t : ℤ}
    (hf : isDefinedAt f (zetaComplex d ^ a)) (ht : Int.gcd t d = 1) :
    isDefinedAt f (zetaComplex d ^ (a * t)) := by
  have hd_pos : 0 < d := by omega
  have : NeZero d := ⟨hd_pos.ne'⟩
  let u : (ZMod d)ˣ := intUnitOfGcdEqOne t ht
  have hpow : zetaComplex d ^ (a * t) = (zetaComplex d ^ a) ^ (u : ZMod d).val := by
    rw [← zpow_natCast, ← zpow_mul]
    apply zetaComplex_zpow_eq_of_zmod_eq hd_pos
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, coe_intUnitOfGcdEqOne]
  rw [hpow]
  exact (isDefinedAt_pow_unit_iff u (zetaComplex_zpow_pow_d hd_pos a) f).mpr hf

/-- If $d > 1$, $f$ is defined at $\zeta_d^a$, $q \mid a$, and $\gcd(q, d) = 1$, then $f$ is
defined at $\zeta_d^{a / q}$. -/
theorem isDefinedAt_zetaComplex_zpow_div {d : ℕ} (hd : 1 < d) {f : RatFunc ℚ} {a q : ℤ}
    (hf : isDefinedAt f (zetaComplex d ^ a)) (hq_dvd : q ∣ a) (hq : Int.gcd q d = 1) :
    isDefinedAt f (zetaComplex d ^ (a / q)) := by
  have hd_pos : 0 < d := by omega
  have : NeZero d := ⟨hd_pos.ne'⟩
  let u : (ZMod d)ˣ := intUnitOfGcdEqOne q hq
  have hpow : zetaComplex d ^ (a / q) = (zetaComplex d ^ a) ^ ((u⁻¹ : (ZMod d)ˣ) : ZMod d).val := by
    rw [← zpow_natCast, ← zpow_mul]
    apply zetaComplex_zpow_eq_of_zmod_eq hd_pos
    have hmul_a : q * (a / q) = a := Int.mul_ediv_cancel' hq_dvd
    have hcast : ((a : ℤ) : ZMod d) = (u : ZMod d) * ((a / q : ℤ) : ZMod d) := by
      rw [coe_intUnitOfGcdEqOne, ← Int.cast_mul, hmul_a]
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, hcast, mul_assoc,
      mul_comm ((a / q : ℤ) : ZMod d), ← mul_assoc, Units.mul_inv, one_mul]
  rw [hpow]
  exact (isDefinedAt_pow_unit_iff u⁻¹ (zetaComplex_zpow_pow_d hd_pos a) f).mpr hf

/-! ### Section 4.2: General Galois Lowering Theorem (Theorem 4.5) -/

private lemma ratFunc_algHom_ext_X' {φ ψ : RatFunc ℚ →ₐ[ℚ] RatFunc ℚ}
    (hX : φ RatFunc.X = ψ RatFunc.X) : φ = ψ := by
  apply AlgHom.ext; intro f
  have hpoly : ∀ p : ℚ[X],
      φ (algebraMap ℚ[X] (RatFunc ℚ) p) = ψ (algebraMap ℚ[X] (RatFunc ℚ) p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add g h hg hh => rw [map_add, map_add, map_add, hg, hh]
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, map_mul,
        map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, hX]
      have hC : RatFunc.C c = algebraMap ℚ (RatFunc ℚ) c := by simp
      rw [hC, AlgHom.commutes, AlgHom.commutes]
  conv_lhs => rw [← RatFunc.num_div_denom f]
  conv_rhs => rw [← RatFunc.num_div_denom f]
  rw [map_div₀, map_div₀, hpoly f.num, hpoly f.denom]

private lemma signSubst_C (ε : ℤˣ) (c : ℚ) : signSubst ε (RatFunc.C c) = RatFunc.C c := by
  have hC : RatFunc.C c = (c : RatFunc ℚ) := by simp
  rw [hC, map_ratCast]

private lemma mahlerAction_C_mul (α : MonoidAlgebra ℤ ℤ⁰) (q : ℚ) (f : RatFunc ℚ) :
    mahlerAction α (RatFunc.C q * f) = RatFunc.C q * mahlerAction α f := by
  rw [mahlerAction_eq_sum_support, mahlerAction_eq_sum_support, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, substZPow_C, mul_smul_comm]

private lemma isDefinedAt_C_mul (q : ℚ) {F : RatFunc ℚ} {ξ : ℂ} (hF : isDefinedAt F ξ) :
    isDefinedAt (RatFunc.C q * F) ξ ∧
      evalComplex (RatFunc.C q * F) ξ = (q : ℂ) * evalComplex F ξ := by
  have hdiv : RatFunc.C q * F = algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C q * F.num) /
      algebraMap ℚ[X] (RatFunc ℚ) F.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom F]
    rw [map_mul, RatFunc.algebraMap_C, mul_div_assoc]
  have hQ : Polynomial.aeval ξ F.denom ≠ 0 := (isDefinedAt_iff _ _).mp hF
  refine ⟨(isDefinedAt_iff_exists_div _ _).mpr ⟨_, _, hdiv, hQ⟩, ?_⟩
  rw [evalComplex_eq_div_of_eq_div hdiv hQ, map_mul, Polynomial.aeval_C,
    evalComplex_eq_num_div_denom, mul_div_assoc]
  rfl

private lemma signSubst_substZPow_even_fixed {f_ev : RatFunc ℚ} (hf : signSubst (-1) f_ev = f_ev)
    (m : ℤ⁰) :
    signSubst (-1) (substZPow m f_ev) = substZPow m f_ev := by
  rcases Int.even_or_odd (m : ℤ) with hev | hodd
  · have hcomp : (signSubst (-1)).comp (substZPow m) = substZPow m := by
      apply ratFunc_algHom_ext_X'
      rw [AlgHom.comp_apply, substZPow_X, map_zpow₀, signSubst_X]
      simp only [Units.val_neg, Units.val_one, neg_smul, one_zsmul]
      obtain ⟨k, hk⟩ := hev
      have hm2 : (m : ℤ) = 2 * k := by omega
      rw [hm2, zpow_mul, zpow_two, neg_mul_neg, ← zpow_two, ← zpow_mul]
    exact AlgHom.congr_fun hcomp f_ev
  · let m' : oddIntSubmonoid := mkOddInt (m : ℤ) hodd
    have hm' : oddToNonZeroInt m' = m := Subtype.ext (by rw [coe_oddToNonZeroInt, coe_mkOddInt])
    rw [← hm', ← AlgHom.comp_apply, signSubst_comp_substZPow_odd, AlgHom.comp_apply, hf]

private lemma signSubst_mahlerAction_even_fixed {f_ev : RatFunc ℚ}
    (hf : signSubst (-1) f_ev = f_ev) (α : MonoidAlgebra ℤ ℤ⁰) :
    signSubst (-1) (mahlerAction α f_ev) = mahlerAction α f_ev := by
  rw [mahlerAction_eq_sum_support, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_zsmul, signSubst_substZPow_even_fixed hf m]

private lemma fixed_by_ker_of_mahler_hyp {d d₁ : ℕ} (hd : 1 < d) (hd₁ : d₁ ∣ d) [NeZero d]
    {f : RatFunc ℚ} {α₁ : MonoidAlgebra ℤ ℤ⁰}
    (hf_sym : invSymmetryPlus ∈ mahlerAnnihilator f)
    (hdef₁ : ∀ a ∈ α₁.coeff.support, isDefinedAt f (zetaComplex d ^ (a : ℤ)))
    (hinv₁ : ∀ (h : ℤ⁰) (u : (ZMod d)ˣ),
      (u : ZMod d) = ((h : ℤ) : ZMod d) → u ∈ (ZMod.unitsMap hd₁).ker →
        mahlerModHom d ((MonoidAlgebra.single h 1 - 1) * α₁) ∈
          Ideal.span {mahlerModHom d invSymmetryPlus}) :
    isDefinedAt (mahlerAction α₁ f) (zetaComplex d) ∧
      ∀ u ∈ (ZMod.unitsMap hd₁).ker,
        Complex.cyclotomicRingHom d u (evalComplex (mahlerAction α₁ f) (zetaComplex d)) =
          evalComplex (mahlerAction α₁ f) (zetaComplex d) := by
  have hd_pos : 0 < d := by omega
  have hF_def : isDefinedAt (mahlerAction α₁ f) (zetaComplex d) :=
    isDefinedAt_mahlerAction_of_ne_zero (zetaComplex_ne_zero d) hdef₁
  refine ⟨hF_def, fun u hu ↦ ?_⟩
  have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr hd.ne'
  have hv_pos : 0 < (u : ZMod d).val :=
    Nat.pos_of_ne_zero fun h0 ↦ u.ne_zero ((ZMod.val_eq_zero _).mp h0)
  let h : ℤ⁰ := ⟨((u : ZMod d).val : ℤ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩
  have hu_eq : (u : ZMod d) = ((h : ℤ) : ZMod d) := by
    rw [show (h : ℤ) = (((u : ZMod d).val : ℕ) : ℤ) from rfl, Int.cast_natCast,
      ZMod.natCast_zmod_val]
  have hcop_h : Int.gcd (h : ℤ) d = 1 := by
    change Int.gcd (((u : ZMod d).val : ℕ) : ℤ) d = 1
    rw [Int.gcd_natCast_natCast]
    exact Nat.coprime_iff_gcd_eq_one.mp (ZMod.val_coe_unit_coprime u)
  have hdef_diff : ∀ (b : ℤ⁰), b ∈ ((MonoidAlgebra.single h 1 - 1) * α₁).coeff.support →
      isDefinedAt f (zetaComplex d ^ (b : ℤ)) := by
    intro b hb
    rw [sub_mul, one_mul, Finsupp.mem_support_iff] at hb
    by_cases hb_α₁ : b ∈ α₁.coeff.support
    · exact hdef₁ b hb_α₁
    · rw [Finsupp.notMem_support_iff] at hb_α₁
      have hb_mul : (MonoidAlgebra.single h 1 * α₁).coeff b ≠ 0 := by
        intro h0
        apply hb
        change (MonoidAlgebra.single h 1 * α₁).coeff b - α₁.coeff b = 0
        rw [h0, hb_α₁, sub_zero]
      rw [monoidAlgebra_eq_sum_support α₁, Finset.mul_sum, coeff_finset_sum] at hb_mul
      obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb_mul
      rw [MonoidAlgebra.single_mul_single, one_mul] at hne
      have hba : h * a = b := by
        by_contra hneq
        exact hne (Finsupp.single_eq_of_ne (Ne.symm hneq))
      rw [← hba, Submonoid.coe_mul, mul_comm (h : ℤ)]
      exact isDefinedAt_zetaComplex_zpow_mul hd (hdef₁ a ha) hcop_h
  have hcyc := isCyclotomicFactor_mahlerAction_of_invSymmetryPlus hd_pos
    (hinv₁ h u hu_eq hu) hf_sym hdef_diff
  have heval0 : evalComplex (mahlerAction ((MonoidAlgebra.single h 1 - 1) * α₁) f)
      (zetaComplex d) = 0 := ((isCyclotomicFactor_iff_eval_zetaComplex hd_pos _).mp hcyc).2
  have hsplit : mahlerAction ((MonoidAlgebra.single h 1 - 1) * α₁) f =
      mahlerAction (MonoidAlgebra.single h 1) (mahlerAction α₁ f) - mahlerAction α₁ f := by
    rw [map_mul, mul_apply_eq_comp, map_sub, LinearMap.sub_apply, map_one, one_apply_eq_self]
  obtain ⟨hdef_h, heval_h⟩ :=
    evalComplex_mahlerAction_single_eq_cyclotomicRingHom hu_eq hF_def
  rw [hsplit, evalComplex_sub hdef_h hF_def, heval_h] at heval0
  exact sub_eq_zero.mp heval0

private lemma isCyclotomicFactor_mul_of_fixed_by_ker {d k : ℕ} (hd : 1 < d) (hk : k ∣ d)
    [NeZero d] {f : RatFunc ℚ} {α₁ α₂ : MonoidAlgebra ℤ ℤ⁰}
    (hF_def : isDefinedAt (mahlerAction α₁ f) (zetaComplex d))
    (hfixed : ∀ u ∈ (ZMod.unitsMap hk).ker,
      Complex.cyclotomicRingHom d u (evalComplex (mahlerAction α₁ f) (zetaComplex d)) =
        evalComplex (mahlerAction α₁ f) (zetaComplex d))
    (hcop₂ : ∀ a ∈ α₂.coeff.support, Int.gcd (a : ℤ) d = 1)
    (hcong : mahlerBracketCong k α₂ 0) :
    isCyclotomicFactor d (mahlerAction (α₁ * α₂) f) := by
  classical
  have hd_pos : 0 < d := by omega
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
    rw [hk0, zero_dvd_iff] at hk; omega
  have : NeZero k := ⟨hk_pos.ne'⟩
  have hζd : zetaComplex d ^ d = 1 := (isPrimitiveRoot_zetaComplex hd_pos).pow_eq_one
  set F := mahlerAction α₁ f
  have hF_mem : evalComplex F (zetaComplex d) ∈ Complex.cyclotomicIntermediateField d :=
    evalComplex_mem_cyclotomicIntermediateField hζd F
  have hF_def_a : ∀ (a : ℤ⁰) (ha : a ∈ α₂.coeff.support),
      isDefinedAt F (zetaComplex d ^ (a : ℤ)) ∧
        evalComplex F (zetaComplex d ^ (a : ℤ)) =
          Complex.cyclotomicRingHom d (intUnitOfGcdEqOne (a : ℤ) (hcop₂ a ha))
            (evalComplex F (zetaComplex d)) := by
    intro a ha
    let u := intUnitOfGcdEqOne (d := d) (a : ℤ) (hcop₂ a ha)
    have hpow : zetaComplex d ^ (a : ℤ) = zetaComplex d ^ (u : ZMod d).val := by
      rw [← zpow_natCast]
      apply zetaComplex_zpow_eq_of_zmod_eq hd_pos
      rw [Int.cast_natCast, ZMod.natCast_zmod_val, coe_intUnitOfGcdEqOne]
    rw [hpow]
    exact ⟨(isDefinedAt_pow_unit_iff u hζd F).mpr hF_def,
      (cyclotomicRingHom_evalComplex_of_pow_eq_one u hζd F).symm⟩
  have hact : mahlerAction (α₁ * α₂) f = mahlerAction α₂ F := by
    rw [mul_comm, map_mul, mul_apply_eq_comp]
  rw [hact, isCyclotomicFactor_iff_eval_zetaComplex hd_pos]
  obtain ⟨hdef_tot, heval_tot⟩ := isDefinedAt_mahlerAction_and_evalComplex
    (fun _ _ _ ↦ zetaComplex_ne_zero d) (fun a ha ↦ (hF_def_a a ha).1)
  refine ⟨hdef_tot, ?_⟩
  rw [heval_tot, ← Finset.sum_fiberwise_of_maps_to
    (s := α₂.coeff.support) (t := (Finset.univ : Finset (ZMod k)))
    (g := fun a : ℤ⁰ ↦ ((a : ℤ) : ZMod k)) (fun _ _ ↦ Finset.mem_univ _)]
  have hmod0 : mahlerModHom k α₂ = 0 :=
    (mahlerModHom_eq_zero_iff_mahlerBracketCong hk_pos α₂).mpr hcong
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  set S := α₂.coeff.support.filter (fun a : ℤ⁰ ↦ ((a : ℤ) : ZMod k) = r)
  by_cases hS : S.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hS
    have ha₀_supp : a₀ ∈ α₂.coeff.support := (Finset.mem_filter.mp ha₀).1
    have ha₀_r : ((a₀ : ℤ) : ZMod k) = r := (Finset.mem_filter.mp ha₀).2
    have hconst : ∑ a ∈ S, α₂.coeff a • evalComplex F (zetaComplex d ^ (a : ℤ)) =
        (∑ a ∈ S, α₂.coeff a) • evalComplex F (zetaComplex d ^ (a₀ : ℤ)) := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha_supp : a ∈ α₂.coeff.support := (Finset.mem_filter.mp ha).1
      have ha_r : ((a : ℤ) : ZMod k) = r := (Finset.mem_filter.mp ha).2
      rw [(hF_def_a a ha_supp).2, (hF_def_a a₀ ha₀_supp).2]
      set u_a := intUnitOfGcdEqOne (d := d) (a : ℤ) (hcop₂ a ha_supp)
      set u_0 := intUnitOfGcdEqOne (d := d) (a₀ : ℤ) (hcop₂ a₀ ha₀_supp)
      have hker : u_0⁻¹ * u_a ∈ (ZMod.unitsMap hk).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
        apply Units.ext
        change ZMod.castHom hk (ZMod k) (u_0 : ZMod d) = ZMod.castHom hk (ZMod k) (u_a : ZMod d)
        rw [coe_intUnitOfGcdEqOne, coe_intUnitOfGcdEqOne, map_intCast, map_intCast, ha₀_r, ha_r]
      have hfix := hfixed (u_0⁻¹ * u_a) hker
      have hu_eq : u_a = u_0 * (u_0⁻¹ * u_a) := by group
      congr 1
      calc Complex.cyclotomicRingHom d u_a (evalComplex F (zetaComplex d))
          = Complex.cyclotomicRingHom d (u_0 * (u_0⁻¹ * u_a)) (evalComplex F (zetaComplex d)) := by
            rw [← hu_eq]
        _ = Complex.cyclotomicRingHom d u_0 (evalComplex F (zetaComplex d)) := by
            rw [cyclotomicRingHom_mul_of_mem u_0 (u_0⁻¹ * u_a) hF_mem, hfix]
    rw [hconst, ← coeff_mahlerModHom k α₂ r, hmod0]
    simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]

/-- If $d > 1$, $d_1 \mid d$, $[1] + [-1] \in \mathrm{Ann}_R(f)$, $f$ is defined on
$\zeta_d^{\mathrm{Supp}(\alpha_1)}$, $([h] - [1])\alpha_1$ lies in $\langle [1] + [-1] \rangle$
modulo $d$ for every $\bar{h} \in \ker((\mathbb{Z}/d)^\times \to (\mathbb{Z}/d_1)^\times)$,
$\mathrm{Supp}(\alpha_2)$ is coprime to $d$, and $\alpha_2 \equiv 0 \pmod{[d_1]}$, then $\Phi_d$
is a factor of $(\alpha_1 \alpha_2) f$. -/
theorem isCyclotomicFactor_galois_part_a {d d₁ : ℕ} (hd : 1 < d) (hd₁ : d₁ ∣ d)
    {f : RatFunc ℚ} {α₁ α₂ : MonoidAlgebra ℤ ℤ⁰}
    (hf_sym : invSymmetryPlus ∈ mahlerAnnihilator f)
    (hdef₁ : ∀ a ∈ α₁.coeff.support, isDefinedAt f (zetaComplex d ^ (a : ℤ)))
    (hinv₁ : ∀ (h : ℤ⁰) (u : (ZMod d)ˣ),
      (u : ZMod d) = ((h : ℤ) : ZMod d) → u ∈ (ZMod.unitsMap hd₁).ker →
        mahlerModHom d ((MonoidAlgebra.single h 1 - 1) * α₁) ∈
          Ideal.span {mahlerModHom d invSymmetryPlus})
    (hcop₂ : ∀ a ∈ α₂.coeff.support, Int.gcd (a : ℤ) d = 1)
    (hcong : mahlerBracketCong d₁ α₂ 0) :
    isCyclotomicFactor d (mahlerAction (α₁ * α₂) f) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨hF_def, hfixed⟩ := fixed_by_ker_of_mahler_hyp hd hd₁ hf_sym hdef₁ hinv₁
  exact isCyclotomicFactor_mul_of_fixed_by_ker hd hd₁ hF_def hfixed hcop₂ hcong

/-- Half-modulus Galois lowering criterion: if $d > 1$, $d_1 \mid d$,
$[1] + [-1] \in \mathrm{Ann}_R(f)$, $f$ is defined on $\zeta_d^{\mathrm{Supp}(\alpha_1)}$,
$([h] - [1])\alpha_1$ lies in $\langle [1] + [-1] \rangle$ modulo $d$ for every
$\bar{h} \in \ker((\mathbb{Z}/d)^\times \to (\mathbb{Z}/d_1)^\times)$, $\mathrm{Supp}(\alpha_2)$
is coprime to $d$, $d_1 = 4 d_0$, $d / d_1$ is odd, $\alpha_1 (f(x) - f(-x))$ is defined and
vanishes at $\zeta_d$, and $\alpha_2 \equiv 0 \pmod{[d_1 / 2]}$, then $\Phi_d$ is a factor of
$(\alpha_1 \alpha_2) f$. -/
theorem isCyclotomicFactor_galois_part_b {d d₁ : ℕ} (hd : 1 < d) (hd₁ : d₁ ∣ d)
    {f : RatFunc ℚ} {α₁ α₂ : MonoidAlgebra ℤ ℤ⁰}
    (hf_sym : invSymmetryPlus ∈ mahlerAnnihilator f)
    (hdef₁ : ∀ a ∈ α₁.coeff.support, isDefinedAt f (zetaComplex d ^ (a : ℤ)))
    (hinv₁ : ∀ (h : ℤ⁰) (u : (ZMod d)ˣ),
      (u : ZMod d) = ((h : ℤ) : ZMod d) → u ∈ (ZMod.unitsMap hd₁).ker →
        mahlerModHom d ((MonoidAlgebra.single h 1 - 1) * α₁) ∈
          Ideal.span {mahlerModHom d invSymmetryPlus})
    (hcop₂ : ∀ a ∈ α₂.coeff.support, Int.gcd (a : ℤ) d = 1)
    (hd₁_4 : ∃ d₀ : ℕ, d₁ = 4 * d₀) (hodd : Odd (d / d₁))
    (hg_def : isDefinedAt (mahlerAction α₁ (f - signSubst (-1) f)) (zetaComplex d))
    (hg_zero : evalComplex (mahlerAction α₁ (f - signSubst (-1) f)) (zetaComplex d) = 0)
    (hcong : mahlerBracketCong (d₁ / 2) α₂ 0) :
    isCyclotomicFactor d (mahlerAction (α₁ * α₂) f) := by
  have hd_pos : 0 < d := by omega
  have : NeZero d := ⟨hd_pos.ne'⟩
  obtain ⟨d₀, hd₁_eq⟩ := hd₁_4
  have ⟨q, hq_eq⟩ := hd₁
  have hq_div : d / d₁ = q := by
    have hd₁_pos : 0 < d₁ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hq_eq; omega
    rw [hq_eq, Nat.mul_div_cancel_left q hd₁_pos]
  rw [hq_div] at hodd
  have hd₀_pos : 0 < d₀ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hd₁_eq; rw [hd₁_eq, zero_mul] at hq_eq; omega
  have hq_pos : 0 < q := by obtain ⟨s, hs⟩ := hodd; omega
  have hd_half : d = 2 * (2 * d₀ * q) := by rw [hq_eq, hd₁_eq]; ring
  have hk_eq : d₁ / 2 = 2 * d₀ := by omega
  have hk_dvd : d₁ / 2 ∣ d := ⟨2 * q, by rw [hq_eq, hk_eq, hd₁_eq]; ring⟩
  obtain ⟨hF_def, hfixed₁⟩ := fixed_by_ker_of_mahler_hyp hd hd₁ hf_sym hdef₁ hinv₁
  set F := mahlerAction α₁ f
  set G := mahlerAction α₁ (f - signSubst (-1) f)
  let f_ev : RatFunc ℚ := RatFunc.C (1 / 2) * (f + signSubst (-1) f)
  have hf_ev_sym : signSubst (-1) f_ev = f_ev := by
    simp only [f_ev, map_mul, map_add, signSubst_C, signSubst_signSubst, neg_mul_neg, one_mul,
      signSubst_one, AlgHom.id_apply, add_comm]
  set H_ev := mahlerAction α₁ f_ev
  have hHev_sym : signSubst (-1) H_ev = H_ev := signSubst_mahlerAction_even_fixed hf_ev_sym α₁
  have hHev_eq : H_ev = F - RatFunc.C (1 / 2) * G := by
    have hf_rel : f_ev = f - RatFunc.C (1 / 2) * (f - signSubst (-1) f) := by
      have h2 : RatFunc.C (1 / 2 : ℚ) + RatFunc.C (1 / 2 : ℚ) = 1 := by
        rw [← map_add]; norm_num
      dsimp only [f_ev]
      linear_combination f * h2
    rw [show H_ev = mahlerAction α₁ f_ev from rfl, hf_rel, map_sub, mahlerAction_C_mul]
  obtain ⟨hG_mul_def, hG_mul_eval⟩ := isDefinedAt_C_mul (1 / 2 : ℚ) hg_def
  have hHev_def : isDefinedAt H_ev (zetaComplex d) := by
    rw [hHev_eq]; exact isDefinedAt_sub hF_def hG_mul_def
  have hHev_eval : evalComplex H_ev (zetaComplex d) = evalComplex F (zetaComplex d) := by
    rw [hHev_eq, evalComplex_sub hF_def hG_mul_def, hG_mul_eval, hg_zero, mul_zero, sub_zero]
  have hv_sq : ((2 * d₀ * q + 1 : ℕ) : ZMod d) * ((2 * d₀ * q + 1 : ℕ) : ZMod d) = 1 := by
    rw [← Nat.cast_mul, show (2 * d₀ * q + 1) * (2 * d₀ * q + 1) = d * (d₀ * q + 1) + 1 by
      rw [hq_eq, hd₁_eq]; ring, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      zero_add, Nat.cast_one]
  let v : (ZMod d)ˣ := ⟨((2 * d₀ * q + 1 : ℕ) : ZMod d), ((2 * d₀ * q + 1 : ℕ) : ZMod d),
    hv_sq, hv_sq⟩
  have hv_val : (v : ZMod d).val = 2 * d₀ * q + 1 :=
    ZMod.val_natCast_of_lt (by nlinarith)
  have hζd : zetaComplex d ^ d = 1 := (isPrimitiveRoot_zetaComplex hd_pos).pow_eq_one
  have hv_fix : Complex.cyclotomicRingHom d v (evalComplex F (zetaComplex d)) =
      evalComplex F (zetaComplex d) := by
    rw [← hHev_eval, cyclotomicRingHom_evalComplex_of_pow_eq_one v hζd H_ev, hv_val,
      pow_succ, zetaComplex_pow_half (by positivity : 0 < 2 * d₀ * q) hd_half, neg_one_mul]
    have hdef_neg : isDefinedAt H_ev (((-1 : ℤˣ) : ℤ) • zetaComplex d) := by
      rw [← isDefinedAt_signSubst_iff, hHev_sym]; exact hHev_def
    have he := (isDefinedAt_signSubst_and_evalComplex hdef_neg).2
    rw [hHev_sym] at he
    simpa using he.symm
  have hF_mem : evalComplex F (zetaComplex d) ∈ Complex.cyclotomicIntermediateField d :=
    evalComplex_mem_cyclotomicIntermediateField hζd F
  apply isCyclotomicFactor_mul_of_fixed_by_ker hd hk_dvd hF_def _ hcop₂ hcong
  intro w hw
  have : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr hd.ne'
  have hw_pos : 1 ≤ (w : ZMod d).val :=
    Nat.pos_of_ne_zero fun h0 ↦ w.ne_zero ((ZMod.val_eq_zero _).mp h0)
  have hw_mod : ((w : ZMod d).val : ZMod (d₁ / 2)) = 1 := by
    have h1 := congrArg (fun x : (ZMod (d₁ / 2))ˣ ↦ (x : ZMod (d₁ / 2))) (MonoidHom.mem_ker.mp hw)
    change ZMod.castHom hk_dvd (ZMod (d₁ / 2)) (w : ZMod d) = 1 at h1
    rw [← ZMod.natCast_zmod_val (w : ZMod d), map_natCast] at h1
    exact h1
  obtain ⟨m, hm⟩ : d₁ / 2 ∣ (w : ZMod d).val - 1 :=
    (Nat.modEq_iff_dvd' hw_pos).mp
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hw_mod)).symm
  rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
  · apply hfixed₁ w
    rw [MonoidHom.mem_ker]
    apply Units.ext
    change ZMod.castHom hd₁ (ZMod d₁) (w : ZMod d) = 1
    rw [← ZMod.natCast_zmod_val (w : ZMod d), map_natCast]
    have hw_eq : (w : ZMod d).val = d₁ * t + 1 := by
      have hm_eq : d₁ / 2 * m = d₁ * t := by rw [ht, hk_eq, hd₁_eq]; ring
      omega
    rw [hw_eq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_one]
  · have hvw : v⁻¹ * w ∈ (ZMod.unitsMap hd₁).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
      apply Units.ext
      change ZMod.castHom hd₁ (ZMod d₁) (v : ZMod d) = ZMod.castHom hd₁ (ZMod d₁) (w : ZMod d)
      rw [← ZMod.natCast_zmod_val (w : ZMod d), map_natCast, map_natCast]
      obtain ⟨s, hs⟩ := hodd
      have h1 : 2 * d₀ * q + 1 = d₁ * s + (2 * d₀ + 1) := by rw [hs, hd₁_eq]; ring
      have h2 : (w : ZMod d).val = d₁ * t + (2 * d₀ + 1) := by
        have hm_eq : d₁ / 2 * m = d₁ * t + 2 * d₀ := by rw [ht, hk_eq, hd₁_eq]; ring
        omega
      rw [h1, h2]
      simp
    have hw_fac : w = v * (v⁻¹ * w) := by group
    rw [hw_fac, cyclotomicRingHom_mul_of_mem v (v⁻¹ * w) hF_mem, hfixed₁ _ hvw, hv_fix]

/-! ### Section 4.3: Proposition 4.1 (Motivating Fekete Examples) -/

private lemma isDefinedAt_feketeSeed_of_ne_one {z : ℂ} (hz : z ≠ 1) :
    isDefinedAt (RatFunc.X / (1 - RatFunc.X)) z ∧
      evalComplex (RatFunc.X / (1 - RatFunc.X)) z = z / (1 - z) := by
  have hdiv : (RatFunc.X / (1 - RatFunc.X) : RatFunc ℚ) =
      algebraMap ℚ[X] (RatFunc ℚ) X / algebraMap ℚ[X] (RatFunc ℚ) (1 - X) := by
    simp [map_sub, map_one, RatFunc.algebraMap_X]
  have hQ : Polynomial.aeval z (1 - X : ℚ[X]) ≠ 0 := by
    simpa [map_sub, map_one, Polynomial.aeval_X] using sub_ne_zero.mpr hz.symm
  refine ⟨(isDefinedAt_iff_exists_div _ _).mpr ⟨_, _, hdiv, hQ⟩, ?_⟩
  rw [evalComplex_eq_div_of_eq_div hdiv hQ]
  simp

private lemma zetaComplex_pow_ne_one_of_not_dvd {d a : ℕ} (hd : 0 < d) (hndvd : ¬ d ∣ a) :
    zetaComplex d ^ a ≠ 1 := fun h ↦
  hndvd ((isPrimitiveRoot_zetaComplex hd).dvd_of_pow_eq_one a h)

/-- Explicit expansion $\psi_{21} = [1] - [3] - [7] + [21]$ in $\mathbb{Z}[\mathbb{Z}^\circ]$. -/
theorem mahlerPsi_21 :
    mahlerPsi 21 =
      MonoidAlgebra.single 1 1 -
        MonoidAlgebra.single ⟨3, mem_nonZeroDivisors_of_ne_zero (by decide)⟩ 1 -
        MonoidAlgebra.single ⟨7, mem_nonZeroDivisors_of_ne_zero (by decide)⟩ 1 +
        MonoidAlgebra.single ⟨21, mem_nonZeroDivisors_of_ne_zero (by decide)⟩ 1 := by
  have h21 : mahlerPsi 21 = mahlerPsi 3 * mahlerPsi 7 :=
    mahlerPsi_mul_of_coprime (by decide : Nat.Coprime 3 7)
  rw [h21, mahlerPsi_prime Nat.prime_three, mahlerPsi_prime (by decide : Nat.Prime 7)]
  simp only [Nat.cast_ofNat]
  have hmul :
      MonoidAlgebra.single (⟨3, mem_nonZeroDivisors_of_ne_zero (by decide)⟩ : ℤ⁰) (1 : ℤ) *
        MonoidAlgebra.single (⟨7, mem_nonZeroDivisors_of_ne_zero (by decide)⟩ : ℤ⁰) (1 : ℤ) =
        MonoidAlgebra.single (⟨21, mem_nonZeroDivisors_of_ne_zero (by decide)⟩ : ℤ⁰) (1 : ℤ) := by
    rw [MonoidAlgebra.single_mul_single, one_mul]; congr 1
  have h1 : (1 : MonoidAlgebra ℤ ℤ⁰) = MonoidAlgebra.single 1 1 := MonoidAlgebra.one_def
  rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hmul, ← h1]
  abel

/-- The modified Fekete rational function $\tilde{F}_{21}$ is defined at $\zeta_{24}$ and satisfies
$\tilde{F}_{21}(\zeta_{24}) = \zeta_{24}^6$. -/
theorem evalComplex_modifiedFekete_21_zetaComplex_24 :
    isDefinedAt (modifiedFekete 21) (zetaComplex 24) ∧
      evalComplex (modifiedFekete 21) (zetaComplex 24) = zetaComplex 24 ^ 6 := by
  set ζ := zetaComplex 24
  have hζ24 : ζ ^ 24 = 1 := (isPrimitiveRoot_zetaComplex (by decide : 0 < 24)).pow_eq_one
  have hζ12 : ζ ^ 12 = -1 := zetaComplex_pow_half (by decide : 0 < 12) rfl
  have hcyc : ζ ^ 8 - ζ ^ 4 + 1 = 0 := by
    have hfac : (ζ ^ 4 + 1) * (ζ ^ 8 - ζ ^ 4 + 1) = 0 := by linear_combination hζ12
    have hne : ζ ^ 4 + 1 ≠ 0 := by
      intro h0
      have h4 : ζ ^ 4 = -1 := eq_neg_of_add_eq_zero_left h0
      have h8 : ζ ^ 8 = 1 := by calc ζ ^ 8 = (ζ ^ 4) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [h4]
        _ = 1 := by norm_num
      exact zetaComplex_pow_ne_one_of_not_dvd (by decide : 0 < 24) (by decide : ¬ 24 ∣ 8) h8
    exact (mul_eq_zero.mp hfac).resolve_left hne
  have h1 : 1 - ζ ≠ 0 := by
    simpa using sub_ne_zero.mpr (zetaComplex_pow_ne_one_of_not_dvd (by decide)
      (by decide : ¬ 24 ∣ 1)).symm
  have h3 : 1 - ζ ^ 3 ≠ 0 := sub_ne_zero.mpr (zetaComplex_pow_ne_one_of_not_dvd (by decide)
    (by decide : ¬ 24 ∣ 3)).symm
  have h7 : 1 - ζ ^ 7 ≠ 0 := sub_ne_zero.mpr (zetaComplex_pow_ne_one_of_not_dvd (by decide)
    (by decide : ¬ 24 ∣ 7)).symm
  have h21 : 1 - ζ ^ 21 ≠ 0 := sub_ne_zero.mpr (zetaComplex_pow_ne_one_of_not_dvd (by decide)
    (by decide : ¬ 24 ∣ 21)).symm
  have hterm : ∀ (k : ℕ) (hk : ¬ 24 ∣ k),
      isDefinedAt (substZPow ⟨(k : ℤ), mem_nonZeroDivisors_of_ne_zero
        (fun h0 ↦ hk (by rw [Int.natCast_eq_zero.mp h0]; simp))⟩
        (RatFunc.X / (1 - RatFunc.X))) ζ ∧
      evalComplex (substZPow ⟨(k : ℤ), mem_nonZeroDivisors_of_ne_zero
        (fun h0 ↦ hk (by rw [Int.natCast_eq_zero.mp h0]; simp))⟩
        (RatFunc.X / (1 - RatFunc.X))) ζ = ζ ^ k / (1 - ζ ^ k) := by
    intro k hk
    have hne := zetaComplex_pow_ne_one_of_not_dvd (by decide : 0 < 24) hk
    obtain ⟨hd, he⟩ := isDefinedAt_feketeSeed_of_ne_one hne
    obtain ⟨hd', he'⟩ := isDefinedAt_substZPow_and_evalComplex
      (m := ⟨(k : ℤ), mem_nonZeroDivisors_of_ne_zero
        (fun h0 ↦ hk (by rw [Int.natCast_eq_zero.mp h0]; simp))⟩)
      (fun _ ↦ zetaComplex_ne_zero 24) (by simpa using hd)
    exact ⟨hd', he'.trans (by simpa [ζ] using he)⟩
  obtain ⟨hd1, he1⟩ := hterm 1 (by decide)
  obtain ⟨hd3, he3⟩ := hterm 3 (by decide)
  obtain ⟨hd7, he7⟩ := hterm 7 (by decide)
  obtain ⟨hd21, he21⟩ := hterm 21 (by decide)
  simp only [Nat.cast_ofNat] at hd3 he3 hd7 he7 hd21 he21
  have hF21 : modifiedFekete 21 =
      substZPow 1 (RatFunc.X / (1 - RatFunc.X)) -
        substZPow ⟨3, mem_nonZeroDivisors_of_ne_zero (by decide)⟩ (RatFunc.X / (1 - RatFunc.X)) -
        substZPow ⟨7, mem_nonZeroDivisors_of_ne_zero (by decide)⟩ (RatFunc.X / (1 - RatFunc.X)) +
        substZPow ⟨21, mem_nonZeroDivisors_of_ne_zero (by decide)⟩
          (RatFunc.X / (1 - RatFunc.X)) := by
    rw [modifiedFekete_eq_necklaceRatFunc (by decide : 1 < 21), necklaceRatFunc_def, mahlerPsi_21]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, mahlerAction_single,
      one_zsmul]
  rw [hF21]
  have hd1' : isDefinedAt (substZPow 1 (RatFunc.X / (1 - RatFunc.X))) ζ := hd1
  have he1' : evalComplex (substZPow 1 (RatFunc.X / (1 - RatFunc.X))) ζ =
      ζ ^ 1 / (1 - ζ ^ 1) := he1
  refine ⟨isDefinedAt_add (isDefinedAt_sub (isDefinedAt_sub hd1' hd3) hd7) hd21, ?_⟩
  rw [evalComplex_add (isDefinedAt_sub (isDefinedAt_sub hd1' hd3) hd7) hd21,
    evalComplex_sub (isDefinedAt_sub hd1' hd3) hd7, evalComplex_sub hd1' hd3, he1', he3, he7, he21,
    pow_one]
  have hp1 : ζ / (1 - ζ) - ζ ^ 3 / (1 - ζ ^ 3) = (ζ + ζ ^ 2) / (1 - ζ ^ 3) := by
    rw [div_sub_div _ _ h1 h3, div_eq_div_iff (mul_ne_zero h1 h3) h3]; ring
  have hp2 : ζ ^ 7 / (1 - ζ ^ 7) - ζ ^ 21 / (1 - ζ ^ 21) =
      (ζ ^ 7 + ζ ^ 14) / (1 - ζ ^ 21) := by
    rw [div_sub_div _ _ h7 h21, div_eq_div_iff (mul_ne_zero h7 h21) h21]; ring
  have hp3 : (ζ ^ 7 + ζ ^ 14) / (1 - ζ ^ 21) = -(ζ ^ 10 + ζ ^ 17) / (1 - ζ ^ 3) := by
    rw [div_eq_div_iff h21 h3]
    linear_combination -(ζ ^ 7 + ζ ^ 14) * hζ24
  have hsum : ζ / (1 - ζ) - ζ ^ 3 / (1 - ζ ^ 3) - ζ ^ 7 / (1 - ζ ^ 7) + ζ ^ 21 / (1 - ζ ^ 21) =
      (ζ + ζ ^ 2 + ζ ^ 10 + ζ ^ 17) / (1 - ζ ^ 3) := by
    have hre : ζ / (1 - ζ) - ζ ^ 3 / (1 - ζ ^ 3) - ζ ^ 7 / (1 - ζ ^ 7) + ζ ^ 21 / (1 - ζ ^ 21) =
        (ζ / (1 - ζ) - ζ ^ 3 / (1 - ζ ^ 3)) - (ζ ^ 7 / (1 - ζ ^ 7) - ζ ^ 21 / (1 - ζ ^ 21)) := by
      ring
    rw [hre, hp1, hp2, hp3, neg_div, sub_neg_eq_add, ← add_div]
    ring
  rw [hsum, div_eq_iff h3]
  linear_combination (ζ ^ 9 + ζ ^ 5 + ζ ^ 2 + ζ) * hcyc

/-- The modified Fekete rational function $\tilde{F}_{15}$ is defined at $\zeta_{20}$ and satisfies
$\tilde{F}_{15}(\zeta_{20}) = \zeta_{20}^8 - \zeta_{20}^{12} = \zeta_{20}^2 - \zeta_{20}^{-2}$. -/
theorem evalComplex_modifiedFekete_15_zetaComplex_20 :
    isDefinedAt (modifiedFekete 15) (zetaComplex 20) ∧
      evalComplex (modifiedFekete 15) (zetaComplex 20) =
        zetaComplex 20 ^ 8 - zetaComplex 20 ^ 12 ∧
      zetaComplex 20 ^ 8 - zetaComplex 20 ^ 12 =
        zetaComplex 20 ^ 2 - (zetaComplex 20)⁻¹ ^ 2 := by
  set ζ := zetaComplex 20
  have hζ20 : ζ ^ 20 = 1 := (isPrimitiveRoot_zetaComplex (by decide : 0 < 20)).pow_eq_one
  have hζ10 : ζ ^ 10 = -1 := zetaComplex_pow_half (by decide : 0 < 10) rfl
  have h1 : 1 - ζ ≠ 0 := by
    simpa using sub_ne_zero.mpr (zetaComplex_pow_ne_one_of_not_dvd (by decide)
      (by decide : ¬ 20 ∣ 1)).symm
  have h3 : 1 - ζ ^ 3 ≠ 0 := sub_ne_zero.mpr (zetaComplex_pow_ne_one_of_not_dvd (by decide)
    (by decide : ¬ 20 ∣ 3)).symm
  have h5 : 1 - ζ ^ 5 ≠ 0 := sub_ne_zero.mpr (zetaComplex_pow_ne_one_of_not_dvd (by decide)
    (by decide : ¬ 20 ∣ 5)).symm
  have h15 : 1 - ζ ^ 15 ≠ 0 := sub_ne_zero.mpr (zetaComplex_pow_ne_one_of_not_dvd (by decide)
    (by decide : ¬ 20 ∣ 15)).symm
  have hterm : ∀ (k : ℕ) (hk : ¬ 20 ∣ k),
      isDefinedAt (substZPow ⟨(k : ℤ), mem_nonZeroDivisors_of_ne_zero
        (fun h0 ↦ hk (by rw [Int.natCast_eq_zero.mp h0]; simp))⟩
        (RatFunc.X / (1 - RatFunc.X))) ζ ∧
      evalComplex (substZPow ⟨(k : ℤ), mem_nonZeroDivisors_of_ne_zero
        (fun h0 ↦ hk (by rw [Int.natCast_eq_zero.mp h0]; simp))⟩
        (RatFunc.X / (1 - RatFunc.X))) ζ = ζ ^ k / (1 - ζ ^ k) := by
    intro k hk
    have hne := zetaComplex_pow_ne_one_of_not_dvd (by decide : 0 < 20) hk
    obtain ⟨hd, he⟩ := isDefinedAt_feketeSeed_of_ne_one hne
    obtain ⟨hd', he'⟩ := isDefinedAt_substZPow_and_evalComplex
      (m := ⟨(k : ℤ), mem_nonZeroDivisors_of_ne_zero
        (fun h0 ↦ hk (by rw [Int.natCast_eq_zero.mp h0]; simp))⟩)
      (fun _ ↦ zetaComplex_ne_zero 20) (by simpa using hd)
    exact ⟨hd', he'.trans (by simpa [ζ] using he)⟩
  obtain ⟨hd1, he1⟩ := hterm 1 (by decide)
  obtain ⟨hd3, he3⟩ := hterm 3 (by decide)
  obtain ⟨hd5, he5⟩ := hterm 5 (by decide)
  obtain ⟨hd15, he15⟩ := hterm 15 (by decide)
  simp only [Nat.cast_ofNat] at hd3 he3 hd5 he5 hd15 he15
  have hF15 : modifiedFekete 15 =
      substZPow 1 (RatFunc.X / (1 - RatFunc.X)) -
        substZPow ⟨3, mem_nonZeroDivisors_of_ne_zero (by decide)⟩ (RatFunc.X / (1 - RatFunc.X)) -
        substZPow ⟨5, mem_nonZeroDivisors_of_ne_zero (by decide)⟩ (RatFunc.X / (1 - RatFunc.X)) +
        substZPow ⟨15, mem_nonZeroDivisors_of_ne_zero (by decide)⟩
          (RatFunc.X / (1 - RatFunc.X)) := by
    rw [modifiedFekete_eq_necklaceRatFunc (by decide : 1 < 15), necklaceRatFunc_def, mahlerPsi_15]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, mahlerAction_single,
      one_zsmul]
  have hd1' : isDefinedAt (substZPow 1 (RatFunc.X / (1 - RatFunc.X))) ζ := hd1
  have he1' : evalComplex (substZPow 1 (RatFunc.X / (1 - RatFunc.X))) ζ =
      ζ ^ 1 / (1 - ζ ^ 1) := he1
  refine ⟨by rw [hF15]; exact isDefinedAt_add (isDefinedAt_sub (isDefinedAt_sub hd1' hd3) hd5) hd15,
    ?_, ?_⟩
  · rw [hF15, evalComplex_add (isDefinedAt_sub (isDefinedAt_sub hd1' hd3) hd5) hd15,
      evalComplex_sub (isDefinedAt_sub hd1' hd3) hd5, evalComplex_sub hd1' hd3, he1', he3, he5,
      he15, pow_one]
    have hp1 : ζ / (1 - ζ) - ζ ^ 5 / (1 - ζ ^ 5) =
        (ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) / (1 - ζ ^ 5) := by
      rw [div_sub_div _ _ h1 h5, div_eq_div_iff (mul_ne_zero h1 h5) h5]; ring
    have hp2 : ζ ^ 3 / (1 - ζ ^ 3) - ζ ^ 15 / (1 - ζ ^ 15) =
        (ζ ^ 3 + ζ ^ 6 + ζ ^ 9 + ζ ^ 12) / (1 - ζ ^ 15) := by
      rw [div_sub_div _ _ h3 h15, div_eq_div_iff (mul_ne_zero h3 h15) h15]; ring
    have hp3 : (ζ ^ 3 + ζ ^ 6 + ζ ^ 9 + ζ ^ 12) / (1 - ζ ^ 15) =
        -(ζ ^ 8 + ζ ^ 11 + ζ ^ 14 + ζ ^ 17) / (1 - ζ ^ 5) := by
      rw [div_eq_div_iff h15 h5]
      linear_combination -(ζ ^ 3 + ζ ^ 6 + ζ ^ 9 + ζ ^ 12) * hζ20
    have hre : ζ / (1 - ζ) - ζ ^ 3 / (1 - ζ ^ 3) - ζ ^ 5 / (1 - ζ ^ 5) + ζ ^ 15 / (1 - ζ ^ 15) =
        (ζ / (1 - ζ) - ζ ^ 5 / (1 - ζ ^ 5)) - (ζ ^ 3 / (1 - ζ ^ 3) - ζ ^ 15 / (1 - ζ ^ 15)) := by
      ring
    rw [hre, hp1, hp2, hp3]
    have hcomb : (ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) / (1 - ζ ^ 5) -
        -(ζ ^ 8 + ζ ^ 11 + ζ ^ 14 + ζ ^ 17) / (1 - ζ ^ 5) =
        (ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 8 + ζ ^ 11 + ζ ^ 14 + ζ ^ 17) / (1 - ζ ^ 5) := by
      rw [neg_div, sub_neg_eq_add, ← add_div]; ring
    rw [hcomb, div_eq_iff h5]
    linear_combination (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ) * hζ10
  · have hinv2 : ζ⁻¹ ^ 2 = -ζ ^ 8 := by
      have hne : ζ ^ 2 ≠ 0 := pow_ne_zero 2 (zetaComplex_ne_zero 20)
      rw [inv_pow, inv_eq_iff_eq_inv, inv_eq_of_mul_eq_one_right]
      linear_combination -hζ10
    rw [hinv2]
    linear_combination -ζ ^ 2 * hζ10

/-- If $p$ is prime and $p \equiv 1 \pmod 4$, then $\Phi_{24}$ is a factor of
$\tilde{F}_{3 \times 7 \times p}$. -/
theorem isCyclotomicFactor_24_modifiedFekete_21_mul_prime {p : ℕ} (hp : p.Prime)
    (hmod : p ≡ 1 [MOD 4]) :
    isCyclotomicFactor 24 (modifiedFekete (3 * 7 * p)) := by
  have hne2 : p ≠ 2 := fun h ↦ by subst h; norm_num [Nat.ModEq] at hmod
  have hne3 : p ≠ 3 := fun h ↦ by subst h; norm_num [Nat.ModEq] at hmod
  have hne7 : p ≠ 7 := fun h ↦ by subst h; norm_num [Nat.ModEq] at hmod
  have hcop21 : Nat.Coprime 21 p := by
    have hc3 : Nat.Coprime 3 p := (Nat.prime_three.coprime_iff_not_dvd).mpr fun hdvd ↦
      hne3 ((hp.eq_one_or_self_of_dvd 3 hdvd).resolve_left (by decide)).symm
    have hc7 : Nat.Coprime 7 p := ((by decide : Nat.Prime 7).coprime_iff_not_dvd).mpr fun hdvd ↦
      hne7 ((hp.eq_one_or_self_of_dvd 7 hdvd).resolve_left (by decide)).symm
    exact hc3.mul_left hc7
  have hcop24 : Int.gcd (p : ℤ) 24 = 1 := by
    change Int.gcd (p : ℤ) ((24 : ℕ) : ℤ) = 1
    rw [Int.gcd_natCast_natCast, ← Nat.coprime_iff_gcd_eq_one]
    have hc2 : Nat.Coprime p 2 := (Nat.prime_two.coprime_iff_not_dvd).mpr (fun hdvd ↦
      hne2 ((hp.eq_one_or_self_of_dvd 2 hdvd).resolve_left (by decide)).symm) |>.symm
    have hc3 : Nat.Coprime p 3 := (Nat.prime_three.coprime_iff_not_dvd).mpr (fun hdvd ↦
      hne3 ((hp.eq_one_or_self_of_dvd 3 hdvd).resolve_left (by decide)).symm) |>.symm
    have : (24 : ℕ) = 2 ^ 3 * 3 := by decide
    rw [this]; exact (hc2.pow_right 3).mul_right hc3
  have hgt1 : 1 < 3 * 7 * p := by have := hp.two_le; omega
  rw [modifiedFekete_eq_necklaceRatFunc hgt1, show 3 * 7 * p = p * 21 by ring,
    necklaceRatFunc_mul_of_coprime hcop21.symm,
    ← modifiedFekete_eq_necklaceRatFunc (by decide : 1 < 21),
    necklaceRatFunc_def, mahlerPsi_prime hp, map_sub, LinearMap.sub_apply, map_one,
    one_apply_eq_self]
  obtain ⟨hdef, heval⟩ := evalComplex_modifiedFekete_21_zetaComplex_24
  let u := intUnitOfGcdEqOne (d := 24) (p : ℤ) hcop24
  obtain ⟨hdef_p, heval_p⟩ := evalComplex_mahlerAction_single_eq_cyclotomicRingHom
    (d := 24)
    (a := ⟨(p : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hp.ne_zero)⟩)
    (u := u) (coe_intUnitOfGcdEqOne (p : ℤ) hcop24) hdef
  rw [isCyclotomicFactor_iff_eval_zetaComplex (by decide : 0 < 24)]
  refine ⟨isDefinedAt_sub hdef hdef_p, ?_⟩
  rw [evalComplex_sub hdef hdef_p, heval_p, heval, map_pow,
    Complex.cyclotomicRingHom_apply_of_pow_eq_one u
      (isPrimitiveRoot_zetaComplex (by decide : 0 < 24)).pow_eq_one,
    ← pow_mul, mul_comm]
  have hpow6 : zetaComplex 24 ^ (6 * (u : ZMod 24).val) = zetaComplex 24 ^ 6 := by
    rw [← zpow_natCast, ← zpow_natCast]
    apply zetaComplex_zpow_eq_of_zmod_eq (by decide : 0 < 24)
    have h6 : (6 : ZMod 24) * ((p : ℕ) : ZMod 24) = (6 : ZMod 24) := by
      obtain ⟨k, hk⟩ : 4 ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_le).mp hmod.symm
      have hp_eq : p = 4 * k + 1 := by omega
      rw [hp_eq]; push_cast
      have h24 : (24 : ZMod 24) = 0 := by decide
      linear_combination (k : ZMod 24) * h24
    rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      coe_intUnitOfGcdEqOne, Int.cast_natCast]
    exact h6
  rw [hpow6, sub_self]

/-- If $p$ is prime and $p \equiv 1 \pmod 5$, then $\Phi_{20}$ is a factor of
$\tilde{F}_{3 \times 5 \times p}$. -/
theorem isCyclotomicFactor_20_modifiedFekete_15_mul_prime {p : ℕ} (hp : p.Prime)
    (hmod : p ≡ 1 [MOD 5]) :
    isCyclotomicFactor 20 (modifiedFekete (3 * 5 * p)) := by
  have hne2 : p ≠ 2 := fun h ↦ by subst h; norm_num [Nat.ModEq] at hmod
  have hne3 : p ≠ 3 := fun h ↦ by subst h; norm_num [Nat.ModEq] at hmod
  have hne5 : p ≠ 5 := fun h ↦ by subst h; norm_num [Nat.ModEq] at hmod
  have hcop15 : Nat.Coprime 15 p := by
    have hc3 : Nat.Coprime 3 p := (Nat.prime_three.coprime_iff_not_dvd).mpr fun hdvd ↦
      hne3 ((hp.eq_one_or_self_of_dvd 3 hdvd).resolve_left (by decide)).symm
    have hc5 : Nat.Coprime 5 p := ((by decide : Nat.Prime 5).coprime_iff_not_dvd).mpr fun hdvd ↦
      hne5 ((hp.eq_one_or_self_of_dvd 5 hdvd).resolve_left (by decide)).symm
    exact hc3.mul_left hc5
  have hcop20 : Int.gcd (p : ℤ) 20 = 1 := by
    change Int.gcd (p : ℤ) ((20 : ℕ) : ℤ) = 1
    rw [Int.gcd_natCast_natCast, ← Nat.coprime_iff_gcd_eq_one]
    have hc2 : Nat.Coprime p 2 := (Nat.prime_two.coprime_iff_not_dvd).mpr (fun hdvd ↦
      hne2 ((hp.eq_one_or_self_of_dvd 2 hdvd).resolve_left (by decide)).symm) |>.symm
    have hc5 : Nat.Coprime p 5 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd).mpr (fun hdvd ↦
      hne5 ((hp.eq_one_or_self_of_dvd 5 hdvd).resolve_left (by decide)).symm) |>.symm
    have : (20 : ℕ) = 2 ^ 2 * 5 := by decide
    rw [this]; exact (hc2.pow_right 2).mul_right hc5
  have hgt1 : 1 < 3 * 5 * p := by have := hp.two_le; omega
  rw [modifiedFekete_eq_necklaceRatFunc hgt1, show 3 * 5 * p = p * 15 by ring,
    necklaceRatFunc_mul_of_coprime hcop15.symm,
    ← modifiedFekete_eq_necklaceRatFunc (by decide : 1 < 15),
    necklaceRatFunc_def, mahlerPsi_prime hp, map_sub, LinearMap.sub_apply, map_one,
    one_apply_eq_self]
  obtain ⟨hdef, heval, _⟩ := evalComplex_modifiedFekete_15_zetaComplex_20
  let u := intUnitOfGcdEqOne (d := 20) (p : ℤ) hcop20
  obtain ⟨hdef_p, heval_p⟩ := evalComplex_mahlerAction_single_eq_cyclotomicRingHom
    (d := 20)
    (a := ⟨(p : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hp.ne_zero)⟩)
    (u := u) (coe_intUnitOfGcdEqOne (p : ℤ) hcop20) hdef
  rw [isCyclotomicFactor_iff_eval_zetaComplex (by decide : 0 < 20)]
  refine ⟨isDefinedAt_sub hdef hdef_p, ?_⟩
  rw [evalComplex_sub hdef hdef_p, heval_p, heval, map_sub, map_pow, map_pow,
    Complex.cyclotomicRingHom_apply_of_pow_eq_one u
      (isPrimitiveRoot_zetaComplex (by decide : 0 < 20)).pow_eq_one,
    ← pow_mul, ← pow_mul, mul_comm (u : ZMod 20).val 8, mul_comm (u : ZMod 20).val 12]
  have hmul4 : ∀ c : ℕ, 4 ∣ c → zetaComplex 20 ^ (c * (u : ZMod 20).val) = zetaComplex 20 ^ c := by
    intro c hc
    obtain ⟨m, rfl⟩ := hc
    obtain ⟨k, hk⟩ : 5 ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_le).mp hmod.symm
    have hp_eq : p = 5 * k + 1 := by omega
    rw [← zpow_natCast, ← zpow_natCast]
    apply zetaComplex_zpow_eq_of_zmod_eq (by decide : 0 < 20)
    rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      coe_intUnitOfGcdEqOne, Int.cast_natCast, hp_eq]
    push_cast
    have h20 : (20 : ZMod 20) = 0 := by decide
    linear_combination (m : ZMod 20) * (k : ZMod 20) * h20
  rw [hmul4 8 (by decide), hmul4 12 (by decide), sub_self]

/-! ### Section 4.4: Example 4.6, Proposition 4.3, Remark 4.4, and Counterexamples -/

/-- Explicit description $\ker((\mathbb{Z}/24\mathbb{Z})^\times \to (\mathbb{Z}/8\mathbb{Z})^\times)
= \{\overline{1}, \overline{17}\}$. -/
theorem example46_ker_unitsMap_24_8 (u : (ZMod 24)ˣ) :
    u ∈ (ZMod.unitsMap (by decide : 8 ∣ 24)).ker ↔
      (u : ZMod 24) = 1 ∨ (u : ZMod 24) = 17 := by
  decide +revert

/-- Modulo-$24$ factorization $\phi_{24}(([17] - [1]) \psi_{21}) =
([7] - [1])\,\phi_{24}([1] + [-1])$. -/
theorem example46_mahlerModHom_17_sub_1_psi21 :
    let h17 : ℤ⁰ := ⟨17, mem_nonZeroDivisors_of_ne_zero (by decide)⟩
    mahlerModHom 24 ((MonoidAlgebra.single h17 1 - 1) * mahlerPsi 21) =
      (MonoidAlgebra.single (7 : ZMod 24) 1 - MonoidAlgebra.single (1 : ZMod 24) 1) *
        mahlerModHom 24 invSymmetryPlus := by
  dsimp only
  rw [mahlerPsi_21, invSymmetryPlus_def, map_mul, map_sub, map_one, map_add, map_sub, map_sub,
    map_add, MonoidAlgebra.one_def]
  simp only [mahlerModHom_single, OneMemClass.coe_one, coe_negOneNonZeroInt, Int.cast_one,
    Int.cast_neg, Int.cast_ofNat, sub_mul, mul_add, mul_sub, MonoidAlgebra.single_mul_single,
    one_mul, mul_one]
  have h17_3 : (17 : ZMod 24) * 3 = 3 := by decide
  have h17_7 : (17 : ZMod 24) * 7 = 23 := by decide
  have h17_21 : (17 : ZMod 24) * 21 = 21 := by decide
  have h7_n1 : (7 : ZMod 24) * (-1) = 17 := by decide
  have hn1 : (-1 : ZMod 24) = 23 := by decide
  rw [h17_3, h17_7, h17_21, h7_n1, hn1]
  abel

private lemma example46_inv_hyp (h : ℤ⁰) (u : (ZMod 24)ˣ)
    (hu_eq : (u : ZMod 24) = ((h : ℤ) : ZMod 24))
    (hu : u ∈ (ZMod.unitsMap (by decide : 8 ∣ 24)).ker) :
    mahlerModHom 24 ((MonoidAlgebra.single h 1 - 1) * mahlerPsi 21) ∈
      Ideal.span {mahlerModHom 24 invSymmetryPlus} := by
  rcases (example46_ker_unitsMap_24_8 u).mp hu with h1 | h17
  · have h0 : mahlerModHom 24 ((MonoidAlgebra.single h 1 - 1) * mahlerPsi 21) = 0 := by
      rw [map_mul, map_sub, mahlerModHom_single, map_one, ← hu_eq, h1, MonoidAlgebra.one_def,
        sub_self, zero_mul]
    rw [h0]
    exact Submodule.zero_mem _
  · let a17 : ℤ⁰ := ⟨17, mem_nonZeroDivisors_of_ne_zero (by decide)⟩
    have hEq : mahlerModHom 24 (MonoidAlgebra.single h 1 - 1) =
        mahlerModHom 24 (MonoidAlgebra.single a17 1 - 1) := by
      rw [map_sub, map_sub, mahlerModHom_single, mahlerModHom_single, ← hu_eq, h17]
      rfl
    rw [map_mul, hEq, ← map_mul, example46_mahlerModHom_17_sub_1_psi21]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

private lemma prime_mod4_coprime_24_and_21 {p : ℕ} (hp : p.Prime) (hmod : p ≡ 1 [MOD 4]) :
    Nat.Coprime 21 p ∧ Int.gcd (p : ℤ) 24 = 1 := by
  have hne2 : p ≠ 2 := fun h ↦ by subst h; norm_num [Nat.ModEq] at hmod
  have hne3 : p ≠ 3 := fun h ↦ by subst h; norm_num [Nat.ModEq] at hmod
  have hne7 : p ≠ 7 := fun h ↦ by subst h; norm_num [Nat.ModEq] at hmod
  have hc2 : Nat.Coprime p 2 := ((Nat.prime_two.coprime_iff_not_dvd).mpr fun hdvd ↦
    hne2 ((hp.eq_one_or_self_of_dvd 2 hdvd).resolve_left (by decide)).symm).symm
  have hc3 : Nat.Coprime 3 p := (Nat.prime_three.coprime_iff_not_dvd).mpr fun hdvd ↦
    hne3 ((hp.eq_one_or_self_of_dvd 3 hdvd).resolve_left (by decide)).symm
  have hc7 : Nat.Coprime 7 p := ((by decide : Nat.Prime 7).coprime_iff_not_dvd).mpr fun hdvd ↦
    hne7 ((hp.eq_one_or_self_of_dvd 7 hdvd).resolve_left (by decide)).symm
  refine ⟨hc3.mul_left hc7, ?_⟩
  change Int.gcd (p : ℤ) ((24 : ℕ) : ℤ) = 1
  rw [Int.gcd_natCast_natCast, ← Nat.coprime_iff_gcd_eq_one, show (24 : ℕ) = 2 ^ 3 * 3 by decide]
  exact (hc2.pow_right 3).mul_right hc3.symm

private lemma support_mahlerPsi_21_subset {a : ℤ⁰} (ha : a ∈ (mahlerPsi 21).coeff.support) :
    ∃ k ∈ ({1, 3, 7, 21} : Finset ℕ), (a : ℤ) = (k : ℤ) := by
  obtain ⟨d, hd, _, had⟩ := mem_support_mahlerPsi_iff.mp ha
  have hdiv : Nat.divisors 21 = {1, 3, 7, 21} := by decide
  exact ⟨d, hdiv ▸ hd, had⟩

private lemma coprime_support_mahlerPsi_prime {p d : ℕ} (hp : p.Prime)
    (hcop : Int.gcd (p : ℤ) d = 1) :
    ∀ a ∈ (mahlerPsi p).coeff.support, Int.gcd (a : ℤ) d = 1 := by
  intro a ha
  obtain ⟨k, hk, _, hak⟩ := mem_support_mahlerPsi_iff.mp ha
  simp only [hp.divisors, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · rw [hak]; simp
  · rw [hak]; exact hcop

/-- For $f \in \mathbb{Q}(X)$ with $[1] + [-1] \in \mathrm{Ann}_R(f)$ defined on
$\zeta_{24}^{\mathrm{Supp}(\psi_{21})}$ and prime $p \equiv 1 \pmod 8$, $\Phi_{24}$ is a factor
of $M_{3 \times 7 \times p}(f)$. -/
theorem example46_isCyclotomicFactor_24 {f : RatFunc ℚ} {p : ℕ}
    (hf_sym : invSymmetryPlus ∈ mahlerAnnihilator f)
    (hdef : ∀ a ∈ (mahlerPsi 21).coeff.support, isDefinedAt f (zetaComplex 24 ^ (a : ℤ)))
    (hp : p.Prime) (hmod : p ≡ 1 [MOD 8]) :
    isCyclotomicFactor 24 (necklaceRatFunc (3 * 7 * p) f) := by
  have hmod4 : p ≡ 1 [MOD 4] := hmod.of_dvd (by decide : 4 ∣ 8)
  obtain ⟨hcop21, hcop24⟩ := prime_mod4_coprime_24_and_21 hp hmod4
  rw [necklaceRatFunc_def, show 3 * 7 * p = 21 * p by ring, mahlerPsi_mul_of_coprime hcop21]
  apply isCyclotomicFactor_galois_part_a (d₁ := 8) (by decide) (by decide) hf_sym hdef
    example46_inv_hyp (coprime_support_mahlerPsi_prime hp hcop24)
  rw [← mahlerModHom_eq_zero_iff_mahlerBracketCong (by decide : 0 < 8), mahlerPsi_prime hp,
    map_sub, map_one, mahlerModHom_single]
  have hp8 : ((p : ℤ) : ZMod 8) = 1 := by
    rw [Int.cast_natCast]
    exact (ZMod.natCast_eq_natCast_iff p 1 8).mpr hmod
  rw [hp8, MonoidAlgebra.one_def, sub_self]

/-- If $f(x) + f(1/x) = C$ is constant, $f$ is defined at $\zeta_{24}^a$ for
$a \in \{1, 3, 7, 21\}$, and $p \equiv 1 \pmod 8$ is prime, then $\Phi_{24}$ is a factor of
$M_{3 \times 7 \times p}(f)$. -/
theorem isCyclotomicFactor_24_necklaceRatFunc_21_mul_prime_mod8 {f : RatFunc ℚ} {C : ℚ} {p : ℕ}
    (hf_sym : f + substZPow negOneNonZeroInt f = RatFunc.C C)
    (hdef : ∀ a ∈ ({1, 3, 7, 21} : Finset ℕ), isDefinedAt f (zetaComplex 24 ^ a))
    (hp : p.Prime) (hmod : p ≡ 1 [MOD 8]) :
    isCyclotomicFactor 24 (necklaceRatFunc (3 * 7 * p) f) := by
  let f₁ : RatFunc ℚ := f - RatFunc.C (C / 2)
  have hf₁_sym : invSymmetryPlus ∈ mahlerAnnihilator f₁ := by
    rw [mem_mahlerAnnihilator_iff, mahlerAction_invSymmetryPlus]
    simp only [f₁, map_sub, substZPow_C]
    have h2 : RatFunc.C (C / 2) + RatFunc.C (C / 2) = RatFunc.C C := by
      rw [← map_add]; congr 1; ring
    linear_combination hf_sym - h2
  have hgt1 : 1 < 3 * 7 * p := by have := hp.two_le; omega
  have hneck : necklaceRatFunc (3 * 7 * p) f = necklaceRatFunc (3 * 7 * p) f₁ := by
    simp only [f₁, necklaceRatFunc_sub, necklaceRatFunc_C_of_one_lt hgt1, sub_zero]
  rw [hneck]
  apply example46_isCyclotomicFactor_24 hf₁_sym _ hp hmod
  intro a ha
  obtain ⟨k, hk, hak⟩ := support_mahlerPsi_21_subset ha
  rw [hak, zpow_natCast]
  exact isDefinedAt_sub (hdef k hk) (isDefinedAt_C (C / 2) _)

/-- If $f(x) + f(1/x) = C$ is constant, $f$ is defined at $\pm \zeta_{24}^a$ for
$a \in \{1, 3, 7, 21\}$, $M_{21}(f(x) - f(-x))(\zeta_{24}) = 0$, and $p \equiv 1 \pmod 4$ is
prime, then $\Phi_{24}$ is a factor of $M_{3 \times 7 \times p}(f)$. -/
theorem isCyclotomicFactor_24_necklaceRatFunc_21_mul_prime_mod4 {f : RatFunc ℚ} {C : ℚ} {p : ℕ}
    (hf_sym : f + substZPow negOneNonZeroInt f = RatFunc.C C)
    (hdef : ∀ a ∈ ({1, 3, 7, 21} : Finset ℕ), isDefinedAt f (zetaComplex 24 ^ a))
    (hdef_neg : ∀ a ∈ ({1, 3, 7, 21} : Finset ℕ), isDefinedAt f (-(zetaComplex 24 ^ a)))
    (hg_zero : evalComplex (necklaceRatFunc 21 (f - signSubst (-1) f)) (zetaComplex 24) = 0)
    (hp : p.Prime) (hmod : p ≡ 1 [MOD 4]) :
    isCyclotomicFactor 24 (necklaceRatFunc (3 * 7 * p) f) := by
  let f₁ : RatFunc ℚ := f - RatFunc.C (C / 2)
  have hf₁_sym : invSymmetryPlus ∈ mahlerAnnihilator f₁ := by
    rw [mem_mahlerAnnihilator_iff, mahlerAction_invSymmetryPlus]
    simp only [f₁, map_sub, substZPow_C]
    have h2 : RatFunc.C (C / 2) + RatFunc.C (C / 2) = RatFunc.C C := by
      rw [← map_add]; congr 1; ring
    linear_combination hf_sym - h2
  have hg_eq : f₁ - signSubst (-1) f₁ = f - signSubst (-1) f := by
    simp only [f₁, map_sub, signSubst_C]
    ring
  have hg_def : isDefinedAt (mahlerAction (mahlerPsi 21) (f₁ - signSubst (-1) f₁))
      (zetaComplex 24) := by
    rw [hg_eq]
    refine isDefinedAt_mahlerAction_of_ne_zero (zetaComplex_ne_zero 24) fun a ha ↦ ?_
    obtain ⟨k, hk, hak⟩ := support_mahlerPsi_21_subset ha
    rw [hak, zpow_natCast]
    refine isDefinedAt_sub (hdef k hk) ?_
    rw [isDefinedAt_signSubst_iff]
    simpa using hdef_neg k hk
  obtain ⟨hcop21, hcop24⟩ := prime_mod4_coprime_24_and_21 hp hmod
  have hgt1 : 1 < 3 * 7 * p := by have := hp.two_le; omega
  have hneck : necklaceRatFunc (3 * 7 * p) f = mahlerAction (mahlerPsi 21 * mahlerPsi p) f₁ := by
    rw [show necklaceRatFunc (3 * 7 * p) f = necklaceRatFunc (3 * 7 * p) f₁ by
        simp only [f₁, necklaceRatFunc_sub, necklaceRatFunc_C_of_one_lt hgt1, sub_zero],
      necklaceRatFunc_def, show 3 * 7 * p = 21 * p by ring, mahlerPsi_mul_of_coprime hcop21]
  rw [hneck]
  apply isCyclotomicFactor_galois_part_b (d₁ := 8) (by decide) (by decide) hf₁_sym
    (fun a ha ↦ by
      obtain ⟨k, hk, hak⟩ := support_mahlerPsi_21_subset ha
      rw [hak, zpow_natCast]
      exact isDefinedAt_sub (hdef k hk) (isDefinedAt_C (C / 2) _))
    example46_inv_hyp (coprime_support_mahlerPsi_prime hp hcop24)
    ⟨2, rfl⟩ (by decide) hg_def (by rw [hg_eq, ← necklaceRatFunc_def]; exact hg_zero)
  rw [← mahlerModHom_eq_zero_iff_mahlerBracketCong (by decide : 0 < 8 / 2), mahlerPsi_prime hp,
    map_sub, map_one, mahlerModHom_single]
  have hp4 : ((p : ℤ) : ZMod (8 / 2)) = 1 := by
    rw [Int.cast_natCast]
    exact (ZMod.natCast_eq_natCast_iff p 1 4).mpr hmod
  rw [hp4, MonoidAlgebra.one_def, sub_self]

/-- For $h(x) = x / (1 - x^2)$, the necklace rational function $M_{21}(h)$ is defined and vanishes
at $\zeta_{24}$. -/
theorem evalComplex_necklaceRatFunc_21_odd_seed_zetaComplex_24 :
    isDefinedAt (necklaceRatFunc 21 (RatFunc.X / (1 - RatFunc.X ^ 2))) (zetaComplex 24) ∧
      evalComplex (necklaceRatFunc 21 (RatFunc.X / (1 - RatFunc.X ^ 2))) (zetaComplex 24) = 0 := by
  set ζ := zetaComplex 24
  have hζ24 : ζ ^ 24 = 1 := (isPrimitiveRoot_zetaComplex (by decide : 0 < 24)).pow_eq_one
  have hζ12 : ζ ^ 12 = -1 := zetaComplex_pow_half (by decide : 0 < 12) rfl
  have hterm : ∀ (k : ℕ) (hk : ¬ 24 ∣ 2 * k),
      isDefinedAt (substZPow ⟨(k : ℤ), mem_nonZeroDivisors_of_ne_zero
        (fun h0 ↦ hk (by rw [Int.natCast_eq_zero.mp h0]; simp))⟩
        (RatFunc.X / (1 - RatFunc.X ^ 2))) ζ ∧
      evalComplex (substZPow ⟨(k : ℤ), mem_nonZeroDivisors_of_ne_zero
        (fun h0 ↦ hk (by rw [Int.natCast_eq_zero.mp h0]; simp))⟩
        (RatFunc.X / (1 - RatFunc.X ^ 2))) ζ = ζ ^ k / (1 - (ζ ^ k) ^ 2) := by
    intro k hk
    have hdiv : (RatFunc.X / (1 - RatFunc.X ^ 2) : RatFunc ℚ) =
        algebraMap ℚ[X] (RatFunc ℚ) X / algebraMap ℚ[X] (RatFunc ℚ) (1 - X ^ 2) := by
      simp [map_sub, map_one, map_pow, RatFunc.algebraMap_X]
    have hne : 1 - (ζ ^ k) ^ 2 ≠ 0 := by
      rw [← pow_mul, mul_comm]
      exact sub_ne_zero.mpr (zetaComplex_pow_ne_one_of_not_dvd (by decide) hk).symm
    have hQ : Polynomial.aeval (ζ ^ k) (1 - X ^ 2 : ℚ[X]) ≠ 0 := by
      simpa [map_sub, map_one, map_pow, Polynomial.aeval_X] using hne
    have hd : isDefinedAt (RatFunc.X / (1 - RatFunc.X ^ 2)) (ζ ^ k) :=
      (isDefinedAt_iff_exists_div _ _).mpr ⟨_, _, hdiv, hQ⟩
    have he : evalComplex (RatFunc.X / (1 - RatFunc.X ^ 2)) (ζ ^ k) =
        ζ ^ k / (1 - (ζ ^ k) ^ 2) := by
      rw [evalComplex_eq_div_of_eq_div hdiv hQ]; simp
    obtain ⟨hd', he'⟩ := isDefinedAt_substZPow_and_evalComplex
      (m := ⟨(k : ℤ), mem_nonZeroDivisors_of_ne_zero
        (fun h0 ↦ hk (by rw [Int.natCast_eq_zero.mp h0]; simp))⟩)
      (fun _ ↦ zetaComplex_ne_zero 24) (by simpa using hd)
    exact ⟨hd', he'.trans (by simpa [ζ] using he)⟩
  obtain ⟨hd1, he1⟩ := hterm 1 (by decide)
  obtain ⟨hd3, he3⟩ := hterm 3 (by decide)
  obtain ⟨hd7, he7⟩ := hterm 7 (by decide)
  obtain ⟨hd21, he21⟩ := hterm 21 (by decide)
  simp only [Nat.cast_ofNat] at hd3 he3 hd7 he7 hd21 he21
  have hN21 : necklaceRatFunc 21 (RatFunc.X / (1 - RatFunc.X ^ 2)) =
      substZPow 1 (RatFunc.X / (1 - RatFunc.X ^ 2)) -
        substZPow ⟨3, mem_nonZeroDivisors_of_ne_zero (by decide)⟩
          (RatFunc.X / (1 - RatFunc.X ^ 2)) -
        substZPow ⟨7, mem_nonZeroDivisors_of_ne_zero (by decide)⟩
          (RatFunc.X / (1 - RatFunc.X ^ 2)) +
        substZPow ⟨21, mem_nonZeroDivisors_of_ne_zero (by decide)⟩
          (RatFunc.X / (1 - RatFunc.X ^ 2)) := by
    rw [necklaceRatFunc_def, mahlerPsi_21]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, mahlerAction_single,
      one_zsmul]
  rw [hN21]
  have hd1' : isDefinedAt (substZPow 1 (RatFunc.X / (1 - RatFunc.X ^ 2))) ζ := hd1
  have he1' : evalComplex (substZPow 1 (RatFunc.X / (1 - RatFunc.X ^ 2))) ζ =
      ζ ^ 1 / (1 - (ζ ^ 1) ^ 2) := he1
  refine ⟨isDefinedAt_add (isDefinedAt_sub (isDefinedAt_sub hd1' hd3) hd7) hd21, ?_⟩
  rw [evalComplex_add (isDefinedAt_sub (isDefinedAt_sub hd1' hd3) hd7) hd21,
    evalComplex_sub (isDefinedAt_sub hd1' hd3) hd7, evalComplex_sub hd1' hd3, he1', he3, he7, he21,
    pow_one]
  have hd2 : 1 - ζ ^ 2 ≠ 0 := sub_ne_zero.mpr (zetaComplex_pow_ne_one_of_not_dvd (by decide)
    (by decide : ¬ 24 ∣ 2)).symm
  have hd6 : 1 - ζ ^ 6 ≠ 0 := sub_ne_zero.mpr (zetaComplex_pow_ne_one_of_not_dvd (by decide)
    (by decide : ¬ 24 ∣ 6)).symm
  have hd14 : 1 - ζ ^ 14 ≠ 0 := sub_ne_zero.mpr (zetaComplex_pow_ne_one_of_not_dvd (by decide)
    (by decide : ¬ 24 ∣ 14)).symm
  have hd42 : 1 - ζ ^ 42 ≠ 0 := sub_ne_zero.mpr (zetaComplex_pow_ne_one_of_not_dvd (by decide)
    (by decide : ¬ 24 ∣ 42)).symm
  have hp1 : ζ / (1 - ζ ^ 2) - ζ ^ 3 / (1 - (ζ ^ 3) ^ 2) = ζ * (1 + ζ ^ 4) / (1 - ζ ^ 6) := by
    rw [show (ζ ^ 3) ^ 2 = ζ ^ 6 by ring, div_sub_div _ _ hd2 hd6,
      div_eq_div_iff (mul_ne_zero hd2 hd6) hd6]
    ring
  have hp2 : ζ ^ 7 / (1 - (ζ ^ 7) ^ 2) - ζ ^ 21 / (1 - (ζ ^ 21) ^ 2) =
      ζ ^ 7 * (1 + ζ ^ 28) / (1 - ζ ^ 42) := by
    rw [show (ζ ^ 7) ^ 2 = ζ ^ 14 by ring, show (ζ ^ 21) ^ 2 = ζ ^ 42 by ring,
      div_sub_div _ _ hd14 hd42, div_eq_div_iff (mul_ne_zero hd14 hd42) hd42]
    ring
  have hp3 : ζ ^ 7 * (1 + ζ ^ 28) / (1 - ζ ^ 42) = ζ * (1 + ζ ^ 4) / (1 - ζ ^ 6) := by
    rw [div_eq_div_iff hd42 hd6]
    have h42 : ζ ^ 42 = -ζ ^ 6 := by
      calc ζ ^ 42 = ζ ^ 24 * ζ ^ 12 * ζ ^ 6 := by ring
        _ = 1 * (-1) * ζ ^ 6 := by rw [hζ24, hζ12]
        _ = -ζ ^ 6 := by ring
    have h28 : ζ ^ 28 = ζ ^ 4 := by
      calc ζ ^ 28 = ζ ^ 24 * ζ ^ 4 := by ring
        _ = ζ ^ 4 := by rw [hζ24, one_mul]
    rw [h42, h28]
    linear_combination -(ζ + ζ ^ 5) * hζ12
  have hre : ζ / (1 - ζ ^ 2) - ζ ^ 3 / (1 - (ζ ^ 3) ^ 2) - ζ ^ 7 / (1 - (ζ ^ 7) ^ 2) +
      ζ ^ 21 / (1 - (ζ ^ 21) ^ 2) =
      (ζ / (1 - ζ ^ 2) - ζ ^ 3 / (1 - (ζ ^ 3) ^ 2)) -
        (ζ ^ 7 / (1 - (ζ ^ 7) ^ 2) - ζ ^ 21 / (1 - (ζ ^ 21) ^ 2)) := by ring
  rw [hre, hp1, hp2, hp3, sub_self]

/-- For $f(x) = (1 - x) / (1 + x)$, the $24$-th cyclotomic polynomial $\Phi_{24}$ is a factor of
$M_{105}(f)$. -/
theorem remark44_isCyclotomicFactor_24_necklaceRatFunc_105 :
    isCyclotomicFactor 24 (necklaceRatFunc 105 ((1 - RatFunc.X) / (1 + RatFunc.X))) := by
  let f : RatFunc ℚ := (1 - RatFunc.X) / (1 + RatFunc.X)
  have h1pX : (1 + (RatFunc.X : RatFunc ℚ)) ≠ 0 := by
    have hp : (1 + X : ℚ[X]) ≠ 0 := fun h ↦ by
      have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 0) h; simp at hc
    simpa using RatFunc.algebraMap_ne_zero hp
  have h1mX : (1 - (RatFunc.X : RatFunc ℚ)) ≠ 0 := by
    have hp : (1 - X : ℚ[X]) ≠ 0 := fun h ↦ by
      have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 0) h; simp at hc
    simpa using RatFunc.algebraMap_ne_zero hp
  have hf_sym : f + substZPow negOneNonZeroInt f = RatFunc.C 0 := by
    simp only [f, map_div₀, map_sub, map_add, map_one, substZPow_X, coe_negOneNonZeroInt,
      zpow_neg_one, map_zero]
    conv_lhs => arg 2; rw [← mul_div_mul_right _ _ RatFunc.X_ne_zero]
    have hn : (1 - (RatFunc.X : RatFunc ℚ)⁻¹) * RatFunc.X = -(1 - RatFunc.X) := by
      rw [sub_mul, one_mul, inv_mul_cancel₀ RatFunc.X_ne_zero]; ring
    have hd : (1 + (RatFunc.X : RatFunc ℚ)⁻¹) * RatFunc.X = 1 + RatFunc.X := by
      rw [add_mul, one_mul, inv_mul_cancel₀ RatFunc.X_ne_zero]; ring
    rw [hn, hd, neg_div, add_neg_cancel]
  have hf_def_of : ∀ z : ℂ, z ≠ -1 → isDefinedAt f z := by
    intro z hz
    rw [isDefinedAt_iff_exists_div]
    refine ⟨1 - X, 1 + X, by simp [f], ?_⟩
    simpa [map_add, map_one, Polynomial.aeval_X] using fun h ↦ hz (eq_neg_of_add_eq_zero_right h)
  have hdef : ∀ a ∈ ({1, 3, 7, 21} : Finset ℕ), isDefinedAt f (zetaComplex 24 ^ a) := by
    intro a ha
    apply hf_def_of
    intro hneg
    have h2 : zetaComplex 24 ^ (2 * a) = 1 := by
      rw [mul_comm, pow_mul, hneg]; norm_num
    have hdvd : 24 ∣ 2 * a :=
      (isPrimitiveRoot_zetaComplex (by decide : 0 < 24)).dvd_of_pow_eq_one _ h2
    fin_cases ha <;> omega
  have hdef_neg : ∀ a ∈ ({1, 3, 7, 21} : Finset ℕ), isDefinedAt f (-(zetaComplex 24 ^ a)) := by
    intro a ha
    apply hf_def_of
    intro hneg
    have h1 : zetaComplex 24 ^ a = 1 := by linear_combination -hneg
    have hdvd : 24 ∣ a := (isPrimitiveRoot_zetaComplex (by decide : 0 < 24)).dvd_of_pow_eq_one _ h1
    fin_cases ha <;> omega
  have hg_eq : f - signSubst (-1) f = RatFunc.C (-4) * (RatFunc.X / (1 - RatFunc.X ^ 2)) := by
    simp only [f, map_div₀, map_sub, map_add, map_one, signSubst_X, Units.val_neg, Units.val_one,
      neg_smul, one_zsmul, sub_neg_eq_add, ← sub_eq_add_neg]
    rw [div_sub_div _ _ h1pX h1mX, ← mul_div_assoc]
    have h1mX2 : (1 + (RatFunc.X : RatFunc ℚ)) * (1 - RatFunc.X) = 1 - RatFunc.X ^ 2 := by ring
    rw [h1mX2]
    congr 1
    have hcast : RatFunc.C (-4 : ℚ) = (-4 : RatFunc ℚ) := by simp
    rw [hcast]
    ring
  have hg_zero : evalComplex (necklaceRatFunc 21 (f - signSubst (-1) f)) (zetaComplex 24) = 0 := by
    rw [hg_eq, necklaceRatFunc_def, mahlerAction_C_mul, ← necklaceRatFunc_def]
    obtain ⟨hd, he⟩ := evalComplex_necklaceRatFunc_21_odd_seed_zetaComplex_24
    rw [(isDefinedAt_C_mul (-4 : ℚ) hd).2, he, mul_zero]
  exact isCyclotomicFactor_24_necklaceRatFunc_21_mul_prime_mod4 hf_sym hdef hdef_neg hg_zero
    (by decide : Nat.Prime 5) (by decide : 5 ≡ 1 [MOD 4])

/-- On $f_0(x) = x / (1 - x)$, which satisfies $f_0(x) + f_0(1/x) = -1$, definedness at
$\pm \zeta_{24}^a$ for $a \in \{1, 3, 7, 21\}$, and $M_{21}(f_0(x) - f_0(-x))(\zeta_{24}) = 0$,
divisibility of $M_{3 \cdot 7 \cdot p}(f_0)$ by $\Phi_{24}$ fails at the non-prime integers
$p = 1$, $p = 9$, and $p = 209 = 11 \times 19$ satisfying $p \equiv 1 \pmod 4$. -/
theorem not_isCyclotomicFactor_24_necklaceRatFunc_fekete_counterexamples :
    let f₀ : RatFunc ℚ := RatFunc.X / (1 - RatFunc.X)
    (f₀ + substZPow negOneNonZeroInt f₀ = RatFunc.C (-1)) ∧
    (∀ a ∈ ({1, 3, 7, 21} : Finset ℕ),
      isDefinedAt f₀ (zetaComplex 24 ^ a) ∧ isDefinedAt f₀ (-(zetaComplex 24 ^ a))) ∧
    evalComplex (necklaceRatFunc 21 (f₀ - signSubst (-1) f₀)) (zetaComplex 24) = 0 ∧
    ¬ isCyclotomicFactor 24 (necklaceRatFunc (3 * 7 * 1) f₀) ∧
    ¬ isCyclotomicFactor 24 (necklaceRatFunc (3 * 7 * 9) f₀) ∧
    (209 ≡ 1 [MOD 4] ∧ Nat.Coprime 42 209 ∧
      ¬ isCyclotomicFactor 24 (necklaceRatFunc (3 * 7 * 209) f₀)) := by
  let f₀ : RatFunc ℚ := RatFunc.X / (1 - RatFunc.X)
  have h1pX : (1 + (RatFunc.X : RatFunc ℚ)) ≠ 0 := by
    have hp : (1 + X : ℚ[X]) ≠ 0 := fun h ↦ by
      have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 0) h; simp at hc
    simpa using RatFunc.algebraMap_ne_zero hp
  have h1mX : (1 - (RatFunc.X : RatFunc ℚ)) ≠ 0 := by
    have hp : (1 - X : ℚ[X]) ≠ 0 := fun h ↦ by
      have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 0) h; simp at hc
    simpa using RatFunc.algebraMap_ne_zero hp
  have hsym : f₀ + substZPow negOneNonZeroInt f₀ = RatFunc.C (-1) := by
    simpa [f₀] using feketeSeed_add_inv
  have hdef_all : ∀ a ∈ ({1, 3, 7, 21} : Finset ℕ),
      isDefinedAt f₀ (zetaComplex 24 ^ a) ∧ isDefinedAt f₀ (-(zetaComplex 24 ^ a)) := by
    intro a ha
    refine ⟨(isDefinedAt_feketeSeed_of_ne_one ?_).1, (isDefinedAt_feketeSeed_of_ne_one ?_).1⟩
    · intro h1
      have hdvd := (isPrimitiveRoot_zetaComplex (by decide : 0 < 24)).dvd_of_pow_eq_one a h1
      fin_cases ha <;> omega
    · intro hneg
      have h2 : zetaComplex 24 ^ (2 * a) = 1 := by
        rw [mul_comm, pow_mul, show zetaComplex 24 ^ a = -1 by linear_combination -hneg]; norm_num
      have hdvd := (isPrimitiveRoot_zetaComplex (by decide : 0 < 24)).dvd_of_pow_eq_one _ h2
      fin_cases ha <;> omega
  have hg_eq : f₀ - signSubst (-1) f₀ = RatFunc.C 2 * (RatFunc.X / (1 - RatFunc.X ^ 2)) := by
    simp only [f₀, map_div₀, map_sub, map_one, signSubst_X, Units.val_neg, Units.val_one,
      neg_smul, one_zsmul, sub_neg_eq_add]
    rw [div_sub_div _ _ h1mX h1pX, ← mul_div_assoc]
    have h1mX2 : (1 - (RatFunc.X : RatFunc ℚ)) * (1 + RatFunc.X) = 1 - RatFunc.X ^ 2 := by ring
    rw [h1mX2]
    congr 1
    have hcast : RatFunc.C (2 : ℚ) = (2 : RatFunc ℚ) := by simp
    rw [hcast]
    ring
  have hg_zero :
      evalComplex (necklaceRatFunc 21 (f₀ - signSubst (-1) f₀)) (zetaComplex 24) = 0 := by
    rw [hg_eq, necklaceRatFunc_def, mahlerAction_C_mul, ← necklaceRatFunc_def]
    obtain ⟨hd, he⟩ := evalComplex_necklaceRatFunc_21_odd_seed_zetaComplex_24
    rw [(isDefinedAt_C_mul (2 : ℚ) hd).2, he, mul_zero]
  obtain ⟨hF21_def, hF21_eval⟩ := evalComplex_modifiedFekete_21_zetaComplex_24
  have hζ6_ne : zetaComplex 24 ^ 6 ≠ 0 := pow_ne_zero 6 (zetaComplex_ne_zero 24)
  have hnot1 : ¬ isCyclotomicFactor 24 (necklaceRatFunc (3 * 7 * 1) f₀) := by
    rw [isCyclotomicFactor_iff_eval_zetaComplex (by decide : 0 < 24),
      show 3 * 7 * 1 = 21 by rfl, ← modifiedFekete_eq_necklaceRatFunc (by decide : 1 < 21)]
    rintro ⟨_, h0⟩
    exact hζ6_ne (hF21_eval.symm.trans h0)
  have hnot9 : ¬ isCyclotomicFactor 24 (necklaceRatFunc (3 * 7 * 9) f₀) := by
    have hpsi189 : mahlerPsi (3 * 7 * 9) = mahlerPsi 21 := by
      ext a
      rw [coeff_mahlerPsi, coeff_mahlerPsi]
      have hdiv21 : Nat.divisors 21 = {1, 3, 7, 21} := by decide
      have hdiv189 : Nat.divisors (3 * 7 * 9) = {1, 3, 7, 9, 21, 27, 63, 189} := by decide
      by_cases hpos : 0 < (a : ℤ)
      · rw [hdiv189, hdiv21]
        generalize (a : ℤ).toNat = n
        by_cases hm : n ∈ ({1, 3, 7, 21} : Finset ℕ)
        · have hm' : n ∈ ({1, 3, 7, 9, 21, 27, 63, 189} : Finset ℕ) := by
            fin_cases hm <;> decide
          rw [ite_eq_left ⟨hpos, hm'⟩, ite_eq_left ⟨hpos, hm⟩]
        · by_cases hm' : n ∈ ({1, 3, 7, 9, 21, 27, 63, 189} : Finset ℕ)
          · rw [ite_eq_left ⟨hpos, hm'⟩, ite_eq_right (fun h ↦ hm h.2)]
            apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
            intro hsq
            have h9dvd : (3 * 3) ∣ n := by
              fin_cases hm' <;> simp_all
            exact (by decide : ¬ IsUnit (3 : ℕ)) (hsq 3 h9dvd)
          · rw [ite_eq_right (fun h ↦ hm' h.2), ite_eq_right (fun h ↦ hm h.2)]
      · rw [ite_eq_right (fun h ↦ hpos h.1), ite_eq_right (fun h ↦ hpos h.1)]
    rw [necklaceRatFunc_def, hpsi189, ← necklaceRatFunc_def]
    exact hnot1
  have hnot209 : ¬ isCyclotomicFactor 24 (necklaceRatFunc (3 * 7 * 209) f₀) := by
    rw [isCyclotomicFactor_iff_eval_zetaComplex (by decide : 0 < 24)]
    rintro ⟨_, h0⟩
    have hsplit : necklaceRatFunc (3 * 7 * 209) f₀ =
        mahlerAction (mahlerPsi 11 * mahlerPsi 19) (modifiedFekete 21) := by
      rw [show 3 * 7 * 209 = (11 * 19) * 21 by decide,
        necklaceRatFunc_mul_of_coprime (by decide : Nat.Coprime (11 * 19) 21),
        ← modifiedFekete_eq_necklaceRatFunc (by decide : 1 < 21),
        necklaceRatFunc_def, mahlerPsi_mul_of_coprime (by decide : Nat.Coprime 11 19)]
    let a11 : ℤ⁰ := ⟨11, mem_nonZeroDivisors_of_ne_zero (by decide)⟩
    let a19 : ℤ⁰ := ⟨19, mem_nonZeroDivisors_of_ne_zero (by decide)⟩
    let a209 : ℤ⁰ := ⟨209, mem_nonZeroDivisors_of_ne_zero (by decide)⟩
    have hexp : mahlerPsi 11 * mahlerPsi 19 =
        MonoidAlgebra.single 1 1 - MonoidAlgebra.single a11 1 -
          MonoidAlgebra.single a19 1 + MonoidAlgebra.single a209 1 := by
      rw [mahlerPsi_prime (by decide : Nat.Prime 11), mahlerPsi_prime (by decide : Nat.Prime 19)]
      simp only [Nat.cast_ofNat]
      have hmul : MonoidAlgebra.single a11 (1 : ℤ) * MonoidAlgebra.single a19 (1 : ℤ) =
          MonoidAlgebra.single a209 (1 : ℤ) := by
        rw [MonoidAlgebra.single_mul_single, one_mul]; congr 1
      have h1 : (1 : MonoidAlgebra ℤ ℤ⁰) = MonoidAlgebra.single 1 1 := MonoidAlgebra.one_def
      rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hmul, ← h1]; abel
    have hsingle_eval : ∀ (m₀ : ℤ⁰) (m : ℕ), (m₀ : ℤ) = m → Int.gcd (m : ℤ) 24 = 1 →
        isDefinedAt (mahlerAction (MonoidAlgebra.single m₀ 1) (modifiedFekete 21))
          (zetaComplex 24) ∧
        evalComplex (mahlerAction (MonoidAlgebra.single m₀ 1) (modifiedFekete 21))
          (zetaComplex 24) = zetaComplex 24 ^ (6 * m) := by
      intro m₀ m hm hcop
      let u := intUnitOfGcdEqOne (d := 24) (m : ℤ) hcop
      have hu : (u : ZMod 24) = ((m₀ : ℤ) : ZMod 24) := by
        rw [hm]; exact coe_intUnitOfGcdEqOne (m : ℤ) hcop
      obtain ⟨hd_m, he_m⟩ := evalComplex_mahlerAction_single_eq_cyclotomicRingHom
        (d := 24) (a := m₀) (u := u) hu hF21_def
      refine ⟨hd_m, he_m.trans ?_⟩
      rw [hF21_eval, map_pow, Complex.cyclotomicRingHom_apply_of_pow_eq_one u
        (isPrimitiveRoot_zetaComplex (by decide : 0 < 24)).pow_eq_one, ← pow_mul, mul_comm,
        ← zpow_natCast, ← zpow_natCast]
      apply zetaComplex_zpow_eq_of_zmod_eq (by decide : 0 < 24)
      rw [Nat.cast_mul, Nat.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
        Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, coe_intUnitOfGcdEqOne,
        Int.cast_natCast]
    obtain ⟨hd11, he11⟩ := hsingle_eval a11 11 rfl (by decide)
    obtain ⟨hd19, he19⟩ := hsingle_eval a19 19 rfl (by decide)
    obtain ⟨hd209, he209⟩ := hsingle_eval a209 209 rfl (by decide)
    have hact_eq : mahlerAction (mahlerPsi 11 * mahlerPsi 19) (modifiedFekete 21) =
        modifiedFekete 21 - mahlerAction (MonoidAlgebra.single a11 1) (modifiedFekete 21) -
          mahlerAction (MonoidAlgebra.single a19 1) (modifiedFekete 21) +
          mahlerAction (MonoidAlgebra.single a209 1) (modifiedFekete 21) := by
      rw [hexp]
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
      congr 3
      rw [mahlerAction_single, one_zsmul, substZPow_one, AlgHom.id_apply]
    rw [hsplit, hact_eq,
      evalComplex_add (isDefinedAt_sub (isDefinedAt_sub hF21_def hd11) hd19) hd209,
      evalComplex_sub (isDefinedAt_sub hF21_def hd11) hd19, evalComplex_sub hF21_def hd11,
      hF21_eval, he11, he19, he209] at h0
    have hζ12 : zetaComplex 24 ^ 12 = -1 := zetaComplex_pow_half (by decide : 0 < 12) rfl
    have hζ24 : zetaComplex 24 ^ 24 = 1 :=
      (isPrimitiveRoot_zetaComplex (by decide : 0 < 24)).pow_eq_one
    have h66 : zetaComplex 24 ^ (6 * 11) = -(zetaComplex 24 ^ 6) := by
      calc zetaComplex 24 ^ (6 * 11) = (zetaComplex 24 ^ 24) ^ 2 * zetaComplex 24 ^ 12 *
            zetaComplex 24 ^ 6 := by ring
        _ = -(zetaComplex 24 ^ 6) := by rw [hζ24, hζ12]; ring
    have h114 : zetaComplex 24 ^ (6 * 19) = -(zetaComplex 24 ^ 6) := by
      calc zetaComplex 24 ^ (6 * 19) = (zetaComplex 24 ^ 24) ^ 4 * zetaComplex 24 ^ 12 *
            zetaComplex 24 ^ 6 := by ring
        _ = -(zetaComplex 24 ^ 6) := by rw [hζ24, hζ12]; ring
    have h1254 : zetaComplex 24 ^ (6 * 209) = zetaComplex 24 ^ 6 := by
      calc zetaComplex 24 ^ (6 * 209) = (zetaComplex 24 ^ 24) ^ 52 * zetaComplex 24 ^ 6 := by ring
        _ = zetaComplex 24 ^ 6 := by rw [hζ24, one_pow, one_mul]
    rw [h66, h114, h1254] at h0
    have h4 : (4 : ℂ) * zetaComplex 24 ^ 6 = 0 := by linear_combination h0
    exact mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hζ6_ne h4
  exact ⟨hsym, hdef_all, hg_zero, hnot1, hnot9, by decide, by decide, hnot209⟩

end Papers.arxiv_2606_02324
