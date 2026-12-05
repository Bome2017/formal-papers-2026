module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michail Karatarakis, Sumandeep Kaur,
   "Monogenity of the irreducible factors of $(k,t)$-Fibonacci and $(k,t)$-Lucas polynomials",
   arXiv:2609.38844, https://arxiv.org/abs/2609.38844. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.SubfieldMonogenity
public import Papers.arxiv_2609_38844.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Cyclotomic Subfield Monogenity Engine

This module specializes the general cyclotomic subfield monogenity results of
`PaperLib.NumberTheory.Cyclotomic.SubfieldMonogenity` to subfields of $\mathbb{C}$,
providing 1-to-1 recalls of Section 2 of Karatarakis and Kaur's paper:
* Proposition 2.1 (`prop_main`), Lemma 2.2 (`lem_shift`), Lemma 2.3 (`lem_degree`),
  Lemma 2.4 (`lem_proper`),
* Proposition 2.5 (`prop_critA`), Corollary 2.6 (`cor_washington`),
  Proposition 2.7 (`prop_critB`), Corollary 2.8 (`cor_nakahara`),
* Remark 2.9: counterexample at $n = 5$ (`remark_2_9_counterexample_five`) and the two
  repaired statements (`remark_2_9_repaired_alpha` and `remark_2_9_repaired_neg_I_zeta`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_38844

open scoped IntermediateField

/-- If $\zeta \in \mathbb{C}$ is a primitive $m$-th root of unity ($m > 1$), $c \in \mathbb{Z}$,
and $\mathbb{Q}(\zeta + c \zeta^{-1}) < \mathbb{Q}(\zeta)$, then the ring of integers of
$\mathbb{Q}(\zeta + c \zeta^{-1})$ is $\mathbb{Z}[\zeta + c \zeta^{-1}]$ and the field is
monogenic. -/
theorem prop_main {m : ℕ} (hm : 1 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (c : ℤ)
    (hproper : ℚ⟮ζ + (c : ℂ) * ζ⁻¹⟯ < ℚ⟮ζ⟯) :
    integralClosure ℤ ℚ⟮ζ + (c : ℂ) * ζ⁻¹⟯ =
        Algebra.adjoin ℤ
          ({⟨ζ + (c : ℂ) * ζ⁻¹, IntermediateField.mem_adjoin_simple_self ℚ _⟩} :
            Set ℚ⟮ζ + (c : ℂ) * ζ⁻¹⟯) ∧
      TauCeti.NumberField.IsMonogenic ℚ⟮ζ + (c : ℂ) * ζ⁻¹⟯ :=
  ⟨hζ.integralClosure_adjoin_add_mul_inv_eq_adjoin hm c hproper,
    hζ.isMonogenic_adjoin_add_mul_inv hm c hproper⟩

/-- Degree bound, top coefficient, and evaluation identity for the auxiliary shift polynomial
$\sum_{k=0}^{N} a_k X^{N-k} (X^2 + c)^k \in \mathbb{Q}[X]$ at a nonzero $\zeta \in \mathbb{C}$. -/
theorem lem_shift (c : ℤ) (N : ℕ) (a : Fin (N + 1) → ℚ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    (IsPrimitiveRoot.cyclotomicShiftPoly c N a).natDegree ≤ 2 * N ∧
      (IsPrimitiveRoot.cyclotomicShiftPoly c N a).coeff (2 * N) = a ⟨N, Nat.lt_succ_self N⟩ ∧
      Polynomial.aeval ζ (IsPrimitiveRoot.cyclotomicShiftPoly c N a) =
        ζ ^ N * ∑ k : Fin (N + 1), (a k : ℂ) * (ζ + (c : ℂ) * ζ⁻¹) ^ k.1 :=
  ⟨IsPrimitiveRoot.natDegree_cyclotomicShiftPoly_le c N a,
    IsPrimitiveRoot.coeff_cyclotomicShiftPoly_two_mul c N a,
    IsPrimitiveRoot.aeval_cyclotomicShiftPoly hζ c N a⟩

/-- If $\mathbb{Q}(\zeta + c \zeta^{-1})$ is a proper subfield of $\mathbb{Q}(\zeta)$ for a
primitive $m$-th root of unity $\zeta \in \mathbb{C}$ ($m > 1$), then
$2 [\mathbb{Q}(\zeta + c \zeta^{-1}) : \mathbb{Q}] \le \varphi(m)$. -/
theorem lem_degree {m : ℕ} (hm : 1 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (c : ℤ)
    (hproper : ℚ⟮ζ + (c : ℂ) * ζ⁻¹⟯ < ℚ⟮ζ⟯) :
    2 * Module.finrank ℚ ℚ⟮ζ + (c : ℂ) * ζ⁻¹⟯ ≤ m.totient :=
  hζ.two_mul_finrank_adjoin_le_totient hm c hproper

/-- For a primitive $m$-th root of unity $\zeta \in \mathbb{C}$ ($m > 1$) and $c \in \mathbb{Z}$,
$\mathbb{Q}(\zeta + c \zeta^{-1}) < \mathbb{Q}(\zeta)$ if and only if there is a primitive
$m$-th root of unity $\beta \ne \zeta$ with $\beta + c \beta^{-1} = \zeta + c \zeta^{-1}$. -/
theorem lem_proper {m : ℕ} (hm : 1 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (c : ℤ) :
    ℚ⟮ζ + (c : ℂ) * ζ⁻¹⟯ < ℚ⟮ζ⟯ ↔
      ∃ β : ℂ, IsPrimitiveRoot β m ∧ β ≠ ζ ∧ β + (c : ℂ) * β⁻¹ = ζ + (c : ℂ) * ζ⁻¹ :=
  hζ.adjoin_add_mul_inv_lt_iff hm c

/-- If $N \ge 1$ and $\alpha \in \mathbb{C}$ satisfies $\alpha^{2N} = -1$ and $\alpha^2 \ne -1$,
then $\mathbb{Q}(\alpha - \alpha^{-1})$ is monogenic with ring of integers
$\mathbb{Z}[\alpha - \alpha^{-1}]$. -/
theorem prop_critA {N : ℕ} (hN : 1 ≤ N) {α : ℂ} (hpow : α ^ (2 * N) = -1) (hsq : α ^ 2 ≠ -1) :
    integralClosure ℤ ℚ⟮α - α⁻¹⟯ =
        Algebra.adjoin ℤ
          ({⟨α - α⁻¹, IntermediateField.mem_adjoin_simple_self ℚ _⟩} : Set ℚ⟮α - α⁻¹⟯) ∧
      TauCeti.NumberField.IsMonogenic ℚ⟮α - α⁻¹⟯ :=
  ⟨IsPrimitiveRoot.integralClosure_adjoin_sub_inv_eq_adjoin_of_pow_two_mul_eq_neg_one hN hpow hsq,
    IsPrimitiveRoot.isMonogenic_adjoin_sub_inv_of_pow_two_mul_eq_neg_one hN hpow hsq⟩

/-- For any primitive $m$-th root of unity $\zeta \in \mathbb{C}$ with $m > 2$, the maximal real
cyclotomic subfield $\mathbb{Q}(\zeta + \zeta^{-1})$ is monogenic with ring of integers
$\mathbb{Z}[\zeta + \zeta^{-1}]$. -/
theorem cor_washington {m : ℕ} (hm : 2 < m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    integralClosure ℤ ℚ⟮ζ + ζ⁻¹⟯ =
        Algebra.adjoin ℤ
          ({⟨ζ + ζ⁻¹, IntermediateField.mem_adjoin_simple_self ℚ _⟩} : Set ℚ⟮ζ + ζ⁻¹⟯) ∧
      TauCeti.NumberField.IsMonogenic ℚ⟮ζ + ζ⁻¹⟯ :=
  ⟨hζ.integralClosure_adjoin_add_inv_eq_adjoin hm, hζ.isMonogenic_adjoin_add_inv hm⟩

/-- If $\alpha \in \mathbb{C}$ is a root of unity with $\alpha^2 \ne 1$, then
$\mathbb{Q}(\alpha + \alpha^{-1})$ is monogenic with ring of integers
$\mathbb{Z}[\alpha + \alpha^{-1}]$. -/
theorem prop_critB {α : ℂ} (hroot : ∃ m : ℕ, 0 < m ∧ α ^ m = 1) (hsq : α ^ 2 ≠ 1) :
    integralClosure ℤ ℚ⟮α + α⁻¹⟯ =
        Algebra.adjoin ℤ
          ({⟨α + α⁻¹, IntermediateField.mem_adjoin_simple_self ℚ _⟩} : Set ℚ⟮α + α⁻¹⟯) ∧
      TauCeti.NumberField.IsMonogenic ℚ⟮α + α⁻¹⟯ :=
  ⟨IsPrimitiveRoot.integralClosure_adjoin_add_inv_eq_adjoin_of_isRootOfUnity hroot hsq,
    IsPrimitiveRoot.isMonogenic_adjoin_add_inv_of_isRootOfUnity hroot hsq⟩

/-- For any primitive $m$-th root of unity $\zeta \in \mathbb{C}$ with $m > 4$ and $4 \mid m$,
$\mathbb{Q}(\zeta - \zeta^{-1})$ is monogenic with ring of integers
$\mathbb{Z}[\zeta - \zeta^{-1}]$. -/
theorem cor_nakahara {m : ℕ} (hm : 4 < m) (h4 : 4 ∣ m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    integralClosure ℤ ℚ⟮ζ - ζ⁻¹⟯ =
        Algebra.adjoin ℤ
          ({⟨ζ - ζ⁻¹, IntermediateField.mem_adjoin_simple_self ℚ _⟩} : Set ℚ⟮ζ - ζ⁻¹⟯) ∧
      TauCeti.NumberField.IsMonogenic ℚ⟮ζ - ζ⁻¹⟯ :=
  ⟨hζ.integralClosure_adjoin_sub_inv_eq_adjoin_of_four_dvd hm h4,
    hζ.isMonogenic_adjoin_sub_inv_of_four_dvd hm h4⟩

private lemma isPrimitiveRoot_zeta {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (zeta n) n := by
  rw [zeta_def]
  exact Complex.isPrimitiveRoot_exp n hn

private lemma isPrimitiveRoot_four_of_sq_eq_neg_one {u : ℂ} (hu : u ^ 2 = -1) :
    IsPrimitiveRoot u 4 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hu]; norm_num, fun d hd ↦ ?_⟩
  have h4 : u ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hu]; norm_num
  have hmod : u ^ (d % 4) = 1 := by
    have hdiv : d = 4 * (d / 4) + d % 4 := (Nat.div_add_mod d 4).symm
    rw [hdiv, pow_add, pow_mul, h4, one_pow, one_mul] at hd
    exact hd
  have hlt : d % 4 < 4 := Nat.mod_lt d (by decide)
  have hrem : d % 4 = 0 := by
    interval_cases r : d % 4
    · rfl
    · rw [pow_one] at hmod
      rw [hmod] at hu
      norm_num at hu
    · rw [hu] at hmod
      norm_num at hmod
    · have h3 : u ^ 3 = -u := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hu, pow_one]; ring
      rw [h3] at hmod
      have hu1 : u = -1 := by linear_combination -hmod
      rw [hu1] at hu
      norm_num at hu
  exact Nat.dvd_of_mod_eq_zero hrem

private lemma isPrimitiveRoot_neg_one_two : IsPrimitiveRoot (-1 : ℂ) 2 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by norm_num, fun d hd ↦ ?_⟩
  by_contra h2
  have hodd : Odd d := Nat.odd_iff.mpr (by omega)
  rw [hodd.neg_one_pow] at hd
  norm_num at hd

private lemma isPrimitiveRoot_mul_of_coprime {a b : ℂ} {m n : ℕ}
    (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b n) (hcop : Nat.Coprime m n) :
    IsPrimitiveRoot (a * b) (m * n) := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, fun d hd ↦ ?_⟩
  · rw [mul_pow, pow_mul, ha.pow_eq_one, one_pow, one_mul, mul_comm m n, pow_mul,
      hb.pow_eq_one, one_pow]
  · have hmd : m ∣ d := by
      have h1 : a ^ (d * n) = 1 := by
        have h := congrArg (· ^ n) hd
        rw [one_pow, ← pow_mul, mul_pow] at h
        have hbn : b ^ (d * n) = 1 := by rw [mul_comm, pow_mul, hb.pow_eq_one, one_pow]
        rwa [hbn, mul_one] at h
      exact hcop.dvd_of_dvd_mul_right (ha.dvd_of_pow_eq_one _ h1)
    have hnd : n ∣ d := by
      have h1 : b ^ (d * m) = 1 := by
        have h := congrArg (· ^ m) hd
        rw [one_pow, ← pow_mul, mul_pow] at h
        have ham : a ^ (d * m) = 1 := by rw [mul_comm, pow_mul, ha.pow_eq_one, one_pow]
        rwa [ham, one_mul] at h
      exact hcop.symm.dvd_of_dvd_mul_right (hb.dvd_of_pow_eq_one _ h1)
    exact hcop.mul_dvd_of_dvd_of_dvd hmd hnd

private lemma isPrimitiveRoot_I_mul_zeta {n : ℕ} (hn_pos : 0 < n) (hn_odd : Odd n) :
    IsPrimitiveRoot (Complex.I * zeta n) (4 * n) := by
  have hI : IsPrimitiveRoot Complex.I 4 := isPrimitiveRoot_four_of_sq_eq_neg_one Complex.I_sq
  have hζ : IsPrimitiveRoot (zeta n) n := isPrimitiveRoot_zeta (by omega)
  have hcop : Nat.Coprime 4 n := by
    have h2 : Nat.Coprime 2 n := (Nat.prime_two.coprime_iff_not_dvd).mpr (by
      intro h; exact (Nat.not_even_iff_odd.mpr hn_odd) (even_iff_two_dvd.mpr h))
    simpa [show (4 : ℕ) = 2 ^ 2 by rfl] using h2.pow_left 2
  exact isPrimitiveRoot_mul_of_coprime hI hζ hcop

private lemma isPrimitiveRoot_neg_zeta {n : ℕ} (hn_pos : 0 < n) (hn_odd : Odd n) :
    IsPrimitiveRoot (-zeta n) (2 * n) := by
  have hζ : IsPrimitiveRoot (zeta n) n := isPrimitiveRoot_zeta (by omega)
  have hcop : Nat.Coprime 2 n := (Nat.prime_two.coprime_iff_not_dvd).mpr (by
    intro h; exact (Nat.not_even_iff_odd.mpr hn_odd) (even_iff_two_dvd.mpr h))
  simpa using isPrimitiveRoot_mul_of_coprime isPrimitiveRoot_neg_one_two hζ hcop

private lemma zeta_two_mul_pow_eq_neg_one {n : ℕ} (hn : n ≠ 0) :
    (zeta (2 * n)) ^ n = -1 := by
  rw [zeta_def, ← Complex.exp_nat_mul]
  have harg : (n : ℂ) * (2 * Real.pi * Complex.I / ((2 * n : ℕ) : ℂ)) = Real.pi * Complex.I := by
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    push_cast
    field_simp [hnC]
  rw [harg, Complex.exp_pi_mul_I]

private lemma isPrimitiveRoot_neg_I_mul_zeta_two_mul {n : ℕ} (hn_pos : 0 < n) (hn_odd : Odd n) :
    IsPrimitiveRoot (-Complex.I * zeta (2 * n)) (4 * n) := by
  set w : ℂ := -Complex.I * zeta (2 * n)
  have hζ2n : IsPrimitiveRoot (zeta (2 * n)) (2 * n) := isPrimitiveRoot_zeta (by omega)
  have hnegI4 : (-Complex.I) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, neg_sq, Complex.I_sq]
    norm_num
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, fun d hd ↦ ?_⟩
  · calc
      w ^ (4 * n) = (-Complex.I) ^ (4 * n) * (zeta (2 * n)) ^ (4 * n) := mul_pow _ _ _
      _ = ((-Complex.I) ^ 4) ^ n * ((zeta (2 * n)) ^ (2 * n)) ^ 2 := by
        rw [← pow_mul, ← pow_mul, mul_comm (2 * n) 2, show 2 * (2 * n) = 4 * n by ring]
      _ = 1 := by rw [hnegI4, hζ2n.pow_eq_one, one_pow, one_pow, mul_one]
  · have h4d : (zeta (2 * n)) ^ (4 * d) = 1 := by
      have h1 : w ^ (4 * d) = 1 := by rw [mul_comm, pow_mul, hd, one_pow]
      rw [mul_pow, pow_mul, hnegI4, one_pow, one_mul] at h1
      exact h1
    have h2n_dvd : 2 * n ∣ 4 * d := hζ2n.dvd_of_pow_eq_one (4 * d) h4d
    have hn_dvd_2d : n ∣ 2 * d := by
      obtain ⟨q, hq⟩ := h2n_dvd
      exact ⟨q, by linarith⟩
    have hcop : Nat.Coprime n 2 := (Nat.prime_two.coprime_iff_not_dvd).mpr (by
      intro h; exact (Nat.not_even_iff_odd.mpr hn_odd) (even_iff_two_dvd.mpr h)) |>.symm
    obtain ⟨k, rfl⟩ := hcop.dvd_of_dvd_mul_left hn_dvd_2d
    have hwn : w ^ n = (-Complex.I) ^ n * (-1) := by
      rw [mul_pow, zeta_two_mul_pow_eq_neg_one (by omega)]
    have hwn_sq : (w ^ n) ^ 2 = -1 := by
      rw [hwn, mul_pow, neg_one_sq, mul_one, ← pow_mul, mul_comm, pow_mul, neg_sq, Complex.I_sq,
        hn_odd.neg_one_pow]
    have hwn_prim : IsPrimitiveRoot (w ^ n) 4 := isPrimitiveRoot_four_of_sq_eq_neg_one hwn_sq
    have hwk : (w ^ n) ^ k = 1 := by rwa [← pow_mul]
    obtain ⟨q, rfl⟩ := hwn_prim.dvd_of_pow_eq_one k hwk
    exact ⟨q, by ring⟩

private lemma zeta_add_inv (n : ℕ) :
    zeta n + (zeta n)⁻¹ = 2 * (Real.cos (2 * Real.pi / n) : ℂ) := by
  rw [zeta_def, ← Complex.exp_neg]
  have h1 : (2 * Real.pi * Complex.I / (n : ℂ)) = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h1, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  push_cast
  ring

/-- Counterexample at $n = 5$ to the literal identity
$\alpha - \alpha^{-1} = -i(\zeta_{2n} + \zeta_{2n}^{-1})$ for $\alpha = i \zeta_n$ and odd
$n > 1$: the imaginary part of $\alpha - \alpha^{-1}$ is $2\cos(2\pi/5) > 0$, whereas the
imaginary part of $-i(\zeta_{10} + \zeta_{10}^{-1})$ is $-2\cos(\pi/5) < 0$. -/
theorem remark_2_9_counterexample_five :
    let α := Complex.I * zeta 5
    Odd 5 ∧ 1 < 5 ∧ IsPrimitiveRoot α (4 * 5) ∧
      α - α⁻¹ ≠ -Complex.I * (zeta (2 * 5) + (zeta (2 * 5))⁻¹) := by
  intro α
  have hodd5 : Odd 5 := ⟨2, rfl⟩
  refine ⟨hodd5, by decide, isPrimitiveRoot_I_mul_zeta (by decide) hodd5, ?_⟩
  intro heq
  have hα : α - α⁻¹ = Complex.I * (zeta 5 + (zeta 5)⁻¹) := by
    simp only [α, mul_inv, Complex.inv_I]
    ring
  have him_lhs : (α - α⁻¹).im = 2 * Real.cos (2 * Real.pi / 5) := by
    rw [hα, zeta_add_inv]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him_rhs :
      (-Complex.I * (zeta (2 * 5) + (zeta (2 * 5))⁻¹)).im =
        -(2 * Real.cos (2 * Real.pi / (2 * 5 : ℕ))) := by
    rw [zeta_add_inv]
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hcos5 : 0 < Real.cos (2 * Real.pi / 5) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos10 : 0 < Real.cos (2 * Real.pi / (2 * 5 : ℕ)) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  have him_eq := congrArg Complex.im heq
  rw [him_lhs, him_rhs] at him_eq
  linarith

/-- Repaired identity and monogenity for $\alpha = i \zeta_n$ with odd $n > 1$:
$\alpha$ is a primitive $4n$-th root of unity, $-\zeta_n$ is a primitive $2n$-th root of unity,
$\alpha - \alpha^{-1} = -i((-\zeta_n) + (-\zeta_n)^{-1})$, and the ring of integers of
$\mathbb{Q}(\alpha - \alpha^{-1})$ is $\mathbb{Z}[\alpha - \alpha^{-1}]$. -/
theorem remark_2_9_repaired_alpha {n : ℕ} (hn1 : 1 < n) (hn_odd : Odd n) :
    let α := Complex.I * zeta n
    IsPrimitiveRoot α (4 * n) ∧ IsPrimitiveRoot (-zeta n) (2 * n) ∧
      α - α⁻¹ = -Complex.I * ((-zeta n) + (-zeta n)⁻¹) ∧
      integralClosure ℤ ℚ⟮α - α⁻¹⟯ =
        Algebra.adjoin ℤ
          ({⟨α - α⁻¹, IntermediateField.mem_adjoin_simple_self ℚ _⟩} : Set ℚ⟮α - α⁻¹⟯) := by
  intro α
  have hα : IsPrimitiveRoot α (4 * n) := isPrimitiveRoot_I_mul_zeta (by omega) hn_odd
  have hneg : IsPrimitiveRoot (-zeta n) (2 * n) := isPrimitiveRoot_neg_zeta (by omega) hn_odd
  have hid : α - α⁻¹ = -Complex.I * ((-zeta n) + (-zeta n)⁻¹) := by
    simp only [α, mul_inv, Complex.inv_I, inv_neg]
    ring
  exact ⟨hα, hneg, hid, (cor_nakahara (by omega) (dvd_mul_right 4 n) hα).1⟩

/-- Repaired generator for $-i(\zeta_{2n} + \zeta_{2n}^{-1})$ with odd $n > 1$: taking
$\alpha' = -i \zeta_{2n}$ gives a primitive $4n$-th root of unity with
$\alpha' - \alpha'^{-1} = -i(\zeta_{2n} + \zeta_{2n}^{-1})$, so the ring of integers of
$\mathbb{Q}(-i(\zeta_{2n} + \zeta_{2n}^{-1}))$ is $\mathbb{Z}[-i(\zeta_{2n} + \zeta_{2n}^{-1})]$.
-/
theorem remark_2_9_repaired_neg_I_zeta {n : ℕ} (hn1 : 1 < n) (hn_odd : Odd n) :
    let α' := -Complex.I * zeta (2 * n)
    IsPrimitiveRoot α' (4 * n) ∧
      α' - α'⁻¹ = -Complex.I * (zeta (2 * n) + (zeta (2 * n))⁻¹) ∧
      integralClosure ℤ ℚ⟮-Complex.I * (zeta (2 * n) + (zeta (2 * n))⁻¹)⟯ =
        Algebra.adjoin ℤ
          ({⟨-Complex.I * (zeta (2 * n) + (zeta (2 * n))⁻¹),
              IntermediateField.mem_adjoin_simple_self ℚ _⟩} :
            Set ℚ⟮-Complex.I * (zeta (2 * n) + (zeta (2 * n))⁻¹)⟯) := by
  intro α'
  have hα' : IsPrimitiveRoot α' (4 * n) :=
    isPrimitiveRoot_neg_I_mul_zeta_two_mul (by omega) hn_odd
  have hid : α' - α'⁻¹ = -Complex.I * (zeta (2 * n) + (zeta (2 * n))⁻¹) := by
    simp only [α', mul_inv, inv_neg, Complex.inv_I]
    ring
  have hmon := (cor_nakahara (by omega) (dvd_mul_right 4 n) hα').1
  rw [hid] at hmon
  exact ⟨hα', hid, hmon⟩

end Papers.arxiv_2609_38844
