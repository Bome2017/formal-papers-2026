module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Levent Kargın, Merve Mutluer, "A New
   Expression for the Bernoulli Numbers and its Applications", arXiv:2602.03440,
   https://arxiv.org/abs/2602.03440. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Harmonic.Defs
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.NumberTheory.Supercongruence.PadicCongruence

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic
import PaperLib.Combinatorics.Enumerative.Stirling
import PaperLib.NumberTheory.BernoulliPolynomial.ToddDenominator
import PaperLib.NumberTheory.Supercongruence.Wolstenholme

/-!
# Cauchy Numbers, Stirling Prime Divisibility, Babbage's and Glaisher's Congruences

This module formalizes the foundational arithmetic, integral, and modular ingredients used in the
congruence applications of Levent Kargın and Merve Mutluer's *A New Expression for the Bernoulli
Numbers and its Applications* (`arXiv:2602.03440`):

1. **Cauchy numbers of the first kind (`cauchyNumber`)**: defined via the uniform umbral
   evaluation functional `Polynomial.uniformUmbralEval` on the falling Pochhammer polynomial
   `descPochhammer ℚ n`, bridged to the unit-interval integral
   $\frac{c_n}{n!} = \int_0^1 \binom{x}{n}\,dx$ (`cauchyNumber_cast_real_eq_integral`,
   `cauchyNumber_div_factorial_cast_real`), expanded explicitly in terms of unsigned Stirling
   numbers of the first kind (`cauchyNumber_eq_sum_stirlingFirst`), and evaluated at
   $n = 0, 1, 2, 3$.
2. **Prime divisibility of Stirling numbers**: $p \mid \genfrac{[}{]}{0pt}{}{p}{k}$ and
   $p \mid \genfrac{\{}{\}}{0pt}{}{p}{k}$ for every prime $p$ and $2 \le k \le p - 1$
   (`prime_dvd_stirlingFirst`, `prime_dvd_stirlingSecond`), proved via the polynomial congruences
   $X^{\overline{p}} = X^{\underline{p}} = X^p - X$ over $\mathbb{F}_p$.
3. **Babbage's and Glaisher's congruences**: $H_{p-1} \equiv 0 \pmod p$
   (`babbage_harmonic_pred_prime`) and $(p - 1)! \equiv -p + p B_{p-1} \pmod{p^2}$
   (`glaisher_factorial_modEq_bernoulli`) for every odd prime $p \ge 3$.
4. **Prime congruences for Cauchy numbers**: $c_p \equiv 1 \pmod p$ (`cauchyNumber_prime_modEq_one`)
   and $p c_{p-1} \equiv 1 \pmod p$ (`mul_cauchyNumber_pred_prime_modEq_one`) for every odd prime
   $p \ge 3$.

## Main declarations

- `Papers.arxiv_2602_03440.cauchyNumber`, `Papers.arxiv_2602_03440.cauchyNumber_def`
- `Papers.arxiv_2602_03440.cauchyNumber_cast_real_eq_integral`,
  `Papers.arxiv_2602_03440.cauchyNumber_div_factorial_cast_real`,
  `Papers.arxiv_2602_03440.cauchyNumber_eq_sum_stirlingFirst`
- `Papers.arxiv_2602_03440.prime_dvd_stirlingFirst`,
  `Papers.arxiv_2602_03440.prime_dvd_stirlingSecond`
- `Papers.arxiv_2602_03440.babbage_harmonic_pred_prime`,
  `Papers.arxiv_2602_03440.glaisher_factorial_modEq_bernoulli`
- `Papers.arxiv_2602_03440.cauchyNumber_prime_modEq_one`,
  `Papers.arxiv_2602_03440.mul_cauchyNumber_pred_prime_modEq_one`

## Source correspondence

- `KM-arxiv.tex`, Section 2 (lines 595–620, 683–688, 723–732,
  787–820).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_03440

open Finset Polynomial

/-! ### Cauchy Numbers of the First Kind -/

/-- The $n$-th Cauchy number of the first kind $c_n \in \mathbb{Q}$, defined by applying the uniform
umbral evaluation functional $\mathcal{L}_U$ ($X^j \mapsto \frac{1}{j+1}$) to the falling
Pochhammer polynomial $(X)_n = X (X - 1) \cdots (X - n + 1)$, so that
$c_n / n! = \int_0^1 \binom{x}{n}\,dx$. -/
noncomputable def cauchyNumber (n : ℕ) : ℚ :=
  Polynomial.uniformUmbralEval (descPochhammer ℚ n)

/-- Definitional unfolding of `cauchyNumber` via `Polynomial.uniformUmbralEval`. -/
theorem cauchyNumber_def (n : ℕ) :
    cauchyNumber n = Polynomial.uniformUmbralEval (descPochhammer ℚ n) :=
  rfl

private lemma ratCast_uniformUmbralEval (P : ℚ[X]) :
    ((Polynomial.uniformUmbralEval P : ℚ) : ℝ) =
      Polynomial.uniformUmbralEval (P.map (algebraMap ℚ ℝ)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Rat.cast_add, Polynomial.map_add, hp, hq]
  | monomial n c =>
    simp only [Polynomial.uniformUmbralEval_monomial, Polynomial.map_monomial,
      Algebra.algebraMap_self, eq_ratCast]
    push_cast
    rfl

/-- Bridge from `cauchyNumber n / n!` to `Polynomial.uniformUmbralEval` on the normalized falling
Pochhammer polynomial $\binom{X}{n} = (X)_n / n! \in \mathbb{Q}[X]$. -/
theorem cauchyNumber_div_factorial_eq_uniformUmbralEval (n : ℕ) :
    cauchyNumber n / (n.factorial : ℚ) =
      Polynomial.uniformUmbralEval (descPochhammer ℚ n / Polynomial.C (n.factorial : ℚ)) := by
  have hfac0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hdiv : descPochhammer ℚ n / Polynomial.C (n.factorial : ℚ) =
      ((n.factorial : ℚ)⁻¹) • descPochhammer ℚ n := by
    rw [Polynomial.div_C, mul_comm, ← Polynomial.smul_eq_C_mul]
  rw [cauchyNumber_def, hdiv, LinearMap.map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Integral representation of the Cauchy number $c_n$ on $\mathbb{R}$:
$c_n = \int_0^1 (x)_n\,dx$. -/
theorem cauchyNumber_cast_real_eq_integral_descPochhammer (n : ℕ) :
    ((cauchyNumber n : ℚ) : ℝ) = ∫ x in (0 : ℝ)..1, (descPochhammer ℝ n).eval x := by
  rw [cauchyNumber_def, ratCast_uniformUmbralEval, descPochhammer_map,
    Polynomial.uniformUmbralEval_eq_intervalIntegral]

/-- Integral representation of the Cauchy number $c_n$ in the normalized binomial form:
$c_n = n! \int_0^1 \frac{(x)_n}{n!}\,dx$. -/
theorem cauchyNumber_cast_real_eq_integral (n : ℕ) :
    ((cauchyNumber n : ℚ) : ℝ) =
      (n.factorial : ℝ) * ∫ x in (0 : ℝ)..1, (descPochhammer ℝ n).eval x / (n.factorial : ℝ) := by
  have hfac0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [cauchyNumber_cast_real_eq_integral_descPochhammer, intervalIntegral.integral_div,
    mul_div_cancel₀ _ hfac0]

/-- Exact unit-interval integral defining the Cauchy numbers of the first kind:
$\frac{c_n}{n!} = \int_0^1 \frac{(x)_n}{n!}\,dx$. -/
theorem cauchyNumber_div_factorial_cast_real (n : ℕ) :
    ((cauchyNumber n / (n.factorial : ℚ) : ℚ) : ℝ) =
      ∫ x in (0 : ℝ)..1, (descPochhammer ℝ n).eval x / (n.factorial : ℝ) := by
  rw [Rat.cast_div, Rat.cast_natCast, cauchyNumber_cast_real_eq_integral_descPochhammer,
    intervalIntegral.integral_div]

/-- Explicit Stirling-number formula for `cauchyNumber` across all $k \in \mathbb{N}$:
$c_k = \sum_{j=0}^{k} \genfrac{[}{]}{0pt}{}{k}{j} \frac{(-1)^{k - j}}{j + 1}$. -/
theorem cauchyNumber_eq_sum_range_stirlingFirst (k : ℕ) :
    cauchyNumber k =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.stirlingFirst k j : ℚ) * (-1 : ℚ) ^ (k - j) / (j + 1 : ℚ) := by
  rw [cauchyNumber_def, descPochhammer_eq_sum_C_signedStirlingFirst, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.uniformUmbralEval_monomial,
    Algebra.algebraMap_self, RingHom.id_apply, Nat.signedStirlingFirst_def]
  push_cast
  ring

/-- Explicit expression of Cauchy numbers of the first kind for $k \ge 1$:
$c_k = \sum_{j=1}^{k} \genfrac{[}{]}{0pt}{}{k}{j} \frac{(-1)^{k - j}}{j + 1}$. -/
theorem cauchyNumber_eq_sum_stirlingFirst (k : ℕ) (hk : 1 ≤ k) :
    cauchyNumber k =
      ∑ j ∈ Finset.Icc 1 k,
        (Nat.stirlingFirst k j : ℚ) * (-1 : ℚ) ^ (k - j) / (j + 1 : ℚ) := by
  rw [cauchyNumber_eq_sum_range_stirlingFirst]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Finset.sum_range_succ', Nat.stirlingFirst_succ_zero, Nat.cast_zero, zero_mul, zero_div,
    add_zero, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show m + 1 + 1 - 1 = m + 1 by omega]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_comm 1 j]

/-- Base value $c_0 = 1$. -/
@[simp, grind =]
theorem cauchyNumber_zero : cauchyNumber 0 = 1 := by
  simp [cauchyNumber_def]

/-- Low-degree value $c_1 = 1 / 2$. -/
@[simp, grind =]
theorem cauchyNumber_one : cauchyNumber 1 = 1 / 2 := by
  simp [cauchyNumber_def]

/-- Low-degree value $c_2 = -1 / 6$. -/
@[simp, grind =]
theorem cauchyNumber_two : cauchyNumber 2 = -1 / 6 := by
  rw [cauchyNumber_def, descPochhammer_succ_right, descPochhammer_one, Nat.cast_one]
  rw [show (X : ℚ[X]) * (X - 1) = X ^ 2 - X by ring, map_sub,
    Polynomial.uniformUmbralEval_X_pow, Polynomial.uniformUmbralEval_X]
  norm_num

/-- Low-degree value $c_3 = 1 / 4$. -/
@[simp, grind =]
theorem cauchyNumber_three : cauchyNumber 3 = 1 / 4 := by
  have hp3 : descPochhammer ℚ 3 = X ^ 3 - (3 : ℚ) • X ^ 2 + (2 : ℚ) • X := by
    rw [descPochhammer_succ_right, descPochhammer_succ_right, descPochhammer_one]
    simp only [Nat.cast_one, Nat.cast_ofNat, smul_eq_C_mul, map_ofNat]
    ring
  rw [cauchyNumber_def, hp3, map_add, map_sub, LinearMap.map_smul, LinearMap.map_smul,
    Polynomial.uniformUmbralEval_X_pow, Polynomial.uniformUmbralEval_X_pow,
    Polynomial.uniformUmbralEval_X, smul_eq_mul, smul_eq_mul]
  norm_num

/-! ### Prime Divisibility of Stirling Numbers -/

private lemma ascPochhammer_eq_prod_range (S : Type*) [CommSemiring S] (n : ℕ) :
    ascPochhammer S n = ∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (j : S)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, ih, Finset.prod_range_succ, Polynomial.C_eq_natCast]

private lemma descPochhammer_eq_prod_range (R : Type*) [CommRing R] (n : ℕ) :
    descPochhammer R n = ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (j : R)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, ih, Finset.prod_range_succ, Polynomial.C_eq_natCast]

private lemma prod_X_sub_C_zmod_prime (p : ℕ) [hp : Fact p.Prime] :
    (∏ a : ZMod p, (Polynomial.X - Polynomial.C a)) = Polynomial.X ^ p - Polynomial.X := by
  have hdeg : (Polynomial.X ^ p - Polynomial.X : (ZMod p)[X]).natDegree = p :=
    Polynomial.natDegree_X_pow_sub_X hp.out.one_lt
  have hmon : (Polynomial.X ^ p - Polynomial.X : (ZMod p)[X]).Monic :=
    Polynomial.monic_X_pow_sub (by simpa using hp.out.one_lt)
  have hroots : (Polynomial.X ^ p - Polynomial.X : (ZMod p)[X]).roots = Finset.univ.val := by
    simpa [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have hcard :
      Multiset.card (Polynomial.X ^ p - Polynomial.X : (ZMod p)[X]).roots =
        (Polynomial.X ^ p - Polynomial.X : (ZMod p)[X]).natDegree := by
    rw [hroots, hdeg, Finset.card_val, Finset.card_univ, ZMod.card]
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard
  rw [Finset.prod_eq_multiset_prod, ← hroots]
  exact hprod

private lemma ascPochhammer_zmod_prime (p : ℕ) [hp : Fact p.Prime] :
    ascPochhammer (ZMod p) p = Polynomial.X ^ p - Polynomial.X := by
  rw [ascPochhammer_eq_prod_range, ← prod_X_sub_C_zmod_prime p]
  refine Finset.prod_bij' (fun j _ ↦ -(j : ZMod p)) (fun a _ ↦ (-a).val) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt (-a))
  · intro j hj
    rw [neg_neg, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]
  · intro a _; rw [ZMod.natCast_zmod_val, neg_neg]
  · intro j _; rw [map_neg, sub_neg_eq_add]

private lemma descPochhammer_zmod_prime (p : ℕ) [hp : Fact p.Prime] :
    descPochhammer (ZMod p) p = Polynomial.X ^ p - Polynomial.X := by
  rw [descPochhammer_eq_prod_range, ← prod_X_sub_C_zmod_prime p]
  refine Finset.prod_bij' (fun j _ ↦ (j : ZMod p)) (fun a _ ↦ a.val) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
  · intro j hj; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)
  · intro a _; exact ZMod.natCast_zmod_val a
  · intro _ _; rfl

private lemma eq_of_sum_smul_descPochhammer_eq {R : Type*} [Ring R] :
    ∀ (N : ℕ) (a b : ℕ → R),
      ∑ j ∈ Finset.range N, a j • descPochhammer R j =
        ∑ j ∈ Finset.range N, b j • descPochhammer R j →
      ∀ m < N, a m = b m
  | 0, _, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | N + 1, a, b, h, m, hm => by
    have hcoeff := congrArg (fun P : R[X] ↦ P.coeff N) h
    simp only [Finset.sum_range_succ, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      AddMonoidAlgebra.coeff_smul_apply, coeff_descPochhammer, Nat.signedStirlingFirst_self,
      Int.cast_one, smul_eq_mul, mul_one] at hcoeff
    have hlow : ∀ c : ℕ → R,
        ∑ j ∈ Finset.range N, c j * (Nat.signedStirlingFirst j N : R) = 0 := by
      intro c
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Nat.signedStirlingFirst_eq_zero_of_lt (Finset.mem_range.mp hj), Int.cast_zero, mul_zero]
    rw [hlow a, hlow b, zero_add, zero_add] at hcoeff
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hcoeff] at h
      exact eq_of_sum_smul_descPochhammer_eq N a b (add_right_cancel h) m hlt
    · exact hcoeff

/-- Prime divisibility of unsigned Stirling numbers of the first kind: for every prime $p$ and
every $2 \le k \le p - 1$, $p \mid \genfrac{[}{]}{0pt}{}{p}{k}$. -/
theorem prime_dvd_stirlingFirst {p k : ℕ} (hp : p.Prime) (hk2 : 2 ≤ k) (hkp : k ≤ p - 1) :
    p ∣ Nat.stirlingFirst p k := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff, ← coeff_ascPochhammer (ZMod p) p k, ascPochhammer_zmod_prime]
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hkpNe : k ≠ p := by omega
  have h1k : 1 ≠ k := by omega
  rw [ite_eq_right hkpNe, ite_eq_right h1k, sub_self]

/-- Prime divisibility of Stirling numbers of the second kind: for every prime $p$ and every
$2 \le k \le p - 1$, $p \mid \genfrac{\{}{\}}{0pt}{}{p}{k}$. -/
theorem prime_dvd_stirlingSecond {p k : ℕ} (hp : p.Prime) (hk2 : 2 ≤ k) (hkp : k ≤ p - 1) :
    p ∣ Nat.stirlingSecond p k := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by omega
  rw [← ZMod.natCast_eq_zero_iff]
  have hExp : (Polynomial.X : (ZMod p)[X]) ^ p =
      ∑ j ∈ Finset.range (p + 1), (Nat.stirlingSecond p j : ZMod p) • descPochhammer (ZMod p) j :=
    X_pow_eq_sum_stirlingSecond_descPochhammer (ZMod p) p
  let b : ℕ → ZMod p := fun j ↦ if j = p ∨ j = 1 then 1 else 0
  have hRef : (Polynomial.X : (ZMod p)[X]) ^ p =
      ∑ j ∈ Finset.range (p + 1), b j • descPochhammer (ZMod p) j := by
    have hsplit : ∑ j ∈ Finset.range (p + 1), b j • descPochhammer (ZMod p) j =
        b p • descPochhammer (ZMod p) p + b 1 • descPochhammer (ZMod p) 1 +
          ∑ j ∈ (Finset.range (p + 1)).erase p |>.erase 1, b j • descPochhammer (ZMod p) j := by
      have hpMem : p ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
      have h1Mem : 1 ∈ (Finset.range (p + 1)).erase p :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ hpMem, ← Finset.add_sum_erase _ _ h1Mem]
      ring
    have hrest : ∑ j ∈ (Finset.range (p + 1)).erase p |>.erase 1,
        b j • descPochhammer (ZMod p) j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
      have hjp : j ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [b, hj1, hjp]
    rw [hsplit, hrest, add_zero]
    simp only [b, true_or, or_true, ↓reduceIte, one_smul, descPochhammer_zmod_prime,
      descPochhammer_one]
    ring
  have hEq := eq_of_sum_smul_descPochhammer_eq (p + 1) _ b (hExp.symm.trans hRef) k (by omega)
  simpa [b, show k ≠ p by omega, show k ≠ 1 by omega] using hEq

/-! ### Babbage's and Glaisher's Congruences -/

/-- **Babbage's congruence**: for every odd prime $p \ge 3$, $H_{p-1} \equiv 0 \pmod p$. -/
theorem babbage_harmonic_pred_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Rat.QModEq p (harmonic (p - 1)) 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne p 3 with rfl | hpNe3
  · rw [show (3 - 1 : ℕ) = 2 by rfl, harmonic_succ, harmonic_succ, harmonic_zero]
    norm_num [Rat.qModEq_iff]
  · have hp5 : 5 ≤ p := by
      have hpOdd := hp.eq_two_or_odd.resolve_left (by omega)
      omega
    exact (NumberTheory.wolstenholme_harmonic_pred_prime_modEq_zero hp5).of_dvd
      (dvd_pow_self p two_ne_zero)

private lemma isModIntegral_bernoulli_of_lt {p i : ℕ} (hp : p.Prime) (hi2 : 2 ≤ i)
    (hip : i < p - 1) : Rat.IsModIntegral p (_root_.bernoulli i) := by
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | hodd
  · rw [← two_mul] at hi2 hip ⊢
    have hk : 1 ≤ k := by omega
    have hnot : ¬ (p - 1 ∣ 2 * k) := fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hnd : ¬ p ∣ (_root_.bernoulli (2 * k)).den :=
      (Bernoulli.prime_dvd_den_bernoulli_two_mul_iff hp hk).not.mpr hnot
    exact (hp.coprime_iff_not_dvd.mpr hnd).symm
  · rw [_root_.bernoulli_eq_zero_of_odd hodd (by omega)]
    exact Rat.isModIntegral_zero p

private lemma sum_range_pow_pred_prime_modEq {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Rat.QModEq (p ^ 2) (∑ k ∈ Finset.range p, (k : ℚ) ^ (p - 1))
      ((p : ℚ) * _root_.bernoulli (p - 1)) := by
  have hpQ0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp2Cop : (2 : ℕ).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd
      omega).symm
  have hFaul := sum_range_pow p (p - 1)
  have hpCast : ((p - 1 : ℕ) : ℚ) + 1 = (p : ℚ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    ring
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at hFaul
  simp_rw [hpCast] at hFaul
  rw [hFaul]
  have hSplit :
      (∑ i ∈ Finset.range p, _root_.bernoulli i * (p.choose i : ℚ) * (p : ℚ) ^ (p - i) / (p : ℚ)) =
        (∑ i ∈ Finset.range (p - 1),
          _root_.bernoulli i * (p.choose i : ℚ) * (p : ℚ) ^ (p - i) / (p : ℚ)) +
        _root_.bernoulli (p - 1) * (p.choose (p - 1) : ℚ) *
          (p : ℚ) ^ (p - (p - 1)) / (p : ℚ) := by
    have hSucc : Finset.range p = Finset.range ((p - 1) + 1) := by
      rw [Nat.sub_add_cancel (by omega)]
    rw [hSucc, Finset.sum_range_succ]
  rw [hSplit]
  have hMain :
      _root_.bernoulli (p - 1) * (p.choose (p - 1) : ℚ) * (p : ℚ) ^ (p - (p - 1)) / (p : ℚ) =
        (p : ℚ) * _root_.bernoulli (p - 1) := by
    have hCh : p.choose (p - 1) = p := by
      rw [Nat.choose_symm (by omega), Nat.choose_one_right]
    rw [hCh, show p - (p - 1) = 1 by omega, pow_one]
    field_simp [hpQ0]
  rw [hMain]
  have hTail :
      Rat.QModEq (p ^ 2)
        (∑ i ∈ Finset.range (p - 1),
          _root_.bernoulli i * (p.choose i : ℚ) * (p : ℚ) ^ (p - i) / (p : ℚ)) 0 := by
    have hSumZero : (0 : ℚ) = ∑ _i ∈ Finset.range (p - 1), (0 : ℚ) := by simp
    rw [hSumZero]
    refine Rat.QModEq.sum (Finset.range (p - 1)) fun i hi ↦ ?_
    have hiLt : i < p - 1 := Finset.mem_range.mp hi
    have hPowSplit : (p : ℚ) ^ (p - i) = (p : ℚ) ^ (p - 1 - i) * (p : ℚ) := by
      rw [← pow_succ, show p - 1 - i + 1 = p - i by omega]
    have hTermEq :
        _root_.bernoulli i * (p.choose i : ℚ) * (p : ℚ) ^ (p - i) / (p : ℚ) =
          _root_.bernoulli i * (p.choose i : ℚ) * (p : ℚ) ^ (p - 1 - i) := by
      rw [hPowSplit]
      field_simp [hpQ0]
    rw [hTermEq]
    rcases eq_or_ne i 0 with rfl | hi0
    · simp only [Nat.sub_zero, _root_.bernoulli_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
      have hInt1 := Rat.qModEq_mul_prime_pow_zero (p := p) (k := p - 1) (m := 2)
        (Rat.isModIntegral_one p) (by omega)
      simpa using hInt1
    · rcases eq_or_ne i 1 with rfl | hi1
      · rw [_root_.bernoulli_one, Nat.choose_one_right]
        have hHalfInt : Rat.IsModIntegral p (-1 / 2 : ℚ) :=
          (Rat.isModIntegral_div_two_pow (M := p) (k := 1) (-1) hp2Cop).congr (by norm_num)
        have hPowEq : (-1 / 2 : ℚ) * (p : ℚ) * (p : ℚ) ^ (p - 1 - 1) =
            (p : ℚ) ^ (p - 1) * (-1 / 2 : ℚ) := by
          rw [mul_assoc, show (p : ℚ) * (p : ℚ) ^ (p - 1 - 1) = (p : ℚ) ^ (p - 1) by
            rw [← pow_succ', show p - 1 - 1 + 1 = p - 1 by omega], mul_comm]
        rw [hPowEq]
        exact Rat.qModEq_mul_prime_pow_zero hHalfInt (by omega)
      · have hi2 : 2 ≤ i := by omega
        have hpCh : p ∣ p.choose i := hp.dvd_choose_self hi0 (by omega)
        obtain ⟨c, hc⟩ := hpCh
        have hcQ : (p.choose i : ℚ) = (p : ℚ) * (c : ℚ) := by exact_mod_cast hc
        have hPow2 : (p : ℚ) ^ (p - 1 - i) = (p : ℚ) * (p : ℚ) ^ (p - 2 - i) := by
          rw [← pow_succ', show p - 2 - i + 1 = p - 1 - i by omega]
        rw [hcQ, hPow2]
        have hFactorEq :
            _root_.bernoulli i * ((p : ℚ) * (c : ℚ)) * ((p : ℚ) * (p : ℚ) ^ (p - 2 - i)) =
              (p : ℚ) ^ 2 * (_root_.bernoulli i * (c : ℚ) * (p : ℚ) ^ (p - 2 - i)) := by
          ring
        rw [hFactorEq]
        have hBInt : Rat.IsModIntegral p (_root_.bernoulli i) :=
          isModIntegral_bernoulli_of_lt hp hi2 hiLt
        have hRestInt :
            Rat.IsModIntegral p (_root_.bernoulli i * (c : ℚ) * (p : ℚ) ^ (p - 2 - i)) :=
          (hBInt.mul (Rat.isModIntegral_natCast p c)).mul
            ((Rat.isModIntegral_natCast p p).pow (p - 2 - i))
        exact Rat.qModEq_mul_prime_pow_zero hRestInt (le_refl 2)
  exact (hTail.add (Rat.QModEq.refl (p ^ 2) ((p : ℚ) * _root_.bernoulli (p - 1)))).congr
    rfl (zero_add _)

private lemma factorial_pred_prime_modEq_sum_pow {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Rat.QModEq (p ^ 2) ((p - 1).factorial : ℚ)
      (-(p : ℚ) + ∑ k ∈ Finset.range p, (k : ℚ) ^ (p - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpOdd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hPredEven : Even (p - 1) := by
    refine ⟨(p - 1) / 2, by omega⟩
  have hWilsonZ : (p : ℤ) ∣ ((p - 1).factorial : ℤ) + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_natCast, Int.cast_one,
      ZMod.wilsons_lemma p, neg_add_cancel]
  obtain ⟨w, hw⟩ := hWilsonZ
  have hFacEq : ((p - 1).factorial : ℚ) = -1 + (p : ℚ) * (w : ℚ) := by
    have hZ : ((p - 1).factorial : ℤ) = -1 + (p : ℤ) * w := by linarith
    exact_mod_cast hZ
  have hPowLhs :
      ((p - 1).factorial : ℚ) ^ (p - 1) =
        ∏ _j ∈ Finset.range (p - 1), (1 + (p : ℚ) * (-(w : ℚ))) := by
    rw [Finset.prod_const, Finset.card_range, hFacEq]
    have hNeg : (-1 + (p : ℚ) * (w : ℚ)) = -(1 + (p : ℚ) * (-(w : ℚ))) := by ring
    rw [hNeg, hPredEven.neg_pow]
  have hLhsMod : Rat.QModEq (p ^ 2) (((p - 1).factorial : ℚ) ^ (p - 1))
      (2 + ((p - 1).factorial : ℚ)) := by
    rw [hPowLhs]
    have hProd := Rat.qModEq_prod_one_add_mul_prime_sq (Finset.range (p - 1))
      (fun _ ↦ -(w : ℚ)) (fun _ _ ↦ (Rat.isModIntegral_intCast p w).neg)
    have hSum : (1 + (p : ℚ) * ∑ _j ∈ Finset.range (p - 1), -(w : ℚ)) =
        (2 + ((p - 1).factorial : ℚ)) - (p : ℚ) ^ 2 * (w : ℚ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one,
        hFacEq]
      ring
    have hDrop :
        Rat.QModEq (p ^ 2) ((2 + ((p - 1).factorial : ℚ)) - (p : ℚ) ^ 2 * (w : ℚ))
          (2 + ((p - 1).factorial : ℚ)) := by
      have hZ := (Rat.qModEq_mul_prime_pow_zero (p := p) (k := 2) (m := 2)
        (Rat.isModIntegral_intCast p w) (le_refl 2)).neg
      exact ((Rat.QModEq.refl (p ^ 2) (2 + ((p - 1).factorial : ℚ))).add hZ).congr
        (by ring) (by ring)
    exact hProd.trans (hSum ▸ hDrop)
  have haExists : ∀ k ∈ Finset.Ico 1 p, ∃ a : ℤ, (k : ℤ) ^ (p - 1) - 1 = (p : ℤ) * a := by
    intro k hk
    have hkLt : k < p := (Finset.mem_Ico.mp hk).2
    have hkGe : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkZ : (k : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd ↦ by
        have := Nat.le_of_dvd (by omega) hd
        omega
    change (p : ℤ) ∣ (k : ℤ) ^ (p - 1) - 1
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
      Int.cast_one, ZMod.pow_card_sub_one_eq_one hkZ, sub_self]
  choose a ha using haExists
  let a' : ℕ → ℤ := fun k ↦ if hk : k ∈ Finset.Ico 1 p then a k hk else 0
  have ha'Eq : ∀ k ∈ Finset.Ico 1 p, (k : ℚ) ^ (p - 1) = 1 + (p : ℚ) * (a' k : ℚ) := by
    intro k hk
    simp only [a', hk, ↓reduceDIte]
    have hZ : (k : ℤ) ^ (p - 1) = 1 + (p : ℤ) * a k hk := by linarith [ha k hk]
    exact_mod_cast hZ
  have hProdRhs :
      ((p - 1).factorial : ℚ) ^ (p - 1) =
        ∏ k ∈ Finset.Ico 1 p, (1 + (p : ℚ) * (a' k : ℚ)) := by
    have hFacProd : ((p - 1).factorial : ℚ) = ∏ k ∈ Finset.Ico 1 p, (k : ℚ) := by
      have hIco : Finset.Ico 1 p = Finset.Ico 1 ((p - 1) + 1) := by
        rw [Nat.sub_add_cancel (by omega)]
      rw [hIco, ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial]
    rw [hFacProd, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun k hk ↦ ha'Eq k hk
  have hRhsMod : Rat.QModEq (p ^ 2) (((p - 1).factorial : ℚ) ^ (p - 1))
      (2 - (p : ℚ) + ∑ k ∈ Finset.range p, (k : ℚ) ^ (p - 1)) := by
    rw [hProdRhs]
    have hProd := Rat.qModEq_prod_one_add_mul_prime_sq (Finset.Ico 1 p)
      (fun k ↦ (a' k : ℚ)) (fun _ _ ↦ Rat.isModIntegral_intCast p _)
    have hSumEq :
        1 + (p : ℚ) * ∑ k ∈ Finset.Ico 1 p, (a' k : ℚ) =
          2 - (p : ℚ) + ∑ k ∈ Finset.range p, (k : ℚ) ^ (p - 1) := by
      have hMulSum :
          (p : ℚ) * ∑ k ∈ Finset.Ico 1 p, (a' k : ℚ) =
            ∑ k ∈ Finset.Ico 1 p, ((k : ℚ) ^ (p - 1) - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ha'Eq k hk]
        ring
      have hIcoSum :
          ∑ k ∈ Finset.Ico 1 p, (k : ℚ) ^ (p - 1) = ∑ k ∈ Finset.range p, (k : ℚ) ^ (p - 1) := by
        have hpPos : 0 < p := by omega
        rw [Finset.sum_range_eq_add_Ico _ hpPos, Nat.cast_zero, zero_pow (by omega), zero_add]
      rw [hMulSum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
        Nat.cast_sub (by omega), Nat.cast_one, hIcoSum]
      ring
    exact hSumEq ▸ hProd
  exact ((hLhsMod.symm.trans hRhsMod).sub (Rat.QModEq.refl (p ^ 2) 2)).congr
    (by ring) (by ring)

/-- **Glaisher's congruence**: for every odd prime $p \ge 3$,
$$(p - 1)! \equiv -p + p B_{p - 1} \pmod{p^2}.$$ -/
theorem glaisher_factorial_modEq_bernoulli {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Rat.QModEq (p ^ 2) ((p - 1).factorial : ℚ) (-(p : ℚ) + (p : ℚ) * _root_.bernoulli (p - 1)) :=
  (factorial_pred_prime_modEq_sum_pow hp hp3).trans
    ((Rat.QModEq.refl (p ^ 2) (-(p : ℚ))).add (sum_range_pow_pred_prime_modEq hp hp3))

/-! ### Prime Congruences for Cauchy Numbers -/

/-- Prime congruence for Cauchy numbers: for every odd prime $p \ge 3$, $c_p \equiv 1 \pmod p$. -/
theorem cauchyNumber_prime_modEq_one {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Rat.QModEq p (cauchyNumber p) 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2Cop : (2 : ℕ).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd
      omega).symm
  have hHalfInt : Rat.IsModIntegral p (1 / 2 : ℚ) :=
    (Rat.isModIntegral_div_two_pow (M := p) (k := 1) 1 hp2Cop).congr (by norm_num)
  rw [cauchyNumber_eq_sum_stirlingFirst p (by omega)]
  let f : ℕ → ℚ := fun j ↦ (Nat.stirlingFirst p j : ℚ) * (-1 : ℚ) ^ (p - j) / (j + 1 : ℚ)
  have hSplit :
      (∑ j ∈ Finset.Icc 1 p, f j) =
        f 1 + (∑ j ∈ Finset.Icc 2 (p - 2), f j) + f (p - 1) + f p := by
    have hTop : (∑ j ∈ Finset.Icc 1 p, f j) = (∑ j ∈ Finset.Icc 1 (p - 1), f j) + f p := by
      have hpEq : p = (p - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      rw [hpEq, Finset.sum_Icc_succ_top (by omega)]
      simp
    have hPreTop :
        (∑ j ∈ Finset.Icc 1 (p - 1), f j) = (∑ j ∈ Finset.Icc 1 (p - 2), f j) + f (p - 1) := by
      have hpEq : p - 1 = (p - 2) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p - 1)).symm
      rw [hpEq, Finset.sum_Icc_succ_top (by omega)]
    have hBot : (∑ j ∈ Finset.Icc 1 (p - 2), f j) = f 1 + ∑ j ∈ Finset.Icc 2 (p - 2), f j := by
      have hIcc : Finset.Icc 1 (p - 2) = insert 1 (Finset.Icc 2 (p - 2)) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
    rw [hTop, hPreTop, hBot]
  change (∑ j ∈ Finset.Icc 1 p, f j) = _ at *
  rw [hSplit]
  have hf1 : Rat.QModEq p (f 1) (-1 / 2 : ℚ) := by
    have hOdd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have hEven : Even (p - 1) := ⟨(p - 1) / 2, by omega⟩
    have hSt1 : Nat.stirlingFirst p 1 = (p - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ p)]
      exact Nat.stirlingFirst_one_right (p - 1)
    have hEq1 : f 1 = ((p - 1).factorial : ℚ) * (1 / 2 : ℚ) := by
      dsimp only [f]
      rw [hSt1, hEven.neg_pow, one_pow]
      norm_num [div_eq_mul_inv]
    have hWil : Rat.QModEq p ((p - 1).factorial : ℚ) (-1 : ℚ) := by
      rw [show (-1 : ℚ) = ((-1 : ℤ) : ℚ) by norm_num,
        show ((p - 1).factorial : ℚ) = (((p - 1).factorial : ℤ) : ℚ) by push_cast; rfl,
        Rat.qModEq_intCast_iff, Int.modEq_iff_dvd]
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [ZMod.wilsons_lemma p]
    rw [hEq1]
    exact (hWil.mul_right hHalfInt).congr rfl (by ring)
  have hfMid : Rat.QModEq p (∑ j ∈ Finset.Icc 2 (p - 2), f j) 0 := by
    have hZero : (0 : ℚ) = ∑ _j ∈ Finset.Icc 2 (p - 2), (0 : ℚ) := by simp
    rw [hZero]
    refine Rat.QModEq.sum (Finset.Icc 2 (p - 2)) fun j hj ↦ ?_
    have hjGe : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjLe : j ≤ p - 2 := (Finset.mem_Icc.mp hj).2
    have hDvd : p ∣ Nat.stirlingFirst p j := prime_dvd_stirlingFirst hp hjGe (by omega)
    obtain ⟨c, hc⟩ := hDvd
    have hCop : (j + 1).Coprime p :=
      (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
        have := Nat.le_of_dvd (by omega) hd
        omega).symm
    have hTermInt : Rat.IsModIntegral p ((c : ℚ) * (-1 : ℚ) ^ (p - j) / ((j + 1 : ℕ) : ℚ)) :=
      ((Rat.isModIntegral_natCast p c).mul ((Rat.isModIntegral_one p).neg.pow (p - j))).div_natCast
        (by omega) hCop
    have hcQ : (Nat.stirlingFirst p j : ℚ) = (p : ℚ) * (c : ℚ) := by exact_mod_cast hc
    have hEq : f j = (p : ℚ) * ((c : ℚ) * (-1 : ℚ) ^ (p - j) / ((j + 1 : ℕ) : ℚ)) := by
      dsimp only [f]
      rw [hcQ]
      push_cast
      ring
    rw [hEq]
    have hZ := Rat.qModEq_mul_prime_pow_zero (p := p) (k := 1) (m := 1) hTermInt (le_refl 1)
    simp only [pow_one] at hZ
    exact hZ
  have hfPre : Rat.QModEq p (f (p - 1)) (1 / 2 : ℚ) := by
    have hStPre : Nat.stirlingFirst p (p - 1) = p.choose 2 := by
      have hpEq : p = (p - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p)).symm
      conv_lhs =>
        arg 1
        rw [hpEq]
      rw [Nat.stirlingFirst_succ_self_left, ← hpEq]
    have hCh2 : (p.choose 2 : ℚ) = (p : ℚ) * ((p : ℚ) - 1) / 2 := by
      have hNat : 2 * p.choose 2 = p * (p - 1) := by
        simpa [Nat.factorial_two, Nat.descFactorial_succ, Nat.descFactorial_one, mul_comm] using
          (Nat.descFactorial_eq_factorial_mul_choose p 2).symm
      have hQ : (2 : ℚ) * (p.choose 2 : ℚ) = (p : ℚ) * ((p - 1 : ℕ) : ℚ) := by
        exact_mod_cast hNat
      rw [Nat.cast_sub (by omega), Nat.cast_one] at hQ
      linarith
    have hpQ0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hEqPre : f (p - 1) = (1 / 2 : ℚ) + (p : ℚ) * (-1 / 2 : ℚ) := by
      dsimp only [f]
      rw [hStPre, hCh2, show p - (p - 1) = 1 by omega, pow_one,
        show ((p - 1 : ℕ) : ℚ) + 1 = (p : ℚ) by rw [Nat.cast_sub (by omega), Nat.cast_one]; ring]
      field_simp [hpQ0]
      ring
    have hNegHalfInt : Rat.IsModIntegral p (-1 / 2 : ℚ) :=
      (Rat.isModIntegral_div_two_pow (M := p) (k := 1) (-1) hp2Cop).congr (by norm_num)
    have hZ := Rat.qModEq_mul_prime_pow_zero (p := p) (k := 1) (m := 1) hNegHalfInt (le_refl 1)
    simp only [pow_one] at hZ
    rw [hEqPre]
    exact ((Rat.QModEq.refl p (1 / 2 : ℚ)).add hZ).congr rfl (add_zero _)
  have hfTop : Rat.QModEq p (f p) 1 := by
    have hStP : Nat.stirlingFirst p p = 1 := Nat.stirlingFirst_self p
    have hCop : (p + 1).Coprime p :=
      (hp.coprime_iff_not_dvd.mpr fun hd ↦
        hp.not_dvd_one ((Nat.dvd_add_right dvd_rfl).mp hd)).symm
    have hfPEq : f p = (((p + 1 : ℕ) : ℚ))⁻¹ := by
      dsimp only [f]
      rw [hStP, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, one_div]
      push_cast
      rfl
    have hIntTop : Rat.IsModIntegral p ((((p + 1 : ℕ) : ℚ))⁻¹) := by
      rw [← one_div]
      exact (Rat.isModIntegral_one p).div_natCast (by omega) hCop
    rw [hfPEq, Rat.qModEq_iff_zmodOf_eq hIntTop (Rat.isModIntegral_one p),
      Rat.zmodOf_natCast_inv (by omega) hCop, show (1 : ℚ) = ((1 : ℕ) : ℚ) by rfl,
      Rat.zmodOf_natCast, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add, inv_one]
  exact (((hf1.add hfMid).add hfPre).add hfTop).congr rfl (by ring)

/-- Scaled prime congruence for Cauchy numbers: for every odd prime $p \ge 3$,
$p c_{p - 1} \equiv 1 \pmod p$. -/
theorem mul_cauchyNumber_pred_prime_modEq_one {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Rat.QModEq p ((p : ℚ) * cauchyNumber (p - 1)) 1 := by
  rw [cauchyNumber_eq_sum_stirlingFirst (p - 1) (by omega), Finset.mul_sum]
  let g : ℕ → ℚ := fun j ↦
    (p : ℚ) * ((Nat.stirlingFirst (p - 1) j : ℚ) * (-1 : ℚ) ^ (p - 1 - j) / (j + 1 : ℚ))
  have hSplit :
      (∑ j ∈ Finset.Icc 1 (p - 1), g j) = (∑ j ∈ Finset.Icc 1 (p - 2), g j) + g (p - 1) := by
    have hpEq : p - 1 = (p - 2) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ p - 1)).symm
    rw [hpEq, Finset.sum_Icc_succ_top (by omega)]
  change (∑ j ∈ Finset.Icc 1 (p - 1), g j) = _ at *
  rw [hSplit]
  have hpQ0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hgTop : g (p - 1) = 1 := by
    dsimp only [g]
    rw [Nat.stirlingFirst_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul,
      show ((p - 1 : ℕ) : ℚ) + 1 = (p : ℚ) by rw [Nat.cast_sub (by omega), Nat.cast_one]; ring]
    field_simp [hpQ0]
  have hgTail : Rat.QModEq p (∑ j ∈ Finset.Icc 1 (p - 2), g j) 0 := by
    have hZero : (0 : ℚ) = ∑ _j ∈ Finset.Icc 1 (p - 2), (0 : ℚ) := by simp
    rw [hZero]
    refine Rat.QModEq.sum (Finset.Icc 1 (p - 2)) fun j hj ↦ ?_
    have hjLe : j ≤ p - 2 := (Finset.mem_Icc.mp hj).2
    have hCop : (j + 1).Coprime p :=
      (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
        have := Nat.le_of_dvd (by omega) hd
        omega).symm
    have hTermInt :
        Rat.IsModIntegral p
          ((Nat.stirlingFirst (p - 1) j : ℚ) * (-1 : ℚ) ^ (p - 1 - j) / ((j + 1 : ℕ) : ℚ)) :=
      ((Rat.isModIntegral_natCast p _).mul
        ((Rat.isModIntegral_one p).neg.pow (p - 1 - j))).div_natCast (by omega) hCop
    have hZ := Rat.qModEq_mul_prime_pow_zero (p := p) (k := 1) (m := 1) hTermInt (le_refl 1)
    simp only [pow_one] at hZ
    simpa [g, Nat.cast_add, Nat.cast_one] using hZ
  rw [hgTop]
  exact (hgTail.add (Rat.QModEq.refl p 1)).congr rfl (zero_add 1)

/-- For every prime $p$ and $k + 1 < p$, the Cauchy number $c_k$ is $p$-integral. -/
theorem isModIntegral_cauchyNumber_of_add_one_lt {p k : ℕ} (hp : p.Prime) (hk : k + 1 < p) :
    Rat.IsModIntegral p (cauchyNumber k) := by
  rw [cauchyNumber_eq_sum_range_stirlingFirst]
  refine Rat.isModIntegral_sum _ _ fun j hj ↦ ?_
  have hjLt : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hCop : (j + 1).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd
      omega).symm
  rw [← Nat.cast_add_one]
  exact ((Rat.isModIntegral_natCast p (Nat.stirlingFirst k j)).mul
    ((Rat.isModIntegral_one p).neg.pow (k - j))).div_natCast (by omega) hCop

/-- For every odd prime $p \ge 3$, $c_p$ is $p$-integral. -/
theorem isModIntegral_cauchyNumber_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Rat.IsModIntegral p (cauchyNumber p) :=
  (cauchyNumber_prime_modEq_one hp hp3).isModIntegral_left (Rat.isModIntegral_one p)

/-- For every odd prime $p \ge 3$, $p c_{p - 1}$ is $p$-integral. -/
theorem isModIntegral_mul_cauchyNumber_pred_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Rat.IsModIntegral p ((p : ℚ) * cauchyNumber (p - 1)) :=
  (mul_cauchyNumber_pred_prime_modEq_one hp hp3).isModIntegral_left (Rat.isModIntegral_one p)

end Papers.arxiv_2602_03440
