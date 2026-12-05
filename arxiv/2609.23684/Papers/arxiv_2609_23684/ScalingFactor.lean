module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Liu, "Two Legendre-symbol determinants
   of Sun and Bernoulli numbers", arXiv:2609.23684, https://arxiv.org/abs/2609.23684. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

import PaperLib.NumberTheory.DirichletCharacter.RealPrimitive
import PaperLib.NumberTheory.LegendreSymbol.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Wilson
import TauCeti.Data.ZMod.Count
import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Cotangent
import TauCeti.NumberTheory.DirichletCharacter.LValues
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values
import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber
import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Model

/-!
# Mordell's Half-Factorial Congruence and the Determinant Scaling Factor

This module formalizes unconditionally under standard Lean axioms both Mordell's 1961 congruence
for the half-factorial $((p - 1) / 2)! \pmod{p}$ at primes $p > 3$ with $p \equiv 3 \pmod{4}$ and
the specialization scaling-factor congruence $P_{(p - 1)/2} \equiv \varepsilon_p \pmod{p}$ used to
reduce Sun's Legendre-symbol determinants $D_p^{\pm}$ modulo $p$.

Starting from the imaginary quadratic analytic class number formula for $\mathbb{Q}(\sqrt{-p})$
away from $D = -3, -4$, the finite cotangent expansion of $L(1, \chi_{-p})$, the exact quadratic
Gauss sum $\tau(\chi_{-p}) = i\sqrt{p}$, and the degree-one generalized Bernoulli number
$B_{1, \chi_{-p}}$, we establish Dirichlet's integer formula
$$p \cdot h(-p) = -\sum_{a=1}^{p-1} a \left(\frac{a}{p}\right),$$
deduce the half-interval character sum
$$\left(2 - \left(\frac{2}{p}\right)\right) h(-p) = \sum_{a=1}^{(p-1)/2} \left(\frac{a}{p}\right),$$
prove that $h(-p)$ is odd and $(-1)^{(h(-p)+1)/2} = \left(\frac{((p-1)/2)!}{p}\right)$, and combine
Wilson's theorem with Euler's criterion to prove Mordell's congruence and $P_n \equiv \varepsilon_p
\pmod{p}$ for all primes $p > 3$. We also prove the sharpness of $p > 3$ at $p = 3$ together with
concrete evaluations at $p = 5$ and $p = 7$.

## Main declarations

* `Papers.arxiv_2609_23684.scalingFactor`, `Papers.arxiv_2609_23684.scalingFactor_def`,
  `Papers.arxiv_2609_23684.scalingFactor_eq_pow_mul_factorial_pow`: the combinatorial scaling
  factor $P_n = \bigl(\prod_{j=1}^{n-1} j!\bigr)^2 \prod_{r=0}^{n+1} \binom{n+1}{r}$ and its closed
  form $(n + 1)^n (n!)^{n - 2}$ for $n \ge 2$.
* `Papers.arxiv_2609_23684.epsilonSign`, `Papers.arxiv_2609_23684.epsilonSign_def`,
  `Papers.arxiv_2609_23684.epsilonSign_of_mod_four_eq_one`,
  `Papers.arxiv_2609_23684.epsilonSign_of_mod_four_eq_three`: the arithmetic sign $\varepsilon_p$
  governed by $p \bmod 4$, $\left(\frac{2}{p}\right)$, and the class number $h(-p)$ of
  $\mathbb{Q}(\sqrt{-p})$.
* `Papers.arxiv_2609_23684.dirichlet_imagQuad_weighted_sum`,
  `Papers.arxiv_2609_23684.dirichlet_imagQuad_half_sum`,
  `Papers.arxiv_2609_23684.odd_classNumber_imagQuad_of_mod_four_eq_three`: Dirichlet's weighted
  and half-interval Legendre-symbol formulas for $h(-p)$ and oddness of $h(-p)$ for primes $p > 3$
  with $p \equiv 3 \pmod{4}$.
* `Papers.arxiv_2609_23684.mordell_half_factorial_zmod`,
  `Papers.arxiv_2609_23684.mordell_half_factorial_modEq`: Mordell's congruence
  $((p - 1)/2)! \equiv (-1)^{(h(-p) + 1)/2} \pmod{p}$ for primes $p > 3$ with $p \equiv 3 \pmod{4}$.
* `Papers.arxiv_2609_23684.scalingFactor_cast_zmod`,
  `Papers.arxiv_2609_23684.scalingFactor_modEq_epsilonSign`: the congruence
  $P_{(p-1)/2} \equiv \varepsilon_p \pmod{p}$ for every prime $p > 3$.
* `Papers.arxiv_2609_23684.not_scalingFactor_modEq_epsilonSign_three`: sharpness of the hypothesis
  $3 < p$ demonstrated at $p = 3$.

## Source correspondence

* `article.tex`, `\label{lem:scalar-factor}` (lines 330–410):
  `scalingFactor`, `epsilonSign`, `scalingFactor_eq_pow_mul_factorial_pow`,
  `mordell_half_factorial_modEq`, `scalingFactor_modEq_epsilonSign`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_23684

/-! ### Combinatorial scaling factor $P_n$ and its factorial-power identity -/

/-- The specialization scaling factor
$P_n = \bigl(\prod_{j=1}^{n-1} j!\bigr)^2 \prod_{r=0}^{n+1} \binom{n+1}{r}$ arising from the
Vandermonde product $\Delta(1, \dots, n)^2$ and the binomial row product of order $n + 1$. -/
def scalingFactor (n : ℕ) : ℕ :=
  (∏ j ∈ Finset.Icc 1 (n - 1), j.factorial) ^ 2 * ∏ r ∈ Finset.range (n + 2), (n + 1).choose r

/-- Definitional unfolding of `scalingFactor`. -/
theorem scalingFactor_def (n : ℕ) :
    scalingFactor n =
      (∏ j ∈ Finset.Icc 1 (n - 1), j.factorial) ^ 2 *
        ∏ r ∈ Finset.range (n + 2), (n + 1).choose r := by
  rw [scalingFactor]

/-- At $n = 0$, the scaling factor $P_0$ equals $1$. -/
@[simp, grind =]
theorem scalingFactor_zero : scalingFactor 0 = 1 := by
  rw [scalingFactor_def]
  decide

/-- At $n = 1$, the scaling factor $P_1$ equals $2$. -/
@[simp, grind =]
theorem scalingFactor_one : scalingFactor 1 = 2 := by
  rw [scalingFactor_def]
  decide

/-- At $n = 2$, the scaling factor $P_2$ equals $9$. -/
@[simp, grind =]
theorem scalingFactor_two : scalingFactor 2 = 9 := by
  rw [scalingFactor_def]
  decide

private lemma prod_Icc_one_factorial_eq_prod_range (m : ℕ) :
    ∏ j ∈ Finset.Icc 1 m, j.factorial = ∏ j ∈ Finset.range (m + 1), j.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), Finset.prod_range_succ, ih]

private lemma prod_choose_mul_prod_factorial_sq (m : ℕ) :
    (∏ r ∈ Finset.range (m + 1), m.choose r) * (∏ r ∈ Finset.range (m + 1), r.factorial) ^ 2 =
      m.factorial ^ (m + 1) := by
  have hterm :
      ∏ r ∈ Finset.range (m + 1), (m.choose r * r.factorial * (m - r).factorial) =
        ∏ _r ∈ Finset.range (m + 1), m.factorial :=
    Finset.prod_congr rfl fun r hr ↦
      Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  have hrefl :
      ∏ r ∈ Finset.range (m + 1), (m - r).factorial =
        ∏ r ∈ Finset.range (m + 1), r.factorial := by
    simpa using Finset.prod_range_reflect (fun r ↦ r.factorial) (m + 1)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    hrefl] at hterm
  linear_combination hterm

/-- Closed form of the scaling factor: for every $n \ge 2$,
$P_n = (n + 1)^n (n!)^{n - 2}$. -/
theorem scalingFactor_eq_pow_mul_factorial_pow {n : ℕ} (hn : 2 ≤ n) :
    scalingFactor n = (n + 1) ^ n * n.factorial ^ (n - 2) := by
  have hIcc : ∏ j ∈ Finset.Icc 1 (n - 1), j.factorial = ∏ j ∈ Finset.range n, j.factorial := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
      prod_Icc_one_factorial_eq_prod_range (n - 1)
  set A := ∏ j ∈ Finset.range n, j.factorial
  have hrange :
      ∏ r ∈ Finset.range (n + 2), r.factorial = A * n.factorial * (n + 1).factorial := by
    rw [show n + 2 = (n + 1) + 1 from rfl, Finset.prod_range_succ, Finset.prod_range_succ]
  have hbinom := prod_choose_mul_prod_factorial_sq (n + 1)
  rw [hrange] at hbinom
  have hpow : (n + 1).factorial ^ (n + 2) =
      ((n + 1) ^ n * n.factorial ^ (n - 2)) * (n.factorial ^ 2 * (n + 1).factorial ^ 2) := by
    calc (n + 1).factorial ^ (n + 2)
      _ = (n + 1).factorial ^ n * (n + 1).factorial ^ 2 := by rw [pow_add]
      _ = ((n + 1) * n.factorial) ^ n * (n + 1).factorial ^ 2 := by rw [Nat.factorial_succ]
      _ = (n + 1) ^ n * n.factorial ^ ((n - 2) + 2) * (n + 1).factorial ^ 2 := by
        rw [mul_pow, Nat.sub_add_cancel hn]
      _ = ((n + 1) ^ n * n.factorial ^ (n - 2)) * (n.factorial ^ 2 * (n + 1).factorial ^ 2) := by
        rw [pow_add]
        ring
  have hpos : 0 < n.factorial ^ 2 * (n + 1).factorial ^ 2 :=
    mul_pos (pow_pos (Nat.factorial_pos n) 2) (pow_pos (Nat.factorial_pos (n + 1)) 2)
  refine Nat.mul_right_cancel hpos ?_
  rw [scalingFactor_def, hIcc]
  calc
    (A ^ 2 * ∏ r ∈ Finset.range (n + 2), (n + 1).choose r) *
        (n.factorial ^ 2 * (n + 1).factorial ^ 2)
      = (∏ r ∈ Finset.range (n + 2), (n + 1).choose r) *
          (A * n.factorial * (n + 1).factorial) ^ 2 := by ring
    _ = (n + 1).factorial ^ (n + 2) := hbinom
    _ = ((n + 1) ^ n * n.factorial ^ (n - 2)) * (n.factorial ^ 2 * (n + 1).factorial ^ 2) := hpow

/-! ### Arithmetic sign $\varepsilon_p$ -/

/-- The arithmetic sign $\varepsilon_p$ attached to a prime $p$: equal to $-1$ when
$p \equiv 1 \pmod{4}$ and to $\left(\frac{2}{p}\right) (-1)^{(h(-p) + 1)/2}$ otherwise, where
$h(-p)$ is the class number of $\mathbb{Q}(\sqrt{-p})$. -/
noncomputable def epsilonSign (p : ℕ) [Fact p.Prime] : ℤ :=
  if p % 4 = 1 then -1
  else
    legendreSym p 2 *
      (-1) ^ ((NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0) + 1) / 2)

/-- Definitional unfolding of `epsilonSign`. -/
theorem epsilonSign_def (p : ℕ) [Fact p.Prime] :
    epsilonSign p =
      if p % 4 = 1 then -1
      else
        legendreSym p 2 *
          (-1) ^
            ((NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0) + 1) / 2) := by
  rw [epsilonSign]

/-- When $p \equiv 1 \pmod{4}$, the sign $\varepsilon_p$ equals $-1$. -/
@[simp, grind =]
theorem epsilonSign_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    epsilonSign p = -1 := by
  simp [epsilonSign_def, hp]

/-- When $p \equiv 3 \pmod{4}$, the sign $\varepsilon_p$ equals
$\left(\frac{2}{p}\right) (-1)^{(h(-p) + 1)/2}$. -/
@[simp, grind =]
theorem epsilonSign_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    epsilonSign p =
      legendreSym p 2 *
        (-1) ^
          ((NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0) + 1) / 2) := by
  have hne : p % 4 ≠ 1 := by omega
  simp [epsilonSign_def, hne]

/-! ### Analytic class number bridge and Dirichlet's weighted character sum -/

private lemma quadraticChar_complex_properties {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (hp4 : p % 4 = 3) :
    let χ : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
    χ.IsQuadratic ∧ χ⁻¹ = χ ∧ χ.Odd ∧ χ ≠ 1 ∧ χ.IsPrimitive := by
  have hp_prime : p.Prime := Fact.out
  set χ : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hquad : χ.IsQuadratic := fun a ↦ by
    rcases eq_or_ne a 0 with rfl | ha
    · exact Or.inl (by simp [χ])
    · rcases quadraticChar_dichotomy ha with h1 | hneg
      · exact Or.inr (Or.inl (by simp [χ, h1]))
      · exact Or.inr (Or.inr (by simp [χ, hneg]))
  have hinv : χ⁻¹ = χ := (DirichletCharacter.isQuadratic_iff_inv_eq_self χ).mp hquad
  have hodd : χ.Odd := by
    change χ (-1) = -1
    have hneg1 : legendreSym p (-1) = -1 := by
      rw [legendreSym.at_neg_one (by omega), ZMod.χ₄_nat_three_mod_four hp4]
    have hval : quadraticChar (ZMod p) (-1 : ZMod p) = legendreSym p (-1) := by
      change quadraticChar (ZMod p) (-1 : ZMod p) = quadraticChar (ZMod p) ((-1 : ℤ) : ZMod p)
      simp
    simp [χ, hval, hneg1]
  have hne1 : χ ≠ 1 := by
    intro h1
    rw [h1] at hodd
    exact DirichletCharacter.Odd.not_even 1 hodd DirichletCharacter.even_one
  have hprim : χ.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    rcases hp_prime.eq_one_or_self_of_dvd _ χ.conductor_dvd_level with hc1 | hcp
    · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc1) hne1
    · exact hcp
  exact ⟨hquad, hinv, hodd, hne1, hprim⟩

private lemma gaussSum_quadraticChar_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (hp4 : p % 4 = 3) :
    gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar =
      Complex.I * (Real.sqrt p : ℂ) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hmod : (p - 1) / 2 % 2 = 1 := by omega
  rw [ZMod.gaussSum_quadraticChar_stdAddChar_eq_quadGaussSum (by omega),
    ZMod.quadGaussSum_one_of_odd_eq_I_pow hp_odd, hmod, pow_one]

/-- **Dirichlet's weighted Legendre-symbol formula for $h(-p)$.** For every prime $p > 3$ with
$p \equiv 3 \pmod{4}$, the class number $h(-p)$ of $\mathbb{Q}(\sqrt{-p})$ satisfies
$p \cdot h(-p) = -\sum_{a=1}^{p-1} a \left(\frac{a}{p}\right)$. -/
theorem dirichlet_imagQuad_weighted_sum {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hp4 : p % 4 = 3) :
    (p : ℤ) * (NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0) : ℤ) =
      -∑ a ∈ Finset.Icc 1 (p - 1), (a : ℤ) * legendreSym p a := by
  have hp_prime : p.Prime := Fact.out
  set d : ℤ := -(p : ℤ)
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  have hsf : Squarefree d := Int.squarefree_natAbs.mp (by simpa [d] using hp_prime.squarefree)
  have hd4 : d % 4 = 1 := by omega
  have hdiscr : NumberField.discr K = d := QuadraticAlgebra.discr_eq_of_mod_four_eq_one hsf hd4
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have : NumberField.IsTotallyComplex K :=
    QuadraticAlgebra.isTotallyComplex_iff.mpr (by exact_mod_cast (by omega : d < 0))
  have hd3 : NumberField.discr K ≠ -3 := by rw [hdiscr]; omega
  have hd4_ne : NumberField.discr K ≠ -4 := by rw [hdiscr]; omega
  have hcnf := TauCeti.NumberField.classNumber_eq_LFunction_one_of_discr_ne hK hd3 hd4_ne
  set χ : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  obtain ⟨_, hχ_inv, hχ_odd, hχ_ne1, hχ_prim⟩ := quadraticChar_complex_properties hp3 hp4
  have hL_eq :
      DirichletCharacter.LFunction
          ((TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr K)
            (TauCeti.Multiquadratic.isFundamentalDiscr_discr hK)).ringHomComp
              (Int.castRingHom ℂ)) 1 =
        χ.LFunction 1 := by
    have habs : (NumberField.discr K).natAbs = p := by rw [hdiscr]; simp [d]
    have : NeZero (NumberField.discr K).natAbs := ⟨by rw [habs]; exact hp_prime.ne_zero⟩
    have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
    have hagree : ∀ n : ℤ,
        ((TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr K)
            (TauCeti.Multiquadratic.isFundamentalDiscr_discr hK)).ringHomComp
              (Int.castRingHom ℂ)) n = χ n := fun n ↦ by
      simp only [MulChar.ringHomComp_apply, Int.coe_castRingHom,
        TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast]
      have hodd_discr : NumberField.discr K = TauCeti.Multiquadratic.oddPrimeDiscriminant p := by
        rw [hdiscr, TauCeti.Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_three hp4]
      have hf := TauCeti.Multiquadratic.fundamentalDiscriminantChar_oddPrimeDiscriminant hp_odd n
      rw [TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast] at hf
      rw [hodd_discr, hf]
      rfl
    have haux : ∀ (m : ℕ) [NeZero m] (_ : m = p) (ψ : DirichletCharacter ℂ m),
        (∀ n : ℤ, ψ (n : ZMod m) = χ (n : ZMod p)) → ψ.LFunction 1 = χ.LFunction 1 := by
      rintro m _ rfl ψ hψ
      congr 1
      exact MulChar.ext' fun x ↦ by
        obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
        exact hψ n
    exact haux _ habs _ hagree
  have habs_discr : |(NumberField.discr K : ℝ)| = (p : ℝ) := by
    rw [hdiscr]
    simp [d]
  rw [hL_eq, habs_discr] at hcnf
  -- Evaluate `2 * p * L(1, χ)` via the cotangent sum, Gauss sum, and `B_{1, χ}`.
  have hcot := χ.two_mul_LFunction_one_eq_sum_mul_cot hχ_odd
  have hsum_cot := hχ_prim.sum_inv_mul_pi_mul_cot (dvd_refl p) hχ_ne1
  rw [hχ_inv, gaussSum_quadraticChar_of_mod_four_eq_three hp3 hp4] at hsum_cot
  simp only [ZMod.natCast_zmod_val] at hsum_cot
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2L : 2 * (p : ℂ) * χ.LFunction 1 =
      -2 * Real.pi * (Real.sqrt p : ℂ) * χ.generalizedBernoulli 1 := by
    have hcot' : 2 * (p : ℂ) * χ.LFunction 1 =
        ∑ a : ZMod p, χ a * (Real.pi * Complex.cot (Real.pi * (a.val / p))) := by
      calc 2 * (p : ℂ) * χ.LFunction 1
        _ = (p : ℂ) * (2 * χ.LFunction 1) := by ring
        _ = (p : ℂ) * ∑ a : ZMod p,
              χ a / p * (Real.pi * Complex.cot (Real.pi * (a.val / p))) := by rw [hcot]
        _ = ∑ a : ZMod p, χ a * (Real.pi * Complex.cot (Real.pi * (a.val / p))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          field_simp [hpC]
    rw [hcot', hsum_cot]
    have hcancel : (p : ℂ) * (2 * Real.pi * Complex.I / p * (Complex.I * (Real.sqrt p : ℂ)) *
        χ.generalizedBernoulli 1) =
        2 * Real.pi * (Complex.I * Complex.I) * (Real.sqrt p : ℂ) * χ.generalizedBernoulli 1 := by
      field_simp [hpC]
    rw [hcancel, Complex.I_mul_I]
    ring
  have hsqrt_sq : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  have hp_cn_B1 :
      (p : ℂ) * (NumberField.classNumber K : ℂ) = -((p : ℂ) * χ.generalizedBernoulli 1) := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hpiC)
    have hcnf' : 2 * Real.pi * ((p : ℂ) * (NumberField.classNumber K : ℂ)) =
        (Real.sqrt p : ℂ) * (2 * (p : ℂ) * χ.LFunction 1) := by
      rw [hcnf]
      field_simp [hpiC]
    rw [hcnf', h2L]
    calc (Real.sqrt p : ℂ) * (-2 * Real.pi * (Real.sqrt p : ℂ) * χ.generalizedBernoulli 1)
      _ = -2 * Real.pi * ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ)) * χ.generalizedBernoulli 1 := by
        ring
      _ = 2 * Real.pi * -((p : ℂ) * χ.generalizedBernoulli 1) := by rw [hsqrt_sq]; ring
  rw [DirichletCharacter.natCast_mul_generalizedBernoulli_one_of_ne_one hχ_ne1] at hp_cn_B1
  have hB1_range : ∑ a : ZMod p, χ a * (a.val : ℂ) =
      ∑ a ∈ Finset.Icc 1 (p - 1), (a : ℂ) * (legendreSym p a : ℂ) := by
    have hval_eq : ∑ a : ZMod p, χ a * (a.val : ℂ) =
        ∑ a : ZMod p, χ (a.val : ZMod p) * (a.val : ℂ) := by
      simp only [ZMod.natCast_zmod_val]
    have hIco : Finset.Ico 1 p = Finset.Icc 1 (p - 1) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [hval_eq, ZMod.sum_val_eq_sum_range (fun a : ℕ ↦ χ a * (a : ℂ)),
      Finset.sum_range_eq_add_Ico (fun a : ℕ ↦ χ a * (a : ℂ)) (by omega : 1 ≤ p), hIco]
    simp only [Nat.cast_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hleg : χ a = (legendreSym p a : ℂ) := by
      change ((quadraticChar (ZMod p) (a : ZMod p) : ℤ) : ℂ) =
        ((quadraticChar (ZMod p) ((a : ℤ) : ZMod p) : ℤ) : ℂ)
      rw [Int.cast_natCast]
    rw [hleg, mul_comm]
  rw [hB1_range] at hp_cn_B1
  apply Int.cast_injective (α := ℂ)
  push_cast
  exact hp_cn_B1

/-! ### Half-interval character sum, oddness of $h(-p)$, and Mordell's congruence -/

private lemma legendreSym_p_sub {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hp4 : p % 4 = 3) (x : ℤ) :
    legendreSym p ((p : ℤ) - x) = -legendreSym p x := by
  rw [legendreSym.mod, Int.sub_emod, Int.emod_self, zero_sub, ← legendreSym.mod,
    legendreSym.at_neg (by omega), ZMod.χ₄_nat_three_mod_four hp4, neg_one_mul,
    ← legendreSym.mod]

/-- **Dirichlet's half-interval Legendre-symbol sum for $h(-p)$.** For every prime $p > 3$ with
$p \equiv 3 \pmod{4}$,
$\bigl(2 - \left(\frac{2}{p}\right)\bigr) h(-p) = \sum_{a=1}^{(p-1)/2} \left(\frac{a}{p}\right)$. -/
theorem dirichlet_imagQuad_half_sum {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hp4 : p % 4 = 3) :
    (2 - legendreSym p 2) *
        (NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0) : ℤ) =
      ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), legendreSym p a := by
  set n := (p - 1) / 2
  have hp_eq : p = 2 * n + 1 := by omega
  have hp_sub : p - 1 = 2 * n := by omega
  set S₁ : ℤ := ∑ a ∈ Finset.Icc 1 (2 * n), (a : ℤ) * legendreSym p a
  set A : ℤ := ∑ a ∈ Finset.Icc 1 n, (a : ℤ) * legendreSym p a
  set B : ℤ := ∑ a ∈ Finset.Icc 1 n, legendreSym p a
  set lam : ℤ := legendreSym p 2
  -- First identity: split `[1, 2n]` into `[1, n]` and `[n + 1, 2n]`, reflecting `a ↦ p - a`.
  have h1 : S₁ = 2 * A - (p : ℤ) * B := by
    have hunion : Finset.Icc 1 (2 * n) = Finset.Icc 1 n ∪ Finset.Icc (n + 1) (2 * n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) (2 * n)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Icc] at hx1 hx2
      omega
    have hrefl : ∑ a ∈ Finset.Icc (n + 1) (2 * n), (a : ℤ) * legendreSym p a =
        ∑ b ∈ Finset.Icc 1 n, (((p : ℤ) - b) * -legendreSym p b) := by
      symm
      refine Finset.sum_bij (fun b _ ↦ p - b)
        (fun b hb ↦ by rw [Finset.mem_Icc] at hb ⊢; omega)
        (fun b₁ hb₁ b₂ hb₂ h ↦ by rw [Finset.mem_Icc] at hb₁ hb₂; omega)
        (fun a ha ↦ ⟨p - a, by rw [Finset.mem_Icc] at ha ⊢; omega,
          by rw [Finset.mem_Icc] at ha; omega⟩)
        (fun b hb ↦ ?_)
      rw [Finset.mem_Icc] at hb
      have hcast : ((p - b : ℕ) : ℤ) = (p : ℤ) - (b : ℤ) := Int.ofNat_sub (by omega)
      rw [hcast, legendreSym_p_sub hp3 hp4]
    have hsimp_refl : ∑ b ∈ Finset.Icc 1 n, (((p : ℤ) - b) * -legendreSym p b) =
        A - (p : ℤ) * B := by
      have hlin : ∀ b : ℕ, ((p : ℤ) - b) * -legendreSym p b =
          (b : ℤ) * legendreSym p b - (p : ℤ) * legendreSym p b := fun b ↦ by ring
      simp_rw [hlin, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    rw [show S₁ = ∑ a ∈ Finset.Icc 1 (2 * n), (a : ℤ) * legendreSym p a from rfl,
      hunion, Finset.sum_union hdisj, hrefl, hsimp_refl]
    ring
  -- Second identity: split `[1, 2n]` into `{2b | 1 ≤ b ≤ n}` and `{p - 2b | 1 ≤ b ≤ n}`.
  have h2 : S₁ = 4 * lam * A - (p : ℤ) * lam * B := by
    let sEven := (Finset.Icc 1 n).image (fun b ↦ 2 * b)
    let sOdd := (Finset.Icc 1 n).image (fun b ↦ p - 2 * b)
    have hunion : Finset.Icc 1 (2 * n) = sEven ∪ sOdd := by
      ext x
      simp only [sEven, sOdd, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      constructor
      · intro ⟨hx1, hx2⟩
        rcases Nat.mod_two_eq_zero_or_one x with hxe | hxo
        · exact Or.inl ⟨x / 2, ⟨by omega, by omega⟩, by omega⟩
        · exact Or.inr ⟨(p - x) / 2, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨b, ⟨hb1, hb2⟩, rfl⟩ | ⟨b, ⟨hb1, hb2⟩, rfl⟩) <;> omega
    have hdisj : Disjoint sEven sOdd := by
      rw [Finset.disjoint_left]
      rintro x hx1 hx2
      simp only [sEven, sOdd, Finset.mem_image, Finset.mem_Icc] at hx1 hx2
      rcases hx1 with ⟨b₁, ⟨_, hb₁⟩, rfl⟩
      rcases hx2 with ⟨b₂, ⟨_, hb₂⟩, heq⟩
      omega
    have hsum_even : ∑ a ∈ sEven, (a : ℤ) * legendreSym p a = 2 * lam * A := by
      rw [Finset.sum_image (fun b₁ _ b₂ _ h ↦ by omega)]
      have hterm : ∀ b ∈ Finset.Icc 1 n,
          ((2 * b : ℕ) : ℤ) * legendreSym p (2 * b : ℕ) =
            2 * lam * ((b : ℤ) * legendreSym p b) := fun b _ ↦ by
        rw [Nat.cast_mul, Nat.cast_ofNat, legendreSym.mul]
        dsimp only [lam]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum_odd : ∑ a ∈ sOdd, (a : ℤ) * legendreSym p a =
        2 * lam * A - (p : ℤ) * lam * B := by
      rw [Finset.sum_image (fun b₁ hb₁ b₂ hb₂ h ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hb₁ hb₂
        omega)]
      have hterm : ∀ b ∈ Finset.Icc 1 n,
          ((p - 2 * b : ℕ) : ℤ) * legendreSym p (p - 2 * b : ℕ) =
            2 * lam * ((b : ℤ) * legendreSym p b) - (p : ℤ) * lam * legendreSym p b :=
        fun b hb ↦ by
          rw [Finset.mem_Icc] at hb
          have hcast : ((p - 2 * b : ℕ) : ℤ) = (p : ℤ) - 2 * (b : ℤ) := by omega
          rw [hcast, legendreSym_p_sub hp3 hp4, legendreSym.mul]
          dsimp only [lam]
          ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [show S₁ = ∑ a ∈ Finset.Icc 1 (2 * n), (a : ℤ) * legendreSym p a from rfl,
      hunion, Finset.sum_union hdisj, hsum_even, hsum_odd]
    ring
  have h2_nz : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [show ((2 : ℤ) : ZMod p) = (2 : ℕ) by norm_cast, Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hlam_sq : lam ^ 2 = 1 := legendreSym.sq_one p h2_nz
  have helim : (2 - lam) * S₁ = -(p : ℤ) * B := by
    linear_combination 2 * h1 - lam * h2 - (4 * A - (p : ℤ) * B) * hlam_sq
  have hdir := dirichlet_imagQuad_weighted_sum hp3 hp4
  rw [hp_sub] at hdir
  have hS1_eq : S₁ = -(p : ℤ) *
      (NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0) : ℤ) := by
    dsimp only [S₁]
    linarith
  rw [hS1_eq] at helim
  have hp_ne : (p : ℤ) ≠ 0 := by omega
  apply mul_left_cancel₀ hp_ne
  linarith

private lemma half_interval_nonresidue_count {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    (∑ a ∈ Finset.Icc 1 ((p - 1) / 2), legendreSym p a =
        (((p - 1) / 2 : ℕ) : ℤ) -
          2 * (((Finset.Icc 1 ((p - 1) / 2)).filter
            (fun a : ℕ ↦ legendreSym p a = -1)).card : ℤ)) ∧
      legendreSym p ((p - 1) / 2).factorial =
        (-1 : ℤ) ^
          ((Finset.Icc 1 ((p - 1) / 2)).filter (fun a : ℕ ↦ legendreSym p a = -1)).card := by
  set n := (p - 1) / 2
  set S_neg := (Finset.Icc 1 n).filter (fun a : ℕ ↦ legendreSym p a = -1)
  set S_pos := (Finset.Icc 1 n).filter (fun a : ℕ ↦ ¬legendreSym p a = -1)
  have hpm : ∀ a ∈ Finset.Icc 1 n, ¬legendreSym p a = -1 → legendreSym p a = 1 :=
    fun a ha hnot ↦ by
      rw [Finset.mem_Icc] at ha
      have ha_nz : ((a : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      exact (legendreSym.eq_one_or_neg_one p ha_nz).resolve_right hnot
  have hcard : S_neg.card + S_pos.card = n := by
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 n)
      (fun a : ℕ ↦ legendreSym p a = -1)
    rwa [Nat.card_Icc, show n + 1 - 1 = n by omega] at hc
  constructor
  · rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n)
      (fun a : ℕ ↦ legendreSym p a = -1)]
    have hs1 : ∑ a ∈ S_neg, legendreSym p a = -(S_neg.card : ℤ) := by
      rw [Finset.sum_congr rfl fun a ha ↦ (Finset.mem_filter.mp ha).2, Finset.sum_const]
      change S_neg.card • (-1 : ℤ) = -(S_neg.card : ℤ)
      simp
    have hs2 : ∑ a ∈ S_pos, legendreSym p a = (S_pos.card : ℤ) := by
      rw [Finset.sum_congr rfl fun a ha ↦
        hpm a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2, Finset.sum_const]
      change S_pos.card • (1 : ℤ) = (S_pos.card : ℤ)
      simp
    change ∑ a ∈ S_neg, legendreSym p a + ∑ a ∈ S_pos, legendreSym p a =
      (n : ℤ) - 2 * (S_neg.card : ℤ)
    rw [hs1, hs2]
    omega
  · have hfac : (n.factorial : ℤ) = ∏ a ∈ Finset.Icc 1 n, (a : ℤ) := by
      rw [← Nat.cast_prod, ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_id_eq_factorial]
    have hhom : legendreSym p (∏ a ∈ Finset.Icc 1 n, (a : ℤ)) =
        ∏ a ∈ Finset.Icc 1 n, legendreSym p a :=
      map_prod (legendreSym.hom p) (fun a : ℕ ↦ (a : ℤ)) (Finset.Icc 1 n)
    rw [hfac, hhom, ← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 n)
      (fun a : ℕ ↦ legendreSym p a = -1)]
    change (∏ a ∈ S_neg, legendreSym p a) * (∏ a ∈ S_pos, legendreSym p a) =
      (-1 : ℤ) ^ S_neg.card
    have hp1 : ∏ a ∈ S_neg, legendreSym p a = (-1 : ℤ) ^ S_neg.card := by
      rw [Finset.prod_congr rfl fun a ha ↦ (Finset.mem_filter.mp ha).2, Finset.prod_const]
    have hp2 : ∏ a ∈ S_pos, legendreSym p a = 1 :=
      Finset.prod_eq_one fun a ha ↦
        hpm a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
    rw [hp1, hp2, mul_one]

/-- **Oddness of the imaginary quadratic class number $h(-p)$.** For every prime $p > 3$ with
$p \equiv 3 \pmod{4}$, the class number $h(-p)$ of $\mathbb{Q}(\sqrt{-p})$ is odd. -/
theorem odd_classNumber_imagQuad_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (hp4 : p % 4 = 3) :
    Odd (NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0)) := by
  have hhalf := dirichlet_imagQuad_half_sum hp3 hp4
  obtain ⟨hsum, _⟩ := half_interval_nonresidue_count hp3
  rw [hsum] at hhalf
  have h2_nz : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [show ((2 : ℤ) : ZMod p) = (2 : ℕ) by norm_cast, Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  rcases legendreSym.eq_one_or_neg_one p h2_nz with h2 | h2 <;>
    rw [h2] at hhalf <;>
    rw [Nat.odd_iff] <;>
    omega

/-- Exact divisibility and sign-shift consequences of oddness of $h(-p)$: for every prime $p > 3$
with $p \equiv 3 \pmod{4}$, $h(-p) \ge 1$, $(h(-p) + 1) / 2 = (h(-p) - 1) / 2 + 1$, and
$(-1)^{(h(-p) + 1)/2} = -(-1)^{(h(-p) - 1)/2}$. -/
theorem classNumber_imagQuad_div_two_add_one {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (hp4 : p % 4 = 3) :
    let cn := NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0)
    1 ≤ cn ∧ (cn + 1) / 2 = (cn - 1) / 2 + 1 ∧
      (-1 : ℤ) ^ ((cn + 1) / 2) = -(-1 : ℤ) ^ ((cn - 1) / 2) := by
  obtain ⟨k, hk⟩ := odd_classNumber_imagQuad_of_mod_four_eq_three hp3 hp4
  refine ⟨by omega, by omega, ?_⟩
  rw [show (NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0) + 1) / 2 =
    (NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0) - 1) / 2 + 1 by omega,
    pow_succ]
  ring

private lemma legendreSym_half_factorial_eq {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (hp4 : p % 4 = 3) :
    legendreSym p ((p - 1) / 2).factorial =
      (-1) ^
        ((NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0) + 1) / 2) := by
  set cn := NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0)
  set n := (p - 1) / 2
  set R := ((Finset.Icc 1 n).filter (fun a : ℕ ↦ legendreSym p a = -1)).card
  have hhalf := dirichlet_imagQuad_half_sum hp3 hp4
  change (2 - legendreSym p 2) * (cn : ℤ) = ∑ a ∈ Finset.Icc 1 n, legendreSym p a at hhalf
  obtain ⟨hsum, hprod⟩ := half_interval_nonresidue_count hp3
  change ∑ a ∈ Finset.Icc 1 n, legendreSym p a = (n : ℤ) - 2 * (R : ℤ) at hsum
  change legendreSym p n.factorial = (-1 : ℤ) ^ R at hprod
  rw [hsum] at hhalf
  have hleg2 : legendreSym p 2 = if p % 8 = 7 then 1 else -1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  rw [hleg2] at hhalf
  have hmod2 : R % 2 = ((cn + 1) / 2) % 2 := by
    have hp8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
    rcases hp8 with h3 | h7
    · simp only [h3, show (3 : ℕ) ≠ 7 by decide, ↓reduceIte] at hhalf
      omega
    · simp only [h7, ↓reduceIte] at hhalf
      omega
  have hpow_mod : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := fun a b hab ↦ by
    rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, hab]
    simp [pow_add, pow_mul]
  rw [hprod]
  exact hpow_mod R ((cn + 1) / 2) hmod2

private lemma half_factorial_sq_eq_one_of_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) :
    (((p - 1) / 2).factorial : ZMod p) ^ 2 = 1 := by
  have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
  have hn_odd : Odd ((p - 1) / 2) := Nat.odd_iff.mpr (by omega)
  have hw := ZMod.factorial_eq_neg_one_pow_mul_half_factorial_sq hp_odd
  rw [ZMod.wilsons_lemma p, hn_odd.neg_one_pow, neg_one_mul] at hw
  exact neg_inj.mp hw.symm

/-- **Mordell's half-factorial congruence (`ZMod p` form).** For every prime $p > 3$ with
$p \equiv 3 \pmod{4}$,
$(((p - 1) / 2)! : \mathrm{ZMod}\, p) = (-1)^{(h(-p) + 1)/2}$. -/
theorem mordell_half_factorial_zmod {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hp4 : p % 4 = 3) :
    (((p - 1) / 2).factorial : ZMod p) =
      (-1 : ZMod p) ^
        ((NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0) + 1) / 2) := by
  set n := (p - 1) / 2
  have hn_eq : p / 2 = n := by omega
  have heuler := legendreSym.eq_pow p (n.factorial : ℤ)
  rw [Int.cast_natCast, hn_eq, legendreSym_half_factorial_eq hp3 hp4] at heuler
  have hsq : (n.factorial : ZMod p) ^ 2 = 1 := half_factorial_sq_eq_one_of_mod_four_eq_three hp4
  have hpow : (n.factorial : ZMod p) ^ n = (n.factorial : ZMod p) := by
    have hn_split : n = 2 * (n / 2) + 1 := by omega
    conv_lhs => rhs; rw [hn_split]
    rw [pow_add, pow_mul, hsq, one_pow, one_mul, pow_one]
  rw [hpow] at heuler
  simpa using heuler.symm

/-- **Mordell's 1961 half-factorial congruence.** For every prime $p > 3$ with
$p \equiv 3 \pmod{4}$,
$((p - 1) / 2)! \equiv (-1)^{(h(-p) + 1)/2} \pmod{p}$. -/
theorem mordell_half_factorial_modEq {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hp4 : p % 4 = 3) :
    (((p - 1) / 2).factorial : ℤ) ≡
      (-1) ^
        ((NumberField.classNumber
          (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0) + 1) / 2) [ZMOD p] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  simpa using mordell_half_factorial_zmod hp3 hp4

/-! ### Scaling factor congruence modulo $p$ and sharpness at $p = 3$ -/

private lemma half_add_one_pow_eq_legendreSym_two {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    ((((p - 1) / 2 + 1 : ℕ) : ZMod p)) ^ ((p - 1) / 2) = (legendreSym p 2 : ZMod p) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  set n := (p - 1) / 2
  have h2_inv : (2 : ZMod p) * ((n + 1 : ℕ) : ZMod p) = 1 := by
    have hmul : 2 * (n + 1) = p + 1 := by obtain ⟨k, hk⟩ := hp_odd; omega
    calc (2 : ZMod p) * ((n + 1 : ℕ) : ZMod p)
      _ = ((2 * (n + 1) : ℕ) : ZMod p) := by norm_cast
      _ = ((p + 1 : ℕ) : ZMod p) := by rw [hmul]
      _ = 1 := by simp
  have hpow_one : (2 : ZMod p) ^ n * ((n + 1 : ℕ) : ZMod p) ^ n = 1 := by
    rw [← mul_pow, h2_inv, one_pow]
  have heuler := legendreSym.eq_pow p 2
  have hn_eq : p / 2 = n := by obtain ⟨k, hk⟩ := hp_odd; omega
  rw [show ((2 : ℤ) : ZMod p) = (2 : ZMod p) by norm_cast, hn_eq] at heuler
  have h2_nz : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [show ((2 : ℤ) : ZMod p) = (2 : ℕ) by norm_cast, Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hsq : (legendreSym p 2 : ZMod p) * (legendreSym p 2 : ZMod p) = 1 := by
    rw [← Int.cast_mul, ← sq, legendreSym.sq_one p h2_nz, Int.cast_one]
  calc (((n + 1 : ℕ) : ZMod p)) ^ n
    _ = ((legendreSym p 2 : ZMod p) * (2 : ZMod p) ^ n) * (((n + 1 : ℕ) : ZMod p)) ^ n := by
      rw [← heuler, hsq, one_mul]
    _ = (legendreSym p 2 : ZMod p) * ((2 : ZMod p) ^ n * (((n + 1 : ℕ) : ZMod p)) ^ n) := by ring
    _ = (legendreSym p 2 : ZMod p) := by rw [hpow_one, mul_one]

/-- **Scaling-factor congruence (`ZMod p` form).** For every prime $p > 3$,
$(P_{(p - 1)/2} : \mathrm{ZMod}\, p) = (\varepsilon_p : \mathrm{ZMod}\, p)$. -/
theorem scalingFactor_cast_zmod {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    (scalingFactor ((p - 1) / 2) : ZMod p) = (epsilonSign p : ZMod p) := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  set n := (p - 1) / 2
  have hn2 : 2 ≤ n := by obtain ⟨k, hk⟩ := hp_odd; omega
  rw [scalingFactor_eq_pow_mul_factorial_pow hn2, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    half_add_one_pow_eq_legendreSym_two hp]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hp_odd) with hp1 | hp3_mod
  · -- Case `p ≡ 1 (mod 4)`: `n` is even, `(n!)^2 = -1`, and `(2 / p) (-1)^((n - 2)/2) = -1`.
    rw [epsilonSign_of_mod_four_eq_one hp1]
    have hsq : (n.factorial : ZMod p) ^ 2 = -1 :=
      ZMod.half_factorial_sq_eq_neg_one (by omega)
    have hn_sub : n - 2 = 2 * ((n - 2) / 2) := by omega
    have hfac_pow : (n.factorial : ZMod p) ^ (n - 2) = (-1 : ZMod p) ^ ((n - 2) / 2) := by
      conv_lhs => rhs; rw [hn_sub]
      rw [pow_mul, hsq]
    rw [hfac_pow]
    have hsign : legendreSym p 2 * (-1 : ℤ) ^ ((n - 2) / 2) = -1 := by
      rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
      have hp8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
      rcases hp8 with h1 | h5
      · have hodd_k : Odd ((n - 2) / 2) := Nat.odd_iff.mpr (by omega)
        simp [h1, show p % 2 = 1 by omega, hodd_k.neg_one_pow]
      · have heven_k : Even ((n - 2) / 2) := Nat.even_iff.mpr (by omega)
        simp [h5, show p % 2 = 1 by omega, heven_k.neg_one_pow]
    exact_mod_cast congrArg (fun z : ℤ ↦ (z : ZMod p)) hsign
  · -- Case `p ≡ 3 (mod 4)`: `n ≥ 3` is odd, `(n!)^2 = 1`, and `n! ≡ (-1)^((h(-p) + 1)/2) (mod p)`.
    rw [epsilonSign_of_mod_four_eq_three hp3_mod, Int.cast_mul]
    have hsq : (n.factorial : ZMod p) ^ 2 = 1 :=
      half_factorial_sq_eq_one_of_mod_four_eq_three hp3_mod
    have hn_sub : n - 2 = 2 * ((n - 3) / 2) + 1 := by omega
    have hfac_pow : (n.factorial : ZMod p) ^ (n - 2) = (n.factorial : ZMod p) := by
      conv_lhs => rhs; rw [hn_sub]
      rw [pow_add, pow_mul, hsq, one_pow, one_mul, pow_one]
    rw [hfac_pow, mordell_half_factorial_zmod hp hp3_mod]
    push_cast
    rfl

/-- **Scaling-factor congruence modulo $p$.** For every prime $p > 3$,
$P_{(p - 1)/2} \equiv \varepsilon_p \pmod{p}$. -/
theorem scalingFactor_modEq_epsilonSign {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    (scalingFactor ((p - 1) / 2) : ℤ) ≡ epsilonSign p [ZMOD p] := by
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]
  exact scalingFactor_cast_zmod hp

/-! ### Sharpness at $p = 3$ and concrete benchmark witnesses at $p = 5$ and $p = 7$ -/

/-- At $p = 3$, the sign $\varepsilon_3$ equals $1$ (since $h(-3) = 1$ and
$\left(\frac{2}{3}\right) = -1$). -/
theorem epsilonSign_three :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    epsilonSign 3 = 1 := by
  intro _
  have hcn : NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-((3 : ℕ) : ℤ))) 0) = 1 :=
    QuadraticAlgebra.classNumber_eq_one_of_mod_four_eq_one_of_natAbs_le_nine
      (d := -((3 : ℕ) : ℤ)) (by decide) (by decide)
  have hleg : legendreSym 3 2 = -1 := by
    rw [legendreSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
    decide
  rw [epsilonSign_of_mod_four_eq_three (by decide), hcn, hleg]
  norm_num

/-- **Sharpness of $3 < p$ in the scaling-factor congruence.** At the prime $p = 3$,
$P_{(3 - 1)/2} = P_1 = 2$ while $\varepsilon_3 = 1$, so $P_{(3 - 1)/2} \not\equiv \varepsilon_3
\pmod{3}$ because $\mathbb{Q}(\sqrt{-3})$ has $6$ roots of unity rather than $2$. -/
theorem not_scalingFactor_modEq_epsilonSign_three :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ¬((scalingFactor ((3 - 1) / 2) : ℤ) ≡ epsilonSign 3 [ZMOD 3]) := by
  intro _
  rw [show (3 - 1) / 2 = 1 by decide, scalingFactor_one, epsilonSign_three]
  decide

/-- Concrete benchmark evaluation at $p = 5$ ($p \equiv 1 \pmod{4}$): $P_2 = 9 \equiv -1 =
\varepsilon_5 \pmod{5}$. -/
theorem scalingFactor_five_modEq :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    scalingFactor ((5 - 1) / 2) = 9 ∧ epsilonSign 5 = -1 ∧
      (scalingFactor ((5 - 1) / 2) : ℤ) ≡ epsilonSign 5 [ZMOD 5] := by
  intro _
  exact ⟨by decide, epsilonSign_of_mod_four_eq_one (by decide),
    scalingFactor_modEq_epsilonSign (by decide)⟩

/-- Concrete benchmark evaluation at $p = 7$ ($p \equiv 3 \pmod{4}$, $h(-7) = 1$):
$P_3 = 384 \equiv -1 = \varepsilon_7 \pmod{7}$. -/
theorem scalingFactor_seven_modEq :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    scalingFactor ((7 - 1) / 2) = 384 ∧ epsilonSign 7 = -1 ∧
      (scalingFactor ((7 - 1) / 2) : ℤ) ≡ epsilonSign 7 [ZMOD 7] := by
  intro _
  have hcn : NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-((7 : ℕ) : ℤ))) 0) = 1 :=
    QuadraticAlgebra.classNumber_eq_one_of_mod_four_eq_one_of_natAbs_le_nine
      (d := -((7 : ℕ) : ℤ)) (by decide) (by decide)
  have hleg : legendreSym 7 2 = 1 := by
    rw [legendreSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
    decide
  have heps : epsilonSign 7 = -1 := by
    rw [epsilonSign_of_mod_four_eq_three (by decide), hcn, hleg]
    norm_num
  exact ⟨by decide, heps, scalingFactor_modEq_epsilonSign (by decide)⟩

end Papers.arxiv_2609_23684
