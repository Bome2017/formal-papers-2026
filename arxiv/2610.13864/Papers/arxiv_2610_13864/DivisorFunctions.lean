module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin N. Huxley, Matthew C. Lettington,
   Karl Michael Schmidt, "On Divisor Function Polynomials and Dirichlet Series",
   arXiv:2610.13864 (v1), https://arxiv.org/abs/2610.13864. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.Classical

import PaperLib.Combinatorics.Enumerative.Twelvefold
import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
import Mathlib.NumberTheory.LSeries.Linearity

/-!
# Divisor Functions, Ordered Factorizations, and Dirichlet Series

This module formalizes Section 2 (`\label{sec:df}`) and the squarefree Stirling factorization
evaluation (`\eqref{eq:sff}`) of Martin N. Huxley, Matthew C. Lettington, and Karl Michael Schmidt,
*On Divisor Function Polynomials and Dirichlet Series* (`arXiv:2610.13864v1`), under standard Lean
axioms.

## Main declarations

* `orderedFactorizations`, `nonTrivialOrderedFactorizations`,
  `sqfreeNonTrivialOrderedFactorizations`: finite sets of $j$-tuples of positive divisors,
  divisors $\ge 2$, and squarefree divisors $\ge 2$ multiplying to $n$.
* `prod_apply_eq_sum_orderedFactorizations`, `pow_apply_eq_sum_orderedFactorizations`,
  `arithmeticFunction_isUnit_iff`, `arithmeticFunction_isUnit_iff_apply_one_ne_zero`: $j$-fold
  Dirichlet convolution over ordered factorizations and convolution-unit characterization.
* `divisorCount`, `nonTrivialInd`, `nonTrivialDivisor`, `assocDivisor`, `balancedDivisor`,
  `sqfreeNonTrivialDivisor`: the divisor function hierarchy $d_j$, $c_j$, $c_j^{(r)}$,
  $c_j^{(-j)}$, and $b_j$.
* `sqfreeNonTrivialDivisor_eq_sqfree_sub_one_pow`, `LSeries_sqfreeNonTrivialDivisor`,
  `LSeries_balancedDivisor`, `LSeries_nonTrivialDivisor`: convolution identity
  $b_j = (|\mu| - 1)^{*j}$ and Dirichlet series on $\mathrm{Re}(s) > 1$.
* `nonTrivialDivisor_apply_of_squarefree`, `sqfreeNonTrivialDivisor_apply_of_squarefree`,
  `balancedDivisor_apply_of_squarefree`: Stirling evaluations at squarefree integers.

## Source correspondence

* `DIVGEN_AAS.tex` (`arXiv:2610.13864v1`), Section 2
  (`\label{sec:df}`):
  * Definition 2.1 (`\eqref{econvo}`) and convolution units: `orderedFactorizations`,
    `prod_apply_eq_sum_orderedFactorizations`, `pow_apply_eq_sum_orderedFactorizations`,
    `arithmeticFunction_isUnit_iff`, `arithmeticFunction_isUnit_iff_apply_one_ne_zero`.
  * Divisor hierarchy (`\eqref{eq:bdef}`, `\eqref{lembj}`): `divisorCount`,
    `divisorCount_succ_apply`, `nonTrivialDivisor`, `nonTrivialDivisor_succ_apply`, `assocDivisor`,
    `balancedDivisor`, `sqfreeNonTrivialDivisor`.
  * Theorem 2.2 (`\label{thm:Db}`) and Remark 2.3 (`\eqref{eq:Dbal}`):
    `sqfreeNonTrivialDivisor_eq_sqfree_sub_one_pow`, `LSeries_sqfreeNonTrivialDivisor`,
    `LSeries_balancedDivisor`, `LSeries_nonTrivialDivisor`.
* Section 4 (`\label{sec:Bell}`), proof of Theorem 4.2 (`\eqref{eq:sff}`):
  `nonTrivialDivisor_apply_of_squarefree`, `sqfreeNonTrivialDivisor_apply_of_squarefree`,
  `balancedDivisor_apply_of_squarefree`.
-/

public section

namespace Papers.arxiv_2610_13864

open ArithmeticFunction Finset Nat
open scoped zeta Moebius omega Omega LSeries.notation

/-- The finite set of ordered $j$-factorizations $(n_1, \dots, n_j)$ of a positive integer $n$,
defined as the empty set when $n = 0$. -/
def orderedFactorizations (j n : ℕ) : Finset (Fin j → ℕ) :=
  if n = 0 then ∅ else (Fintype.piFinset fun _ : Fin j ↦ n.divisors).filter (fun f ↦ ∏ i, f i = n)

/-- Definitional unfolding of `orderedFactorizations`. -/
theorem orderedFactorizations_def (j n : ℕ) :
    orderedFactorizations j n =
      if n = 0 then ∅
      else (Fintype.piFinset fun _ : Fin j ↦ n.divisors).filter (fun f ↦ ∏ i, f i = n) := by rfl

@[simp]
theorem orderedFactorizations_zero (j : ℕ) : orderedFactorizations j 0 = ∅ := by rfl

@[simp, grind =]
theorem mem_orderedFactorizations_iff {j n : ℕ} {f : Fin j → ℕ} :
    f ∈ orderedFactorizations j n ↔ n ≠ 0 ∧ ∏ i, f i = n := by
  rw [orderedFactorizations_def]
  split_ifs with hn
  · simp [hn]
  · simp only [mem_filter, Fintype.mem_piFinset, mem_divisors]
    exact ⟨fun h ↦ ⟨hn, h.2⟩, fun ⟨_, h⟩ ↦ ⟨fun i ↦ ⟨h ▸ dvd_prod_of_mem f (mem_univ i), hn⟩, h⟩⟩

/-- The finite set of non-trivial ordered $j$-factorizations of $n$, in which every factor
satisfies $f_i \ge 2$. -/
def nonTrivialOrderedFactorizations (j n : ℕ) : Finset (Fin j → ℕ) :=
  (orderedFactorizations j n).filter (fun f ↦ ∀ i, 2 ≤ f i)

/-- Definitional unfolding of `nonTrivialOrderedFactorizations`. -/
theorem nonTrivialOrderedFactorizations_def (j n : ℕ) :
    nonTrivialOrderedFactorizations j n =
      (orderedFactorizations j n).filter (fun f ↦ ∀ i, 2 ≤ f i) := by rfl

@[simp, grind =]
theorem mem_nonTrivialOrderedFactorizations_iff {j n : ℕ} {f : Fin j → ℕ} :
    f ∈ nonTrivialOrderedFactorizations j n ↔ (∏ i, f i = n) ∧ ∀ i, 2 ≤ f i := by
  rw [nonTrivialOrderedFactorizations_def, mem_filter, mem_orderedFactorizations_iff, and_assoc]
  refine ⟨fun h ↦ h.2, fun ⟨hprod, hf⟩ ↦ ⟨?_, hprod, hf⟩⟩
  rw [← hprod, prod_ne_zero_iff]
  exact fun i _ ↦ by have := hf i; omega

/-- The finite set of squarefree non-trivial ordered $j$-factorizations of $n$, in which every
factor satisfies $f_i \ge 2$ and `Squarefree (f i)`. -/
def sqfreeNonTrivialOrderedFactorizations (j n : ℕ) : Finset (Fin j → ℕ) :=
  (nonTrivialOrderedFactorizations j n).filter (fun f ↦ ∀ i, Squarefree (f i))

/-- Definitional unfolding of `sqfreeNonTrivialOrderedFactorizations`. -/
theorem sqfreeNonTrivialOrderedFactorizations_def (j n : ℕ) :
    sqfreeNonTrivialOrderedFactorizations j n =
      (nonTrivialOrderedFactorizations j n).filter (fun f ↦ ∀ i, Squarefree (f i)) := by rfl

@[simp, grind =]
theorem mem_sqfreeNonTrivialOrderedFactorizations_iff {j n : ℕ} {f : Fin j → ℕ} :
    f ∈ sqfreeNonTrivialOrderedFactorizations j n ↔
      (∏ i, f i = n) ∧ (∀ i, 2 ≤ f i) ∧ ∀ i, Squarefree (f i) := by
  rw [sqfreeNonTrivialOrderedFactorizations_def, mem_filter,
    mem_nonTrivialOrderedFactorizations_iff, and_assoc]


section ConvolutionAlgebra

/-- Over a commutative semiring, the $j$-fold Dirichlet convolution product of arithmetic functions
evaluates at any $n \in \mathbb{N}$ as the sum over `orderedFactorizations j n`. -/
theorem prod_apply_eq_sum_orderedFactorizations {R : Type*} [CommSemiring R] (j : ℕ)
    (f : Fin j → ArithmeticFunction R) (n : ℕ) :
    (∏ k, f k) n = ∑ g ∈ orderedFactorizations j n, ∏ i, f i (g i) := by
  induction j generalizing n with
  | zero =>
    rw [univ_eq_empty, prod_empty]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    rcases eq_or_ne n 1 with rfl | hn1
    · have huniv : orderedFactorizations 0 1 = {Fin.elim0} := by
        ext g
        simp [Subsingleton.elim g Fin.elim0]
      rw [one_one, huniv, sum_singleton, prod_empty]
    · have hemp : orderedFactorizations 0 n = ∅ := by
        ext g; simp [hn1.symm]
      rw [one_apply_ne hn1, hemp, sum_empty]
  | succ j ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    rw [Fin.prod_univ_castSucc, ArithmeticFunction.mul_apply]
    have hstep :
        ∑ p ∈ n.divisorsAntidiagonal, (∏ k : Fin j, f k.castSucc) p.1 * f (Fin.last j) p.2 =
          ∑ x ∈ n.divisorsAntidiagonal.sigma (fun p ↦ orderedFactorizations j p.1),
            (∏ i : Fin j, f i.castSucc (x.2 i)) * f (Fin.last j) x.1.2 := by
      rw [sum_sigma]
      exact sum_congr rfl fun p _ ↦ by rw [ih (fun k ↦ f k.castSucc) p.1, sum_mul]
    rw [hstep]
    refine sum_nbij' (fun x ↦ Fin.snoc x.2 x.1.2)
      (fun g ↦ ⟨(∏ i : Fin j, g i.castSucc, g (Fin.last j)), fun i ↦ g i.castSucc⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨a, b⟩, g₀⟩ hx
      simp only [mem_sigma, mem_divisorsAntidiagonal, mem_orderedFactorizations_iff] at hx ⊢
      refine ⟨hn0, ?_⟩
      rw [Fin.prod_univ_castSucc]
      simp [hx.2.2, hx.1.1]
    · intro g hg
      rw [mem_orderedFactorizations_iff] at hg
      have hsplit : (∏ i : Fin j, g i.castSucc) * g (Fin.last j) = n :=
        (Fin.prod_univ_castSucc g).symm.trans hg.2
      have ha0 : ∏ i : Fin j, g i.castSucc ≠ 0 := left_ne_zero_of_mul (hsplit.symm ▸ hn0)
      simp only [mem_sigma, mem_divisorsAntidiagonal, mem_orderedFactorizations_iff, and_true]
      exact ⟨⟨hsplit, hn0⟩, ha0⟩
    · rintro ⟨⟨a, b⟩, g₀⟩ hx
      simp only [mem_sigma, mem_orderedFactorizations_iff] at hx
      refine Sigma.ext ?_ (heq_of_eq ?_)
      · ext
        · simp [hx.2.2]
        · simp
      · ext i; simp
    · intro g _
      ext k; cases k using Fin.lastCases <;> simp
    · rintro ⟨⟨a, b⟩, g₀⟩ _
      rw [Fin.prod_univ_castSucc]
      simp

/-- Over a commutative semiring, the $j$-th Dirichlet convolution power `(f ^ j) n` equals the sum
of $\prod_{i < j} f(g_i)$ over all $g \in \mathrm{orderedFactorizations}(j, n)$. -/
theorem pow_apply_eq_sum_orderedFactorizations {R : Type*} [CommSemiring R]
    (f : ArithmeticFunction R) (j n : ℕ) :
    (f ^ j) n = ∑ g ∈ orderedFactorizations j n, ∏ i, f (g i) := by
  simpa using prod_apply_eq_sum_orderedFactorizations j (fun _ ↦ f) n

/-- Over a commutative ring, an arithmetic function is a unit in the Dirichlet convolution ring if
and only if its value at $1$ is a unit. -/
theorem arithmeticFunction_isUnit_iff {R : Type*} [CommRing R] {f : ArithmeticFunction R} :
    IsUnit f ↔ IsUnit (f 1) :=
  isUnit_iff_isUnit_apply_one

/-- Over a field, an arithmetic function is invertible under Dirichlet convolution if and only if
$f(1) \neq 0$. -/
theorem arithmeticFunction_isUnit_iff_apply_one_ne_zero {K : Type*} [Field K]
    {f : ArithmeticFunction K} : IsUnit f ↔ f 1 ≠ 0 :=
  arithmeticFunction_isUnit_iff.trans isUnit_iff_ne_zero

end ConvolutionAlgebra

/-! ### Plain, non-trivial, associated, balanced, and squarefree non-trivial divisor functions -/

section DivisorHierarchy

private lemma natCoe_pow {R : Type*} [Semiring R] (f : ArithmeticFunction ℕ) (j : ℕ) :
    ((f ^ j : ArithmeticFunction ℕ) : ArithmeticFunction R) = (f : ArithmeticFunction R) ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [_root_.pow_succ, _root_.pow_succ, natCoe_mul, ih]

private lemma intCoe_pow {R : Type*} [Ring R] (f : ArithmeticFunction ℤ) (j : ℕ) :
    ((f ^ j : ArithmeticFunction ℤ) : ArithmeticFunction R) = (f : ArithmeticFunction R) ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [_root_.pow_succ, _root_.pow_succ, intCoe_mul, ih]

/-- The $j$-th divisor function $d_j = \zeta^{*j}$ in `ArithmeticFunction ℕ`. -/
def divisorCount (j : ℕ) : ArithmeticFunction ℕ :=
  (ζ : ArithmeticFunction ℕ) ^ j

/-- Definitional unfolding of `divisorCount`. -/
theorem divisorCount_def (j : ℕ) : divisorCount j = (ζ : ArithmeticFunction ℕ) ^ j := by rfl

@[simp]
theorem divisorCount_zero : divisorCount 0 = 1 := pow_zero ζ

/-- At $j = 1$, `divisorCount 1` coincides with the constant-$1$ arithmetic function `ζ`. -/
theorem divisorCount_one : divisorCount 1 = ζ := pow_one ζ

/-- Combinatorial evaluation: `divisorCount j n` equals the number of ordered $j$-factorizations
of $n$. -/
theorem divisorCount_apply_eq_card (j n : ℕ) :
    divisorCount j n = #(orderedFactorizations j n) := by
  rw [divisorCount_def, pow_apply_eq_sum_orderedFactorizations]
  have h1 : ∀ g ∈ orderedFactorizations j n, (∏ i : Fin j, ζ (g i)) = 1 := fun g hg ↦ by
    rw [mem_orderedFactorizations_iff] at hg
    refine prod_eq_one fun i _ ↦ zeta_apply_ne ?_
    exact prod_ne_zero_iff.mp (hg.2.symm ▸ hg.1) i (mem_univ i)
  rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]

/-- Sum-over-divisors recurrence $d_{j + 1}(n) = \sum_{k \mid n} d_j(k)$. -/
theorem divisorCount_succ_apply (j n : ℕ) :
    divisorCount (j + 1) n = ∑ k ∈ n.divisors, divisorCount j k := by
  rw [divisorCount_def, divisorCount_def, _root_.pow_succ, mul_zeta_apply]

/-- Indicator arithmetic function of integers $n \ge 2$ (`1 - e` on $\mathbb{N}_{>0}$). -/
def nonTrivialInd : ArithmeticFunction ℕ :=
  ⟨fun n ↦ if 2 ≤ n then 1 else 0, rfl⟩

/-- Definitional unfolding of `nonTrivialInd`. -/
theorem nonTrivialInd_def : nonTrivialInd = ⟨fun n ↦ if 2 ≤ n then 1 else 0, rfl⟩ := by rfl

@[simp, grind =]
theorem nonTrivialInd_apply (n : ℕ) : nonTrivialInd n = if 2 ≤ n then 1 else 0 := by rfl

/-- Cast to `ArithmeticFunction ℤ`, `nonTrivialInd` equals `ζ - 1`. -/
theorem intCast_nonTrivialInd :
    (nonTrivialInd : ArithmeticFunction ℤ) = (ζ : ArithmeticFunction ℤ) - 1 := by
  ext n
  rcases n with _ | _ | n <;> simp

/-- The $j$-th non-trivial divisor function $c_j = (\zeta - 1)^{*j}$ in `ArithmeticFunction ℕ`. -/
def nonTrivialDivisor (j : ℕ) : ArithmeticFunction ℕ :=
  nonTrivialInd ^ j

/-- Definitional unfolding of `nonTrivialDivisor`. -/
theorem nonTrivialDivisor_def (j : ℕ) : nonTrivialDivisor j = nonTrivialInd ^ j := by rfl

@[simp]
theorem nonTrivialDivisor_zero : nonTrivialDivisor 0 = 1 := pow_zero nonTrivialInd

/-- At $j = 1$, `nonTrivialDivisor 1` is `nonTrivialInd`. -/
theorem nonTrivialDivisor_one : nonTrivialDivisor 1 = nonTrivialInd := pow_one nonTrivialInd

/-- Cast to `ArithmeticFunction ℤ`, `nonTrivialDivisor j` equals `(ζ - 1) ^ j`. -/
theorem intCast_nonTrivialDivisor (j : ℕ) :
    (nonTrivialDivisor j : ArithmeticFunction ℤ) = ((ζ : ArithmeticFunction ℤ) - 1) ^ j := by
  rw [nonTrivialDivisor_def, natCoe_pow, intCast_nonTrivialInd]

/-- Combinatorial evaluation: `nonTrivialDivisor j n` equals the number of non-trivial ordered
$j$-factorizations of $n$. -/
theorem nonTrivialDivisor_apply_eq_card (j n : ℕ) :
    nonTrivialDivisor j n = #(nonTrivialOrderedFactorizations j n) := by
  classical
  rw [nonTrivialDivisor_def, pow_apply_eq_sum_orderedFactorizations,
    nonTrivialOrderedFactorizations_def, card_filter]
  refine sum_congr rfl fun g _ ↦ ?_
  by_cases hg : ∀ i, 2 ≤ g i
  · rw [ite_eq_left hg]
    exact prod_eq_one fun i _ ↦ by simp [hg i]
  · rw [ite_eq_right hg]
    push Not at hg
    obtain ⟨i, hi⟩ := hg
    exact prod_eq_zero (mem_univ i) (by simp [show ¬ 2 ≤ g i by omega])

/-- Proper-divisor recurrence $c_{j + 1}(n) = \sum_{k \mid n,\, k < n} c_j(k)$. -/
theorem nonTrivialDivisor_succ_apply (j n : ℕ) :
    nonTrivialDivisor (j + 1) n = ∑ k ∈ n.properDivisors, nonTrivialDivisor j k := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [nonTrivialDivisor_def, nonTrivialDivisor_def, _root_.pow_succ, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b ↦ (nonTrivialInd ^ j) a * nonTrivialInd b),
    ← Nat.cons_self_properDivisors hn0, sum_cons, Nat.div_self (Nat.pos_of_ne_zero hn0)]
  have hself : (nonTrivialInd ^ j) n * nonTrivialInd 1 = 0 := by simp
  rw [hself, zero_add]
  refine sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hk
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0)
  have hq : 2 ≤ n / k := by
    have hmul : k * (n / k) = n := Nat.mul_div_cancel' hdvd
    by_contra! hle
    interval_cases hnk : n / k <;> omega
  simp [hq]

private lemma cardFactors_prod {j : ℕ} (g : Fin j → ℕ) (hg : ∀ i, g i ≠ 0) :
    cardFactors (∏ i, g i) = ∑ i, cardFactors (g i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc,
      cardFactors_mul (prod_ne_zero_iff.mpr fun i _ ↦ hg i.castSucc) (hg (Fin.last j)),
      ih (fun i ↦ g i.castSucc) (fun i ↦ hg i.castSucc)]

/-- When $n$ has fewer than $j$ prime factors counted with multiplicity (`Ω n < j`),
`nonTrivialDivisor j n` vanishes. -/
theorem nonTrivialDivisor_eq_zero_of_cardFactors_lt {j n : ℕ} (h : cardFactors n < j) :
    nonTrivialDivisor j n = 0 := by
  rw [nonTrivialDivisor_apply_eq_card, Finset.card_eq_zero, eq_empty_iff_forall_notMem]
  intro g hg
  rw [mem_nonTrivialOrderedFactorizations_iff] at hg
  obtain ⟨hprod, h2⟩ := hg
  have hle : j ≤ cardFactors n := by
    calc
      j = ∑ _ : Fin j, 1 := by simp
      _ ≤ ∑ i : Fin j, cardFactors (g i) :=
          sum_le_sum fun i _ ↦ cardFactors_pos_iff_one_lt.mpr (by have := h2 i; omega)
      _ = cardFactors n := by
          rw [← hprod, cardFactors_prod g (fun i ↦ by have := h2 i; omega)]
  omega

@[simp]
theorem nonTrivialDivisor_succ_apply_one (j : ℕ) : nonTrivialDivisor (j + 1) 1 = 0 :=
  nonTrivialDivisor_eq_zero_of_cardFactors_lt (by simp)

/-- The associated divisor function $c_j^{(r)} = (\zeta - 1)^{*j} * \zeta^{*r}$ for
$j \in \mathbb{N}$ and $r \in \mathbb{Z}$, valued in `ArithmeticFunction ℤ`. -/
def assocDivisor (j : ℕ) (r : ℤ) : ArithmeticFunction ℤ :=
  ((ζ : ArithmeticFunction ℤ) - 1) ^ j * ↑((zetaUnit : (ArithmeticFunction ℤ)ˣ) ^ r)

/-- Definitional unfolding of `assocDivisor`. -/
theorem assocDivisor_def (j : ℕ) (r : ℤ) :
    assocDivisor j r =
      ((ζ : ArithmeticFunction ℤ) - 1) ^ j * ↑((zetaUnit : (ArithmeticFunction ℤ)ˣ) ^ r) := by rfl

@[simp]
theorem assocDivisor_zero_right (j : ℕ) : assocDivisor j 0 = nonTrivialDivisor j := by
  rw [assocDivisor_def, zpow_zero, Units.val_one, mul_one, intCast_nonTrivialDivisor]

/-- For non-negative upper index $r \in \mathbb{N}$, $c_j^{(r)} = c_j * d_r$. -/
theorem assocDivisor_natCast (j r : ℕ) :
    assocDivisor j r = (nonTrivialDivisor j : ArithmeticFunction ℤ) * divisorCount r := by
  rw [assocDivisor_def, zpow_natCast, Units.val_pow_eq_pow_val, coe_zetaUnit,
    intCast_nonTrivialDivisor, divisorCount_def, natCoe_pow]

/-- For non-positive upper index $-r$ ($r \in \mathbb{N}$),
$c_j^{(-r)} = (\zeta - 1)^{*j} * \mu^{*r}$. -/
theorem assocDivisor_neg_natCast (j r : ℕ) :
    assocDivisor j (-(r : ℤ)) = ((ζ : ArithmeticFunction ℤ) - 1) ^ j * μ ^ r := by
  rw [assocDivisor_def, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, inv_zetaUnit,
    intCoe_int]

/-- Popovici's convolution powers of Möbius: $c_0^{(-r)} = \mu^{*r}$. -/
theorem assocDivisor_zero_left_neg_natCast (r : ℕ) : assocDivisor 0 (-(r : ℤ)) = μ ^ r := by
  rw [assocDivisor_neg_natCast, pow_zero, one_mul]

/-- The balanced divisor function $c_j^{(-j)} = \mathrm{assocDivisor}(j, -j)$ in
`ArithmeticFunction ℤ`. -/
def balancedDivisor (j : ℕ) : ArithmeticFunction ℤ :=
  assocDivisor j (-(j : ℤ))

/-- Definitional unfolding of `balancedDivisor`. -/
theorem balancedDivisor_def (j : ℕ) : balancedDivisor j = assocDivisor j (-(j : ℤ)) := by rfl

@[simp]
theorem balancedDivisor_zero : balancedDivisor 0 = 1 := by
  simp [balancedDivisor_def]

/-- Convolution power identity $c_j^{(-j)} = (1 - \mu)^{*j}$. -/
theorem balancedDivisor_eq_one_sub_moebius_pow (j : ℕ) : balancedDivisor j = (1 - μ) ^ j := by
  rw [balancedDivisor_def, assocDivisor_neg_natCast, ← mul_pow, sub_mul, coe_zeta_mul_moebius,
    one_mul]

/-- Signed convolution power identity $c_j^{(-j)} = (-1)^j (\mu - 1)^{*j}$. -/
theorem balancedDivisor_eq_neg_one_pow_smul (j : ℕ) :
    balancedDivisor j = (-1 : ℤ) ^ j • (μ - 1) ^ j := by
  rw [balancedDivisor_eq_one_sub_moebius_pow]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [_root_.pow_succ, _root_.pow_succ (-1 : ℤ), _root_.pow_succ (μ - 1), ih,
      show (1 - μ : ArithmeticFunction ℤ) = -(μ - 1) by abel, mul_neg, smul_mul_assoc,
      mul_comm ((-1 : ℤ) ^ j) (-1), mul_smul, neg_one_smul]

/-- Factorization identity $c_j = d_j * c_j^{(-j)}$ in `ArithmeticFunction ℤ`. -/
theorem nonTrivialDivisor_eq_divisorCount_mul_balancedDivisor (j : ℕ) :
    (nonTrivialDivisor j : ArithmeticFunction ℤ) =
      (divisorCount j : ArithmeticFunction ℤ) * balancedDivisor j := by
  rw [intCast_nonTrivialDivisor, divisorCount_def, natCoe_pow,
    balancedDivisor_eq_one_sub_moebius_pow, ← mul_pow, mul_sub, mul_one, coe_zeta_mul_moebius]

/-- The squarefree non-trivial divisor function $b_j = |c_j^{(-j)}|$ in `ArithmeticFunction ℤ`. -/
def sqfreeNonTrivialDivisor (j : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n ↦ |balancedDivisor j n|, by simp⟩

/-- Definitional unfolding of `sqfreeNonTrivialDivisor`. -/
theorem sqfreeNonTrivialDivisor_def (j : ℕ) :
    sqfreeNonTrivialDivisor j = ⟨fun n ↦ |balancedDivisor j n|, by simp⟩ := by rfl

@[simp, grind =]
theorem sqfreeNonTrivialDivisor_apply (j n : ℕ) :
    sqfreeNonTrivialDivisor j n = |balancedDivisor j n| := by rfl

private lemma pmul_liouville_moebius :
    liouville.pmul μ = (sqfree : ArithmeticFunction ℤ) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [pmul_apply, liouville_apply hn0, natCoe_apply, sqfree_eq_ite_squarefree]
  by_cases hsq : Squarefree n
  · rw [moebius_apply_of_squarefree hsq, ite_eq_left hsq, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, Nat.cast_one]
  · simp [hsq]

private lemma pmul_liouville_moebius_sub_one_pow (j : ℕ) :
    liouville.pmul ((μ - 1) ^ j) = ((sqfree : ArithmeticFunction ℤ) - 1) ^ j := by
  have hhom := map_pow (isCompletelyMultiplicative_liouville.pmulRingHom liouville) (μ - 1) j
  rwa [IsCompletelyMultiplicative.pmulRingHom_apply, map_sub, map_one,
    IsCompletelyMultiplicative.pmulRingHom_apply, pmul_liouville_moebius] at hhom

private lemma sqfree_sub_one_apply (n : ℕ) :
    ((sqfree : ArithmeticFunction ℤ) - 1) n = if 2 ≤ n ∧ Squarefree n then 1 else 0 := by
  rcases n with _ | _ | n
  · simp
  · simp
  · have h2 : 2 ≤ n + 2 := by omega
    have hne1 : n + 2 ≠ 1 := by omega
    rw [sub_apply, natCoe_apply, sqfree_eq_ite_squarefree, one_apply_ne hne1, sub_zero]
    by_cases hsq : Squarefree (n + 2) <;> simp [h2, hsq]

private lemma sqfree_sub_one_pow_apply_eq_card (j n : ℕ) :
    (((sqfree : ArithmeticFunction ℤ) - 1) ^ j) n =
      (#(sqfreeNonTrivialOrderedFactorizations j n) : ℤ) := by
  classical
  rw [pow_apply_eq_sum_orderedFactorizations, sqfreeNonTrivialOrderedFactorizations_def,
    nonTrivialOrderedFactorizations_def, filter_filter, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun g _ ↦ ?_
  by_cases hg : (∀ i, 2 ≤ g i) ∧ ∀ i, Squarefree (g i)
  · rw [ite_eq_left hg, Nat.cast_one]
    exact prod_eq_one fun i _ ↦ by rw [sqfree_sub_one_apply, ite_eq_left ⟨hg.1 i, hg.2 i⟩]
  · rw [ite_eq_right hg, Nat.cast_zero]
    have hex : ∃ i, ¬ (2 ≤ g i ∧ Squarefree (g i)) := by
      by_contra! hall
      exact hg ⟨fun i ↦ (hall i).1, fun i ↦ (hall i).2⟩
    obtain ⟨i, hi⟩ := hex
    exact prod_eq_zero (mem_univ i) (by rw [sqfree_sub_one_apply, ite_eq_right hi])

private lemma balancedDivisor_apply_eq_sign_mul_sqfree_sub_one_pow {n : ℕ} (hn0 : n ≠ 0) (j : ℕ) :
    balancedDivisor j n =
      (-1 : ℤ) ^ j * liouville n * (((sqfree : ArithmeticFunction ℤ) - 1) ^ j) n := by
  rw [← pmul_liouville_moebius_sub_one_pow, pmul_apply, balancedDivisor_eq_neg_one_pow_smul,
    smul_apply, smul_eq_mul]
  have hl2 : liouville n * liouville n = 1 := by
    rw [liouville_apply hn0, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination (-1 : ℤ) ^ j * (((μ - 1) ^ j) n) * hl2.symm

/-- Convolution identity $b_j = (|\mu| - 1)^{*j}$ in `ArithmeticFunction ℤ`. -/
theorem sqfreeNonTrivialDivisor_eq_sqfree_sub_one_pow (j : ℕ) :
    sqfreeNonTrivialDivisor j = ((sqfree : ArithmeticFunction ℤ) - 1) ^ j := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hnonneg : 0 ≤ (((sqfree : ArithmeticFunction ℤ) - 1) ^ j) n := by
    rw [sqfree_sub_one_pow_apply_eq_card]
    exact Nat.cast_nonneg _
  rw [sqfreeNonTrivialDivisor_apply, balancedDivisor_apply_eq_sign_mul_sqfree_sub_one_pow hn0,
    abs_mul, abs_mul, liouville_apply hn0, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow,
    one_mul, one_mul, abs_of_nonneg hnonneg]

/-- Pointwise Liouville relation $b_j = (-1)^j \lambda \cdot c_j^{(-j)}$. -/
theorem sqfreeNonTrivialDivisor_eq_neg_one_pow_pmul_liouville (j : ℕ) :
    sqfreeNonTrivialDivisor j = (-1 : ℤ) ^ j • liouville.pmul (balancedDivisor j) := by
  rw [sqfreeNonTrivialDivisor_eq_sqfree_sub_one_pow, ← pmul_liouville_moebius_sub_one_pow,
    balancedDivisor_eq_neg_one_pow_smul, pmul_smul, smul_smul, ← mul_pow, neg_mul_neg, one_mul,
    one_pow, one_smul]

/-- Pointwise Liouville relation $b_j = \lambda \cdot (\mu - 1)^{*j}$. -/
theorem sqfreeNonTrivialDivisor_eq_pmul_liouville_moebius_sub_one_pow (j : ℕ) :
    sqfreeNonTrivialDivisor j = liouville.pmul ((μ - 1) ^ j) := by
  rw [sqfreeNonTrivialDivisor_eq_sqfree_sub_one_pow, pmul_liouville_moebius_sub_one_pow]

/-- Combinatorial evaluation: `sqfreeNonTrivialDivisor j n` counts the squarefree non-trivial
ordered $j$-factorizations of $n$. -/
theorem sqfreeNonTrivialDivisor_apply_eq_card (j n : ℕ) :
    sqfreeNonTrivialDivisor j n = (#(sqfreeNonTrivialOrderedFactorizations j n) : ℤ) := by
  rw [sqfreeNonTrivialDivisor_eq_sqfree_sub_one_pow, sqfree_sub_one_pow_apply_eq_card]

/-- Signed combinatorial evaluation: for $n \ge 1$,
$c_j^{(-j)}(n) = (-1)^{j + \Omega(n)} \#\mathrm{sqfreeNonTrivialOrderedFactorizations}(j, n)$. -/
theorem balancedDivisor_apply_eq_sign_mul_card {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    balancedDivisor j n =
      (-1 : ℤ) ^ (j + cardFactors n) * (#(sqfreeNonTrivialOrderedFactorizations j n) : ℤ) := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  rw [balancedDivisor_apply_eq_sign_mul_sqfree_sub_one_pow hn0, liouville_apply hn0, ← pow_add,
    sqfree_sub_one_pow_apply_eq_card]

/-- When $n$ has fewer than $j$ prime factors counted with multiplicity (`Ω n < j`),
`sqfreeNonTrivialDivisor j n` vanishes. -/
theorem sqfreeNonTrivialDivisor_eq_zero_of_cardFactors_lt {j n : ℕ} (h : cardFactors n < j) :
    sqfreeNonTrivialDivisor j n = 0 := by
  rw [sqfreeNonTrivialDivisor_apply_eq_card, sqfreeNonTrivialOrderedFactorizations_def,
    Nat.cast_eq_zero, Finset.card_eq_zero, filter_eq_empty_iff]
  have hemp : nonTrivialOrderedFactorizations j n = ∅ := by
    rw [← Finset.card_eq_zero, ← nonTrivialDivisor_apply_eq_card]
    exact nonTrivialDivisor_eq_zero_of_cardFactors_lt h
  simp [hemp]

/-- When $n$ has fewer than $j$ prime factors counted with multiplicity (`Ω n < j`),
`balancedDivisor j n` vanishes. -/
theorem balancedDivisor_eq_zero_of_cardFactors_lt {j n : ℕ} (h : cardFactors n < j) :
    balancedDivisor j n = 0 :=
  abs_eq_zero.mp ((sqfreeNonTrivialDivisor_apply j n).symm.trans
    (sqfreeNonTrivialDivisor_eq_zero_of_cardFactors_lt h))

@[simp]
theorem balancedDivisor_succ_apply_one (j : ℕ) : balancedDivisor (j + 1) 1 = 0 :=
  balancedDivisor_eq_zero_of_cardFactors_lt (by simp)

end DivisorHierarchy

/-! ### Complex Dirichlet series (`LSeries`) on $\mathrm{Re}(s) > 1$ -/

section LSeries

private lemma LSeriesHasSum_one_arith (s : ℂ) :
    LSeriesHasSum ↗(1 : ArithmeticFunction ℂ) s 1 := by
  rw [one_eq_delta, LSeriesHasSum, funext (LSeries.term_delta s)]
  exact hasSum_ite_eq (1 : ℕ) (1 : ℂ)

private lemma LSeriesHasSum_pow {f : ArithmeticFunction ℂ} {s a : ℂ}
    (hf : LSeriesHasSum ↗f s a) (j : ℕ) :
    LSeriesHasSum ↗(f ^ j) s (a ^ j) := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero]
    exact LSeriesHasSum_one_arith s
  | succ j ih =>
    rw [_root_.pow_succ, _root_.pow_succ]
    exact LSeriesHasSum_mul ih hf

private lemma intCoe_sub_complex (f g : ArithmeticFunction ℤ) :
    ((f - g : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) =
      (f : ArithmeticFunction ℂ) - (g : ArithmeticFunction ℂ) := by
  ext n; simp

/-- On $\mathrm{Re}(s) > 1$, the Dirichlet series of `sqfreeNonTrivialDivisor j` converges
absolutely to $(\zeta(s) / \zeta(2s) - 1)^j$. -/
theorem LSeriesHasSum_sqfreeNonTrivialDivisor (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum ↗(sqfreeNonTrivialDivisor j) s
      ((riemannZeta s / riemannZeta (2 * s) - 1) ^ j) := by
  have hsq : LSeriesHasSum ↗(sqfree : ArithmeticFunction ℂ) s
      (riemannZeta s / riemannZeta (2 * s)) :=
    LSeries_sqfree hs ▸ (LSeriesSummable_sqfree_iff.mpr hs).LSeriesHasSum
  have hsub : LSeriesHasSum ↗((sqfree : ArithmeticFunction ℂ) - 1) s
      (riemannZeta s / riemannZeta (2 * s) - 1) :=
    hsq.sub (LSeriesHasSum_one_arith s)
  have hcast : (sqfreeNonTrivialDivisor j : ArithmeticFunction ℂ) =
      ((sqfree : ArithmeticFunction ℂ) - 1) ^ j := by
    rw [sqfreeNonTrivialDivisor_eq_sqfree_sub_one_pow, intCoe_pow, intCoe_sub_complex, coe_coe,
      intCoe_one]
  exact (LSeriesHasSum_congr s _ fun {_} _ ↦ by simpa using DFunLike.congr_fun hcast _).mpr
    (LSeriesHasSum_pow hsub j)

/-- On $\mathrm{Re}(s) > 1$, the Dirichlet series of `sqfreeNonTrivialDivisor j` is summable. -/
theorem LSeriesSummable_sqfreeNonTrivialDivisor (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ↗(sqfreeNonTrivialDivisor j) s :=
  (LSeriesHasSum_sqfreeNonTrivialDivisor j hs).LSeriesSummable

/-- On $\mathrm{Re}(s) > 1$, $L(b_j, s) = (\zeta(s) / \zeta(2s) - 1)^j$. -/
theorem LSeries_sqfreeNonTrivialDivisor (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗(sqfreeNonTrivialDivisor j) s = (riemannZeta s / riemannZeta (2 * s) - 1) ^ j :=
  (LSeriesHasSum_sqfreeNonTrivialDivisor j hs).LSeries_eq

/-- On $\mathrm{Re}(s) > 1$, the Dirichlet series of `balancedDivisor j` converges absolutely to
$(1 - 1 / \zeta(s))^j$. -/
theorem LSeriesHasSum_balancedDivisor (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum ↗(balancedDivisor j) s ((1 - 1 / riemannZeta s) ^ j) := by
  have hmu_eq : LSeries ↗μ s = 1 / riemannZeta s := by
    rw [eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs), mul_comm,
      ← LSeries_zeta_eq_riemannZeta hs, LSeries_zeta_mul_Lseries_moebius hs]
  have hmu : LSeriesHasSum ↗(μ : ArithmeticFunction ℂ) s (1 / riemannZeta s) :=
    hmu_eq ▸ (LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum
  have hsub : LSeriesHasSum ↗((1 : ArithmeticFunction ℂ) - μ) s (1 - 1 / riemannZeta s) :=
    (LSeriesHasSum_one_arith s).sub hmu
  have hcast : (balancedDivisor j : ArithmeticFunction ℂ) =
      ((1 : ArithmeticFunction ℂ) - μ) ^ j := by
    rw [balancedDivisor_eq_one_sub_moebius_pow, intCoe_pow, intCoe_sub_complex, intCoe_one]
  exact (LSeriesHasSum_congr s _ fun {_} _ ↦ by simpa using DFunLike.congr_fun hcast _).mpr
    (LSeriesHasSum_pow hsub j)

/-- On $\mathrm{Re}(s) > 1$, the Dirichlet series of `balancedDivisor j` is summable. -/
theorem LSeriesSummable_balancedDivisor (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ↗(balancedDivisor j) s :=
  (LSeriesHasSum_balancedDivisor j hs).LSeriesSummable

/-- On $\mathrm{Re}(s) > 1$, $L(c_j^{(-j)}, s) = (1 - 1 / \zeta(s))^j$. -/
theorem LSeries_balancedDivisor (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗(balancedDivisor j) s = (1 - 1 / riemannZeta s) ^ j :=
  (LSeriesHasSum_balancedDivisor j hs).LSeries_eq

/-- On $\mathrm{Re}(s) > 1$, the Dirichlet series of `nonTrivialDivisor j` converges absolutely to
$(\zeta(s) - 1)^j$. -/
theorem LSeriesHasSum_nonTrivialDivisor (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum ↗(nonTrivialDivisor j) s ((riemannZeta s - 1) ^ j) := by
  have hsub : LSeriesHasSum ↗((ζ : ArithmeticFunction ℂ) - 1) s (riemannZeta s - 1) :=
    (LSeriesHasSum_zeta hs).sub (LSeriesHasSum_one_arith s)
  have hcast : (nonTrivialDivisor j : ArithmeticFunction ℂ) =
      ((ζ : ArithmeticFunction ℂ) - 1) ^ j := by
    rw [ ← coe_coe, intCast_nonTrivialDivisor, intCoe_pow, intCoe_sub_complex, coe_coe, intCoe_one]
  exact (LSeriesHasSum_congr s _ fun {_} _ ↦ by simpa using DFunLike.congr_fun hcast _).mpr
    (LSeriesHasSum_pow hsub j)

/-- On $\mathrm{Re}(s) > 1$, the Dirichlet series of `nonTrivialDivisor j` is summable. -/
theorem LSeriesSummable_nonTrivialDivisor (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ↗(nonTrivialDivisor j) s :=
  (LSeriesHasSum_nonTrivialDivisor j hs).LSeriesSummable

/-- On $\mathrm{Re}(s) > 1$, $L(c_j, s) = (\zeta(s) - 1)^j$. -/
theorem LSeries_nonTrivialDivisor (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗(nonTrivialDivisor j) s = (riemannZeta s - 1) ^ j :=
  (LSeriesHasSum_nonTrivialDivisor j hs).LSeries_eq

end LSeries

/-! ### Stirling evaluations at squarefree integers -/

section SquarefreeStirling

private lemma factorIdx_unique_of_squarefree {j n : ℕ} (hn : Squarefree n) {g : Fin j → ℕ}
    (hprod : ∏ i, g i = n) {p : ℕ} (hp : p.Prime) {i₁ i₂ : Fin j}
    (hd₁ : p ∣ g i₁) (hd₂ : p ∣ g i₂) : i₁ = i₂ := by
  by_contra hne
  have hpair : g i₁ * g i₂ ∣ n := by
    rw [← hprod, ← prod_pair hne]
    exact prod_dvd_prod_of_subset ({i₁, i₂} : Finset (Fin j)) univ g (subset_univ _)
  exact hp.not_isUnit (hn p (dvd_trans (mul_dvd_mul hd₁ hd₂) hpair))

private noncomputable def surjectivePrimeFactorsEquivNonTrivial {n : ℕ} (hn : Squarefree n)
    (j : ℕ) :
    {u : n.primeFactors → Fin j // Function.Surjective u} ≃
      nonTrivialOrderedFactorizations j n := by
  classical
  refine Equiv.ofBijective
    (fun u ↦ ⟨fun i ↦ ∏ p : n.primeFactors with u.1 p = i, (p : ℕ), ?_⟩) ⟨?_, ?_⟩
  · rw [mem_nonTrivialOrderedFactorizations_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · have hfib : (∏ i : Fin j, ∏ p : n.primeFactors with u.1 p = i, (p : ℕ)) =
          ∏ p : n.primeFactors, (p : ℕ) :=
        prod_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _) _
      rw [hfib, prod_coe_sort n.primeFactors (fun p ↦ p)]
      exact Nat.prod_primeFactors_of_squarefree hn
    · obtain ⟨p, rfl⟩ := u.2 i
      have hp : (p : ℕ).Prime := prime_of_mem_primeFactors p.2
      have hmem : p ∈ (univ : Finset n.primeFactors).filter (fun q ↦ u.1 q = u.1 p) := by simp
      have hdvd : (p : ℕ) ∣ ∏ q : n.primeFactors with u.1 q = u.1 p, (q : ℕ) :=
        dvd_prod_of_mem _ hmem
      have hpos : 0 < ∏ q : n.primeFactors with u.1 q = u.1 p, (q : ℕ) :=
        prod_pos fun q _ ↦ (prime_of_mem_primeFactors q.2).pos
      exact hp.two_le.trans (Nat.le_of_dvd hpos hdvd)
  · rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hEq
    refine Subtype.ext (funext fun p ↦ ?_)
    have hval : (∏ q : n.primeFactors with u₁ q = u₁ p, (q : ℕ)) =
        ∏ q : n.primeFactors with u₂ q = u₁ p, (q : ℕ) :=
      congrFun (congrArg Subtype.val hEq) (u₁ p)
    have hp : (p : ℕ).Prime := prime_of_mem_primeFactors p.2
    have hd₁ : (p : ℕ) ∣ ∏ q : n.primeFactors with u₁ q = u₁ p, (q : ℕ) :=
      dvd_prod_of_mem _ (by simp)
    have hd₂ : (p : ℕ) ∣ ∏ q : n.primeFactors with u₂ q = u₁ p, (q : ℕ) := hval ▸ hd₁
    obtain ⟨q, hqmem, hqp⟩ := hp.prime.exists_mem_finset_dvd hd₂
    have hqp_eq : (p : ℕ) = (q : ℕ) :=
      (Nat.dvd_prime (prime_of_mem_primeFactors q.2)).mp hqp |>.resolve_left hp.ne_one
    have hpq : p = q := Subtype.ext hqp_eq
    subst hpq
    exact ((mem_filter.mp hqmem).2).symm
  · rintro ⟨g, hg⟩
    rw [mem_nonTrivialOrderedFactorizations_iff] at hg
    obtain ⟨hprod, h2⟩ := hg
    have hex : ∀ p : n.primeFactors, ∃ i : Fin j, (p : ℕ) ∣ g i := fun p ↦ by
      have hp : (p : ℕ).Prime := prime_of_mem_primeFactors p.2
      have hdvd : (p : ℕ) ∣ ∏ i, g i := hprod.symm ▸ dvd_of_mem_primeFactors p.2
      obtain ⟨i, -, hi⟩ := hp.prime.exists_mem_finset_dvd hdvd
      exact ⟨i, hi⟩
    let u : n.primeFactors → Fin j := fun p ↦ (hex p).choose
    have hu_dvd : ∀ p : n.primeFactors, (p : ℕ) ∣ g (u p) := fun p ↦ (hex p).choose_spec
    have hu_iff : ∀ (p : n.primeFactors) (i : Fin j), u p = i ↔ (p : ℕ) ∣ g i := fun p i ↦
      ⟨fun h ↦ h ▸ hu_dvd p, fun hd ↦
        factorIdx_unique_of_squarefree hn hprod (prime_of_mem_primeFactors p.2) (hu_dvd p) hd⟩
    have hsurj : Function.Surjective u := fun i ↦ by
      obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by have := h2 i; omega : g i ≠ 1)
      have hqn : q ∈ n.primeFactors := mem_primeFactors.mpr
        ⟨hq_prime, dvd_trans hq_dvd (hprod ▸ dvd_prod_of_mem g (mem_univ i)), hn.ne_zero⟩
      exact ⟨⟨q, hqn⟩, (hu_iff ⟨q, hqn⟩ i).mpr hq_dvd⟩
    refine ⟨⟨u, hsurj⟩, Subtype.ext (funext fun i ↦ ?_)⟩
    have hsq_gi : Squarefree (g i) :=
      hn.squarefree_of_dvd (hprod ▸ dvd_prod_of_mem g (mem_univ i))
    let emb : n.primeFactors ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    have hmap : ((univ : Finset n.primeFactors).filter (fun p ↦ u p = i)).map emb =
        (g i).primeFactors := by
      ext q
      simp only [emb, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
      refine ⟨?_, fun hq ↦ ?_⟩
      · rintro ⟨⟨q, hqn⟩, huq, rfl⟩
        exact mem_primeFactors.mpr
          ⟨prime_of_mem_primeFactors hqn, (hu_iff ⟨q, hqn⟩ i).mp huq, by have := h2 i; omega⟩
      · have hqp : q.Prime := prime_of_mem_primeFactors hq
        have hqd : q ∣ g i := dvd_of_mem_primeFactors hq
        have hqn : q ∈ n.primeFactors := mem_primeFactors.mpr
          ⟨hqp, dvd_trans hqd (hprod ▸ dvd_prod_of_mem g (mem_univ i)), hn.ne_zero⟩
        exact ⟨⟨q, hqn⟩, (hu_iff ⟨q, hqn⟩ i).mpr hqd, rfl⟩
    calc
      (∏ p : n.primeFactors with u p = i, (p : ℕ))
          = ∏ p ∈ (univ : Finset n.primeFactors).filter (fun p ↦ u p = i), emb p := by rfl
      _ = ∏ q ∈ ((univ : Finset n.primeFactors).filter (fun p ↦ u p = i)).map emb, q :=
          (prod_map _ emb (fun q ↦ q)).symm
      _ = ∏ q ∈ (g i).primeFactors, q := by rw [hmap]
      _ = g i := Nat.prod_primeFactors_of_squarefree hsq_gi

/-- For any squarefree integer $n$ and $j \in \mathbb{N}$,
$c_j(n) = j!\,S(\omega(n), j)$. -/
theorem nonTrivialDivisor_apply_of_squarefree {n : ℕ} (hn : Squarefree n) (j : ℕ) :
    nonTrivialDivisor j n = j.factorial * (cardDistinctFactors n).stirlingSecond j := by
  classical
  rw [nonTrivialDivisor_apply_eq_card, ← Fintype.card_coe,
    ← Fintype.card_congr (surjectivePrimeFactorsEquivNonTrivial hn j), Fintype.card_surjective,
    Fintype.card_fin, Fintype.card_coe, ← cardDistinctFactors_eq_card_primeFactors]

/-- For any squarefree integer $n$ and $j \in \mathbb{N}$,
$b_j(n) = j!\,S(\omega(n), j)$. -/
theorem sqfreeNonTrivialDivisor_apply_of_squarefree {n : ℕ} (hn : Squarefree n) (j : ℕ) :
    sqfreeNonTrivialDivisor j n = (j.factorial * (cardDistinctFactors n).stirlingSecond j : ℤ) := by
  have hfilter : sqfreeNonTrivialOrderedFactorizations j n =
      nonTrivialOrderedFactorizations j n := by
    rw [sqfreeNonTrivialOrderedFactorizations_def, filter_true_of_mem]
    intro g hg
    rw [mem_nonTrivialOrderedFactorizations_iff] at hg
    exact fun i ↦ hn.squarefree_of_dvd (hg.1 ▸ dvd_prod_of_mem g (mem_univ i))
  rw [sqfreeNonTrivialDivisor_apply_eq_card, hfilter, ← nonTrivialDivisor_apply_eq_card,
    nonTrivialDivisor_apply_of_squarefree hn, Nat.cast_mul]

/-- For any squarefree integer $n$ and $j \in \mathbb{N}$,
$c_j^{(-j)}(n) = (-1)^{j + \omega(n)}\,j!\,S(\omega(n), j)$. -/
theorem balancedDivisor_apply_of_squarefree {n : ℕ} (hn : Squarefree n) (j : ℕ) :
    balancedDivisor j n =
      (-1 : ℤ) ^ (j + cardDistinctFactors n) *
        (j.factorial * (cardDistinctFactors n).stirlingSecond j : ℤ) := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn.ne_zero
  have homega : cardDistinctFactors n = cardFactors n :=
    (cardDistinctFactors_eq_cardFactors_iff_squarefree hn.ne_zero).mpr hn
  rw [balancedDivisor_apply_eq_sign_mul_card hn1, ← homega,
    ← sqfreeNonTrivialDivisor_apply_eq_card, sqfreeNonTrivialDivisor_apply_of_squarefree hn]

end SquarefreeStirling


end Papers.arxiv_2610_13864
