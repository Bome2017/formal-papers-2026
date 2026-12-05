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

public import Papers.arxiv_2609_38844.Defs
public import TauCeti.RingTheory.Polynomial.Dickson
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Dickson Polynomials and $(k,t)$-Fibonacci / $(k,t)$-Lucas Families

This module formalizes Section 3 and the Chebyshev polynomial identities of Section 4 of
Karatarakis and Kaur's paper on the monogenity of the irreducible factors of $(k,t)$-Fibonacci
and $(k,t)$-Lucas polynomials.

All definitions and theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_38844

open Polynomial

private lemma dickson_monic_and_natDegree {R : Type*} [CommRing R] [Nontrivial R]
    (j : ℕ) (a : R) (n : ℕ) :
    (dickson j a (n + 1)).Monic ∧ (dickson j a (n + 1)).natDegree = n + 1 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [zero_add, dickson_one]
    exact ⟨monic_X, natDegree_X⟩
  | one =>
    rw [show 1 + 1 = 2 from rfl, dickson_two, sub_eq_add_neg]
    have hconst : (C a * (3 - (j : R[X]))).natDegree ≤ 0 := by
      have h3 : (3 - (j : R[X])).natDegree ≤ 0 := by
        rw [← map_ofNat C 3, ← map_natCast C j, ← map_sub, natDegree_C]
      exact (natDegree_C_mul_le a _).trans h3
    have hdeg : (-(C a * (3 - (j : R[X])))).natDegree < (X ^ 2 : R[X]).natDegree := by
      rw [natDegree_neg, natDegree_X_pow]
      omega
    refine ⟨(monic_X_pow 2).add_of_left (degree_lt_degree hdeg), ?_⟩
    rw [natDegree_add_eq_left_of_natDegree_lt hdeg, natDegree_X_pow]
  | more n ih0 ih1 =>
    rw [show n + 2 + 1 = (n + 1) + 2 from rfl, dickson_add_two, sub_eq_add_neg]
    have hXmonic : (X * dickson j a (n + 2)).Monic := monic_X.mul ih1.1
    have hXdeg : (X * dickson j a (n + 2)).natDegree = n + 3 := by
      rw [monic_X.natDegree_mul ih1.1, natDegree_X, ih1.2]
      omega
    have hCdeg : (-(C a * dickson j a (n + 1))).natDegree <
        (X * dickson j a (n + 2)).natDegree := by
      rw [natDegree_neg, hXdeg]
      have h1 : (C a * dickson j a (n + 1)).natDegree ≤ (dickson j a (n + 1)).natDegree :=
        natDegree_C_mul_le a _
      omega
    refine ⟨hXmonic.add_of_left (degree_lt_degree hCdeg), ?_⟩
    rw [natDegree_add_eq_left_of_natDegree_lt hCdeg, hXdeg]

/-- For $n \ge 1$, the first-kind Dickson polynomial $D_n^{(1)}(X; a)$ is monic. -/
theorem dicksonFirst_monic {R : Type*} [CommRing R] (a : R) {n : ℕ} (hn : 1 ≤ n) :
    (dicksonFirst a n).Monic := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (dickson_monic_and_natDegree 1 a m).1

/-- For every $n \ge 0$, the second-kind Dickson polynomial $D_n^{(2)}(X; a)$ is monic. -/
theorem dicksonSecond_monic {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    (dicksonSecond a n).Monic := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · cases n with
    | zero =>
      rw [dicksonSecond_def, dickson_zero]
      norm_num
    | succ m =>
      exact (dickson_monic_and_natDegree 2 a m).1

/-- Over a nontrivial ring, the first-kind Dickson polynomial $D_n^{(1)}(X; a)$ has degree $n$ for
every $n \ge 1$. -/
theorem dicksonFirst_natDegree {R : Type*} [CommRing R] [Nontrivial R]
    (a : R) {n : ℕ} (hn : 1 ≤ n) :
    (dicksonFirst a n).natDegree = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (dickson_monic_and_natDegree 1 a m).2

/-- Over a nontrivial ring, the second-kind Dickson polynomial $D_n^{(2)}(X; a)$ has degree $n$ for
every $n \ge 0$. -/
theorem dicksonSecond_natDegree {R : Type*} [CommRing R] [Nontrivial R] (a : R) (n : ℕ) :
    (dicksonSecond a n).natDegree = n := by
  cases n with
  | zero =>
    rw [dicksonSecond_def, dickson_zero]
    norm_num
  | succ m =>
    exact (dickson_monic_and_natDegree 2 a m).2

/-- Identification of $(k,t)$-Fibonacci polynomials with second-kind Dickson polynomials:
$F_{n+1}^{(k,t)}(X) = D_n^{(2)}(k X; -t)$ for all $n \ge 0$ and $k, t \in \mathbb{Z}$. -/
theorem lem_kt_is_dickson_fibonacci (k t : ℤ) (n : ℕ) :
    genFibonacciPoly k t (n + 1) = (dicksonSecond (-t) n).comp (C k * X) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [zero_add, genFibonacciPoly_one, dicksonSecond_def, dickson_zero]
    norm_num
  | one =>
    rw [show 1 + 1 = 2 from rfl, genFibonacciPoly_add_two, genFibonacciPoly_one,
      genFibonacciPoly_zero, mul_one, mul_zero, add_zero, dicksonSecond_def, dickson_one, X_comp]
  | more n ih0 ih1 =>
    rw [show n + 2 + 1 = (n + 1) + 2 from rfl, genFibonacciPoly_add_two]
    rw [dicksonSecond_def, dickson_add_two, sub_comp, mul_comp, mul_comp, X_comp, C_comp, map_neg]
    rw [← dicksonSecond_def, ← ih1, ← ih0]
    ring

/-- Identification of $(k,t)$-Lucas polynomials with first-kind Dickson polynomials:
$L_n^{(k,t)}(X) = D_n^{(1)}(k X; -t)$ for all $n \ge 0$ and $k, t \in \mathbb{Z}$. -/
theorem lem_kt_is_dickson_lucas (k t : ℤ) (n : ℕ) :
    genLucasPoly k t n = (dicksonFirst (-t) n).comp (C k * X) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [genLucasPoly_zero, dicksonFirst_def, dickson_zero]
    norm_num
  | one =>
    rw [genLucasPoly_one, dicksonFirst_def, dickson_one, X_comp]
  | more n ih0 ih1 =>
    rw [genLucasPoly_add_two]
    rw [dicksonFirst_def, dickson_add_two, sub_comp, mul_comp, mul_comp, X_comp, C_comp, map_neg]
    rw [← dicksonFirst_def, ← ih1, ← ih0]
    ring

/-- Binet formula for first-kind Dickson polynomials: if $\alpha + \beta = x$ and
$\alpha \beta = a$ in a commutative ring $R$, then $D_n^{(1)}(x; a) = \alpha^n + \beta^n$. -/
theorem lem_binet_first {R : Type*} [CommRing R] {x α β a : R}
    (hsum : α + β = x) (hprod : α * β = a) (n : ℕ) :
    (dicksonFirst a n).eval x = α ^ n + β ^ n := by
  rw [← hsum]
  exact dickson_one_eval_add hprod n

/-- Binet formula for second-kind Dickson polynomials: if $\alpha + \beta = x$ and
$\alpha \beta = a$ in a commutative ring $R$, then
$(\alpha - \beta) D_n^{(2)}(x; a) = \alpha^{n+1} - \beta^{n+1}$. -/
theorem lem_binet_second {R : Type*} [CommRing R] {x α β a : R}
    (hsum : α + β = x) (hprod : α * β = a) (n : ℕ) :
    (α - β) * (dicksonSecond a n).eval x = α ^ (n + 1) - β ^ (n + 1) := by
  rw [← hsum, mul_comm]
  exact dickson_two_eval_add_mul_sub hprod n

/-- Repeated-root Binet formula for first-kind Dickson polynomials:
$D_n^{(1)}(2\alpha; \alpha^2) = 2 \alpha^n$ in any commutative ring $R$. -/
theorem lem_binet_eq_first {R : Type*} [CommRing R] (α : R) (n : ℕ) :
    (dicksonFirst (α ^ 2) n).eval (2 * α) = 2 * α ^ n := by
  rw [lem_binet_first (two_mul α).symm (sq α).symm n, two_mul]

/-- Repeated-root Binet formula for second-kind Dickson polynomials:
$\alpha D_n^{(2)}(2\alpha; \alpha^2) = (n + 1) \alpha^{n+1}$ in any commutative ring $R$. -/
theorem lem_binet_eq_second {R : Type*} [CommRing R] (α : R) (n : ℕ) :
    α * (dicksonSecond (α ^ 2) n).eval (2 * α) = (n + 1) * α ^ (n + 1) := by
  rw [dicksonSecond_def, dickson_two_sq_eval_two_mul]
  ring

/-- Rescaling identity for Dickson polynomials over any commutative ring $R$:
$D_n^{(j)}(c X; c^2 a) = c^n D_n^{(j)}(X; a)$ for all $j, n \in \mathbb{N}$ and $a, c \in R$. -/
theorem lem_rescale {R : Type*} [CommRing R] (j : ℕ) (a c : R) (n : ℕ) :
    (dickson j (c ^ 2 * a) n).comp (C c * X) = C (c ^ n) * dickson j a n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [dickson_zero]
  | one =>
    simp [dickson_one]
  | more n ih0 ih1 =>
    rw [dickson_add_two, sub_comp, mul_comp, mul_comp, X_comp, C_comp, ih1, ih0, dickson_add_two]
    simp only [map_pow, map_mul]
    ring

/-- Rescaling of roots of Dickson polynomials: if $c \in R^\times$ and $x \in R$ is a root of
$D_n^{(j)}(X; c^2 a)$, then $c^{-1} x$ is a root of $D_n^{(j)}(X; a)$. -/
theorem lem_rescale_root {R : Type*} [CommRing R] (j : ℕ) (a : R) (c : Rˣ) (x : R) (n : ℕ)
    (hx : (dickson j ((c : R) ^ 2 * a) n).eval x = 0) :
    (dickson j a n).eval ((c⁻¹ : Rˣ) * x) = 0 := by
  have h := congr_arg (eval ((c⁻¹ : Rˣ) * x)) (lem_rescale j a (c : R) n)
  rw [eval_comp, eval_mul, eval_C, eval_X, ← mul_assoc, Units.mul_inv, one_mul, hx,
    eval_mul, eval_C, mul_comm] at h
  have hunit : IsUnit ((c : R) ^ n) := (c ^ n).isUnit
  exact hunit.mul_left_eq_zero.mp h.symm

/-- Every complex quadratic polynomial $\chi_{x,a}(Y) = Y^2 - x Y + a$ factors over $\mathbb{C}$
into linear factors $(Y - \alpha)(Y - \beta)$ with $\alpha + \beta = x$ and $\alpha \beta = a$. -/
theorem exists_roots_charPoly (x a : ℂ) :
    ∃ α β : ℂ, charPoly x a = (X - C α) * (X - C β) ∧ α + β = x ∧ α * β = a := by
  have hdeg : 0 < (charPoly x a).degree := by
    rw [charPoly_def, sub_eq_add_neg, add_assoc]
    have hlt : (-(C x * X) + C a).natDegree < (X ^ 2 : ℂ[X]).natDegree := by
      have h1 : (-(C x * X) + C a).natDegree ≤ 1 := by
        refine (natDegree_add_le _ _).trans ?_
        rw [natDegree_neg]
        exact max_le ((natDegree_C_mul_le x X).trans_eq natDegree_X)
          ((natDegree_C a).le.trans zero_le_one)
      rw [natDegree_X_pow]
      omega
    rw [natDegree_pos_iff_degree_pos.symm, natDegree_add_eq_left_of_natDegree_lt hlt,
      natDegree_X_pow]
    omega
  obtain ⟨α, hroot⟩ := Complex.exists_root hdeg
  rw [IsRoot.def, charPoly_def, eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_C,
    eval_X] at hroot
  have ha_eq : a = x * α - α ^ 2 := by linear_combination hroot
  refine ⟨α, x - α, ?_, add_sub_cancel α x, ?_⟩
  · rw [charPoly_def, ha_eq]
    simp only [map_sub, map_mul, map_pow]
    ring
  · linear_combination -hroot

/-- Non-degeneracy of characteristic roots: if $a \in \mathbb{Z} \setminus \{0\}$ and
$x \in \mathbb{C}$ is a root of $D_m^{(1)}(\,\cdot\,; a)$ or $D_m^{(2)}(\,\cdot\,; a)$, then any
$\alpha, \beta \in \mathbb{C}$ with $\alpha + \beta = x$ and $\alpha \beta = a$ are distinct. -/
theorem lem_nondeg {a : ℤ} (ha : a ≠ 0) {x α β : ℂ}
    (hsum : α + β = x) (hprod : α * β = (a : ℂ)) (m : ℕ)
    (hroot : (dicksonFirst (a : ℂ) m).eval x = 0 ∨
      (dicksonSecond (a : ℂ) m).eval x = 0) :
    α ≠ β := by
  intro hab
  subst hab
  have haC : (a : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hα : α ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact haC hprod.symm
  rcases hroot with h1 | h2
  · have h := lem_binet_first hsum hprod m
    rw [h1, ← two_mul] at h
    exact absurd h.symm (mul_ne_zero two_ne_zero (pow_ne_zero m hα))
  · have hx : x = 2 * α := by rw [← hsum, two_mul]
    have ha_sq : (a : ℂ) = α ^ 2 := by rw [← hprod, sq]
    have h := lem_binet_eq_second α m
    rw [← hx, ← ha_sq, h2, mul_zero] at h
    have hm : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
    exact absurd h.symm (mul_ne_zero hm (pow_ne_zero (m + 1) hα))

/-- Power relation for first-kind Dickson roots: if $\alpha + \beta = x$, $\alpha \beta = a$,
and $D_m^{(1)}(x; a) = 0$ for $a \in \mathbb{Z}$, then $\alpha^{2m} = -a^m$. -/
theorem lem_alpha_first {a : ℤ} {x α β : ℂ}
    (hsum : α + β = x) (hprod : α * β = (a : ℂ)) (m : ℕ)
    (hroot : (dicksonFirst (a : ℂ) m).eval x = 0) :
    α ^ (2 * m) = -((a : ℂ) ^ m) := by
  have h := lem_binet_first hsum hprod m
  rw [hroot] at h
  have hβ : β ^ m = -(α ^ m) := eq_neg_of_add_eq_zero_right h.symm
  calc
    α ^ (2 * m) = α ^ m * α ^ m := by ring
    _ = -(α ^ m * β ^ m) := by rw [hβ]; ring
    _ = -((α * β) ^ m) := by rw [mul_pow]
    _ = -((a : ℂ) ^ m) := by rw [hprod]

/-- Power relation for second-kind Dickson roots: if $\alpha + \beta = x$, $\alpha \beta = a$,
and $D_m^{(2)}(x; a) = 0$ for $a \in \mathbb{Z}$, then $\alpha^{2(m+1)} = a^{m+1}$. -/
theorem lem_alpha_second {a : ℤ} {x α β : ℂ}
    (hsum : α + β = x) (hprod : α * β = (a : ℂ)) (m : ℕ)
    (hroot : (dicksonSecond (a : ℂ) m).eval x = 0) :
    α ^ (2 * (m + 1)) = (a : ℂ) ^ (m + 1) := by
  have h := lem_binet_second hsum hprod m
  rw [hroot, mul_zero] at h
  have hβ : β ^ (m + 1) = α ^ (m + 1) := (sub_eq_zero.mp h.symm).symm
  calc
    α ^ (2 * (m + 1)) = α ^ (m + 1) * α ^ (m + 1) := by ring
    _ = α ^ (m + 1) * β ^ (m + 1) := by rw [hβ]
    _ = (α * β) ^ (m + 1) := by rw [mul_pow]
    _ = (a : ℂ) ^ (m + 1) := by rw [hprod]

/-- Identification of the Chebyshev polynomial $C_n$ with the first-kind Dickson polynomial
$D_n^{(1)}(X; 1)$ over $\mathbb{Z}$. -/
theorem chebyshevC_eq_dicksonFirst (n : ℕ) : chebyshevC n = dicksonFirst 1 n :=
  (dickson_one_one_eq_chebyshev_C ℤ n).symm

/-- Identification of the Chebyshev polynomial $S_n$ with the second-kind Dickson polynomial
$D_n^{(2)}(X; 1)$ over $\mathbb{Z}$. -/
theorem chebyshevS_eq_dicksonSecond (n : ℕ) : chebyshevS n = dicksonSecond 1 n :=
  (dickson_two_one_eq_chebyshev_S ℤ n).symm

/-- Rescaling relation $U_n(X) = S_n(2X)$ between second-kind Chebyshev polynomials over
$\mathbb{Z}$. -/
theorem chebyshevU_eq_chebyshevS_comp (n : ℕ) :
    chebyshevU n = (chebyshevS n).comp (2 * X) :=
  (Chebyshev.S_comp_two_mul_X ℤ (n : ℤ)).symm

/-- Rescaling relation $2 T_n(X) = C_n(2X)$ between first-kind Chebyshev polynomials over
$\mathbb{Z}$. -/
theorem two_mul_chebyshevT_eq_chebyshevC_comp (n : ℕ) :
    2 * chebyshevT n = (chebyshevC n).comp (2 * X) :=
  (Chebyshev.C_comp_two_mul_X ℤ (n : ℤ)).symm

end Papers.arxiv_2609_38844
