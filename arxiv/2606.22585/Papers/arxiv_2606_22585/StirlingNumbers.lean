module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Lahcen Oussi, Matthias
   Schork, "Normal ordering in the $(p,q)$-deformed generalized Weyl algebra. I: Algebraic
   Framework and Combinatorial Identities", arXiv:2606.22585 (v3),
   https://arxiv.org/abs/2606.22585v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.QStirling
public import Mathlib.Combinatorics.Enumerative.Bell
public import Papers.arxiv_2606_22585.SpecialCases

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized $(p, q)$-Stirling Numbers, Bell Polynomials, and Source Counterexamples

This module formalizes generalized $(p, q)$-Stirling numbers of the second kind, $(p, q)$-Bell
polynomials, canonical bridges to $q$-Stirling, classical Stirling, and Bell numbers (including
Scherk's 1823 normal-ordering formula), PBW uniqueness of normal-ordering coefficients, and
concrete operator/polynomial counterexamples for source discrepancies in Toufik Mansour, Lahcen
Oussi, and Matthias Schork, *Normal ordering in the $(p,q)$-deformed generalized Weyl algebra. I:
Algebraic Framework and Combinatorial Identities* (`arXiv:2606.22585v3`).

## Main declarations

- `genPQStirling`: generalized $(p, q)$-Stirling numbers $\mathfrak{S}_{s; h}(n, k \mid p, q)$
  and their triangular recurrence, boundary values, diagonal $q^{\binom{n}{2}}$ evaluation, and
  homomorphism naturality.
- `IsPQGenWeylTriple.mul_Y_X_pow_eq_sum`, `genPQStirling_unique_s_zero`,
  `genPQStirling_unique_p_one`: normal ordering of $(Y X)^n$ in $A_{s; h \mid p, q}$ and PBW
  uniqueness of its coefficients.
- `pqStirlingSecond`, `pqStirlingSecond_one_left`, `pqStirlingSecond_one_one`,
  `mul_Y_X_pow_qWeyl`, `mul_Y_X_pow_classical`: $(p, q)$-Stirling numbers $S_{p, q}(n, k)$,
  canonical bridges to `QAnalogue.qStirlingSecond` and `Nat.stirlingSecond`, and Scherk's 1823
  normal-ordering identity.
- `genPQStirling_scale_h`, `genPQBellPoly`, `eval_genPQBellPoly_mul_h`,
  `eval_genPQBellPoly_eq_scale`, `eval_genPQBellPoly_classical`: $h$-scaling of generalized
  Stirling numbers and $(p, q)$-Bell polynomials $\mathfrak{B}^{(s; h)}_{n \mid p, q}(x)$, with
  evaluation at $(0, 1, 1, 1)$ recovering `Nat.bell`.
- `counterexample_example25_g2_one`, `counterexample_deriv_comp_vs_eval`,
  `counterexample_lemma29_pqBinom`, `counterexample_cor211_weyl`,
  `counterexample_jordan_xmyn2`, `counterexample_prop219_jordan`: genuine polynomial and
  operator-representation counterexamples documenting source discrepancies in Sections 2.1--2.3.

## Source correspondence (`TLM_Part_I_arXiv_v3.tex`, `arXiv:2606.22585v3`)

- Section 1:
  - Eq. `\label{Scherk}` and its $q$-analog: `mul_Y_X_pow_classical`, `mul_Y_X_pow_qWeyl`.
- Section 3.2:
  - Eqs. `\label{StirGen}` & `\label{Stirlingrecu}`: `genPQStirling`, `genPQStirling_succ_succ`,
    `IsPQGenWeylTriple.mul_Y_X_pow_eq_sum`, `genPQStirling_unique_s_zero`,
    `genPQStirling_unique_p_one`.
  - Example 3.6 (`\label{pqStirling}`, eqs. `\label{StirGenS0}` & `\label{pqStirlingRecu}`):
    `pqStirlingSecond`, `pqStirlingSecond_succ_succ`, `IsPQGenWeylTriple.mul_Y_X_pow_weyl`,
    `IsPQGenWeylTriple.mul_Y_X_pow_weyl_one`, `pqStirlingSecond_one_left`,
    `pqStirlingSecond_one_one`.
  - $h$-scaling and eqs. `\label{PQBellpol}` & `\label{Bellscale}`: `genPQStirling_scale_h`,
    `genPQBellPoly`, `comp_genPQBellPoly_C_mul_X`, `eval_genPQBellPoly_mul_h`,
    `eval_genPQBellPoly_eq_scale`, `eval_genPQBellPoly_classical`.

## Formalization notes

See `Papers/arxiv_2606_22585/README.md` (`## Formalization Notes`) for full details on:
- Example 2.5: `g_2(1; Y)` missing factor `f(Y)`, and pre-derivative vs
  post-derivative $q$-scaling (`gdPoly_two_X_one_two`, `counterexample_example25_g2_one`,
  `counterexample_deriv_comp_vs_eval`).
- Lemma 2.10, Corollary 2.13, eqs. `\label{xmynWeyl}`, and Proposition 2.19:
  `counterexample_lemma29_pqBinom`, `counterexample_cor211_weyl`, `counterexample_jordan_xmyn2`,
  `counterexample_prop219_jordan`.

## Implementation notes

`genPQStirling` and `pqStirlingSecond` (and `nat_bell_eq_sum_stirlingSecond`) remain defined
locally because `PaperLib.Combinatorics.Enumerative.PQStirling` (via `PQAnalogue.lean`) and
`PaperLib.Combinatorics.Enumerative.Twelvefold` (via `Stirling.lean`) currently fail to build
under Lean `v4.36.0` on `HEAD` and `PaperLib/` is add-only in this revisit.
-/

public section

namespace Papers.arxiv_2606_22585

open scoped BigOperators Polynomial

private lemma ite_true_of {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_false_of {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma eval_sum_finset {R ι : Type*} [CommSemiring R] (x : R) (s : Finset ι)
    (f : ι → R[X]) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private lemma coeff_sum_finset {R ι : Type*} [Semiring R] (k : ℕ) (s : Finset ι)
    (f : ι → R[X]) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

section GeneralizedPQStirling

section Semiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Generalized $(p, q)$-Stirling numbers $\mathfrak{S}_{s; h}(n, k \mid p, q)$ of the second kind
over a commutative semiring `R`, defined recursively by $\mathfrak{S}_{s; h}(0, 0 \mid p, q) = 1$,
$\mathfrak{S}_{s; h}(0, k + 1 \mid p, q) = \mathfrak{S}_{s; h}(n + 1, 0 \mid p, q) = 0$, and
$\mathfrak{S}_{s; h}(n + 1, k + 1 \mid p, q) = p^{n - k} q^{s (n - k) + k}
\mathfrak{S}_{s; h}(n, k \mid p, q) + h [s (n - (k + 1)) + (k + 1)]_{p, q}
\mathfrak{S}_{s; h}(n, k + 1 \mid p, q)$. -/
def genPQStirling (s : ℕ) (h p q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
      p ^ (n - k) * q ^ (s * (n - k) + k) * genPQStirling s h p q n k +
        h * pqInt p q (s * (n - (k + 1)) + (k + 1)) * genPQStirling s h p q n (k + 1)

/-- Explicit structural match unfolding of `genPQStirling`. -/
lemma genPQStirling_def (s : ℕ) (h p q : R) (n k : ℕ) :
    genPQStirling s h p q n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | n + 1, k + 1 =>
          p ^ (n - k) * q ^ (s * (n - k) + k) * genPQStirling s h p q n k +
            h * pqInt p q (s * (n - (k + 1)) + (k + 1)) * genPQStirling s h p q n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base evaluation $\mathfrak{S}_{s; h}(0, 0 \mid p, q) = 1$. -/
@[simp, grind =] lemma genPQStirling_zero_zero (s : ℕ) (h p q : R) :
    genPQStirling s h p q 0 0 = 1 := by rfl

/-- Boundary vanishing $\mathfrak{S}_{s; h}(0, k + 1 \mid p, q) = 0$. -/
@[simp, grind =] lemma genPQStirling_zero_succ (s : ℕ) (h p q : R) (k : ℕ) :
    genPQStirling s h p q 0 (k + 1) = 0 := by rfl

/-- Boundary vanishing $\mathfrak{S}_{s; h}(n + 1, 0 \mid p, q) = 0$. -/
@[simp, grind =] lemma genPQStirling_succ_zero (s : ℕ) (h p q : R) (n : ℕ) :
    genPQStirling s h p q (n + 1) 0 = 0 := by rfl

/-- Compatibility of the $k = 0$ boundary with the homogeneous recurrence term
$h [s n]_{p, q} \mathfrak{S}_{s; h}(n, 0 \mid p, q)$. -/
lemma genPQStirling_succ_zero_rec (s : ℕ) (h p q : R) (n : ℕ) :
    genPQStirling s h p q (n + 1) 0 =
      h * pqInt p q (s * n) * genPQStirling s h p q n 0 := by
  cases n <;> simp

/-- Triangular recurrence for $\mathfrak{S}_{s; h}(n + 1, k + 1 \mid p, q)$. -/
@[grind =] lemma genPQStirling_succ_succ (s : ℕ) (h p q : R) (n k : ℕ) :
    genPQStirling s h p q (n + 1) (k + 1) =
      p ^ (n - k) * q ^ (s * (n - k) + k) * genPQStirling s h p q n k +
        h * pqInt p q (s * (n - (k + 1)) + (k + 1)) * genPQStirling s h p q n (k + 1) := by rfl

/-- Upper-triangular vanishing $\mathfrak{S}_{s; h}(n, k \mid p, q) = 0$ for $n < k$. -/
@[simp low, grind =] lemma genPQStirling_eq_zero_of_lt (s : ℕ) (h p q : R) {n k : ℕ}
    (hlt : n < k) : genPQStirling s h p q n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact absurd hlt (Nat.lt_irrefl 0)
    | succ k => exact genPQStirling_zero_succ s h p q k
  | succ n ih =>
    cases k with
    | zero => exact absurd hlt (Nat.not_lt_zero _)
    | succ k =>
      have hnk : n < k := Nat.lt_of_succ_lt_succ hlt
      rw [genPQStirling_succ_succ, ih hnk, ih (Nat.lt_succ_of_lt hnk), mul_zero, mul_zero,
        add_zero]

/-- Diagonal evaluation $\mathfrak{S}_{s; h}(n, n \mid p, q) = q^{\binom{n}{2}}$. -/
@[grind =] lemma genPQStirling_self (s : ℕ) (h p q : R) (n : ℕ) :
    genPQStirling s h p q n n = q ^ (n.choose 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [genPQStirling_succ_succ, ih, genPQStirling_eq_zero_of_lt s h p q (Nat.lt_succ_self n),
      Nat.sub_self, pow_zero, one_mul, mul_zero, zero_add, mul_zero, add_zero, ← pow_add,
      Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- First-column evaluation $\mathfrak{S}_{s; h}(n + 1, 1 \mid p, q) =
h^n \prod_{j = 0}^{n - 1} [s j + 1]_{p, q}$. -/
lemma genPQStirling_succ_one (s : ℕ) (h p q : R) (n : ℕ) :
    genPQStirling s h p q (n + 1) 1 =
      h ^ n * ∏ j ∈ Finset.range n, pqInt p q (s * j + 1) := by
  induction n with
  | zero => simp [genPQStirling_self]
  | succ n ih =>
    rw [genPQStirling_succ_succ, genPQStirling_succ_zero, mul_zero, zero_add,
      Nat.add_sub_cancel, ih, Finset.prod_range_succ, pow_succ]
    ring

/-- Ring homomorphisms preserve `genPQStirling`. -/
lemma map_genPQStirling (f : R →+* S) (s : ℕ) (h p q : R) (n k : ℕ) :
    f (genPQStirling s h p q n k) = genPQStirling s (f h) (f p) (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [genPQStirling_succ_succ, ih, map_pqInt]

end Semiring

section NormalOrderingAndUniqueness

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private lemma smul_pqInt_Y_mul_pow (p q h : R) (s r : ℕ) (Y Z : A) :
    (h * pqInt p q r) • (Y * (Y ^ s * Y ^ (r - 1) * Z)) =
      (h * pqInt p q r) • (Y ^ (s + r) * Z) := by
  cases r with
  | zero => simp
  | succ m =>
    congr 1
    rw [Nat.add_sub_cancel, ← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_add,
      show s + 1 + m = s + (m + 1) by omega]

/-- Normal ordering of $(Y X)^n$ in any $(p, q)$-deformed generalized Weyl triple
`IsPQGenWeylTriple s h p q X Y Z`:
$(Y X)^n = \sum_{k = 0}^n \mathfrak{S}_{s; h}(n, k \mid p, q)\, Y^{s (n - k) + k} Z_p^{n - k} X^k$.
-/
theorem IsPQGenWeylTriple.mul_Y_X_pow_eq_sum {s : ℕ} {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple s h p q X Y Z) (n : ℕ) :
    (Y * X) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        genPQStirling s h p q n k • (Y ^ (s * (n - k) + k) * Z ^ (n - k) * X ^ k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, Finset.mul_sum]
    have hstep : ∀ k ∈ Finset.range (n + 1),
        (Y * X) * (genPQStirling s h p q n k • (Y ^ (s * (n - k) + k) * Z ^ (n - k) * X ^ k)) =
          (p ^ (n - k) * q ^ (s * (n - k) + k) * genPQStirling s h p q n k) •
            (Y ^ (s * (n + 1 - (k + 1)) + (k + 1)) * Z ^ (n + 1 - (k + 1)) * X ^ (k + 1)) +
          (h * pqInt p q (s * (n - k) + k) * genPQStirling s h p q n k) •
            (Y ^ (s * (n + 1 - k) + k) * Z ^ (n + 1 - k) * X ^ k) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      let r := s * (n - k) + k
      let u := n - k
      have hXZ : X * Z ^ u = p ^ u • (Z ^ u * X) := by
        simpa [pow_one, one_mul] using ht.X_pow_mul_Z_pow 1 u
      have hu1 : u + 1 = n + 1 - k := by omega
      have hsr : s + r = s * (n + 1 - k) + k := by
        change s + (s * u + k) = s * (n + 1 - k) + k
        rw [← hu1]; ring
      have hcore :
          (Y * X) * (Y ^ r * Z ^ u * X ^ k) =
            (p ^ u * q ^ r) • (Y ^ (r + 1) * Z ^ u * X ^ (k + 1)) +
              (h * pqInt p q r) • (Y ^ (s * (n + 1 - k) + k) * Z ^ (n + 1 - k) * X ^ k) := by
        calc
          (Y * X) * (Y ^ r * Z ^ u * X ^ k)
            = Y * (X * Y ^ r) * Z ^ u * X ^ k := by simp only [mul_assoc]
          _ = Y * (q ^ r • (Y ^ r * X) + (h * pqInt p q r) • (Y ^ s * Y ^ (r - 1) * Z)) *
                Z ^ u * X ^ k := by rw [ht.X_mul_Y_pow r]
          _ = q ^ r • ((Y * Y ^ r) * (X * Z ^ u) * X ^ k) +
                ((h * pqInt p q r) • (Y * (Y ^ s * Y ^ (r - 1) * Z))) * Z ^ u * X ^ k := by
                rw [mul_add, add_mul, add_mul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
                  mul_smul_comm]
                simp only [mul_assoc]
          _ = (p ^ u * q ^ r) • (Y ^ (r + 1) * Z ^ u * X ^ (k + 1)) +
                (h * pqInt p q r) • (Y ^ (s * (n + 1 - k) + k) * Z ^ (n + 1 - k) * X ^ k) := by
                rw [← pow_succ', hXZ, mul_smul_comm, smul_mul_assoc, smul_smul,
                  mul_comm (q ^ r) (p ^ u), ← mul_assoc (Y ^ (r + 1)) (Z ^ u) X,
                  mul_assoc (Y ^ (r + 1) * Z ^ u) X (X ^ k), ← pow_succ',
                  smul_pqInt_Y_mul_pow, smul_mul_assoc, smul_mul_assoc,
                  mul_assoc (Y ^ (s + r)) Z (Z ^ u), ← pow_succ', hu1, hsr]
      rw [mul_smul_comm, hcore, smul_add, smul_smul, smul_smul, Nat.add_sub_add_right]
      congr 2 <;> ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hshift :
        (∑ k ∈ Finset.range (n + 1),
          (h * pqInt p q (s * (n - k) + k) * genPQStirling s h p q n k) •
            (Y ^ (s * (n + 1 - k) + k) * Z ^ (n + 1 - k) * X ^ k)) =
        ∑ k ∈ Finset.range (n + 1),
          (h * pqInt p q (s * (n - (k + 1)) + (k + 1)) * genPQStirling s h p q n (k + 1)) •
            (Y ^ (s * (n + 1 - (k + 1)) + (k + 1)) * Z ^ (n + 1 - (k + 1)) * X ^ (k + 1)) := by
      rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n]
      have h0 : h * pqInt p q (s * (n - 0) + 0) * genPQStirling s h p q n 0 = 0 := by
        cases n <;> simp
      rw [h0, zero_smul, add_zero, genPQStirling_eq_zero_of_lt s h p q (Nat.lt_succ_self n),
        mul_zero, zero_smul, add_zero]
    rw [hshift, ← Finset.sum_add_distrib, Finset.sum_range_succ' _ (n + 1),
      genPQStirling_succ_zero, zero_smul, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← add_smul, ← genPQStirling_succ_succ]

/-- For $n \ge 1$, the $k = 0$ summand vanishes and normal ordering of $(Y X)^n$ ranges over
`Finset.Icc 1 n`. -/
theorem IsPQGenWeylTriple.mul_Y_X_pow_eq_sum_Icc {s : ℕ} {h p q : R} {X Y Z : A}
    (ht : IsPQGenWeylTriple s h p q X Y Z) {n : ℕ} (hn : 1 ≤ n) :
    (Y * X) ^ n =
      ∑ k ∈ Finset.Icc 1 n,
        genPQStirling s h p q n k • (Y ^ (s * (n - k) + k) * Z ^ (n - k) * X ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [ht.mul_Y_X_pow_eq_sum (m + 1), Finset.sum_range_succ', genPQStirling_succ_zero, zero_smul,
    add_zero]
  have hIcc : Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).map
      ⟨(· + 1), fun _ _ h ↦ Nat.succ.inj h⟩ := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
    exact ⟨fun _ ↦ ⟨x - 1, by omega, by change (x - 1) + 1 = x; omega⟩,
      fun ⟨k, _, hk⟩ ↦ by subst hk; change 1 ≤ k + 1 ∧ k + 1 ≤ m + 1; omega⟩
  rw [hIcc, Finset.sum_map]
  rfl

/-- PBW uniqueness of the normal-ordering coefficients of $(Y X)^n$ at $s = 0$: in the faithful
bivariate polynomial representation `(bivXOp p q h, bivYOp R, bivZOp p)` over an integral domain
`R` with $h \neq 0$ and $[m]_{p, q} \neq 0$ ($m > 0$), the coefficients of
$Y^k Z_p^{n - k} X^k$ are uniquely equal to `genPQStirling 0 h p q n k`. -/
theorem genPQStirling_unique_s_zero [IsDomain R] {h p q : R}
    (hh : h ≠ 0) (hpq : ∀ m : ℕ, 0 < m → pqInt p q m ≠ 0) {n : ℕ} {c : ℕ → R}
    (hc : (bivYOp R * bivXOp p q h) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        c k • (bivYOp R ^ k * bivZOp p ^ (n - k) * bivXOp p q h ^ k)) :
    ∀ k ≤ n, c k = genPQStirling 0 h p q n k := by
  have hstd := (isPQGenWeylTriple_bivOp p q h).mul_Y_X_pow_eq_sum n
  simp only [zero_mul, zero_add] at hstd
  have hli := (linearIndependent_bivOp_monomials hh hpq).comp
    (fun k : ℕ ↦ (k, n - k, k)) (fun _ _ hab ↦ congrArg Prod.fst hab)
  rw [linearIndependent_iff'] at hli
  have hsub : ∑ k ∈ Finset.range (n + 1),
      (c k - genPQStirling 0 h p q n k) •
        (bivYOp R ^ k * bivZOp p ^ (n - k) * bivXOp p q h ^ k) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← hc, ← hstd, sub_self]
  intro k hk
  exact sub_eq_zero.mp (hli (Finset.range (n + 1)) (fun i ↦ c i - genPQStirling 0 h p q n i)
    hsub k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

private lemma mulXOp_pow_apply (r : ℕ) (g : R[X]) :
    (mulXOp ^ r : Module.End R R[X]) g = Polynomial.X ^ r * g := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', mul_apply_eq_comp, mulXOp_apply, ih, pow_succ', mul_assoc]

private lemma qDerivShiftOp_zero_pow_X_pow (q h : R) (k m : ℕ) :
    (qDerivShiftOp 0 q h ^ k : Module.End R R[X]) (Polynomial.X ^ m) =
      if k ≤ m then
        (h ^ k * ∏ j ∈ Finset.range k, QAnalogue.qInt q (m - j)) • Polynomial.X ^ (m - k)
      else 0 := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, qDerivShiftOp_apply, pow_zero, one_mul,
      pqDeriv_X_pow, pqInt_one_left, ← Polynomial.smul_eq_C_mul, smul_smul, map_smul]
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, ih m]
      rcases le_or_gt k m with hkm | hlt
      · rw [ite_true_of hkm, ite_true_of (Nat.succ_le_succ hkm), smul_smul,
          Nat.succ_sub_succ_eq_sub, Finset.prod_range_succ' _ k, Nat.sub_zero, pow_succ]
        congr 1; simp only [Nat.succ_sub_succ_eq_sub]; ring
      · rw [ite_false_of (not_le.mpr hlt), smul_zero,
          ite_false_of (not_le.mpr (Nat.succ_lt_succ hlt))]

private lemma qDerivShiftOp_succ_pow_X_pow (t : ℕ) (q h : R) (k m : ℕ) :
    (qDerivShiftOp (t + 1) q h ^ k : Module.End R R[X]) (Polynomial.X ^ m) =
      (h ^ k * ∏ j ∈ Finset.range k, QAnalogue.qInt q (j * t + m)) •
        Polynomial.X ^ (m + k * t) := by
  have hstep (d : ℕ) : qDerivShiftOp (t + 1) q h (Polynomial.X ^ d) =
      (h * QAnalogue.qInt q d) • Polynomial.X ^ (d + t) := by
    rw [qDerivShiftOp_apply, pqDeriv_X_pow, pqInt_one_left,
      ← Polynomial.smul_eq_C_mul, mul_smul_comm, smul_smul, ← pow_add]
    cases d with
    | zero => simp
    | succ r => congr 2; omega
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hstep, smul_smul, Finset.prod_range_succ,
      pow_succ, show m + k * t + t = m + (k + 1) * t by ring, add_comm m (k * t)]
    congr 1; ring

private noncomputable def qShiftBasisPoly (q h : R) (t k : ℕ) : R[X] :=
  Polynomial.C (h ^ k) * ∏ j ∈ Finset.range k,
    (Polynomial.C (QAnalogue.qInt q (j * t)) + Polynomial.C (q ^ (j * t)) * Polynomial.X)

private lemma eval_qShiftBasisPoly_qInt (q h : R) (t k m : ℕ) :
    (qShiftBasisPoly q h t k).eval (QAnalogue.qInt q m) =
      h ^ k * ∏ j ∈ Finset.range k, QAnalogue.qInt q (j * t + m) := by
  simp only [qShiftBasisPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_add, Polynomial.eval_X]
  exact congrArg (h ^ k * ·) (Finset.prod_congr rfl fun j _ ↦ by
    simpa [pqInt_one_left] using (pqInt_add (1 : R) q (j * t) m).symm)

private lemma natDegree_and_coeff_qShiftBasisPoly (q h : R) (t k : ℕ) :
    (qShiftBasisPoly q h t k).natDegree ≤ k ∧
      (qShiftBasisPoly q h t k).coeff k = h ^ k * ∏ j ∈ Finset.range k, q ^ (j * t) := by
  induction k with
  | zero => simp [qShiftBasisPoly]
  | succ k ih =>
    have hrec : qShiftBasisPoly q h t (k + 1) =
        (Polynomial.C h * qShiftBasisPoly q h t k) *
          (Polynomial.C (QAnalogue.qInt q (k * t)) +
            Polynomial.C (q ^ (k * t)) * Polynomial.X) := by
      simp only [qShiftBasisPoly, pow_succ, Polynomial.C_mul, Finset.prod_range_succ]; ring
    rw [hrec]
    set g := Polynomial.C h * qShiftBasisPoly q h t k
    have hg_deg : g.natDegree ≤ k := (Polynomial.natDegree_C_mul_le h _).trans ih.1
    have hlin_deg : (Polynomial.C (QAnalogue.qInt q (k * t)) +
        Polynomial.C (q ^ (k * t)) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      rw [Polynomial.natDegree_C, zero_max, ← pow_one Polynomial.X,
        Polynomial.C_mul_X_pow_eq_monomial]
      exact Polynomial.natDegree_monomial_le (q ^ (k * t))
    refine ⟨(Polynomial.natDegree_mul_le).trans (Nat.add_le_add hg_deg hlin_deg), ?_⟩
    rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hg_deg), zero_mul, zero_add,
      ← mul_assoc g, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
      Polynomial.coeff_C_mul, ih.2, Finset.prod_range_succ, pow_succ]
    ring

/-- PBW uniqueness of the normal-ordering coefficients of $(Y X)^n$ at $p = 1$ for every
$s \in \mathbb{N}$: in the univariate $q$-derivative-shift representation
`(qDerivShiftOp s q h, mulXOp, 1)` on `R[X]` over an integral domain `R` with $h \neq 0$,
$q \neq 0$, and $[m]_q \neq 0$ ($m > 0$), the coefficients are uniquely equal to
`genPQStirling s h 1 q n k`. -/
theorem genPQStirling_unique_p_one [IsDomain R] (s : ℕ) {h q : R}
    (hh : h ≠ 0) (hq0 : q ≠ 0) (hq : ∀ m : ℕ, 0 < m → QAnalogue.qInt q m ≠ 0)
    {n : ℕ} {c : ℕ → R}
    (hc : (mulXOp * qDerivShiftOp s q h) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        c k • ((mulXOp ^ (s * (n - k) + k) : Module.End R R[X]) * qDerivShiftOp s q h ^ k)) :
    ∀ k ≤ n, c k = genPQStirling s h (1 : R) q n k := by
  classical
  have hstd := (isPQGenWeylTriple_qDerivShiftOp s q h).mul_Y_X_pow_eq_sum n
  simp only [one_pow, mul_one] at hstd
  let d : ℕ → R := fun k ↦ c k - genPQStirling s h (1 : R) q n k
  have hsum : ∑ k ∈ Finset.range (n + 1),
      d k • ((mulXOp ^ (s * (n - k) + k) : Module.End R R[X]) * qDerivShiftOp s q h ^ k) = 0 := by
    simp only [d, sub_smul, Finset.sum_sub_distrib, ← hc, ← hstd, sub_self]
  cases s with
  | zero =>
    intro k hk
    by_contra hdk
    let sNe := (Finset.range (n + 1)).filter (fun i ↦ d i ≠ 0)
    have hne : sNe.Nonempty :=
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
        sub_ne_zero.mpr hdk⟩⟩
    let k0 := sNe.min' hne
    have hk0_mem : k0 ∈ sNe := Finset.min'_mem sNe hne
    have hev : (∑ i ∈ Finset.range (n + 1),
        d i • ((mulXOp ^ (0 * (n - i) + i) : Module.End R R[X]) *
          qDerivShiftOp 0 q h ^ i)) (Polynomial.X ^ k0) = 0 := by rw [hsum]; rfl
    simp only [zero_mul, zero_add, LinearMap.sum_apply, LinearMap.smul_apply,
      mul_apply_eq_comp, qDerivShiftOp_zero_pow_X_pow] at hev
    rw [Finset.sum_eq_single k0 (fun i hi hik0 ↦ by
      rcases lt_trichotomy i k0 with hlt | rfl | hgt
      · have hdi : d i = 0 := by
          by_contra hdi0
          exact not_le.mpr hlt (Finset.min'_le sNe i (Finset.mem_filter.mpr ⟨hi, hdi0⟩))
        rw [hdi, zero_smul]
      · exact absurd rfl hik0
      · rw [ite_false_of (not_le.mpr hgt), map_zero, smul_zero])
      (fun hnot ↦ absurd (Finset.mem_filter.mp hk0_mem).1 hnot)] at hev
    rw [ite_true_of le_rfl, Nat.sub_self, pow_zero, map_smul, mulXOp_pow_apply, mul_one,
      smul_smul] at hev
    have hcoeff := congrArg (fun p : R[X] ↦ p.coeff k0) hev
    simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self,
      mul_one, Polynomial.coeff_zero] at hcoeff
    have hprod_ne : (∏ j ∈ Finset.range k0, QAnalogue.qInt q (k0 - j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦
        hq (k0 - j) (by have := Finset.mem_range.mp hj; omega)
    exact mul_ne_zero (Finset.mem_filter.mp hk0_mem).2
      (mul_ne_zero (pow_ne_zero k0 hh) hprod_ne) hcoeff
  | succ t =>
    let P : R[X] := ∑ k ∈ Finset.range (n + 1), d k • qShiftBasisPoly q h t k
    have hevalP (m : ℕ) : P.eval (QAnalogue.qInt q m) = 0 := by
      have hev : (∑ k ∈ Finset.range (n + 1),
          d k • ((mulXOp ^ ((t + 1) * (n - k) + k) : Module.End R R[X]) *
            qDerivShiftOp (t + 1) q h ^ k)) (Polynomial.X ^ m) = 0 := by rw [hsum]; rfl
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp,
        qDerivShiftOp_succ_pow_X_pow, map_smul, mulXOp_pow_apply, ← pow_add, smul_smul] at hev
      have hcongr :
          (∑ k ∈ Finset.range (n + 1),
            (d k * (h ^ k * ∏ j ∈ Finset.range k, QAnalogue.qInt q (j * t + m))) •
              (Polynomial.X : R[X]) ^ ((t + 1) * (n - k) + k + (m + k * t))) =
          (∑ k ∈ Finset.range (n + 1),
            d k * (qShiftBasisPoly q h t k).eval (QAnalogue.qInt q m)) •
              (Polynomial.X : R[X]) ^ (m + (t + 1) * n) := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hexp : (t + 1) * (n - k) + k + (m + k * t) = m + (t + 1) * n := by
          calc
            (t + 1) * (n - k) + k + (m + k * t) = t * (n - k + k) + (n - k + k) + m := by ring
            _ = m + (t + 1) * n := by rw [Nat.sub_add_cancel hkn]; ring
        rw [hexp, eval_qShiftBasisPoly_qInt]
      rw [hcongr] at hev
      have hcoeff := congrArg (fun p : R[X] ↦ p.coeff (m + (t + 1) * n)) hev
      simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self,
        mul_one, Polynomial.coeff_zero] at hcoeff
      dsimp only [P]; rw [eval_sum_finset]
      simpa [Polynomial.smul_eq_C_mul] using hcoeff
    have hlt_ne {a b : ℕ} (hab : a < b) : QAnalogue.qInt q a ≠ QAnalogue.qInt q b := by
      intro heq
      have hadd := pqInt_add (1 : R) q a (b - a)
      rw [Nat.add_sub_of_le (Nat.le_of_lt hab), pqInt_one_left, pqInt_one_left, pqInt_one_left,
        one_pow, one_mul] at hadd
      have h0 : q ^ a * QAnalogue.qInt q (b - a) = 0 := by
        have := congrArg (· - QAnalogue.qInt q a) hadd
        simpa [heq] using this.symm
      exact mul_ne_zero (pow_ne_zero a hq0) (hq (b - a) (by omega)) h0
    have hinj : Function.Injective (fun i : Fin (n + 1) ↦ QAnalogue.qInt q i.1) := fun i₁ i₂ h ↦ by
      rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
      · exact absurd h (hlt_ne hlt)
      · exact Fin.ext heq
      · exact absurd h.symm (hlt_ne hgt)
    have hP0 : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hinj
      (fun i ↦ hevalP i.1) <| by
        rw [Fintype.card_fin]
        refine Nat.lt_succ_of_le ((Polynomial.natDegree_sum_le _ _).trans
          (Finset.sup_le fun k hk ↦ (Polynomial.natDegree_smul_le (d k) _).trans
            ((natDegree_and_coeff_qShiftBasisPoly q h t k).1.trans
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))))
    intro k hk
    by_contra hdk
    let sNe := (Finset.range (n + 1)).filter (fun i ↦ d i ≠ 0)
    have hne : sNe.Nonempty :=
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
        sub_ne_zero.mpr hdk⟩⟩
    let km := sNe.max' hne
    have hkm_mem : km ∈ sNe := Finset.max'_mem sNe hne
    have hcoeffP : P.coeff km = 0 := by rw [hP0, Polynomial.coeff_zero]
    dsimp only [P] at hcoeffP
    rw [coeff_sum_finset] at hcoeffP
    simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul] at hcoeffP
    rw [Finset.sum_eq_single km] at hcoeffP
    · rw [(natDegree_and_coeff_qShiftBasisPoly q h t km).2] at hcoeffP
      exact mul_ne_zero (Finset.mem_filter.mp hkm_mem).2
        (mul_ne_zero (pow_ne_zero km hh)
          (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ hq0)) hcoeffP
    · intro i hi hikm
      rcases lt_trichotomy i km with hlt | rfl | hgt
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (natDegree_and_coeff_qShiftBasisPoly q h t i).1 hlt), mul_zero]
      · exact absurd rfl hikm
      · have hdi : d i = 0 := by
          by_contra hdi0
          exact not_le.mpr hgt (Finset.le_max' sNe i (Finset.mem_filter.mpr ⟨hi, hdi0⟩))
        rw [hdi, zero_mul]
    · exact fun hnot ↦ absurd (Finset.mem_filter.mp hkm_mem).1 hnot

end NormalOrderingAndUniqueness

end GeneralizedPQStirling

section PQStirlingAndScherk

section Semiring

variable {R : Type*} [CommSemiring R]

/-- The $(p, q)$-Stirling numbers of the second kind $S_{p, q}(n, k) =
\mathfrak{S}_{0; 1}(n, k \mid p, q)$. -/
def pqStirlingSecond (p q : R) (n k : ℕ) : R :=
  genPQStirling 0 1 p q n k

/-- Unfolding of `pqStirlingSecond` as `genPQStirling 0 1`. -/
lemma pqStirlingSecond_def (p q : R) (n k : ℕ) :
    pqStirlingSecond p q n k = genPQStirling 0 1 p q n k := by rfl

/-- Base evaluation $S_{p, q}(0, 0) = 1$. -/
@[simp, grind =] lemma pqStirlingSecond_zero_zero (p q : R) :
    pqStirlingSecond p q 0 0 = 1 := by rfl

/-- Boundary vanishing $S_{p, q}(0, k + 1) = 0$. -/
@[simp, grind =] lemma pqStirlingSecond_zero_succ (p q : R) (k : ℕ) :
    pqStirlingSecond p q 0 (k + 1) = 0 := by rfl

/-- Boundary vanishing $S_{p, q}(n + 1, 0) = 0$. -/
@[simp, grind =] lemma pqStirlingSecond_succ_zero (p q : R) (n : ℕ) :
    pqStirlingSecond p q (n + 1) 0 = 0 := by rfl

/-- Triangular recurrence $S_{p, q}(n + 1, k + 1) =
p^{n - k} q^k S_{p, q}(n, k) + [k + 1]_{p, q} S_{p, q}(n, k + 1)$. -/
@[grind =] lemma pqStirlingSecond_succ_succ (p q : R) (n k : ℕ) :
    pqStirlingSecond p q (n + 1) (k + 1) =
      p ^ (n - k) * q ^ k * pqStirlingSecond p q n k +
        pqInt p q (k + 1) * pqStirlingSecond p q n (k + 1) := by
  simp [pqStirlingSecond_def, genPQStirling_succ_succ]

/-- Upper-triangular vanishing $S_{p, q}(n, k) = 0$ for $n < k$. -/
@[simp low, grind =] lemma pqStirlingSecond_eq_zero_of_lt (p q : R) {n k : ℕ} (h : n < k) :
    pqStirlingSecond p q n k = 0 :=
  genPQStirling_eq_zero_of_lt 0 1 p q h

/-- Diagonal evaluation $S_{p, q}(n, n) = q^{\binom{n}{2}}$. -/
@[grind =] lemma pqStirlingSecond_self (p q : R) (n : ℕ) :
    pqStirlingSecond p q n n = q ^ (n.choose 2) :=
  genPQStirling_self 0 1 p q n

/-- First-column evaluation $S_{p, q}(n, 1) = 1$ for $n \ge 1$. -/
lemma pqStirlingSecond_one_right (p q : R) {n : ℕ} (hn : 1 ≤ n) :
    pqStirlingSecond p q n 1 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [pqStirlingSecond_def, genPQStirling_succ_one]

/-- Canonical bridge $S_{1, q}(n, k) = S_q(n, k)$ to `QAnalogue.qStirlingSecond`. -/
@[simp, grind =] theorem pqStirlingSecond_one_left (q : R) (n k : ℕ) :
    pqStirlingSecond (1 : R) q n k = QAnalogue.qStirlingSecond q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp [QAnalogue.qStirlingSecond_succ_zero]
    | succ k =>
      rw [pqStirlingSecond_succ_succ, ih k, ih (k + 1), one_pow, one_mul, pqInt_one_left,
        QAnalogue.qStirlingSecond_succ_succ]

/-- Canonical bridge $S_{1, 1}(n, k) = S(n, k)$ to `Nat.stirlingSecond`. -/
@[grind =] theorem pqStirlingSecond_one_one (n k : ℕ) :
    pqStirlingSecond (1 : R) 1 n k = (Nat.stirlingSecond n k : R) := by
  rw [pqStirlingSecond_one_left, QAnalogue.qStirlingSecond_one_left]

end Semiring

section WeylAndScherk

/-- Normal ordering of $(Y X)^n$ in the $(p, q)$-deformed Weyl algebra ($s = 0$):
$(Y X)^n = \sum_{k = 0}^n \mathfrak{S}_{0; h}(n, k \mid p, q)\, Y^k Z_p^{n - k} X^k$. -/
theorem IsPQGenWeylTriple.mul_Y_X_pow_weyl {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {h p q : R} {X Y Z : A} (ht : IsPQGenWeylTriple 0 h p q X Y Z) (n : ℕ) :
    (Y * X) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        genPQStirling 0 h p q n k • (Y ^ k * Z ^ (n - k) * X ^ k) := by
  simpa using ht.mul_Y_X_pow_eq_sum n

/-- Normal ordering of $(Y X)^n$ in $A_{0; 1 \mid p, q}$ expressed via `pqStirlingSecond`:
$(Y X)^n = \sum_{k = 0}^n S_{p, q}(n, k)\, Y^k Z_p^{n - k} X^k$. -/
theorem IsPQGenWeylTriple.mul_Y_X_pow_weyl_one {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {p q : R} {X Y Z : A} (ht : IsPQGenWeylTriple 0 (1 : R) p q X Y Z) (n : ℕ) :
    (Y * X) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        pqStirlingSecond p q n k • (Y ^ k * Z ^ (n - k) * X ^ k) := by
  simp_rw [pqStirlingSecond_def]
  exact ht.mul_Y_X_pow_weyl n

/-- Normal ordering of $(Y X)^n$ in the $q$-deformed Weyl algebra ($X Y - q Y X = 1$) for
$n \ge 1$ in terms of `QAnalogue.qStirlingSecond`. -/
theorem mul_Y_X_pow_qWeyl {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {q : R} {X Y : A}
    (hcomm : X * Y - q • (Y * X) = 1) {n : ℕ} (hn : 1 ≤ n) :
    (Y * X) ^ n =
      ∑ k ∈ Finset.Icc 1 n, QAnalogue.qStirlingSecond q n k • (Y ^ k * X ^ k) := by
  have ht : IsPQGenWeylTriple 0 (1 : R) (1 : R) q X Y (1 : A) := by
    rw [isPQGenWeylTriple_iff]; simp [hcomm]
  rw [ht.mul_Y_X_pow_eq_sum_Icc hn]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← pqStirlingSecond_def, pqStirlingSecond_one_left, zero_mul, zero_add, one_pow, mul_one]

/-- Scherk's 1823 normal-ordering identity: if $X Y - Y X = 1$ in a ring `A` and $n \ge 1$, then
$(Y X)^n = \sum_{k = 1}^n S(n, k)\, Y^k X^k$. -/
theorem mul_Y_X_pow_classical {A : Type*} [Ring A] {X Y : A}
    (hcomm : X * Y - Y * X = 1) {n : ℕ} (hn : 1 ≤ n) :
    (Y * X) ^ n =
      ∑ k ∈ Finset.Icc 1 n, Nat.stirlingSecond n k • (Y ^ k * X ^ k) := by
  have hcommZ : X * Y - (1 : ℤ) • (Y * X) = 1 := by simpa using hcomm
  rw [mul_Y_X_pow_qWeyl hcommZ hn]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [QAnalogue.qStirlingSecond_one_left, natCast_zsmul]

end WeylAndScherk

end PQStirlingAndScherk

section ScalingAndBellPolynomials

section Semiring

variable {R : Type*} [CommSemiring R]

/-- Homogeneous $h$-scaling of generalized $(p, q)$-Stirling numbers:
$\mathfrak{S}_{s; h}(n, k \mid p, q) = h^{n - k} \mathfrak{S}_{s; 1}(n, k \mid p, q)$. -/
theorem genPQStirling_scale_h (s : ℕ) (h p q : R) (n k : ℕ) :
    genPQStirling s h p q n k = h ^ (n - k) * genPQStirling s 1 p q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases le_or_gt k n with hkn | hlt
      · rw [genPQStirling_succ_succ, genPQStirling_succ_succ, ih k, ih (k + 1), one_mul,
          Nat.add_sub_add_right]
        rcases eq_or_lt_of_le hkn with rfl | hklt
        · rw [genPQStirling_eq_zero_of_lt s 1 p q (Nat.lt_succ_self k), mul_zero, mul_zero,
            mul_zero, add_zero, add_zero]; ring
        · rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ]; ring
      · have hlt' : n + 1 < k + 1 := Nat.succ_lt_succ hlt
        rw [genPQStirling_eq_zero_of_lt s h p q hlt',
          genPQStirling_eq_zero_of_lt s 1 p q hlt', mul_zero]

/-- Generalized $(p, q)$-Bell polynomial
$\mathfrak{B}^{(s; h)}_{n \mid p, q}(X) = \sum_{k = 0}^n \mathfrak{S}_{s; h}(n, k \mid p, q) X^k$
in `R[X]`. -/
noncomputable def genPQBellPoly (s : ℕ) (h p q : R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (genPQStirling s h p q n k)

/-- Explicit finite-sum unfolding of `genPQBellPoly`. -/
lemma genPQBellPoly_def (s : ℕ) (h p q : R) (n : ℕ) :
    genPQBellPoly s h p q n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (genPQStirling s h p q n k) := by rfl

/-- Base polynomial $\mathfrak{B}^{(s; h)}_{0 \mid p, q}(X) = 1$. -/
@[simp, grind =] lemma genPQBellPoly_zero (s : ℕ) (h p q : R) :
    genPQBellPoly s h p q 0 = 1 := by
  simp [genPQBellPoly_def]

/-- Coefficient extraction $(\mathfrak{B}^{(s; h)}_{n \mid p, q}).\mathrm{coeff}\, k =
\mathfrak{S}_{s; h}(n, k \mid p, q)$ for all $n, k \in \mathbb{N}$. -/
@[simp, grind =] lemma coeff_genPQBellPoly (s : ℕ) (h p q : R) (n k : ℕ) :
    (genPQBellPoly s h p q n).coeff k = genPQStirling s h p q n k := by
  rw [genPQBellPoly_def, coeff_sum_finset]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rcases le_or_gt k n with hkn | hlt
  · rw [Finset.sum_eq_single k (fun i _ hik ↦ ite_false_of (fun hki ↦ hik hki) _ _)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hnot)]
    simp
  · rw [genPQStirling_eq_zero_of_lt s h p q hlt]
    exact Finset.sum_eq_zero fun i hi ↦
      ite_false_of (by have := Finset.mem_range.mp hi; omega) _ _

/-- Pointwise evaluation of `genPQBellPoly`:
$\mathfrak{B}^{(s; h)}_{n \mid p, q}(x) = \sum_{k = 0}^n \mathfrak{S}_{s; h}(n, k \mid p, q) x^k$.
-/
@[simp, grind =] lemma eval_genPQBellPoly (s : ℕ) (h p q : R) (n : ℕ) (x : R) :
    (genPQBellPoly s h p q n).eval x =
      ∑ k ∈ Finset.range (n + 1), genPQStirling s h p q n k * x ^ k := by
  simp [genPQBellPoly_def, eval_sum_finset]

/-- Polynomial composition scaling
$\mathfrak{B}^{(s; h)}_{n \mid p, q}(h X) = h^n \mathfrak{B}^{(s; 1)}_{n \mid p, q}(X)$ over any
commutative semiring `R`. -/
theorem comp_genPQBellPoly_C_mul_X (s : ℕ) (h p q : R) (n : ℕ) :
    (genPQBellPoly s h p q n).comp (Polynomial.C h * Polynomial.X) =
      Polynomial.C (h ^ n) * genPQBellPoly s 1 p q n := by
  rw [genPQBellPoly_def, genPQBellPoly_def, Polynomial.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow,
    ← Polynomial.C_mul_X_pow_eq_monomial, genPQStirling_scale_h]
  simp only [← mul_assoc, ← Polynomial.C_mul]
  congr 2
  calc
    h ^ (n - k) * genPQStirling s 1 p q n k * h ^ k
      = (h ^ (n - k) * h ^ k) * genPQStirling s 1 p q n k := by ring
    _ = h ^ n * genPQStirling s 1 p q n k := by rw [← pow_add, Nat.sub_add_cancel hkn]

/-- Multiplicative evaluation scaling
$\mathfrak{B}^{(s; h)}_{n \mid p, q}(h x) = h^n \mathfrak{B}^{(s; 1)}_{n \mid p, q}(x)$ over any
commutative semiring `R`. -/
theorem eval_genPQBellPoly_mul_h (s : ℕ) (h p q : R) (n : ℕ) (x : R) :
    (genPQBellPoly s h p q n).eval (h * x) =
      h ^ n * (genPQBellPoly s 1 p q n).eval x := by
  have hev := congrArg (Polynomial.eval x) (comp_genPQBellPoly_C_mul_X s h p q n)
  simpa [Polynomial.eval_comp] using hev

private lemma sum_choose_mul_stirlingSecond (n k : ℕ) :
    ∑ j ∈ Finset.range (n + 1), n.choose j * j.stirlingSecond k =
      (n + 1).stirlingSecond (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [Nat.stirlingSecond_self]
    | succ k => simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : 1 < k + 1 + 1)]
  | succ n ih =>
    cases k with
    | zero =>
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.stirlingSecond_zero, mul_one,
        Nat.stirlingSecond_one_right]
      simp [Nat.stirlingSecond_succ_zero]
    | succ k =>
      rw [Finset.sum_range_succ', Nat.stirlingSecond_zero_succ, mul_zero, add_zero]
      have hsplit :
          ∑ j ∈ Finset.range (n + 1),
              (n + 1).choose (j + 1) * (j + 1).stirlingSecond (k + 1) =
            ∑ j ∈ Finset.range (n + 1), n.choose j * (j + 1).stirlingSecond (k + 1) +
            ∑ j ∈ Finset.range (n + 1),
              n.choose (j + 1) * (j + 1).stirlingSecond (k + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.choose_succ_succ]
        ring
      have hpart1 :
          ∑ j ∈ Finset.range (n + 1), n.choose j * (j + 1).stirlingSecond (k + 1) =
            (k + 1) * (n + 1).stirlingSecond (k + 2) + (n + 1).stirlingSecond (k + 1) := by
        have hexp :
            ∑ j ∈ Finset.range (n + 1), n.choose j * (j + 1).stirlingSecond (k + 1) =
              (k + 1) * ∑ j ∈ Finset.range (n + 1), n.choose j * j.stirlingSecond (k + 1) +
                ∑ j ∈ Finset.range (n + 1), n.choose j * j.stirlingSecond k := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Nat.stirlingSecond_succ_succ]
          ring
        rw [hexp, ih (k + 1), ih k]
      have hpart2 :
          ∑ j ∈ Finset.range (n + 1), n.choose (j + 1) * (j + 1).stirlingSecond (k + 1) =
            (n + 1).stirlingSecond (k + 2) := by
        have h0 : ∑ j ∈ Finset.range (n + 1),
            n.choose (j + 1) * (j + 1).stirlingSecond (k + 1) =
              ∑ j ∈ Finset.range (n + 1), n.choose j * j.stirlingSecond (k + 1) := by
          rw [Finset.sum_range_succ, Nat.choose_succ_self, zero_mul, add_zero,
            Finset.sum_range_succ' (fun j ↦ n.choose j * j.stirlingSecond (k + 1)),
            Nat.stirlingSecond_zero_succ, mul_zero, add_zero]
        rw [h0, ih (k + 1)]
      rw [hsplit, hpart1, hpart2]
      rw [Nat.stirlingSecond_succ_succ (n + 1) (k + 1)]
      ring

private lemma nat_bell_eq_sum_stirlingSecond (n : ℕ) :
    n.bell = ∑ k ∈ Finset.range (n + 1), n.stirlingSecond k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [Nat.bell_zero, Nat.stirlingSecond_zero]
    | succ n =>
      rw [Nat.bell_succ]
      have hIic : Finset.Iic n = Finset.range (n + 1) := by
        ext i; simp
      rw [hIic]
      have hih : ∀ i ∈ Finset.range (n + 1),
          n.choose i * (n - i).bell =
            ∑ k ∈ Finset.range (n + 1), n.choose i * (n - i).stirlingSecond k := by
        intro i hi
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [ih (n - i) (by omega), Finset.mul_sum]
        have hsub : Finset.range (n - i + 1) ⊆ Finset.range (n + 1) :=
          Finset.range_mono (by omega)
        refine Finset.sum_subset hsub fun k _ hnot ↦ ?_
        have hlt : n - i < k := by
          simp only [Finset.mem_range, not_lt] at hnot
          exact hnot
        rw [Nat.stirlingSecond_eq_zero_of_lt hlt, mul_zero]
      rw [Finset.sum_congr rfl hih, Finset.sum_comm]
      have hcol : ∀ k ∈ Finset.range (n + 1),
          ∑ i ∈ Finset.range (n + 1), n.choose i * (n - i).stirlingSecond k =
            (n + 1).stirlingSecond (k + 1) := by
        intro k _
        rw [← Finset.sum_range_reflect (fun i ↦ n.choose i * (n - i).stirlingSecond k) (n + 1)]
        have hrefl : ∑ i ∈ Finset.range (n + 1),
            n.choose (n + 1 - 1 - i) * (n - (n + 1 - 1 - i)).stirlingSecond k =
            ∑ j ∈ Finset.range (n + 1), n.choose j * j.stirlingSecond k := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [Nat.add_sub_cancel, Nat.sub_sub_self hjn, Nat.choose_symm hjn]
        rw [hrefl, sum_choose_mul_stirlingSecond]
      rw [Finset.sum_congr rfl hcol, Finset.sum_range_succ' (fun k ↦ (n + 1).stirlingSecond k),
        Nat.stirlingSecond_succ_zero, add_zero]

/-- Classical Bell-number specialization $\mathfrak{B}^{(0; 1)}_{n \mid 1, 1}(1) = B_n$ bridging
to `Nat.bell`. -/
theorem eval_genPQBellPoly_classical (n : ℕ) :
    (genPQBellPoly 0 (1 : R) 1 1 n).eval 1 = (Nat.bell n : R) := by
  rw [eval_genPQBellPoly, nat_bell_eq_sum_stirlingSecond, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [one_pow, mul_one, ← pqStirlingSecond_def, pqStirlingSecond_one_one]

end Semiring

section Field

/-- Field-division scaling identity
$\mathfrak{B}^{(s; h)}_{n \mid p, q}(x) = h^n \mathfrak{B}^{(s; 1)}_{n \mid p, q}(x / h)$ for
$h \neq 0$ over any field `K`. -/
theorem eval_genPQBellPoly_eq_scale {K : Type*} [Field K] {h p q : K} (hh : h ≠ 0)
    (s n : ℕ) (x : K) :
    (genPQBellPoly s h p q n).eval x =
      h ^ n * (genPQBellPoly s 1 p q n).eval (x / h) := by
  conv_lhs => rw [← mul_div_cancel₀ x hh]
  exact eval_genPQBellPoly_mul_h s h p q n (x / h)

end Field

end ScalingAndBellPolynomials

section SourceErrataCounterexamples

/-- For $f(Y) = Y$ and $(p, q) = (1, 2)$, every 2-part diagram $\lambda : \mathrm{Fin}\, 2 \to
\mathbb{N}$ gives the degree-1 polynomial $g_2(\lambda; Y) = 2^{\lambda_0 + \lambda_1} Y$. -/
lemma gdPoly_two_X_one_two (lam : Fin 2 → ℕ) :
    gdPoly (1 : ℚ) 2 Polynomial.X 2 lam =
      Polynomial.C ((2 : ℚ) ^ (lam 0 + lam 1)) * Polynomial.X := by
  have h := gdPoly_X_pow (p := (1 : ℚ)) (q := (2 : ℚ)) (s := 1) le_rfl 1 lam
  simpa [Fin.sum_univ_two] using h

/-- Counterexample showing that for $f(Y) = Y$ and $(p, q) = (1, 2)$, no 2-part indexing
$\lambda : \mathrm{Fin}\, 2 \to \mathbb{N}$ satisfies $g_2(\lambda; Y) = D_{p, q}(f(q Y))$ or
$g_2(\lambda; Y) = (D_{p, q} f)(q Y)$, because $g_2(\lambda; Y)$ has degree 1 and vanishes at
$0$ while both putative right-hand sides are nonzero constants ($2$ and $1$). -/
theorem counterexample_example25_g2_one (lam : Fin 2 → ℕ) :
    gdPoly (1 : ℚ) 2 Polynomial.X 2 lam ≠
        pqDeriv (1 : ℚ) 2 ((Polynomial.X : ℚ[X]).comp (Polynomial.C 2 * Polynomial.X)) ∧
      gdPoly (1 : ℚ) 2 Polynomial.X 2 lam ≠
        (pqDeriv (1 : ℚ) 2 (Polynomial.X : ℚ[X])).comp (Polynomial.C 2 * Polynomial.X) := by
  rw [gdPoly_two_X_one_two]
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h0 := congrArg (Polynomial.eval 0) heq
    rw [Polynomial.X_comp, ← Polynomial.smul_eq_C_mul (2 : ℚ), map_smul, pqDeriv_X,
      Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one] at h0
    norm_num at h0
  · have h0 := congrArg (Polynomial.eval 0) heq
    rw [pqDeriv_X, Polynomial.one_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one] at h0
    norm_num at h0

/-- Counterexample distinguishing pre-derivative composition $f(Y) D_{p, q}(f(q Y))$ from
post-derivative evaluation $f(Y) (D_{p, q} f)(q Y)$ in $g_2((1, 0); Y)$ at $f(Y) = Y^2$,
$(p, q) = (1, 2)$: the former equals $12 Y^3$ while the latter equals $6 Y^3$. -/
theorem counterexample_deriv_comp_vs_eval :
    gdPoly (1 : ℚ) 2 ((Polynomial.X : ℚ[X]) ^ 2) 2 ![1, 0] =
        (Polynomial.X : ℚ[X]) ^ 2 *
          pqDeriv (1 : ℚ) 2
            (((Polynomial.X : ℚ[X]) ^ 2).comp (Polynomial.C 2 * Polynomial.X)) ∧
      gdPoly (1 : ℚ) 2 ((Polynomial.X : ℚ[X]) ^ 2) 2 ![1, 0] ≠
        (Polynomial.X : ℚ[X]) ^ 2 *
          (pqDeriv (1 : ℚ) 2 ((Polynomial.X : ℚ[X]) ^ 2)).comp
            (Polynomial.C 2 * Polynomial.X) := by
  refine ⟨gdPoly_two_oneZero (1 : ℚ) 2 (Polynomial.X ^ 2), fun heq ↦ ?_⟩
  rw [gdPoly_two_oneZero, Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow,
    ← Polynomial.smul_eq_C_mul ((2 : ℚ) ^ 2), map_smul, pqDeriv_X_pow, pqInt_two,
    Polynomial.smul_eq_C_mul] at heq
  have hev := congrArg (Polynomial.eval 1) heq
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hev
  norm_num at hev

/-- Counterexample at $(p, q, s, m, k) = (2, 3, 2, 2, 1)$ showing that the partition generating
sum $\sum_{\lambda \in \mathcal{I}_{1, 1}} p^{|\lambda|} q^{(s - 1) |\lambda|}$ equals
$1 + p q = 7$, whereas the homogeneous twin-basic binomial $\binom{2}{1}_{2, 3}$ equals
$p + q = 5$. -/
theorem counterexample_lemma29_pqBinom :
    (∑ lam : BoxPart (2 - 1) 1,
        (2 : ℚ) ^ lam.1.card * (3 : ℚ) ^ ((2 - 1) * lam.1.card)) = 7 ∧
      pqBinom (2 : ℚ) ((3 : ℚ) ^ (2 - 1)) 2 1 = 5 ∧
      (∑ lam : BoxPart (2 - 1) 1,
        (2 : ℚ) ^ lam.1.card * (3 : ℚ) ^ ((2 - 1) * lam.1.card)) ≠
        pqBinom (2 : ℚ) ((3 : ℚ) ^ (2 - 1)) 2 1 := by
  have hL : (∑ lam : BoxPart (2 - 1) 1,
      (2 : ℚ) ^ lam.1.card * (3 : ℚ) ^ ((2 - 1) * lam.1.card)) = 7 := by
    rw [sum_boxPart_pow_mul_pow (2 : ℚ) (3 : ℚ) 2 (by decide), ← pqBinom_one_left,
      pqBinom_one_right, pqInt_two]; norm_num
  have hR : pqBinom (2 : ℚ) ((3 : ℚ) ^ (2 - 1)) 2 1 = 5 := by
    rw [pqBinom_one_right, pqInt_two]; norm_num
  exact ⟨hL, hR, by rw [hL, hR]; norm_num⟩

/-- Counterexample in the faithful operator representation `isPQGenWeylTriple_bivOp 2 3 1` of
$A_{0; 1 \mid 2, 3}$ showing that replacing the single-base Gaussian binomial
$\binom{2}{k}_{p q^{-1}}$ by the homogeneous twin-basic binomial $\binom{2}{k}_{p, q^{-1}}$ in
the normal ordering of $X^2 Y$ fails: on $x_0$, $X^2 Y$ produces $5 x_1^2$ while the homogeneous
binomial sum produces $7 x_1^2$. -/
theorem counterexample_cor211_weyl :
    bivXOp (2 : ℚ) 3 1 ^ 2 * bivYOp ℚ ≠
      ∑ k ∈ Finset.range 3,
        ((1 : ℚ) ^ k * (3 : ℚ) ^ (2 - k) * pqBinom (2 : ℚ) (3⁻¹ : ℚ) 2 k *
          pqStepProd (2 : ℚ) 3 0 1 k) •
          (bivYOp ℚ ^ (1 - k) * bivZOp (2 : ℚ) ^ k * bivXOp (2 : ℚ) 3 1 ^ (2 - k)) := by
  intro heq
  let v : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.monomial (Finsupp.single 0 (0 + 1) + Finsupp.single 1 0) 1
  have hv := congrArg (fun F : Module.End ℚ (MvPolynomial (Fin 2) ℚ) ↦
    (F v).coeff (Finsupp.single 0 0 + Finsupp.single 1 2)) heq
  have hL : ((bivXOp (2 : ℚ) 3 1 ^ 2 * bivYOp ℚ) v).coeff
      (Finsupp.single 0 0 + Finsupp.single 1 2) = 5 := by
    dsimp only [v]
    rw [sq, mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp, bivYOp_monomial,
      bivXOp_monomial_succ, bivXOp_monomial_succ, MvPolynomial.coeff_monomial,
      ite_true_of rfl, pqInt_two, pqInt_one]; norm_num
  have hk0 : (bivYOp ℚ ^ (1 - 0) * bivZOp (2 : ℚ) ^ 0 * bivXOp (2 : ℚ) 3 1 ^ (2 - 0)) v = 0 := by
    dsimp only [v]
    rw [Nat.sub_zero, pow_one, pow_zero, mul_one, sq, mul_apply_eq_comp,
      mul_apply_eq_comp, bivXOp_monomial_succ, bivXOp_monomial_zero, map_zero]
  have hk1 : (((bivYOp ℚ ^ (1 - 1) * bivZOp (2 : ℚ) ^ 1 *
      bivXOp (2 : ℚ) 3 1 ^ (2 - 1)) v)).coeff
      (Finsupp.single 0 0 + Finsupp.single 1 2) = 1 := by
    dsimp only [v]
    rw [Nat.sub_self, pow_zero, one_mul, pow_one, show (2 - 1 : ℕ) = 1 by rfl, pow_one,
      mul_apply_eq_comp, bivXOp_monomial_succ, bivZOp_monomial, MvPolynomial.coeff_monomial,
      ite_true_of rfl, pqInt_one]; norm_num
  have hk2 : pqStepProd (2 : ℚ) 3 0 1 2 = 0 := by rw [pqStepProd_zero]; simp
  rw [hL, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hk2, mul_zero,
    zero_smul, add_zero, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hk0,
    smul_zero, zero_add, MvPolynomial.coeff_smul, hk1, smul_eq_mul, pqBinom_one_right,
    pqInt_two, pqStepProd_one_right, pqInt_one] at hv
  norm_num at hv

/-- Counterexample in the bivariate operator representation
`isPQGenWeylTriple_truncBivOp 2 (-1 : ℚ) 3 1` of the $(p, q)$-deformed Jordan plane
$A_{2; 1 \mid -1, 3}$ (satisfying $p^2 = 1$) showing that replacing
$[k]_{p, q}! \binom{m}{k}_{p q}$ by $\frac{[m]_{p, q}!}{[m - k]_{p, q}!}$ (or
$\binom{m}{k}_{p, q}$) in the normal ordering of $X^2 Y$ fails: on $(1, 0)$,
$Y^2 Z_{-1} X$ contributes $-1$ at $x_0^2 x_1$ and the true second component of $X^2 Y$ has
coefficient $6$ at $x_0^2 x_1$, whereas both twin-basic formulas give $-6$. -/
theorem counterexample_jordan_xmyn2 :
    truncBivXOp 2 (-1 : ℚ) 3 1 ^ 2 * truncBivYOp ℚ ≠
        ∑ k ∈ Finset.range 3,
          ((1 : ℚ) ^ k * (3 : ℚ) ^ (2 - k) * pqBinom (-1 : ℚ) 3 (1 + k - 1) k *
            (pqFactorial (-1 : ℚ) 3 2 / pqFactorial (-1 : ℚ) 3 (2 - k))) •
            (truncBivYOp ℚ ^ (1 + k) * truncBivZOp (-1 : ℚ) ^ k *
              truncBivXOp 2 (-1 : ℚ) 3 1 ^ (2 - k)) ∧
      truncBivXOp 2 (-1 : ℚ) 3 1 ^ 2 * truncBivYOp ℚ ≠
        ∑ k ∈ Finset.range 3,
          ((1 : ℚ) ^ k * (3 : ℚ) ^ (2 - k) * pqBinom (-1 : ℚ) 3 2 k *
            pqStepProd (-1 : ℚ) 3 2 1 k) •
            (truncBivYOp ℚ ^ (1 + k) * truncBivZOp (-1 : ℚ) ^ k *
              truncBivXOp 2 (-1 : ℚ) 3 1 ^ (2 - k)) := by
  have ht := isPQGenWeylTriple_truncBivOp 2 (-1 : ℚ) 3 1
  have ht1 := isPQGenWeylTriple_truncBivOp 1 (-1 : ℚ) 1 1
  have hov0 : truncBivYOp ℚ * truncBivZOp (-1 : ℚ) ^ 2 = 0 := by
    simpa [pow_one] using (smul_eq_zero.mp ht1.overlap_zero).resolve_left (by norm_num)
  have hYZ2 : truncBivYOp ℚ ^ (1 + 2) * truncBivZOp (-1 : ℚ) ^ 2 *
      truncBivXOp 2 (-1 : ℚ) 3 1 ^ (2 - 2) = 0 := by
    rw [Nat.sub_self, pow_zero, mul_one, show (1 + 2 : ℕ) = 2 + 1 by rfl, pow_succ, mul_assoc,
      hov0, mul_zero]
  have hk0_snd : ((truncBivYOp ℚ ^ (1 + 0) * truncBivZOp (-1 : ℚ) ^ 0 *
      truncBivXOp 2 (-1 : ℚ) 3 1 ^ (2 - 0)) (1, 0)).2 = 0 := by
    rw [Nat.add_zero, pow_zero, mul_one, Nat.sub_zero,
      truncBivOp_Y_pow_X_pow_apply 2 (-1 : ℚ) 3 1 1 2]
  have hk1_snd : (((truncBivYOp ℚ ^ (1 + 1) * truncBivZOp (-1 : ℚ) ^ 1 *
      truncBivXOp 2 (-1 : ℚ) 3 1 ^ (2 - 1)) (1, 0)).2).coeff
      (Finsupp.single 0 2 + Finsupp.single 1 1) = -1 := by
    rw [show (1 + 1 : ℕ) = 2 by rfl, pow_one (truncBivZOp (-1 : ℚ)),
      show (2 - 1 : ℕ) = 1 by rfl, truncBivOp_Y_pow_Z_X_pow_apply 2 (-1 : ℚ) 3 1 2 1,
      MvPolynomial.coeff_monomial, ite_true_of rfl, pow_one]
  have hsum3 (g : ℕ → ℚ) : (((∑ k ∈ Finset.range 3, g k •
      (truncBivYOp ℚ ^ (1 + k) * truncBivZOp (-1 : ℚ) ^ k *
        truncBivXOp 2 (-1 : ℚ) 3 1 ^ (2 - k))) (1, 0)).2).coeff
      (Finsupp.single 0 2 + Finsupp.single 1 1) = g 1 * (-1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hYZ2, smul_zero,
      add_zero, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, Prod.snd_add,
      Prod.smul_snd, Prod.smul_snd, hk0_snd, smul_zero, zero_add, MvPolynomial.coeff_smul,
      hk1_snd, smul_eq_mul]
  have hL : (((truncBivXOp 2 (-1 : ℚ) 3 1 ^ 2 * truncBivYOp ℚ) (1, 0)).2).coeff
      (Finsupp.single 0 2 + Finsupp.single 1 1) = 6 := by
    have hj := ht.X_pow_mul_Y_pow_jordan 2 1
    rw [pow_one] at hj
    rw [hj, hsum3, ← pqBinom_one_left, pqBinom_one_right, pqInt_two, pqStepProd_one_right,
      pqInt_one]
    norm_num
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hv := congrArg (fun F ↦ ((F (1, 0)).2).coeff (Finsupp.single 0 2 + Finsupp.single 1 1))
      heq
    rw [hL, hsum3, Nat.add_sub_cancel, pqBinom_self, pqFactorial_succ, pqFactorial_succ,
      pqFactorial_zero, pqInt_one, pqInt_two] at hv
    norm_num at hv
  · have hv := congrArg (fun F ↦ ((F (1, 0)).2).coeff (Finsupp.single 0 2 + Finsupp.single 1 1))
      heq
    rw [hL, hsum3, pqBinom_one_right, pqInt_two, pqStepProd_one_right, pqInt_one] at hv
    norm_num at hv

/-- Counterexample to the twin-basic factorial-quotient structure constants $\mathscr{E}_{p, q, h}$
in the $(p, q)$-deformed Jordan plane $A_{2; 1 \mid -1, 3}$ (satisfying $p^2 = 1$) at
$(r_1, r_2, s_1, s_2, t_1, t_2) = (1, 0, 0, 0, 0, 2)$, where the true coefficient at $x_0^2 x_1$
is $6$ while the Proposition 2.19 formula gives $-6$. -/
theorem counterexample_prop219_jordan :
    (truncBivYOp ℚ ^ 0 * truncBivZOp (-1 : ℚ) ^ 0 * truncBivXOp 2 (-1 : ℚ) 3 1 ^ 2) *
        (truncBivYOp ℚ ^ 1 * truncBivZOp (-1 : ℚ) ^ 0 * truncBivXOp 2 (-1 : ℚ) 3 1 ^ 0) ≠
      ∑ k ∈ Finset.range (2 + 1),
        ((1 : ℚ) ^ k * (-1 : ℚ) ^ (0 * 1 + 0 * 2 + k * 0 - k * 0) * (3 : ℚ) ^ (1 * (2 - k)) *
          pqBinom (-1 : ℚ) 3 (1 + k - 1) k *
          (pqFactorial (-1 : ℚ) 3 2 / pqFactorial (-1 : ℚ) 3 (2 - k))) •
          (truncBivYOp ℚ ^ (0 + 1 + k) * truncBivZOp (-1 : ℚ) ^ (0 + 0 + k) *
            truncBivXOp 2 (-1 : ℚ) 3 1 ^ (2 + 0 - k)) := by
  simpa using counterexample_jordan_xmyn2.1

end SourceErrataCounterexamples

end Papers.arxiv_2606_22585
