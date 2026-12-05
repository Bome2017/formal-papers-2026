module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neranga Fernando, Bhitali Kousik, "A
   further study of polynomial $g_{n,q}$ over finite fields", arXiv:2606.01037 (v1),
   https://arxiv.org/abs/2606.01037. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Multiplicity
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Foundational Definitions, Waring's Formula, and Shift Identities for $g_{n,q}$

This module formalizes the core univariate definitions, functional equation, Waring expansion,
trace polynomial $S_k$, and $q$-power shift identities from Section 1 and Section 2 (up to
Proposition 2.1) of Neranga Fernando and Bhitali Kousik, *A further study of polynomial $g_{n,q}$
over finite fields* (`arXiv:2606.01037v1`):

1. **The Hou polynomial $g_{n,q}$ (`houPoly`)**: defined over any commutative ring $R$ by the
   characteristic-free recurrence $g_{n,q} = 0$ for $n < q - 1$, $g_{q-1,q} = -1$, and
   $g_{n,q} = X g_{n-q,q} + g_{n-q+1,q}$ for $n \ge q$ ($q \ge 2$), with ring-homomorphism
   covariance `map_houPoly`.
2. **Waring's explicit formula (`waringHouCoeff`, `waringHouPolyInt`, `houPoly_eq_sum_waring`)**:
   proves exactness of the integer coefficient $\frac{n}{l} \binom{l}{n - l(q-1)}$, establishes
   the $\mathbb{Z}[X]$ recurrence for Waring's sum, and deduces Eq. (1.2) whenever
   $(q : R) = 0$ and $n \ge 1$.
3. **Defining functional equation and uniqueness (`sum_X_add_C_pow_eq_houPoly_comp`,
   `existsUnique_poly_comp_X_pow_sub_X_eq`)**: proves $\sum_{a \in K} (X + a)^n =
   g_{n,q}(X^q - X)$ over any finite field $K$ of cardinality $q$ together with uniqueness of
   $g_{n,q}$ (Eq. (1.1)).
4. **Desirable triples (`IsDesirable`)** and **the trace polynomial $S_k$ (`traceSumPoly`)**,
   bridging $S_e(x)$ to $\mathrm{Tr}_{L/K}(x)$ over finite-field extensions.
5. **Proposition 2.1 (`houPoly_add_pow`)** and **iterated binomial and
   elementary-symmetric shift expansions (`houPoly_add_mul_pow`, `houPoly_add_list_pow`)**.

## Main declarations

- `Papers.arxiv_2606_01037.houPoly`, `Papers.arxiv_2606_01037.map_houPoly`
- `Papers.arxiv_2606_01037.waringHouCoeff`, `Papers.arxiv_2606_01037.waringHouPolyInt`,
  `Papers.arxiv_2606_01037.houPoly_eq_sum_waring`
- `Papers.arxiv_2606_01037.sum_X_add_C_pow_eq_houPoly_comp`,
  `Papers.arxiv_2606_01037.existsUnique_poly_comp_X_pow_sub_X_eq`
- `Papers.arxiv_2606_01037.IsDesirable`, `Papers.arxiv_2606_01037.traceSumPoly`,
  `Papers.arxiv_2606_01037.eval_traceSumPoly_finrank`
- `Papers.arxiv_2606_01037.houPoly_add_pow`, `Papers.arxiv_2606_01037.houPoly_add_mul_pow`,
  `Papers.arxiv_2606_01037.houPoly_add_list_pow`

## Source correspondence

- `draftMay31.tex` (`arXiv:2606.01037v1`):
  - Section 1, Eq. (1.1) (lines 73–76): `houPoly`,
    `sum_X_add_C_pow_eq_houPoly_comp`, `existsUnique_poly_comp_X_pow_sub_X_eq`,
    `existsUnique_zmod_poly_comp_X_pow_sub_X_eq`.
  - Section 1, Eq. (1.2) (lines 77–80): `waringHouCoeff`, `waringHouPolyInt`,
    `map_waringHouPolyInt_eq_houPoly`, `houPoly_eq_sum_waring`, `houPoly_eq_sum_waring_of_charP`.
  - Section 1, Definition of desirable triple (line 82): `IsDesirable`, `isDesirable_def`,
    `isDesirable_iff`.
  - Section 2, Definition of $S_k$ (lines 119–120): `traceSumPoly`,
    `eval_traceSumPoly_finrank`.
  - Section 2, Proposition 2.1 (lines 123–125): `houPoly_add_pow`,
    `houPoly_add_mul_pow`, `houPoly_add_list_pow`.

## Formalization notes

None (in Eq. (1.2), $n \ge 1$ avoids the $l = 0$ denominator when $n = 0$, while
$g_{0,q} = 0$ in characteristic $p$ dividing $q$).
-/

@[expose] public section

namespace Papers.arxiv_2606_01037

open Finset Polynomial

/-! ### 1. Univariate Hou Polynomial $g_{n,q}$ -/

section HouPoly

/-- The univariate polynomial $g_{n,q}(X) \in R[X]$ over a commutative ring $R$, defined by the
recurrence $g_{n,q} = 0$ for $n < q - 1$, $g_{q-1,q} = -1$, and
$g_{n,q} = X g_{n-q,q} + g_{n-q+1,q}$ for $n \ge q$ ($q \ge 2$). -/
noncomputable def houPoly (R : Type*) [CommRing R] (q : ℕ) : ℕ → R[X]
  | n =>
    if _ : n + 1 < q then 0
    else if _ : n + 1 = q then -1
    else if _ : 2 ≤ q then X * houPoly R q (n - q) + houPoly R q (n - q + 1)
    else 0
  termination_by n => n
  decreasing_by
    all_goals omega

/-- Unfolding equation for `houPoly`. -/
theorem houPoly_def (R : Type*) [CommRing R] (q n : ℕ) :
    houPoly R q n =
      if n + 1 < q then 0
      else if n + 1 = q then -1
      else if 2 ≤ q then X * houPoly R q (n - q) + houPoly R q (n - q + 1)
      else 0 := by
  rw [houPoly]
  split_ifs <;> rfl

@[simp]
theorem houPoly_of_lt {R : Type*} [CommRing R] {q n : ℕ} (h : n + 1 < q) :
    houPoly R q n = 0 := by
  rw [houPoly_def, ite_eq_left h]

@[simp]
theorem houPoly_pred {R : Type*} [CommRing R] {q : ℕ} (hq : 1 ≤ q) :
    houPoly R q (q - 1) = -1 := by
  have h1 : ¬ (q - 1 + 1 < q) := by omega
  have h2 : q - 1 + 1 = q := by omega
  rw [houPoly_def, ite_eq_right h1, ite_eq_left h2]

@[simp]
theorem houPoly_of_ge {R : Type*} [CommRing R] {q n : ℕ} (hq : 2 ≤ q) (hn : q ≤ n) :
    houPoly R q n = X * houPoly R q (n - q) + houPoly R q (n - q + 1) := by
  have h1 : ¬ (n + 1 < q) := by omega
  have h2 : ¬ (n + 1 = q) := by omega
  rw [houPoly_def, ite_eq_right h1, ite_eq_right h2, ite_eq_left hq]

/-- For $q \ge 2$, $g_{0,q} = 0$. -/
theorem houPoly_zero (R : Type*) [CommRing R] {q : ℕ} (hq : 2 ≤ q) :
    houPoly R q 0 = 0 :=
  houPoly_of_lt (by omega)

/-- Additive-index form of the defining recurrence for `houPoly` ($q \ge 2$). -/
theorem houPoly_add_self (R : Type*) [CommRing R] {q : ℕ} (hq : 2 ≤ q) (l : ℕ) :
    houPoly R q (l + q) = X * houPoly R q l + houPoly R q (l + 1) := by
  rw [houPoly_of_ge hq (by omega), Nat.add_sub_cancel]

/-- For $k + 2 < q$, $g_{q + k, q} = 0$. -/
theorem houPoly_add_of_lt (R : Type*) [CommRing R] {q k : ℕ} (hk : k + 2 < q) :
    houPoly R q (q + k) = 0 := by
  rw [add_comm, houPoly_add_self R (by omega), houPoly_of_lt (by omega),
    houPoly_of_lt (by omega), mul_zero, add_zero]

/-- For $q \ge 3$, $g_{q,q} = 0$. -/
theorem houPoly_self_of_three_le (R : Type*) [CommRing R] {q : ℕ} (hq : 3 ≤ q) :
    houPoly R q q = 0 := by
  simpa using houPoly_add_of_lt R (q := q) (k := 0) (by omega)

/-- For $q \ge 2$, $g_{2q - 2, q} = -1$. -/
theorem houPoly_two_mul_sub_two (R : Type*) [CommRing R] {q : ℕ} (hq : 2 ≤ q) :
    houPoly R q (2 * q - 2) = -1 := by
  rw [show 2 * q - 2 = (q - 2) + q by omega, houPoly_add_self R hq,
    houPoly_of_lt (by omega), show q - 2 + 1 = q - 1 by omega,
    houPoly_pred (by omega), mul_zero, zero_add]

/-- In characteristic $2$, $g_{q - 1, q} = 1$ for every $q \ge 1$. -/
theorem houPoly_pred_of_charTwo (R : Type*) [CommRing R] [CharP R 2] {q : ℕ} (hq : 1 ≤ q) :
    houPoly R q (q - 1) = 1 := by
  rw [houPoly_pred hq]
  have h2 : (2 : R[X]) = 0 := by
    rw [← Nat.cast_ofNat, ← C_eq_natCast, (CharP.cast_eq_zero_iff R 2 2).mpr dvd_rfl, map_zero]
  linear_combination -h2

/-- `houPoly` commutes with any ring homomorphism $R \to+* S$. -/
theorem map_houPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q n : ℕ) :
    (houPoly R q n).map f = houPoly S q n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [houPoly_def R q n, houPoly_def S q n]
    split_ifs with h1 h2 hq
    · exact Polynomial.map_zero f
    · simp
    · simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X]
      rw [ih (n - q) (by omega), ih (n - q + 1) (by omega)]
    · exact Polynomial.map_zero f

end HouPoly

/-! ### 2. Waring's Explicit Formula (`Eq. (1.2)`) -/

section WaringFormula

/-- Integer coefficient $\frac{n}{l} \binom{l}{n - l(q - 1)}$ appearing in Waring's formula for
$g_{n,q}$, written division-free via Pascal absorption
$n \binom{l}{\beta} = l \bigl((q - 1) \binom{l}{\beta} + \binom{l - 1}{\beta - 1}\bigr)$ for
$\beta = n - l(q - 1) \ge 1$. -/
def waringHouCoeff (q n l : ℕ) : ℕ :=
  if l = 0 then 0
  else if n < l * (q - 1) then 0
  else if n = l * (q - 1) then q - 1
  else (q - 1) * l.choose (n - l * (q - 1)) + (l - 1).choose (n - l * (q - 1) - 1)

/-- Definitional unfolding of `waringHouCoeff`. -/
theorem waringHouCoeff_def (q n l : ℕ) :
    waringHouCoeff q n l =
      if l = 0 then 0
      else if n < l * (q - 1) then 0
      else if n = l * (q - 1) then q - 1
      else (q - 1) * l.choose (n - l * (q - 1)) + (l - 1).choose (n - l * (q - 1) - 1) :=
  rfl

private lemma waringHouCoeff_eq_zero_of_lt {q n l : ℕ} (h : n < l * (q - 1)) :
    waringHouCoeff q n l = 0 := by
  rw [waringHouCoeff_def]
  split_ifs <;> omega

private lemma waringHouCoeff_eq_zero_of_gt {q n l : ℕ} (hq : 1 ≤ q) (h : l * q < n) :
    waringHouCoeff q n l = 0 := by
  by_cases hl : l = 0
  · simp [waringHouCoeff_def, hl]
  · have hgt : l * (q - 1) + l < n := by
      have hmul : l * q = l * (q - 1) + l := by
        conv_lhs => rw [show q = (q - 1) + 1 by omega]
        ring
      omega
    have hlt : ¬ n < l * (q - 1) := by omega
    have hne : ¬ n = l * (q - 1) := by omega
    rw [waringHouCoeff_def, ite_eq_right hl, ite_eq_right hlt, ite_eq_right hne,
      Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    omega

/-- Exact multiplication identity $l \cdot \mathrm{waringHouCoeff}(q, n, l) =
n \binom{l}{n - l(q - 1)}$ whenever $1 \le l$ and $l(q - 1) \le n$. -/
theorem mul_waringHouCoeff_eq_mul_choose {q n l : ℕ} (hl : 1 ≤ l) (h : l * (q - 1) ≤ n) :
    l * waringHouCoeff q n l = n * l.choose (n - l * (q - 1)) := by
  have hl0 : l ≠ 0 := by omega
  have hnot_lt : ¬ n < l * (q - 1) := by omega
  by_cases heq : n = l * (q - 1)
  · subst heq
    rw [waringHouCoeff_def, ite_eq_right hl0, ite_eq_right hnot_lt, ite_eq_left rfl, Nat.sub_self,
      Nat.choose_zero_right, mul_one]
  · rw [waringHouCoeff_def, ite_eq_right hl0, ite_eq_right hnot_lt, ite_eq_right heq]
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    have hpos : 1 ≤ n - (m + 1) * (q - 1) := by omega
    obtain ⟨k, hk⟩ : ∃ k, n - (m + 1) * (q - 1) = k + 1 := ⟨_, (Nat.sub_add_cancel hpos).symm⟩
    rw [hk, Nat.add_sub_cancel]
    have habs : (m + 1) * m.choose k = (m + 1).choose (k + 1) * (k + 1) :=
      Nat.add_one_mul_choose_eq m k
    have hn : n = (m + 1) * (q - 1) + (k + 1) := by omega
    calc (m + 1) * ((q - 1) * (m + 1).choose (k + 1) + m.choose k)
        = (m + 1) * (q - 1) * (m + 1).choose (k + 1) + (m + 1) * m.choose k := by ring
      _ = (m + 1) * (q - 1) * (m + 1).choose (k + 1) +
            (m + 1).choose (k + 1) * (k + 1) := by rw [habs]
      _ = ((m + 1) * (q - 1) + (k + 1)) * (m + 1).choose (k + 1) := by ring
      _ = n * (m + 1).choose (k + 1) := by rw [← hn]

/-- Exact integer-division formula $\mathrm{waringHouCoeff}(q, n, l) =
\bigl(n \binom{l}{n - l(q - 1)}\bigr) / l$ for $1 \le l$ and $l(q - 1) \le n$. -/
theorem waringHouCoeff_eq_mul_choose_div {q n l : ℕ} (hl : 1 ≤ l) (h : l * (q - 1) ≤ n) :
    waringHouCoeff q n l = n * l.choose (n - l * (q - 1)) / l := by
  rw [← mul_waringHouCoeff_eq_mul_choose hl h, Nat.mul_div_right _ (by omega)]

/-- Integer Waring lift of $g_{n,q}$ in $\mathbb{Z}[X]$, equal to $q$ at $n = 0$ and
$\sum_{\lceil n/q \rceil \le l \le \lfloor n/(q-1) \rfloor}
\mathrm{waringHouCoeff}(q, n, l)\,X^{n - l(q - 1)}$ for $n \ge 1$. -/
noncomputable def waringHouPolyInt (q n : ℕ) : ℤ[X] :=
  if n = 0 then (q : ℤ[X])
  else ∑ l ∈ Finset.Icc ((n + q - 1) / q) (n / (q - 1)),
    (waringHouCoeff q n l : ℤ) • X ^ (n - l * (q - 1))

/-- Definitional unfolding of `waringHouPolyInt`. -/
theorem waringHouPolyInt_def (q n : ℕ) :
    waringHouPolyInt q n =
      if n = 0 then (q : ℤ[X])
      else ∑ l ∈ Finset.Icc ((n + q - 1) / q) (n / (q - 1)),
        (waringHouCoeff q n l : ℤ) • X ^ (n - l * (q - 1)) :=
  rfl

/-- At $n = 0$, `waringHouPolyInt q 0 = q` in $\mathbb{Z}[X]$. -/
@[simp]
theorem waringHouPolyInt_zero (q : ℕ) : waringHouPolyInt q 0 = (q : ℤ[X]) :=
  rfl

private lemma waringHouPolyInt_eq_sum_Icc_one {q n N : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hN : n ≤ N) :
    waringHouPolyInt q n =
      ∑ l ∈ Finset.Icc 1 N, (waringHouCoeff q n l : ℤ) • X ^ (n - l * (q - 1)) := by
  rw [waringHouPolyInt_def, ite_eq_right (by omega)]
  have hsub : Finset.Icc ((n + q - 1) / q) (n / (q - 1)) ⊆ Finset.Icc 1 N := by
    intro l hl
    rw [Finset.mem_Icc] at hl ⊢
    have hlow : 1 ≤ (n + q - 1) / q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hhigh : n / (q - 1) ≤ n := Nat.div_le_self n (q - 1)
    omega
  refine Finset.sum_subset hsub fun l hl hnot ↦ ?_
  rw [Finset.mem_Icc] at hl hnot
  push Not at hnot
  by_cases hlt : l < (n + q - 1) / q
  · have hgt_n : l * q < n := by
      by_contra! hle
      have hdiv : (n + q - 1) / q ≤ l := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega), mul_comm q l]
        omega
      omega
    rw [waringHouCoeff_eq_zero_of_gt (by omega) hgt_n, Nat.cast_zero, zero_smul]
  · have hgt_div : n / (q - 1) < l := hnot (by omega)
    have hlt_n : n < l * (q - 1) := by
      by_contra! hle
      have hle_div : l ≤ n / (q - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hle
      omega
    rw [waringHouCoeff_eq_zero_of_lt hlt_n, Nat.cast_zero, zero_smul]

/-- For $1 \le n < q - 1$, `waringHouPolyInt q n = 0`. -/
theorem waringHouPolyInt_of_lt {q n : ℕ} (hq : 2 ≤ q) (hn1 : 1 ≤ n) (hn : n + 1 < q) :
    waringHouPolyInt q n = 0 := by
  rw [waringHouPolyInt_eq_sum_Icc_one hq hn1 le_rfl]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  have hlt : n < l * (q - 1) := by
    calc n < q - 1 := by omega
      _ = 1 * (q - 1) := (one_mul _).symm
      _ ≤ l * (q - 1) := Nat.mul_le_mul_right _ hl.1
  rw [waringHouCoeff_eq_zero_of_lt hlt, Nat.cast_zero, zero_smul]

/-- At $n = q - 1$ ($q \ge 2$), `waringHouPolyInt q (q - 1) = q - 1` in $\mathbb{Z}[X]$. -/
theorem waringHouPolyInt_pred {q : ℕ} (hq : 2 ≤ q) :
    waringHouPolyInt q (q - 1) = ((q - 1 : ℕ) : ℤ[X]) := by
  rw [waringHouPolyInt_eq_sum_Icc_one hq (by omega) le_rfl, Finset.sum_eq_single 1]
  · have hc : waringHouCoeff q (q - 1) 1 = q - 1 := by
      rw [waringHouCoeff_def]
      simp
    rw [hc, one_mul, Nat.sub_self, pow_zero, zsmul_one]
    simp
  · intro l hl hne
    rw [Finset.mem_Icc] at hl
    have hlt : q - 1 < l * (q - 1) := by
      calc q - 1 = 1 * (q - 1) := (one_mul _).symm
        _ < l * (q - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    rw [waringHouCoeff_eq_zero_of_lt hlt, Nat.cast_zero, zero_smul]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)

private lemma waringHouTerm_step {q n m : ℕ} (hq : 2 ≤ q) (hn : q < n) (hm : 1 ≤ m) :
    ((waringHouCoeff q n (m + 1) : ℤ) • (X : ℤ[X]) ^ (n - (m + 1) * (q - 1))) =
      X * ((waringHouCoeff q (n - q) m : ℤ) • X ^ (n - q - m * (q - 1))) +
        (waringHouCoeff q (n - q + 1) m : ℤ) • X ^ (n - q + 1 - m * (q - 1)) := by
  have hm_mul : (m + 1) * (q - 1) = m * (q - 1) + (q - 1) := add_one_mul m (q - 1)
  have hsub_eq : n - (m + 1) * (q - 1) = n - q + 1 - m * (q - 1) := by omega
  set A := m * (q - 1)
  set B := n - q + 1
  have hm0 : m ≠ 0 := by omega
  by_cases hBA : B < A
  · have h1 : waringHouCoeff q n (m + 1) = 0 := waringHouCoeff_eq_zero_of_lt (by omega)
    have h2 : waringHouCoeff q (n - q) m = 0 := waringHouCoeff_eq_zero_of_lt (by omega)
    have h3 : waringHouCoeff q B m = 0 := waringHouCoeff_eq_zero_of_lt hBA
    rw [h1, h2, h3]
    simp
  · by_cases hBE : B = A
    · have hnA : n = (m + 1) * (q - 1) := by omega
      have h1 : waringHouCoeff q n (m + 1) = q - 1 := by
        rw [waringHouCoeff_def, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left hnA]
      have h2 : waringHouCoeff q (n - q) m = 0 := waringHouCoeff_eq_zero_of_lt (by omega)
      have h3 : waringHouCoeff q B m = q - 1 := by
        rw [waringHouCoeff_def, ite_eq_right hm0, ite_eq_right (by omega), ite_eq_left hBE]
      rw [hsub_eq, h1, h2, h3, show B - A = 0 by omega]
      simp
    · by_cases hB1 : B = A + 1
      · have h1 : waringHouCoeff q n (m + 1) = (q - 1) * (m + 1) + 1 := by
          rw [waringHouCoeff_def, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), show n - (m + 1) * (q - 1) = 1 by omega]
          simp
        have h2 : waringHouCoeff q (n - q) m = q - 1 := by
          rw [waringHouCoeff_def, ite_eq_right hm0, ite_eq_right (by omega),
            ite_eq_left (by omega)]
        have h3 : waringHouCoeff q B m = (q - 1) * m + 1 := by
          rw [waringHouCoeff_def, ite_eq_right hm0, ite_eq_right (by omega),
            ite_eq_right (by omega), show B - A = 1 by omega]
          simp
        have hc_eq : waringHouCoeff q n (m + 1) =
            waringHouCoeff q (n - q) m + waringHouCoeff q B m := by
          rw [h1, h2, h3]
          ring
        rw [hsub_eq, hc_eq, show B - A = 1 by omega, show n - q - A = 0 by omega,
          Nat.cast_add, add_smul, pow_zero, pow_one, mul_smul_comm, mul_one]
      · obtain ⟨k, hk⟩ : ∃ k, B - A = k + 2 := ⟨B - A - 2, by omega⟩
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have h1 : waringHouCoeff q n (m' + 1 + 1) =
            (q - 1) * (m' + 1 + 1).choose (k + 2) + (m' + 1).choose (k + 1) := by
          rw [waringHouCoeff_def, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), hsub_eq, hk, show k + 2 - 1 = k + 1 by omega,
            show m' + 1 + 1 - 1 = m' + 1 by omega]
        have h2 : waringHouCoeff q (n - q) (m' + 1) =
            (q - 1) * (m' + 1).choose (k + 1) + m'.choose k := by
          rw [waringHouCoeff_def, ite_eq_right hm0, ite_eq_right (by omega),
            ite_eq_right (by omega), show n - q - A = k + 1 by omega,
            show k + 1 - 1 = k by omega, show m' + 1 - 1 = m' by omega]
        have h3 : waringHouCoeff q B (m' + 1) =
            (q - 1) * (m' + 1).choose (k + 2) + m'.choose (k + 1) := by
          rw [waringHouCoeff_def, ite_eq_right hm0, ite_eq_right (by omega),
            ite_eq_right (by omega), hk, show k + 2 - 1 = k + 1 by omega,
            show m' + 1 - 1 = m' by omega]
        have hc_eq : waringHouCoeff q n (m' + 1 + 1) =
            waringHouCoeff q (n - q) (m' + 1) + waringHouCoeff q B (m' + 1) := by
          rw [h1, h2, h3, Nat.choose_succ_succ (m' + 1) (k + 1), Nat.choose_succ_succ m' k]
          ring
        rw [hsub_eq, hk, show n - q - A = k + 1 by omega, hc_eq, Nat.cast_add, add_smul]
        congr 1
        rw [pow_succ', ← mul_smul_comm]

/-- Exact $\mathbb{Z}[X]$ recurrence for `waringHouPolyInt` when $q \ge 2$ and $n \ge q$. -/
theorem waringHouPolyInt_of_ge {q n : ℕ} (hq : 2 ≤ q) (hn : q ≤ n) :
    waringHouPolyInt q n =
      X * waringHouPolyInt q (n - q) + waringHouPolyInt q (n - q + 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn_gt
  · rw [Nat.sub_self, zero_add, waringHouPolyInt_zero,
      waringHouPolyInt_eq_sum_Icc_one hq (by omega) le_rfl]
    by_cases hq2 : q = 2
    · subst q
      rw [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide,
        Finset.sum_pair (by decide), waringHouPolyInt_pred (by decide)]
      have hc1 : waringHouCoeff 2 2 1 = 2 := by decide
      have hc2 : waringHouCoeff 2 2 2 = 1 := by decide
      rw [hc1, hc2]
      simp only [Nat.reduceSub, mul_one, pow_one, pow_zero, zsmul_eq_mul, Int.cast_ofNat,
        Int.cast_one, Nat.cast_ofNat, Nat.cast_one]
      ring
    · rw [waringHouPolyInt_of_lt hq le_rfl (by omega), add_zero, Finset.sum_eq_single 1]
      · have hc1 : waringHouCoeff q q 1 = q := by
          rw [waringHouCoeff_def, ite_eq_right one_ne_zero, ite_eq_right (by omega),
            ite_eq_right (by omega), one_mul, show q - (q - 1) = 1 by omega]
          simp
          omega
        rw [hc1, one_mul, show q - (q - 1) = 1 by omega, pow_one, zsmul_eq_mul, Int.cast_natCast]
        ring
      · intro l hl hne
        rw [Finset.mem_Icc] at hl
        have hlt : q < l * (q - 1) := by
          calc q < 2 * (q - 1) := by omega
            _ ≤ l * (q - 1) := Nat.mul_le_mul_right _ (by omega)
        rw [waringHouCoeff_eq_zero_of_lt hlt, Nat.cast_zero, zero_smul]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  · rw [waringHouPolyInt_eq_sum_Icc_one hq (by omega) (le_add_right le_rfl : n ≤ n + 1),
      waringHouPolyInt_eq_sum_Icc_one hq (by omega) (by omega : n - q ≤ n),
      waringHouPolyInt_eq_sum_Icc_one hq (by omega) (by omega : n - q + 1 ≤ n)]
    have hc1 : waringHouCoeff q n 1 = 0 := waringHouCoeff_eq_zero_of_gt (by omega) (by simpa)
    have hsplit :
        (∑ l ∈ Finset.Icc 1 (n + 1),
          (waringHouCoeff q n l : ℤ) • (X : ℤ[X]) ^ (n - l * (q - 1))) =
          ∑ m ∈ Finset.Icc 1 n,
            (waringHouCoeff q n (m + 1) : ℤ) • (X : ℤ[X]) ^ (n - (m + 1) * (q - 1)) := by
      have h1 : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), hc1, Nat.cast_zero, zero_smul, zero_add]
      refine Finset.sum_bij (fun l _ ↦ l - 1) (fun l hl ↦ ?_) (fun l₁ hl₁ l₂ hl₂ h ↦ ?_)
        (fun m hm ↦ ⟨m + 1, ?_, Nat.add_sub_cancel m 1⟩) (fun l hl ↦ ?_)
      · rw [Finset.mem_Icc] at hl ⊢; omega
      · rw [Finset.mem_Icc] at hl₁ hl₂; omega
      · rw [Finset.mem_Icc] at hm ⊢; omega
      · rw [Finset.mem_Icc] at hl
        rw [Nat.sub_add_cancel (by omega : 1 ≤ l)]
    rw [hsplit, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m hm ↦
      waringHouTerm_step hq hn_gt (Finset.mem_Icc.mp hm).1

/-- Reducing `waringHouPolyInt q n` modulo $q$ (into any commutative ring $R$ where $(q : R) = 0$)
recovers `houPoly R q n` for every $n \ge 0$. -/
theorem map_waringHouPolyInt_eq_houPoly {R : Type*} [CommRing R] {q : ℕ} (hq : 2 ≤ q)
    (hq0 : (q : R) = 0) (n : ℕ) :
    (waringHouPolyInt q n).map (Int.castRingHom R) = houPoly R q n := by
  have hqR0 : (q : R[X]) = 0 := by rw [← C_eq_natCast, hq0, map_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      rw [waringHouPolyInt_zero, houPoly_zero R hq, Polynomial.map_natCast, hqR0]
    · by_cases hlt : n + 1 < q
      · rw [waringHouPolyInt_of_lt hq (by omega) hlt, houPoly_of_lt hlt, Polynomial.map_zero]
      · by_cases heq : n + 1 = q
        · have hn_pred : n = q - 1 := by omega
          subst hn_pred
          rw [waringHouPolyInt_pred hq, houPoly_pred (by omega), Polynomial.map_natCast,
            Nat.cast_sub (by omega : 1 ≤ q), hqR0, zero_sub, Nat.cast_one]
        · have hge : q ≤ n := by omega
          rw [waringHouPolyInt_of_ge hq hge, houPoly_of_ge hq hge, Polynomial.map_add,
            Polynomial.map_mul, Polynomial.map_X, ih (n - q) (by omega),
            ih (n - q + 1) (by omega)]

/-- **Waring's explicit formula** over any commutative ring $R$ in which $q = 0$: for $q \ge 2$
and $n \ge 1$,
$g_{n,q}(X) = \sum_{\lceil n/q \rceil \le l \le \lfloor n/(q-1) \rfloor}
\frac{n}{l} \binom{l}{n - l(q - 1)} X^{n - l(q - 1)}$. -/
theorem houPoly_eq_sum_waring {R : Type*} [CommRing R] {q n : ℕ} (hq : 2 ≤ q)
    (hq0 : (q : R) = 0) (hn : 1 ≤ n) :
    houPoly R q n =
      ∑ l ∈ Finset.Icc ((n + q - 1) / q) (n / (q - 1)),
        ((n * l.choose (n - l * (q - 1)) / l : ℕ) : R) • X ^ (n - l * (q - 1)) := by
  rw [← map_waringHouPolyInt_eq_houPoly hq hq0 n, waringHouPolyInt_def,
    ite_eq_right (by omega), Polynomial.map_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  have hl1 : 1 ≤ l := le_trans ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega)) hl.1
  have hmul_le : l * (q - 1) ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp hl.2
  rw [waringHouCoeff_eq_mul_choose_div hl1 hmul_le]
  set c := n * l.choose (n - l * (q - 1)) / l
  rw [zsmul_eq_mul, Polynomial.map_mul, Polynomial.map_intCast, Int.cast_natCast,
    Polynomial.map_pow, Polynomial.map_X, ← C_eq_natCast, ← smul_eq_C_mul]

/-- Prime-power specialization of `houPoly_eq_sum_waring` in characteristic $p$ with $q = p^m$
($p \ge 2$, $m \ge 1$). -/
theorem houPoly_eq_sum_waring_of_charP {R : Type*} [CommRing R] {p m q n : ℕ} [CharP R p]
    (hp : 2 ≤ p) (hq : q = p ^ m) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    houPoly R q n =
      ∑ l ∈ Finset.Icc ((n + q - 1) / q) (n / (q - 1)),
        ((n * l.choose (n - l * (q - 1)) / l : ℕ) : R) • X ^ (n - l * (q - 1)) := by
  have hq2 : 2 ≤ q := hq ▸ le_trans hp (Nat.le_self_pow (by omega) p)
  have hq0 : (q : R) = 0 := by
    rw [hq, Nat.cast_pow, (CharP.cast_eq_zero_iff R p p).mpr dvd_rfl, zero_pow (by omega)]
  exact houPoly_eq_sum_waring hq2 hq0 hn

end WaringFormula

/-! ### 3. Defining Functional Equation and Uniqueness -/

section FunctionalEquation

private lemma sum_pow_card_sub_one (K : Type*) [Field K] [Fintype K] :
    ∑ a : K, a ^ (Fintype.card K - 1) = -1 := by
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  rw [← Finset.insert_erase (Finset.mem_univ (0 : K)),
    Finset.sum_insert (Finset.notMem_erase 0 _), zero_pow (by omega), zero_add]
  have h1 : ∀ a ∈ (Finset.univ : Finset K).erase 0, a ^ (Fintype.card K - 1) = 1 :=
    fun a ha ↦ FiniteField.pow_card_sub_one_eq_one a (Finset.ne_of_mem_erase ha)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, nsmul_one, Nat.cast_sub (by omega), Nat.cast_card_eq_zero, zero_sub,
    Nat.cast_one]

private lemma X_add_C_pow_card (K : Type*) [Field K] [Fintype K] (a : K) :
    (X + C a : K[X]) ^ Fintype.card K = X ^ Fintype.card K + C a := by
  obtain ⟨m, hp, hcard⟩ := FiniteField.card K (ringChar K)
  have : Fact (ringChar K).Prime := ⟨hp⟩
  rw [hcard, add_pow_char_pow, ← map_pow, ← hcard, FiniteField.pow_card]

/-- **Defining functional equation of $g_{n,q}$**: over any finite field $K$ of cardinality
$q = |K|$, $\sum_{a \in K} (X + a)^n = g_{n,q}(X^q - X)$ in $K[X]$ for every $n \ge 0$. -/
theorem sum_X_add_C_pow_eq_houPoly_comp (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    ∑ a : K, (X + C a : K[X]) ^ n =
      (houPoly K (Fintype.card K) n).comp (X ^ Fintype.card K - X) := by
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n + 1 < q
    · rw [houPoly_of_lt hlt, zero_comp]
      have hexp : ∀ a : K, (X + C a : K[X]) ^ n =
          ∑ j ∈ Finset.range (n + 1), X ^ j * C (a ^ (n - j)) * (n.choose j : K[X]) := fun a ↦ by
        rw [add_pow]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← map_pow]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hpow0 : ∑ a : K, a ^ (n - j) = 0 :=
        FiniteField.sum_pow_lt_card_sub_one K (n - j) (by omega)
      have hsum_term :
          (∑ x : K, (X : K[X]) ^ j * C (x ^ (n - j)) * (n.choose j : K[X])) =
            X ^ j * C (∑ x : K, x ^ (n - j)) * (n.choose j : K[X]) := by
        rw [map_sum, Finset.mul_sum, Finset.sum_mul]
      rw [hsum_term, hpow0, map_zero, mul_zero, zero_mul]
    · by_cases heq : n + 1 = q
      · have hn : n = q - 1 := by omega
        subst hn
        rw [houPoly_pred (by omega), neg_comp, one_comp]
        have hexp : ∀ a : K, (X + C a : K[X]) ^ (q - 1) =
            ∑ j ∈ Finset.range q,
              X ^ j * C (a ^ (q - 1 - j)) * ((q - 1).choose j : K[X]) := fun a ↦ by
          rw [show q = q - 1 + 1 by omega, add_pow]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← map_pow]
        simp_rw [hexp]
        rw [Finset.sum_comm, Finset.sum_eq_single 0]
        · have hsum0 :
              (∑ x : K, (X : K[X]) ^ 0 * C (x ^ (q - 1 - 0)) * ((q - 1).choose 0 : K[X])) =
                C (∑ x : K, x ^ (q - 1)) := by
            simp [map_sum]
          rw [hsum0, sum_pow_card_sub_one K, map_neg, map_one]
        · intro j hj hj0
          rw [Finset.mem_range] at hj
          have hpow0 : ∑ a : K, a ^ (q - 1 - j) = 0 :=
            FiniteField.sum_pow_lt_card_sub_one K (q - 1 - j) (by omega)
          have hsum_term :
              (∑ x : K, (X : K[X]) ^ j * C (x ^ (q - 1 - j)) * ((q - 1).choose j : K[X])) =
                X ^ j * C (∑ x : K, x ^ (q - 1 - j)) * ((q - 1).choose j : K[X]) := by
            rw [map_sum, Finset.mul_sum, Finset.sum_mul]
          rw [hsum_term, hpow0, map_zero, mul_zero, zero_mul]
        · intro hnot
          exfalso
          exact hnot (Finset.mem_range.mpr (by omega))
      · have hge : q ≤ n := by omega
        have hstep : ∀ a : K, (X + C a : K[X]) ^ n =
            (X ^ q - X) * (X + C a) ^ (n - q) + (X + C a) ^ (n - q + 1) := fun a ↦ by
          calc (X + C a : K[X]) ^ n
              = (X + C a) ^ q * (X + C a) ^ (n - q) := by rw [← pow_add, Nat.add_sub_of_le hge]
            _ = (X ^ q + C a) * (X + C a) ^ (n - q) := by rw [X_add_C_pow_card K a]
            _ = ((X ^ q - X) + (X + C a)) * (X + C a) ^ (n - q) := by ring
            _ = (X ^ q - X) * (X + C a) ^ (n - q) + (X + C a) ^ (n - q + 1) := by
                  rw [add_mul, pow_succ']
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih (n - q) (by omega),
          ih (n - q + 1) (by omega), houPoly_of_ge hq hge, add_comp, mul_comp, X_comp]

/-- Precomposition `g ↦ g.comp P` by a monic polynomial $P \in R[X]$ of positive degree over an
integral domain $R$ is injective. -/
theorem comp_injective_of_monic {R : Type*} [CommRing R] [IsDomain R] {P : R[X]}
    (hmonic : P.Monic) (hdeg : 1 ≤ P.natDegree) :
    Function.Injective (fun g : R[X] ↦ g.comp P) := by
  intro g₁ g₂ h
  by_contra hne
  have hd : g₁ - g₂ ≠ 0 := sub_ne_zero.mpr hne
  have hcomp0 : (g₁ - g₂).comp P = 0 := by rw [sub_comp, sub_eq_zero]; exact h
  have hlc : ((g₁ - g₂).comp P).leadingCoeff = (g₁ - g₂).leadingCoeff := by
    rw [leadingCoeff_comp (by omega), hmonic.leadingCoeff, one_pow, mul_one]
  rw [hcomp0, leadingCoeff_zero] at hlc
  exact leadingCoeff_ne_zero.mpr hd hlc.symm

/-- Injectivity of `g ↦ g.comp (X ^ |K| - X)` on $K[X]$ over any finite field $K$. -/
theorem comp_X_pow_card_sub_X_injective (K : Type*) [Field K] [Fintype K] :
    Function.Injective (fun g : K[X] ↦ g.comp (X ^ Fintype.card K - X)) := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hmonic : (X ^ Fintype.card K - X : K[X]).Monic :=
    monic_X_pow_sub (degree_X_le.trans_lt (by exact_mod_cast (by omega : 1 < Fintype.card K)))
  have hdeg : (X ^ Fintype.card K - X : K[X]).natDegree = Fintype.card K :=
    natDegree_eq_of_degree_eq_some (degree_X_pow_sub_X (by omega))
  exact comp_injective_of_monic hmonic (by omega)

/-- **Existence and uniqueness of $g_{n,q}$ in $K[X]$**: for every $n \ge 0$,
`houPoly K (Fintype.card K) n` is the unique polynomial $g \in K[X]$ satisfying
$\sum_{a \in K} (X + a)^n = g(X^{|K|} - X)$. -/
theorem existsUnique_poly_comp_X_pow_sub_X_eq (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    ∃! g : K[X], ∑ a : K, (X + C a : K[X]) ^ n = g.comp (X ^ Fintype.card K - X) :=
  ⟨houPoly K (Fintype.card K) n, sum_X_add_C_pow_eq_houPoly_comp K n,
    fun _ hg ↦ comp_X_pow_card_sub_X_injective K
      (hg.symm.trans (sum_X_add_C_pow_eq_houPoly_comp K n))⟩

/-- `houPoly K (Fintype.card K) n` is the image of
`houPoly (ZMod (ringChar K)) (Fintype.card K) n` under the canonical embedding from the prime
subfield $\mathbb{F}_p$. -/
theorem houPoly_eq_map_zmod_ringChar (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    houPoly K (Fintype.card K) n =
      (houPoly (ZMod (ringChar K)) (Fintype.card K) n).map
        (ZMod.castHom dvd_rfl K) :=
  (map_houPoly (ZMod.castHom dvd_rfl K) (Fintype.card K) n).symm

/-- **Existence and uniqueness of $g_{n,q} \in \mathbb{F}_p[X]$**: over a finite field $K$ of
prime characteristic $p$, `houPoly (ZMod p) (Fintype.card K) n` is the unique polynomial
$g \in \mathbb{F}_p[X]$ whose image in $K[X]$ satisfies
$\sum_{a \in K} (X + a)^n = g(X^{|K|} - X)$. -/
theorem existsUnique_zmod_poly_comp_X_pow_sub_X_eq (K : Type*) [Field K] [Fintype K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) :
    ∃! g : (ZMod p)[X],
      ∑ a : K, (X + C a : K[X]) ^ n =
        (g.map (ZMod.castHom dvd_rfl K)).comp (X ^ Fintype.card K - X) := by
  refine ⟨houPoly (ZMod p) (Fintype.card K) n, ?_, fun g hg ↦ ?_⟩
  · dsimp only
    rw [map_houPoly]
    exact sum_X_add_C_pow_eq_houPoly_comp K n
  · dsimp only at hg
    apply Polynomial.map_injective (ZMod.castHom dvd_rfl K) (RingHom.injective _)
    rw [map_houPoly]
    exact comp_X_pow_card_sub_X_injective K
      (hg.symm.trans (sum_X_add_C_pow_eq_houPoly_comp K n))

end FunctionalEquation

/-! ### 4. Desirable Triples and the Trace Polynomial $S_k$ -/

section DesirableAndTrace

/-- A triple $(n, e; q)$ is *desirable* over a finite field $L$ of cardinality $q^e$ if
$g_{n,q}(X)$ is a permutation polynomial of $L$. -/
def IsDesirable (L : Type*) [Field L] [Fintype L] (n e q : ℕ) : Prop :=
  Fintype.card L = q ^ e ∧ (houPoly L q n).IsPermutation

/-- Definitional unfolding of `IsDesirable`. -/
theorem isDesirable_def (L : Type*) [Field L] [Fintype L] (n e q : ℕ) :
    IsDesirable L n e q = (Fintype.card L = q ^ e ∧ (houPoly L q n).IsPermutation) :=
  rfl

/-- Equivalence characterization of `IsDesirable`. -/
@[grind =]
theorem isDesirable_iff {L : Type*} [Field L] [Fintype L] {n e q : ℕ} :
    IsDesirable L n e q ↔ Fintype.card L = q ^ e ∧ (houPoly L q n).IsPermutation :=
  Iff.rfl

/-- The partial trace-sum polynomial $S_k(X) = \sum_{j=0}^{k-1} X^{q^j} \in R[X]$. -/
noncomputable def traceSumPoly (R : Type*) [CommSemiring R] (q k : ℕ) : R[X] :=
  ∑ j ∈ Finset.range k, X ^ (q ^ j)

/-- Definitional unfolding of `traceSumPoly`. -/
theorem traceSumPoly_def (R : Type*) [CommSemiring R] (q k : ℕ) :
    traceSumPoly R q k = ∑ j ∈ Finset.range k, X ^ (q ^ j) :=
  rfl

@[simp]
theorem traceSumPoly_zero (R : Type*) [CommSemiring R] (q : ℕ) :
    traceSumPoly R q 0 = 0 := by
  simp [traceSumPoly_def]

@[simp]
theorem traceSumPoly_one (R : Type*) [CommSemiring R] (q : ℕ) :
    traceSumPoly R q 1 = X := by
  simp [traceSumPoly_def]

/-- Explicit two-term expansion $S_2(X) = X + X^q$. -/
theorem traceSumPoly_two (R : Type*) [CommSemiring R] (q : ℕ) :
    traceSumPoly R q 2 = X + X ^ q := by
  simp [traceSumPoly_def, Finset.sum_range_succ]

/-- Explicit three-term expansion $S_3(X) = X + X^q + X^{q^2}$. -/
theorem traceSumPoly_three (R : Type*) [CommSemiring R] (q : ℕ) :
    traceSumPoly R q 3 = X + X ^ q + X ^ (q ^ 2) := by
  simp [traceSumPoly_def, Finset.sum_range_succ, pow_two]

/-- Right step $S_{k + 1}(X) = S_k(X) + X^{q^k}$. -/
theorem traceSumPoly_succ (R : Type*) [CommSemiring R] (q k : ℕ) :
    traceSumPoly R q (k + 1) = traceSumPoly R q k + X ^ (q ^ k) := by
  rw [traceSumPoly_def, traceSumPoly_def, Finset.sum_range_succ]

/-- Addition law $S_{a + b}(X) = S_a(X) + S_b(X^{q^a})$ in any commutative semiring $R$. -/
theorem traceSumPoly_add (R : Type*) [CommSemiring R] (q a b : ℕ) :
    traceSumPoly R q (a + b) =
      traceSumPoly R q a + (traceSumPoly R q b).comp (X ^ (q ^ a)) := by
  rw [traceSumPoly_def, traceSumPoly_def, traceSumPoly_def, Finset.sum_range_add,
    Polynomial.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_comp, X_comp, ← pow_mul, ← pow_add]

/-- Left step $S_{k + 1}(X) = X + S_k(X^q)$. -/
theorem traceSumPoly_succ' (R : Type*) [CommSemiring R] (q k : ℕ) :
    traceSumPoly R q (k + 1) = X + (traceSumPoly R q k).comp (X ^ q) := by
  simpa [add_comm] using traceSumPoly_add R q 1 k

/-- `traceSumPoly` commutes with semiring homomorphisms. -/
theorem map_traceSumPoly {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (q k : ℕ) : (traceSumPoly R q k).map f = traceSumPoly S q k := by
  simp [traceSumPoly_def, Polynomial.map_sum]

@[simp]
theorem eval_traceSumPoly {R : Type*} [CommSemiring R] (q k : ℕ) (x : R) :
    (traceSumPoly R q k).eval x = ∑ j ∈ Finset.range k, x ^ (q ^ j) := by
  induction k with
  | zero => simp
  | succ k ih => simp [traceSumPoly_succ, Finset.sum_range_succ, ih]

/-- In prime characteristic $p$ with $q = p^m$, $S_k(X^{q^a}) = S_k(X)^{q^a}$. -/
theorem traceSumPoly_comp_X_pow_eq_pow {R : Type*} [CommSemiring R] {p m q : ℕ} [CharP R p]
    (hp : p.Prime) (hq : q = p ^ m) (k a : ℕ) :
    (traceSumPoly R q k).comp (X ^ (q ^ a)) = traceSumPoly R q k ^ (q ^ a) := by
  have : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero =>
    rw [traceSumPoly_zero, zero_comp, hq, ← pow_mul, zero_pow (pow_ne_zero _ hp.ne_zero)]
  | succ k ih =>
    rw [traceSumPoly_succ, add_comp, ih, hq, ← pow_mul, add_pow_char_pow,
      pow_comp, X_comp, ← pow_mul, ← pow_mul, mul_comm (p ^ (m * a)), ← pow_mul]

/-- In prime characteristic $p$ with $q = p^m$, $S_{a + b} = S_a + S_b^{q^a}$. -/
theorem traceSumPoly_add_eq_add_pow {R : Type*} [CommSemiring R] {p m q : ℕ} [CharP R p]
    (hp : p.Prime) (hq : q = p ^ m) (a b : ℕ) :
    traceSumPoly R q (a + b) = traceSumPoly R q a + traceSumPoly R q b ^ (q ^ a) := by
  rw [traceSumPoly_add, traceSumPoly_comp_X_pow_eq_pow hp hq]

/-- In prime characteristic $p$ with $q = p^m$, $S_{k + 1} = X + S_k^q$. -/
theorem traceSumPoly_succ_eq_X_add_pow {R : Type*} [CommSemiring R] {p m q : ℕ} [CharP R p]
    (hp : p.Prime) (hq : q = p ^ m) (k : ℕ) :
    traceSumPoly R q (k + 1) = X + traceSumPoly R q k ^ q := by
  rw [add_comm k 1, traceSumPoly_add_eq_add_pow hp hq 1 k, traceSumPoly_one, pow_one]

/-- In prime characteristic $p$ with $q = p^m$ and $a \le b$, $S_b - S_a = S_{b - a}^{q^a}$. -/
theorem traceSumPoly_sub_eq_pow {R : Type*} [CommRing R] {p m q : ℕ} [CharP R p]
    (hp : p.Prime) (hq : q = p ^ m) {a b : ℕ} (hab : a ≤ b) :
    traceSumPoly R q b - traceSumPoly R q a = traceSumPoly R q (b - a) ^ (q ^ a) := by
  conv_lhs => rw [← Nat.add_sub_of_le hab, traceSumPoly_add_eq_add_pow hp hq]
  ring

/-- Over a finite-field extension $L / K$ of degree $e = [L : K]$ with $q = |K|$, evaluating
`traceSumPoly L q e` at $x \in L$ computes the relative field trace $\mathrm{Tr}_{L/K}(x)$. -/
theorem eval_traceSumPoly_finrank (K : Type*) {L : Type*} [Field K] [Fintype K] [Field L]
    [Finite L] [Algebra K L] (x : L) :
    (traceSumPoly L (Fintype.card K) (Module.finrank K L)).eval x =
      algebraMap K L (Algebra.trace K L x) := by
  rw [eval_traceSumPoly, ← Nat.card_eq_fintype_card,
    FiniteField.algebraMap_trace_eq_sum_pow K L x]

end DesirableAndTrace

/-! ### 5. Shift Identities -/

section ShiftIdentities

private lemma houPoly_add_mul_step {R : Type*} [CommRing R] {q d : ℕ} {S : R[X]}
    (hstep : ∀ l : ℕ, houPoly R q (l + d) = houPoly R q (l + 1) + S * houPoly R q l)
    (l r : ℕ) :
    houPoly R q (l + r * d) =
      ∑ j ∈ Finset.range (r + 1),
        (r.choose j : R[X]) * S ^ j * houPoly R q (l + (r - j)) := by
  induction r generalizing l with
  | zero => simp
  | succ r ih =>
    rw [show l + (r + 1) * d = (l + d) + r * d by ring, ih (l + d)]
    have hexp :
        (∑ j ∈ Finset.range (r + 1),
          (r.choose j : R[X]) * S ^ j * houPoly R q (l + d + (r - j))) =
          (∑ j ∈ Finset.range (r + 1),
            (r.choose j : R[X]) * S ^ j * houPoly R q (l + (r + 1 - j))) +
          ∑ j ∈ Finset.range (r + 1),
            (r.choose j : R[X]) * S ^ (j + 1) * houPoly R q (l + (r - j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [show l + d + (r - j) = (l + (r - j)) + d by omega, hstep (l + (r - j)),
        show l + (r - j) + 1 = l + (r + 1 - j) by omega]
      ring
    rw [hexp]
    have hfirst :
        (∑ j ∈ Finset.range (r + 1),
          (r.choose j : R[X]) * S ^ j * houPoly R q (l + (r + 1 - j))) =
          (∑ j ∈ Finset.range (r + 1),
            (r.choose (j + 1) : R[X]) * S ^ (j + 1) * houPoly R q (l + (r - j))) +
          houPoly R q (l + (r + 1)) := by
      conv_lhs => rw [Finset.sum_range_succ']
      conv_rhs => rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul,
        zero_mul, add_zero]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_sub_add_right]
    rw [hfirst, add_right_comm, ← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.add_sub_add_right, Nat.choose_succ_succ r j, Nat.succ_eq_add_one, Nat.cast_add]
    ring

/-- **Hou's $q$-power shift identity**: in characteristic $p$ with $p$ prime and $q = p^m$
($m \ge 1$), for all $l, k \ge 0$, $g_{l + q^k, q} = g_{l + 1, q} + S_k g_{l, q}$. -/
theorem houPoly_add_pow {R : Type*} [CommRing R] {p m q : ℕ} [CharP R p]
    (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (l k : ℕ) :
    houPoly R q (l + q ^ k) = houPoly R q (l + 1) + traceSumPoly R q k * houPoly R q l := by
  have hq2 : 2 ≤ q := hq ▸ le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', houPoly_add_mul_step (fun t ↦ ih t) l q, Finset.sum_range_succ,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, add_zero]
    have hq_split : q = (q - 1) + 1 := by omega
    conv_lhs => rw [hq_split, Finset.sum_range_succ']
    simp only [← hq_split, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
    have hmid :
        ∑ j ∈ Finset.range (q - 1),
          (q.choose (j + 1) : R[X]) * traceSumPoly R q k ^ (j + 1) *
            houPoly R q (l + (q - (j + 1))) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hdvd : p ∣ q.choose (j + 1) := by
        rw [hq]
        exact hp.dvd_choose_pow (by omega) (by omega)
      have hcast0 : (q.choose (j + 1) : R[X]) = 0 := by
        rw [← C_eq_natCast, (CharP.cast_eq_zero_iff R p _).mpr hdvd, map_zero]
      rw [hcast0, zero_mul, zero_mul]
    rw [hmid, zero_add, houPoly_add_self R hq2 l, traceSumPoly_succ_eq_X_add_pow hp hq k]
    ring

/-- Telescoping difference identity $(S_b - S_a) g_{l, q} = g_{l + q^b, q} - g_{l + q^a, q}$ in
prime characteristic $p$ with $q = p^m$ ($m \ge 1$). -/
theorem sub_traceSumPoly_mul_houPoly {R : Type*} [CommRing R] {p m q : ℕ} [CharP R p]
    (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (l a b : ℕ) :
    (traceSumPoly R q b - traceSumPoly R q a) * houPoly R q l =
      houPoly R q (l + q ^ b) - houPoly R q (l + q ^ a) := by
  rw [houPoly_add_pow hp hq hm l b, houPoly_add_pow hp hq hm l a]
  ring

/-- Iterated binomial shift expansion for $g_{l + r q^k, q}$ ($r \ge 0$):
$g_{l + r q^k, q} = \sum_{j=0}^r \binom{r}{j} S_k^j g_{l + (r - j), q}$. -/
theorem houPoly_add_mul_pow {R : Type*} [CommRing R] {p m q : ℕ} [CharP R p]
    (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (l r k : ℕ) :
    houPoly R q (l + r * q ^ k) =
      ∑ j ∈ Finset.range (r + 1),
        (r.choose j : R[X]) * traceSumPoly R q k ^ j * houPoly R q (l + (r - j)) :=
  houPoly_add_mul_step (fun t ↦ houPoly_add_pow hp hq hm t k) l r

/-- Elementary-symmetric shift expansion for an arbitrary list of $q$-power exponents
`cs : List ℕ`:
$g_{l + \sum_{c \in cs} q^c, q} = \sum_{j=0}^{|cs|} e_j\bigl((S_c)_{c \in cs}\bigr)
g_{l + (|cs| - j), q}$. -/
theorem houPoly_add_list_pow {R : Type*} [CommRing R] {p m q : ℕ} [CharP R p]
    (hp : p.Prime) (hq : q = p ^ m) (hm : 1 ≤ m) (l : ℕ) (cs : List ℕ) :
    houPoly R q (l + (cs.map (q ^ ·)).sum) =
      ∑ j ∈ Finset.range (cs.length + 1),
        ((cs.map (traceSumPoly R q ·) : Multiset R[X]).esymm j) *
          houPoly R q (l + (cs.length - j)) := by
  induction cs generalizing l with
  | nil => simp
  | cons k tail ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ← Multiset.cons_coe]
    rw [show l + (q ^ k + (tail.map (q ^ ·)).sum) = (l + q ^ k) + (tail.map (q ^ ·)).sum by omega,
      ih (l + q ^ k)]
    set s : Multiset R[X] := (tail.map (traceSumPoly R q ·) : Multiset R[X])
    set a : R[X] := traceSumPoly R q k
    set N := tail.length
    have hs_card : s.card = N := by simp [s, N]
    have hexp :
        (∑ j ∈ Finset.range (N + 1), s.esymm j * houPoly R q (l + q ^ k + (N - j))) =
          (∑ j ∈ Finset.range (N + 1), s.esymm j * houPoly R q (l + (N + 1 - j))) +
          ∑ j ∈ Finset.range (N + 1),
            (a * s.esymm j) * houPoly R q (l + (N - j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [show l + q ^ k + (N - j) = (l + (N - j)) + q ^ k by omega,
        houPoly_add_pow hp hq hm (l + (N - j)) k,
        show l + (N - j) + 1 = l + (N + 1 - j) by omega]
      ring
    rw [hexp]
    have hfirst :
        (∑ j ∈ Finset.range (N + 1), s.esymm j * houPoly R q (l + (N + 1 - j))) =
          (∑ j ∈ Finset.range (N + 1),
            s.esymm (j + 1) * houPoly R q (l + (N - j))) +
          houPoly R q (l + (N + 1)) := by
      conv_lhs => rw [Finset.sum_range_succ']
      conv_rhs => rw [Finset.sum_range_succ, Multiset.esymm_of_card_lt (by omega), zero_mul,
        add_zero]
      simp only [Multiset.esymm_zero, one_mul, Nat.sub_zero]
      congr 1
      exact Finset.sum_congr rfl fun m _ ↦ by rw [Nat.add_sub_add_right]
    rw [hfirst, add_right_comm, ← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Multiset.esymm_zero, one_mul, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.add_sub_add_right, Multiset.esymm_cons]
    ring

end ShiftIdentities

end Papers.arxiv_2606_01037
