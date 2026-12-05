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

public import PaperLib.FieldTheory.Finite.LinearizedFiber
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2606_01037.Defs

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Algebra.Algebra.ZMod

/-!
# Permutation Polynomials Over Finite Fields of Even Characteristic

This module formalizes Section 3 of Neranga Fernando and Bhitali Kousik, *A further study of
polynomial $g_{n,q}$ over finite fields* (`arXiv:2606.01037v1`), establishing permutation
criteria and new infinite and sporadic families of desirable triples $(n, e; 4)$ in even
characteristic under standard Lean axioms:

1. **Fernando–Hou trace-fiber permutation criterion (`isPermutation_of_traceSumPoly_fiber`,
   `isPermutation_of_traceSumPoly_fiber_div`, `isPermutation_of_traceSumPoly_fiber_gcd`)**:
   bridges the partial trace polynomial $S_e = \sum_{j=0}^{e-1} X^{q^j}$ (`traceSumPoly`) on any
   finite-field tower $F_0 \subseteq K \subseteq L$ directly to
   `FiniteField.isPermutation_of_rPowLinearizedFiber_div` and
   `FiniteField.isPermutation_of_rPowLinearizedFiber_gcd`.
2. **First even-characteristic infinite family (`eval_houPoly_four_family_one`,
   `eval_houPoly_four_family_one_factored`, `isPermutation_houPoly_four_family_one`,
   `isPermutation_reduced_four_family_one`, `isDesirable_four_family_one`)**: for
   $n = 1 + 2 \cdot 4^1 + 2 \cdot 4^2 + 4^e + 2 \cdot 4^{e+2}$ over any finite field $L$ of
   cardinality $4^e$ with $e > 2$ even and $10 \nmid e$, reduces $g_{n,4}$ on $L$ to
   $X^2 + S_e^2 + S_3 S_e + X^8 S_e^3 = S_e S_3 + (X + S_e^3 X^4)^2 + S_e^2$ and proves that
   both polynomials permute $L$, instantiated on $\mathbb{F}_{2^{12}}$ at
   $n = 135209$.
3. **Second even-characteristic infinite family (`eval_houPoly_four_family_two`,
   `isPermutation_houPoly_four_family_two`, `isDesirable_four_family_two`)**: for
   $n = 1 + 2 \cdot 4^2 + 2 \cdot 4^{e-1} + 4^e + 2 \cdot 4^{e+2}$ over any finite field $L$ of
   cardinality $4^e$ with $e > 3$ even and $10 \nmid e$, reduces $g_{n,4}$ on $L$ to
   $S_e S_3 + \bigl(S_e^3 (X + X^4) + (S_e^3 + 1) X^{4^{e-1}}\bigr)^2 + S_e^2$ and proves
   `IsDesirable L n e 4`, instantiated on $\mathbb{F}_{2^{12}}$ at
   $n = 137249$.
4. **Polynomial identity and $e = 5$ permutation theorem (`houPoly_four_sporadic_eq_mul`,
   `houPoly_four_sporadic_eq_add`, `isPermutation_houPoly_four_4289`,
   `isDesirable_four_4289`)**: proves $g_{n,4} = S_3^{4^{e-2}} S_{e-2} =
   S_e S_3^{4^{e-2}} + (S_2 S_3)^{4^{e-2}}$ in characteristic $2$ for
   $n = 1 + 3 \cdot 4^{e-2} + 4^{e+1}$ ($e > 2$) and deduces that $g_{4289, 4}$ permutes every
   finite field of cardinality $4^5$, instantiated on $\mathbb{F}_{2^{10}}$.

## Main declarations

- `Papers.arxiv_2606_01037.isPermutation_of_traceSumPoly_fiber`
- `Papers.arxiv_2606_01037.isPermutation_of_traceSumPoly_fiber_div`
- `Papers.arxiv_2606_01037.isPermutation_of_traceSumPoly_fiber_gcd`
- `Papers.arxiv_2606_01037.eval_houPoly_four_family_one`,
  `Papers.arxiv_2606_01037.eval_houPoly_four_family_one_factored`
- `Papers.arxiv_2606_01037.isPermutation_houPoly_four_family_one`,
  `Papers.arxiv_2606_01037.isPermutation_reduced_four_family_one`,
  `Papers.arxiv_2606_01037.isDesirable_four_family_one`
- `Papers.arxiv_2606_01037.isPermutation_houPoly_galoisField_two_twelve_135209`,
  `Papers.arxiv_2606_01037.isDesirable_galoisField_two_twelve_135209`
- `Papers.arxiv_2606_01037.eval_houPoly_four_family_two`,
  `Papers.arxiv_2606_01037.isPermutation_houPoly_four_family_two`,
  `Papers.arxiv_2606_01037.isDesirable_four_family_two`
- `Papers.arxiv_2606_01037.isPermutation_houPoly_galoisField_two_twelve_137249`,
  `Papers.arxiv_2606_01037.isDesirable_galoisField_two_twelve_137249`
- `Papers.arxiv_2606_01037.houPoly_four_sporadic_eq_mul`,
  `Papers.arxiv_2606_01037.houPoly_four_sporadic_eq_add`
- `Papers.arxiv_2606_01037.isPermutation_houPoly_four_4289`,
  `Papers.arxiv_2606_01037.isDesirable_four_4289`,
  `Papers.arxiv_2606_01037.isPermutation_houPoly_galoisField_two_ten_4289`,
  `Papers.arxiv_2606_01037.isDesirable_galoisField_two_ten_4289`

## Source correspondence

- `draftMay31.tex` (`arXiv:2606.01037v1`):
  - Section 3, Proposition 3.1 (`\label{P3.1}`, lines 297–348):
    `isPermutation_of_traceSumPoly_fiber`, `isPermutation_of_traceSumPoly_fiber_div`,
    `isPermutation_of_traceSumPoly_fiber_gcd`.
  - Section 3, Theorem 3.2 (`\label{T3.25}`, lines 352–372): `eval_houPoly_four_family_one`,
    `eval_houPoly_four_family_one_factored`, `isPermutation_houPoly_four_family_one`,
    `isPermutation_reduced_four_family_one`, `isDesirable_four_family_one`,
    `isDesirable_four_family_one_of_mod_ne_zero`.
  - Section 3, Example 3.3 (lines 376–380): `family_one_exp_six`,
    `isPermutation_houPoly_galoisField_two_twelve_135209`,
    `isDesirable_galoisField_two_twelve_135209`.
  - Section 3, Theorem 3.4 (`\label{T3.27}`, lines 392–417): `eval_houPoly_four_family_two`,
    `isPermutation_houPoly_four_family_two`, `isDesirable_four_family_two`,
    `isDesirable_four_family_two_of_mod_ne_zero`.
  - Section 3, Example 3.5 (lines 421–425): `family_two_exp_six`,
    `isPermutation_houPoly_galoisField_two_twelve_137249`,
    `isDesirable_galoisField_two_twelve_137249`.
  - Section 3, Proposition 3.6 (`\label{T4.5}`, lines 429–439): `houPoly_four_sporadic_eq_mul`,
    `houPoly_four_sporadic_eq_add`, `sporadic_exp_five`, `isPermutation_houPoly_four_4289`,
    `isDesirable_four_4289`, `isPermutation_houPoly_galoisField_two_ten_4289`,
    `isDesirable_galoisField_two_ten_4289`.

## Formalization Notes

None (the polynomial equalities for $g_{n,4}$ in Theorems 3.2 and 3.4 hold as polynomial-function
reductions modulo $X^{4^e} - X$ on $\mathbb{F}_{4^e}$, where $S_{e+2}(x) = S_e(x) + S_2(x)$ and
$S_e(x)^4 = S_e(x)$).
-/

@[expose] public section

namespace Papers.arxiv_2606_01037

open Finset Polynomial

/-! ### 1. Fernando–Hou Trace-Fiber Criterion (`Proposition 3.1`) -/

section TraceFiberCriterion

private lemma trace_comm_of_traceSumPoly (K : Type*) {L : Type*}
    [Field K] [Fintype K] [Field L] [Finite L] [Algebra K L] {f : L[X]}
    (h_comm : ∃ fBar : K[X], fBar.IsPermutation ∧
      ∀ x : L,
        (traceSumPoly L (Fintype.card K) (Module.finrank K L)).eval (f.eval x) =
          (fBar.map (algebraMap K L)).eval
            ((traceSumPoly L (Fintype.card K) (Module.finrank K L)).eval x)) :
    ∃ fBar : K[X], fBar.IsPermutation ∧
      ∀ x : L, Algebra.trace K L (f.eval x) = fBar.eval (Algebra.trace K L x) := by
  obtain ⟨fBar, hfBar_perm, hfBar_eq⟩ := h_comm
  refine ⟨fBar, hfBar_perm, fun x ↦ ?_⟩
  apply (algebraMap K L).injective
  have hx := hfBar_eq x
  rw [eval_traceSumPoly_finrank K (f.eval x), eval_traceSumPoly_finrank K x,
    eval_map_algebraMap, aeval_algebraMap_apply] at hx
  exact hx

private lemma trace_lin_of_traceSumPoly (F₀ K : Type*) [Field F₀] [Field K] [Fintype K]
    [Algebra F₀ K] {fc : K → Fin (Module.finrank F₀ K) → F₀[X]}
    (h_lin : ∀ c : K, ∀ i : Fin (Module.finrank F₀ K),
      (fc c i).IsQLinearized (Fintype.card K)) :
    ∀ c : K, ∀ i : Fin (Module.finrank F₀ K), (fc c i).IsQLinearized (Nat.card K) := by
  intro c i
  rw [Nat.card_eq_fintype_card]
  exact h_lin c i

private lemma trace_fiber_of_traceSumPoly (F₀ K : Type*) {L : Type*}
    [Field F₀] [Fintype F₀] [Field K] [Fintype K] [Field L] [Finite L]
    [Algebra F₀ K] [Algebra K L] [Algebra F₀ L] {f : L[X]}
    {fc : K → Fin (Module.finrank F₀ K) → F₀[X]}
    {ac : K → Fin (Module.finrank F₀ K) → K}
    {bc : K → L}
    (h_fiber : ∀ c : K, ∀ x : L,
      (traceSumPoly L (Fintype.card K) (Module.finrank K L)).eval x = algebraMap K L c →
      f.eval x = (∑ i : Fin (Module.finrank F₀ K),
        algebraMap K L (ac c i) *
          ((fc c i).map (algebraMap F₀ L)).eval x ^ Fintype.card F₀ ^ i.1) + bc c) :
    ∀ c : K, ∀ x : L, Algebra.trace K L x = c →
      f.eval x = (∑ i : Fin (Module.finrank F₀ K),
        algebraMap K L (ac c i) *
          ((fc c i).map (algebraMap F₀ L)).eval x ^ Nat.card F₀ ^ i.1) + bc c := by
  intro c x htr
  have heval : (traceSumPoly L (Fintype.card K) (Module.finrank K L)).eval x =
      algebraMap K L c := by
    rw [eval_traceSumPoly_finrank K x, htr]
  simpa only [Nat.card_eq_fintype_card] using h_fiber c x heval

/-- **Fernando–Hou $q$-linearized trace-fiber criterion** in terms of `traceSumPoly`: over a
tower of finite fields $F_0 \subseteq K \subseteq L$ with $r = |F_0|$, $m = [K : F_0]$,
$q = |K| = r^m$, $e = [L : K]$, and $S_e = \mathrm{traceSumPoly}(L, q, e)$, a polynomial
$f \in L[X]$ permutes $L$ whenever:
1. there exists a permutation polynomial $\bar{f} \in K[X]$ with
   $S_e(f(x)) = \bar{f}(S_e(x))$ for all $x \in L$;
2. on each fiber $S_e(x) = c$ ($c \in K$), $f(x) = \sum_{i=0}^{m-1} a_{c,i} f_{c,i}(x)^{r^i} +
   b_c$ for $q$-linearized polynomials $f_{c,i} \in F_0[X]$;
3. for every $c \in K$, $\det A_c \in K[X]$ is coprime to $\sum_{j=0}^{e-1} X^j$. -/
theorem isPermutation_of_traceSumPoly_fiber (F₀ K : Type*) {L : Type*}
    [Field F₀] [Fintype F₀] [Field K] [Fintype K] [Field L] [Finite L]
    [Algebra F₀ K] [Algebra K L] [Algebra F₀ L] [IsScalarTower F₀ K L]
    {f : L[X]}
    (fc : K → Fin (Module.finrank F₀ K) → F₀[X])
    (ac : K → Fin (Module.finrank F₀ K) → K)
    (bc : K → L)
    (h_comm : ∃ fBar : K[X], fBar.IsPermutation ∧
      ∀ x : L,
        (traceSumPoly L (Fintype.card K) (Module.finrank K L)).eval (f.eval x) =
          (fBar.map (algebraMap K L)).eval
            ((traceSumPoly L (Fintype.card K) (Module.finrank K L)).eval x))
    (h_lin : ∀ c : K, ∀ i : Fin (Module.finrank F₀ K),
      (fc c i).IsQLinearized (Fintype.card K))
    (h_fiber : ∀ c : K, ∀ x : L,
      (traceSumPoly L (Fintype.card K) (Module.finrank K L)).eval x = algebraMap K L c →
      f.eval x = (∑ i : Fin (Module.finrank F₀ K),
        algebraMap K L (ac c i) *
          ((fc c i).map (algebraMap F₀ L)).eval x ^ Fintype.card F₀ ^ i.1) + bc c)
    (h_coprime : ∀ c : K,
      IsCoprime (FiniteField.linearizedFiberMatrix F₀ K (ac c) (fc c)).det
        (∑ j ∈ Finset.range (Module.finrank K L), (X : K[X]) ^ j)) :
    f.IsPermutation :=
  FiniteField.isPermutation_of_rPowLinearizedFiber F₀ K fc ac bc
    (trace_comm_of_traceSumPoly K h_comm) (trace_lin_of_traceSumPoly F₀ K h_lin)
    (trace_fiber_of_traceSumPoly F₀ K h_fiber) h_coprime

/-- Quotient-polynomial formulation of `isPermutation_of_traceSumPoly_fiber` using
$(X^e - 1) / (X - 1)$ in `IsCoprime`. -/
theorem isPermutation_of_traceSumPoly_fiber_div (F₀ K : Type*) {L : Type*}
    [Field F₀] [Fintype F₀] [Field K] [Fintype K] [Field L] [Finite L]
    [Algebra F₀ K] [Algebra K L] [Algebra F₀ L] [IsScalarTower F₀ K L]
    {f : L[X]}
    (fc : K → Fin (Module.finrank F₀ K) → F₀[X])
    (ac : K → Fin (Module.finrank F₀ K) → K)
    (bc : K → L)
    (h_comm : ∃ fBar : K[X], fBar.IsPermutation ∧
      ∀ x : L,
        (traceSumPoly L (Fintype.card K) (Module.finrank K L)).eval (f.eval x) =
          (fBar.map (algebraMap K L)).eval
            ((traceSumPoly L (Fintype.card K) (Module.finrank K L)).eval x))
    (h_lin : ∀ c : K, ∀ i : Fin (Module.finrank F₀ K),
      (fc c i).IsQLinearized (Fintype.card K))
    (h_fiber : ∀ c : K, ∀ x : L,
      (traceSumPoly L (Fintype.card K) (Module.finrank K L)).eval x = algebraMap K L c →
      f.eval x = (∑ i : Fin (Module.finrank F₀ K),
        algebraMap K L (ac c i) *
          ((fc c i).map (algebraMap F₀ L)).eval x ^ Fintype.card F₀ ^ i.1) + bc c)
    (h_coprime : ∀ c : K,
      IsCoprime (FiniteField.linearizedFiberMatrix F₀ K (ac c) (fc c)).det
        (((X : K[X]) ^ Module.finrank K L - 1) / (X - 1))) :
    f.IsPermutation :=
  FiniteField.isPermutation_of_rPowLinearizedFiber_div F₀ K fc ac bc
    (trace_comm_of_traceSumPoly K h_comm) (trace_lin_of_traceSumPoly F₀ K h_lin)
    (trace_fiber_of_traceSumPoly F₀ K h_fiber) h_coprime

/-- Euclidean-GCD formulation of `isPermutation_of_traceSumPoly_fiber` assuming
`EuclideanDomain.gcd (det A_c) ((X ^ e - 1) / (X - 1)) = 1` for every $c \in K$. -/
theorem isPermutation_of_traceSumPoly_fiber_gcd (F₀ K : Type*) {L : Type*}
    [Field F₀] [Fintype F₀] [Field K] [Fintype K] [DecidableEq K] [Field L] [Finite L]
    [Algebra F₀ K] [Algebra K L] [Algebra F₀ L] [IsScalarTower F₀ K L]
    {f : L[X]}
    (fc : K → Fin (Module.finrank F₀ K) → F₀[X])
    (ac : K → Fin (Module.finrank F₀ K) → K)
    (bc : K → L)
    (h_comm : ∃ fBar : K[X], fBar.IsPermutation ∧
      ∀ x : L,
        (traceSumPoly L (Fintype.card K) (Module.finrank K L)).eval (f.eval x) =
          (fBar.map (algebraMap K L)).eval
            ((traceSumPoly L (Fintype.card K) (Module.finrank K L)).eval x))
    (h_lin : ∀ c : K, ∀ i : Fin (Module.finrank F₀ K),
      (fc c i).IsQLinearized (Fintype.card K))
    (h_fiber : ∀ c : K, ∀ x : L,
      (traceSumPoly L (Fintype.card K) (Module.finrank K L)).eval x = algebraMap K L c →
      f.eval x = (∑ i : Fin (Module.finrank F₀ K),
        algebraMap K L (ac c i) *
          ((fc c i).map (algebraMap F₀ L)).eval x ^ Fintype.card F₀ ^ i.1) + bc c)
    (h_gcd : ∀ c : K,
      EuclideanDomain.gcd (FiniteField.linearizedFiberMatrix F₀ K (ac c) (fc c)).det
        (((X : K[X]) ^ Module.finrank K L - 1) / (X - 1)) = 1) :
    f.IsPermutation :=
  FiniteField.isPermutation_of_rPowLinearizedFiber_gcd F₀ K fc ac bc
    (trace_comm_of_traceSumPoly K h_comm) (trace_lin_of_traceSumPoly F₀ K h_lin)
    (trace_fiber_of_traceSumPoly F₀ K h_fiber) h_gcd

end TraceFiberCriterion

/-! ### 2. Characteristic-2 Shift Identities and Finite-Field Helpers -/

section CharTwoHelpers

private lemma add_self_charTwo {R : Type*} [Ring R] [CharP R 2] (x : R) : x + x = 0 := by
  have h2 : ((2 : ℕ) : R) = 0 := (CharP.cast_eq_zero_iff R 2 2).mpr dvd_rfl
  rw [← two_mul, ← Nat.cast_ofNat (n := 2), h2, zero_mul]

private lemma neg_eq_self_charTwo {R : Type*} [Ring R] [CharP R 2] (x : R) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (add_self_charTwo x)

private lemma sub_eq_add_charTwo {R : Type*} [Ring R] [CharP R 2] (x y : R) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self_charTwo]

private lemma sq_add_charTwo {R : Type*} [CommRing R] [CharP R 2] (x y : R) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2 : ((2 : ℕ) : R) = 0 := (CharP.cast_eq_zero_iff R 2 2).mpr dvd_rfl
  calc (x + y) ^ 2 = x ^ 2 + ((2 : ℕ) : R) * (x * y) + y ^ 2 := by push_cast; ring
    _ = x ^ 2 + y ^ 2 := by rw [h2, zero_mul, add_zero]

private lemma pow_four_add_charTwo {R : Type*} [CommRing R] [CharP R 2] (x y : R) :
    (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
  calc (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
    _ = (x ^ 2 + y ^ 2) ^ 2 := by rw [sq_add_charTwo]
    _ = (x ^ 2) ^ 2 + (y ^ 2) ^ 2 := by rw [sq_add_charTwo]
    _ = x ^ 4 + y ^ 4 := by ring

private lemma charP_poly_two (R : Type*) [CommRing R] [CharP R 2] : CharP R[X] 2 :=
  (RingHom.charP_iff C C_injective 2).mp inferInstance

private lemma houPoly_four_three (R : Type*) [CommRing R] [CharP R 2] :
    houPoly R 4 3 = 1 :=
  houPoly_pred_of_charTwo R (q := 4) (by decide)

private lemma houPoly_four_four (R : Type*) [CommRing R] : houPoly R 4 4 = 0 :=
  houPoly_self_of_three_le R (by decide)

private lemma houPoly_four_five (R : Type*) [CommRing R] : houPoly R 4 5 = 0 := by
  rw [houPoly_of_ge (by decide) (by decide), show 5 - 4 = 1 by decide,
    houPoly_of_lt (by decide), houPoly_of_lt (by decide), mul_zero, add_zero]

private lemma houPoly_four_six (R : Type*) [CommRing R] [CharP R 2] :
    houPoly R 4 6 = 1 := by
  rw [houPoly_of_ge (by decide) (by decide), show 6 - 4 = 2 by decide,
    houPoly_of_lt (by decide), show 2 + 1 = 3 by decide, houPoly_four_three R,
    mul_zero, zero_add]

private lemma houPoly_four_seven (R : Type*) [CommRing R] [CharP R 2] :
    houPoly R 4 7 = X := by
  rw [houPoly_of_ge (by decide) (by decide), show 7 - 4 = 3 by decide,
    houPoly_four_three R, show 3 + 1 = 4 by decide, houPoly_four_four R, mul_one, add_zero]

private lemma houPoly_four_eight (R : Type*) [CommRing R] : houPoly R 4 8 = 0 := by
  rw [houPoly_of_ge (by decide) (by decide), show 8 - 4 = 4 by decide,
    houPoly_four_four R, show 4 + 1 = 5 by decide, houPoly_four_five R, mul_zero, add_zero]

private lemma houPoly_four_add_pow {R : Type*} [CommRing R] [CharP R 2] (l k : ℕ) :
    houPoly R 4 (l + 4 ^ k) = houPoly R 4 (l + 1) + traceSumPoly R 4 k * houPoly R 4 l :=
  houPoly_add_pow Nat.prime_two (by decide : 4 = 2 ^ 2) (by decide) l k

private lemma houPoly_four_add_two_mul_pow {R : Type*} [CommRing R] [CharP R 2] (l k : ℕ) :
    houPoly R 4 (l + 2 * 4 ^ k) =
      houPoly R 4 (l + 2) + traceSumPoly R 4 k ^ 2 * houPoly R 4 l := by
  rw [houPoly_add_mul_pow Nat.prime_two (by decide : 4 = 2 ^ 2) (by decide) l 2 k]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h2 : ((Nat.choose 2 1 : ℕ) : R[X]) = 0 := by
    have hc : Nat.choose 2 1 = 2 := by decide
    rw [hc, ← C_eq_natCast, (CharP.cast_eq_zero_iff R 2 2).mpr dvd_rfl, map_zero]
  have h0 : Nat.choose 2 0 = 1 := by decide
  have h22 : Nat.choose 2 2 = 1 := by decide
  rw [h0, h2, h22]
  simp only [Nat.cast_one, pow_zero, one_mul, zero_mul, add_zero, Nat.sub_zero, Nat.sub_self,
    add_zero]

private lemma houPoly_four_five_term {R : Type*} [CommRing R] [CharP R 2] (a b e c : ℕ) :
    houPoly R 4 (1 + 2 * 4 ^ a + 2 * 4 ^ b + 4 ^ e + 2 * 4 ^ c) =
      (traceSumPoly R 4 a ^ 2 * traceSumPoly R 4 b ^ 2 +
        traceSumPoly R 4 a ^ 2 * traceSumPoly R 4 c ^ 2 +
        traceSumPoly R 4 b ^ 2 * traceSumPoly R 4 c ^ 2) * traceSumPoly R 4 e +
      (traceSumPoly R 4 a ^ 2 + traceSumPoly R 4 b ^ 2 + traceSumPoly R 4 c ^ 2) +
      X * traceSumPoly R 4 e := by
  have : CharP R[X] 2 := charP_poly_two R
  rw [houPoly_four_add_two_mul_pow,
    show 1 + 2 * 4 ^ a + 2 * 4 ^ b + 4 ^ e + 2 = 3 + 2 * 4 ^ a + 2 * 4 ^ b + 4 ^ e by omega,
    houPoly_four_add_pow, houPoly_four_add_pow,
    show 3 + 2 * 4 ^ a + 2 * 4 ^ b + 1 = 4 + 2 * 4 ^ a + 2 * 4 ^ b by omega,
    show 1 + 2 * 4 ^ a + 2 * 4 ^ b + 1 = 2 + 2 * 4 ^ a + 2 * 4 ^ b by omega]
  simp only [houPoly_four_add_two_mul_pow]
  rw [show 4 + 2 * 4 ^ a + 2 = 6 + 2 * 4 ^ a by omega,
    show 3 + 2 * 4 ^ a + 2 = 5 + 2 * 4 ^ a by omega,
    show 2 + 2 * 4 ^ a + 2 = 4 + 2 * 4 ^ a by omega,
    show 1 + 2 * 4 ^ a + 2 = 3 + 2 * 4 ^ a by omega]
  simp only [houPoly_four_add_two_mul_pow]
  norm_num only [Nat.reduceAdd]
  rw [houPoly_of_lt (n := 1) (by decide), houPoly_of_lt (n := 2) (by decide),
    houPoly_four_three R, houPoly_four_four R, houPoly_four_five R, houPoly_four_six R,
    houPoly_four_seven R, houPoly_four_eight R]
  ring

private lemma charP_two_of_card_eq_four_pow (L : Type*) [Field L] [Fintype L] {e : ℕ}
    (hcard : Fintype.card L = 4 ^ e) : CharP L 2 := by
  obtain ⟨k, hp, hk⟩ := FiniteField.card L (ringChar L)
  have hdvd_pow : ringChar L ∣ 2 ^ (2 * e) := by
    have h4 : 4 ^ e = 2 ^ (2 * e) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    rw [← h4, ← hcard, hk]
    exact dvd_pow_self (ringChar L) k.ne_zero
  have hp2 : ringChar L = 2 :=
    (Nat.prime_two.eq_one_or_self_of_dvd _ (hp.dvd_of_dvd_pow hdvd_pow)).resolve_left hp.ne_one
  exact ringChar.of_eq hp2

private lemma finrank_zmod_two_of_card_eq_four_pow (L : Type*) [Field L] [Fintype L]
    [Algebra (ZMod 2) L] {e : ℕ} (hcard : Fintype.card L = 4 ^ e) :
    Module.finrank (ZMod 2) L = 2 * e := by
  have hnat : Nat.card L = 2 ^ Module.finrank (ZMod 2) L := by
    simpa [Nat.card_zmod] using Module.natCard_eq_pow_finrank (K := ZMod 2) (V := L)
  have h4 : Nat.card L = 2 ^ (2 * e) := by
    rw [Nat.card_eq_fintype_card, hcard, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  exact Nat.pow_right_injective (by decide : 1 < 2) (hnat.symm.trans h4)

private lemma pow_four_pow_eq_self {L : Type*} [Field L] [Fintype L] {e : ℕ}
    (hcard : Fintype.card L = 4 ^ e) (x : L) : x ^ (4 ^ e) = x := by
  simpa [hcard] using FiniteField.pow_card x

private lemma eval_traceSumPoly_four_add {R : Type*} [CommRing R] [CharP R 2] (k : ℕ) (x y : R) :
    (traceSumPoly R 4 k).eval (x + y) =
      (traceSumPoly R 4 k).eval x + (traceSumPoly R 4 k).eval y := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [eval_traceSumPoly, eval_traceSumPoly, eval_traceSumPoly, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show 4 ^ j = 2 ^ (2 * j) by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul],
    add_pow_char_pow]

private lemma eval_traceSumPoly_four_sq {R : Type*} [CommRing R] [CharP R 2] (k : ℕ) (x : R) :
    (traceSumPoly R 4 k).eval (x ^ 2) = ((traceSumPoly R 4 k).eval x) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [traceSumPoly_succ, eval_add, eval_pow, eval_X, eval_add, eval_pow, eval_X,
      sq_add_charTwo, ih, ← pow_mul, ← pow_mul, mul_comm 2 (4 ^ k)]

private lemma eval_traceSumPoly_four_pow_four_self {L : Type*} [Field L] [Fintype L] [CharP L 2]
    {e : ℕ} (hcard : Fintype.card L = 4 ^ e) (x : L) :
    ((traceSumPoly L 4 e).eval x) ^ 4 = (traceSumPoly L 4 e).eval x := by
  have h1 := congrArg (fun p : L[X] ↦ p.eval x)
    (traceSumPoly_succ_eq_X_add_pow (R := L) Nat.prime_two (by decide : 4 = 2 ^ 2) e)
  have h2 := congrArg (fun p : L[X] ↦ p.eval x) (traceSumPoly_succ L 4 e)
  simp only [eval_add, eval_X, eval_pow] at h1 h2
  rw [pow_four_pow_eq_self hcard x] at h2
  set s := (traceSumPoly L 4 e).eval x
  have hdiff : (s + x) - (x + s ^ 4) = 0 := sub_eq_zero.mpr (h2.symm.trans h1)
  rw [sub_eq_add_charTwo] at hdiff
  calc s ^ 4 = (s + s) + s ^ 4 := by rw [add_self_charTwo, zero_add]
    _ = (s + s ^ 4) + s := by ring
    _ = ((s + x) + (x + s ^ 4)) + s := by
          congr 1
          calc s + s ^ 4 = s + (x + x) + s ^ 4 := by rw [add_self_charTwo, add_zero]
            _ = (s + x) + (x + s ^ 4) := by ring
    _ = s := by rw [hdiff, zero_add]

private lemma eval_traceSumPoly_four_arg_pow_four {L : Type*} [Field L] [Fintype L] [CharP L 2]
    {e : ℕ} (hcard : Fintype.card L = 4 ^ e) (x : L) :
    (traceSumPoly L 4 e).eval (x ^ 4) = (traceSumPoly L 4 e).eval x := by
  have hcomp := congrArg (fun p : L[X] ↦ p.eval x)
    (traceSumPoly_comp_X_pow_eq_pow (R := L) Nat.prime_two (by decide : 4 = 2 ^ 2) e 1)
  simp only [eval_comp, eval_pow, eval_X, pow_one] at hcomp
  exact hcomp.trans (eval_traceSumPoly_four_pow_four_self hcard x)

private lemma eval_traceSumPoly_four_mul_of_pow_four {R : Type*} [CommRing R] {a : R}
    (ha : a ^ 4 = a) (k : ℕ) (x : R) :
    (traceSumPoly R 4 k).eval (a * x) = a * (traceSumPoly R 4 k).eval x := by
  have ha_pow : ∀ j : ℕ, a ^ (4 ^ j) = a := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, ih, ha]
  rw [eval_traceSumPoly, eval_traceSumPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow, ha_pow j]

private lemma eval_traceSumPoly_four_of_pow_four_of_even {R : Type*} [CommRing R] [CharP R 2]
    {a : R} (ha : a ^ 4 = a) {e : ℕ} (he : Even e) :
    (traceSumPoly R 4 e).eval a = 0 := by
  rw [eval_traceSumPoly]
  have hconst : ∀ j : ℕ, a ^ (4 ^ j) = a := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_mul, ih, ha]
  rw [Finset.sum_congr rfl fun j _ ↦ hconst j, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rcases he with ⟨m, rfl⟩
  have h2m : ((m + m : ℕ) : R) = 0 :=
    (CharP.cast_eq_zero_iff R 2 (m + m)).mpr ⟨m, by omega⟩
  rw [h2m, zero_mul]

private lemma not_five_dvd_of_even_of_not_ten_dvd {e : ℕ} (he_even : Even e)
    (he_ten : ¬ 10 ∣ e) : ¬ 5 ∣ e := by
  intro h5
  have h2 : 2 ∣ e := even_iff_two_dvd.mp he_even
  exact he_ten ((Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 5) h2 h5))

private lemma det_linearizedFiberMatrix_two (F₀ K : Type*) [Field F₀] [Field K]
    [Algebra F₀ K] (hm : Module.finrank F₀ K = 2)
    (a : Fin (Module.finrank F₀ K) → K) (f : Fin (Module.finrank F₀ K) → F₀[X]) :
    (FiniteField.linearizedFiberMatrix F₀ K a f).det =
      (C (a ⟨0, by omega⟩) *
        ((f ⟨0, by omega⟩).qAssociate (Nat.card K)).map (algebraMap F₀ K)) *
      (C (a ⟨0, by omega⟩ ^ Nat.card F₀) *
        ((f ⟨0, by omega⟩).qAssociate (Nat.card K)).map (algebraMap F₀ K)) -
      (C (a ⟨1, by omega⟩) *
        ((f ⟨1, by omega⟩).qAssociate (Nat.card K)).map (algebraMap F₀ K)) *
      (C (a ⟨1, by omega⟩ ^ Nat.card F₀) *
        ((f ⟨1, by omega⟩).qAssociate (Nat.card K)).map (algebraMap F₀ K) * X) := by
  rw [← Matrix.det_reindex_self (finCongr hm), Matrix.det_fin_two]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  have h0_eq : (finCongr hm).symm 0 = ⟨0, by omega⟩ := Fin.ext (by simp)
  have h1_eq : (finCongr hm).symm 1 = ⟨1, by omega⟩ := Fin.ext (by simp)
  rw [h0_eq, h1_eq,
    FiniteField.linearizedFiberMatrix_apply_le F₀ K a f (by dsimp only; omega),
    FiniteField.linearizedFiberMatrix_apply_le F₀ K a f (by dsimp only; omega),
    FiniteField.linearizedFiberMatrix_apply_le F₀ K a f (by dsimp only; omega),
    FiniteField.linearizedFiberMatrix_apply_lt F₀ K a f (by dsimp only; omega)]
  simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one,
    show Module.finrank F₀ K + 0 - 1 = 1 by omega]

private lemma qAssociate_four_S2 {R : Type*} [Semiring R] :
    (X + X ^ 4 : R[X]).qAssociate 4 = 1 + X := by
  have h4 : (X ^ 4 : R[X]) = X ^ 4 ^ 1 := by norm_num
  rw [h4, Polynomial.qAssociate_add, Polynomial.qAssociate_X (by decide),
    Polynomial.qAssociate_X_pow (by decide) 1, pow_one]

private lemma qAssociate_four_S3 {R : Type*} [Semiring R] :
    (X + X ^ 4 + X ^ 16 : R[X]).qAssociate 4 = 1 + X + X ^ 2 := by
  have h16 : (X ^ 16 : R[X]) = X ^ 4 ^ 2 := by norm_num
  rw [h16, Polynomial.qAssociate_add, qAssociate_four_S2,
    Polynomial.qAssociate_X_pow (by decide) 2]

private lemma sum_fin_two_of_eq {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : m = 2)
    (g : Fin m → M) :
    (∑ i : Fin m, g i) = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ := by
  subst hm
  exact Fin.sum_univ_two g

private lemma det_four_fiber_ne_zero {K : Type*} [CommRing K] [CharP K 2] {c : K}
    (hc3 : c ^ 3 = 1) :
    C c * (1 + X + X ^ 2) * (C (c ^ 2) * (1 + X + X ^ 2)) - (1 + X) * ((1 + X) * X) =
      (1 + X + X ^ 2 + X ^ 3 + X ^ 4 : K[X]) := by
  have : CharP K[X] 2 := charP_poly_two K
  have hc_prod : (C c * C (c ^ 2) : K[X]) = 1 := by rw [← C_mul, ← pow_succ', hc3, C_1]
  rw [sub_eq_add_charTwo,
    show C c * (1 + X + X ^ 2) * (C (c ^ 2) * (1 + X + X ^ 2)) =
      (C c * C (c ^ 2)) * (1 + X + X ^ 2) ^ 2 by ring,
    hc_prod, one_mul, sq_add_charTwo, sq_add_charTwo, one_pow, ← pow_mul,
    show (1 + X) * ((1 + X) * X) = X * (1 + X) ^ 2 by ring, sq_add_charTwo, one_pow]
  ring

end CharTwoHelpers

/-! ### 3. First Infinite Family (`Theorem 3.2` and `Example 3.3`) -/

section FirstInfiniteFamily

/-- Over any finite field $L$ of cardinality $4^e$ ($e > 0$), for
$n = 1 + 2 \cdot 4^1 + 2 \cdot 4^2 + 4^e + 2 \cdot 4^{e+2}$ and every $x \in L$,
$g_{n,4}(x) = (X^2 + S_e^2 + S_3 S_e + X^8 S_e^3)(x)$. -/
theorem eval_houPoly_four_family_one {L : Type*} [Field L] [Fintype L] {e : ℕ}
    (hcard : Fintype.card L = 4 ^ e) (x : L) :
    (houPoly L 4 (1 + 2 * 4 ^ 1 + 2 * 4 ^ 2 + 4 ^ e + 2 * 4 ^ (e + 2))).eval x =
      (X ^ 2 + traceSumPoly L 4 e ^ 2 + traceSumPoly L 4 3 * traceSumPoly L 4 e +
        X ^ 8 * traceSumPoly L 4 e ^ 3 : L[X]).eval x := by
  have : CharP L 2 := charP_two_of_card_eq_four_pow L hcard
  rw [houPoly_four_five_term 1 2 e (e + 2)]
  set s := (traceSumPoly L 4 e).eval x
  have hSe2 : (traceSumPoly L 4 (e + 2)).eval x = s + (traceSumPoly L 4 2).eval x := by
    rw [traceSumPoly_add L 4 e 2, eval_add, eval_comp, eval_pow, eval_X,
      pow_four_pow_eq_self hcard x]
  have hS1 : (traceSumPoly L 4 1).eval x = x := by simp
  have hS2 : (traceSumPoly L 4 2).eval x = x + x ^ 4 := by simp [traceSumPoly_two]
  have hS3 : (traceSumPoly L 4 3).eval x = x + x ^ 4 + x ^ 16 := by simp [traceSumPoly_three]
  simp only [eval_add, eval_mul, eval_pow, eval_X, hSe2, hS1, hS2, hS3]
  change ((x ^ 2 * (x + x ^ 4) ^ 2 + x ^ 2 * (s + (x + x ^ 4)) ^ 2 +
        (x + x ^ 4) ^ 2 * (s + (x + x ^ 4)) ^ 2) * s +
      (x ^ 2 + (x + x ^ 4) ^ 2 + (s + (x + x ^ 4)) ^ 2) + x * s) =
    x ^ 2 + s ^ 2 + (x + x ^ 4 + x ^ 16) * s + x ^ 8 * s ^ 3
  have hsq1 : (s + (x + x ^ 4)) ^ 2 = s ^ 2 + x ^ 2 + x ^ 8 := by
    rw [sq_add_charTwo, sq_add_charTwo, ← pow_mul, add_assoc]
  have hsq2 : (x + x ^ 4) ^ 2 = x ^ 2 + x ^ 8 := by rw [sq_add_charTwo, ← pow_mul]
  rw [hsq1, hsq2]
  have hexp :
      (x ^ 2 * (x ^ 2 + x ^ 8) + x ^ 2 * (s ^ 2 + x ^ 2 + x ^ 8) +
          (x ^ 2 + x ^ 8) * (s ^ 2 + x ^ 2 + x ^ 8)) * s +
        (x ^ 2 + (x ^ 2 + x ^ 8) + (s ^ 2 + x ^ 2 + x ^ 8)) + x * s =
      (x ^ 2 + s ^ 2 + (x + x ^ 4 + x ^ 16) * s + x ^ 8 * s ^ 3) +
        ((x ^ 2 * s ^ 3 + x ^ 2 * s ^ 3) + (x ^ 4 * s + x ^ 4 * s) +
          (x ^ 10 * s + x ^ 10 * s) + (x ^ 10 * s + x ^ 10 * s) +
          (x ^ 2 + x ^ 2) + (x ^ 8 + x ^ 8)) := by
    ring
  rw [hexp]
  simp only [add_self_charTwo, add_zero]

/-- Factored evaluation identity on $L$ ($|L| = 4^e$): for
$n = 1 + 2 \cdot 4^1 + 2 \cdot 4^2 + 4^e + 2 \cdot 4^{e+2}$,
$g_{n,4}(x) = \bigl(S_e S_3 + (X + S_e^3 X^4)^2 + S_e^2\bigr)(x)$. -/
theorem eval_houPoly_four_family_one_factored {L : Type*} [Field L] [Fintype L] {e : ℕ}
    (hcard : Fintype.card L = 4 ^ e) (x : L) :
    (houPoly L 4 (1 + 2 * 4 ^ 1 + 2 * 4 ^ 2 + 4 ^ e + 2 * 4 ^ (e + 2))).eval x =
      (traceSumPoly L 4 e * traceSumPoly L 4 3 +
        (X + traceSumPoly L 4 e ^ 3 * X ^ 4) ^ 2 + traceSumPoly L 4 e ^ 2 : L[X]).eval x := by
  have : CharP L 2 := charP_two_of_card_eq_four_pow L hcard
  rw [eval_houPoly_four_family_one hcard x]
  set s := (traceSumPoly L 4 e).eval x
  have hs4 : s ^ 4 = s := eval_traceSumPoly_four_pow_four_self hcard x
  have hs6 : s ^ 6 = s ^ 3 := by
    calc s ^ 6 = s ^ 4 * s ^ 2 := by ring
      _ = s * s ^ 2 := by rw [hs4]
      _ = s ^ 3 := by ring
  simp only [eval_add, eval_mul, eval_pow, eval_X]
  change x ^ 2 + s ^ 2 + ((traceSumPoly L 4 3).eval x) * s + x ^ 8 * s ^ 3 =
    s * ((traceSumPoly L 4 3).eval x) + (x + s ^ 3 * x ^ 4) ^ 2 + s ^ 2
  rw [sq_add_charTwo, mul_pow, ← pow_mul, ← pow_mul, hs6]
  ring

/-- Over any finite field $L$ of cardinality $4^e$ where $e > 2$ is even and $10 \nmid e$, the
reduced polynomial $X^2 + S_e^2 + S_3 S_e + X^8 S_e^3 \in L[X]$ is a permutation polynomial of
$L$. -/
theorem isPermutation_reduced_four_family_one {L : Type*} [Field L] [Fintype L] {e : ℕ}
    (hcard : Fintype.card L = 4 ^ e) (he_gt : 2 < e) (he_even : Even e) (he_ten : ¬ 10 ∣ e) :
    (X ^ 2 + traceSumPoly L 4 e ^ 2 + traceSumPoly L 4 3 * traceSumPoly L 4 e +
      X ^ 8 * traceSumPoly L 4 e ^ 3 : L[X]).IsPermutation := by
  classical
  have : CharP L 2 := charP_two_of_card_eq_four_pow L hcard
  let F₀ := ZMod 2
  let _ : Algebra F₀ L := ZMod.algebra L 2
  have hfin_L : Module.finrank F₀ L = 2 * e := finrank_zmod_two_of_card_eq_four_pow L hcard
  have hdvd2 : 2 ∣ Module.finrank F₀ L := by rw [hfin_L]; exact dvd_mul_right 2 e
  let K_sub : IntermediateField F₀ L := IntermediateField.frobeniusPow F₀ L 2
  let K := ↥K_sub
  let _ : Fintype K := Fintype.ofFinite K
  have hm : Module.finrank F₀ K = 2 := IntermediateField.finrank_frobeniusPow_of_dvd hdvd2
  have hq_nat : Nat.card K = 4 := by
    rw [IntermediateField.natCard_frobeniusPow_of_dvd hdvd2, Nat.card_zmod]
    decide
  have hq : Fintype.card K = 4 := Nat.card_eq_fintype_card.symm.trans hq_nat
  have hr : Fintype.card F₀ = 2 := ZMod.card 2
  have hr_nat : Nat.card F₀ = 2 := Nat.card_zmod 2
  have he_fin : Module.finrank K L = e := by
    have hmul := Module.finrank_mul_finrank F₀ K L
    rw [hm, hfin_L] at hmul
    omega
  have : CharP K 2 :=
    (RingHom.charP_iff (algebraMap K L) (algebraMap K L).injective 2).mpr inferInstance
  set P : L[X] := X ^ 2 + traceSumPoly L 4 e ^ 2 + traceSumPoly L 4 3 * traceSumPoly L 4 e +
    X ^ 8 * traceSumPoly L 4 e ^ 3
  have hP_eval : ∀ x : L, P.eval x =
      (traceSumPoly L 4 e).eval x * (traceSumPoly L 4 3).eval x +
        (x + ((traceSumPoly L 4 e).eval x) ^ 3 * x ^ 4) ^ 2 +
        ((traceSumPoly L 4 e).eval x) ^ 2 := fun x ↦ by
    have h1 := (eval_houPoly_four_family_one hcard x).symm.trans
      (eval_houPoly_four_family_one_factored hcard x)
    simpa [P] using h1
  let fc : K → Fin (Module.finrank F₀ K) → F₀[X] := fun c i ↦
    if i.1 = 0 then X + X ^ 4 + X ^ 16
    else if c = 0 then X else X + X ^ 4
  let ac : K → Fin (Module.finrank F₀ K) → K := fun c i ↦
    if i.1 = 0 then c else 1
  let bc : K → L := fun c ↦ algebraMap K L (c ^ 2)
  refine isPermutation_of_traceSumPoly_fiber F₀ K fc ac bc ?_ ?_ ?_ ?_
  · refine ⟨X ^ 2, ?_, fun x ↦ ?_⟩
    · rw [FiniteField.isPermutation_X_pow_iff (by decide : 0 < 2), hq_nat]
      decide
    · rw [hq, he_fin, Polynomial.map_pow, Polynomial.map_X, eval_pow, eval_X, hP_eval x]
      set s := (traceSumPoly L 4 e).eval x
      have hs4 : s ^ 4 = s := eval_traceSumPoly_four_pow_four_self hcard x
      have hs2_4 : (s ^ 2) ^ 4 = s ^ 2 := by
        calc (s ^ 2) ^ 4 = (s ^ 4) ^ 2 := by ring
          _ = s ^ 2 := by rw [hs4]
      rw [eval_traceSumPoly_four_add, eval_traceSumPoly_four_add,
        eval_traceSumPoly_four_of_pow_four_of_even hs2_4 he_even, add_zero,
        eval_traceSumPoly_four_mul_of_pow_four hs4, eval_traceSumPoly_four_sq,
        eval_traceSumPoly_four_add]
      have hs3_4 : (s ^ 3) ^ 4 = s ^ 3 := by
        calc (s ^ 3) ^ 4 = (s ^ 4) ^ 3 := by ring
          _ = s ^ 3 := by rw [hs4]
      rw [eval_traceSumPoly_four_mul_of_pow_four hs3_4,
        eval_traceSumPoly_four_arg_pow_four hcard x]
      have hquad0 : s + s ^ 3 * s = 0 := by
        calc s + s ^ 3 * s = s + s ^ 4 := by ring
          _ = s + s := by rw [hs4]
          _ = 0 := add_self_charTwo s
      have hS3_tr : (traceSumPoly L 4 e).eval ((traceSumPoly L 4 3).eval x) = s := by
        simp only [traceSumPoly_three, eval_add, eval_pow, eval_X]
        rw [eval_traceSumPoly_four_add, eval_traceSumPoly_four_add,
          eval_traceSumPoly_four_arg_pow_four hcard x,
          show x ^ (4 ^ 2) = (x ^ 4) ^ 4 by ring,
          eval_traceSumPoly_four_arg_pow_four hcard (x ^ 4),
          eval_traceSumPoly_four_arg_pow_four hcard x, add_self_charTwo, zero_add]
      rw [hquad0, zero_pow (by decide), add_zero, hS3_tr, sq]
  · intro c i
    rw [hq]
    dsimp only [fc]
    split_ifs
    · have h4 : (X ^ 4 : F₀[X]) = X ^ 4 ^ 1 := by norm_num
      have h16 : (X ^ 16 : F₀[X]) = X ^ 4 ^ 2 := by norm_num
      rw [h4, h16]
      exact ((IsQLinearized.X 4).add (IsQLinearized.X_pow 4 1)).add (IsQLinearized.X_pow 4 2)
    · exact IsQLinearized.X 4
    · have h4 : (X ^ 4 : F₀[X]) = X ^ 4 ^ 1 := by norm_num
      rw [h4]
      exact (IsQLinearized.X 4).add (IsQLinearized.X_pow 4 1)
  · intro c x htr
    rw [hq, he_fin] at htr
    rw [hP_eval x, htr, hr]
    rw [sum_fin_two_of_eq hm]
    dsimp only [ac, fc, bc]
    simp only [ite_true, show ¬ (1 : ℕ) = 0 by decide, ite_false, pow_zero, pow_one, map_one,
      one_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, eval_add, eval_pow,
      eval_X, traceSumPoly_three, show (4 ^ 2 : ℕ) = 16 by decide]
    by_cases hc0 : c = 0
    · subst hc0
      simp
    · have hc3 : c ^ 3 = 1 := by
        simpa [hq] using FiniteField.pow_card_sub_one_eq_one c hc0
      rw [ite_eq_right hc0, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, eval_add,
        eval_pow, eval_X, ← map_pow, hc3, map_one, one_mul, map_pow]
  · intro c
    rw [he_fin, det_linearizedFiberMatrix_two F₀ K hm, hq_nat, hr_nat]
    dsimp only [ac, fc]
    simp only [ite_true, show ¬ (1 : ℕ) = 0 by decide, ite_false, qAssociate_four_S3,
      Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, Polynomial.map_pow, C_1,
      one_pow, one_mul]
    have : CharP K[X] 2 := charP_poly_two K
    by_cases hc0 : c = 0
    · subst hc0
      simp only [ite_true, Polynomial.qAssociate_X (by decide : 1 < 4), Polynomial.map_one, C_0,
        zero_pow (by decide : 2 ≠ 0), zero_mul, sub_eq_add_charTwo, zero_add]
      simpa using FiniteField.isCoprime_X_pow_geomSum (K := K) 1 (by omega : 0 < e)
    · rw [ite_eq_right hc0, qAssociate_four_S2]
      simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_X]
      have hc3 : c ^ 3 = 1 := by simpa [hq] using FiniteField.pow_card_sub_one_eq_one c hc0
      rw [det_four_fiber_ne_zero hc3]
      exact FiniteField.isCoprime_one_add_X_pow_four_geomSum_of_charTwo
        (not_five_dvd_of_even_of_not_ten_dvd he_even he_ten)

/-- **First even-characteristic permutation family**: over any finite field $L$ of cardinality
$4^e$ where $e > 2$ is even and $10 \nmid e$, for
$n = 1 + 2 \cdot 4^1 + 2 \cdot 4^2 + 4 ^ e + 2 \cdot 4^{e+2}$, `houPoly L 4 n` is a permutation
polynomial of $L$. -/
theorem isPermutation_houPoly_four_family_one {L : Type*} [Field L] [Fintype L] {e : ℕ}
    (hcard : Fintype.card L = 4 ^ e) (he_gt : 2 < e) (he_even : Even e) (he_ten : ¬ 10 ∣ e) :
    (houPoly L 4 (1 + 2 * 4 ^ 1 + 2 * 4 ^ 2 + 4 ^ e + 2 * 4 ^ (e + 2))).IsPermutation := by
  rw [Polynomial.isPermutation_iff]
  have hperm := (Polynomial.isPermutation_iff.mp
    (isPermutation_reduced_four_family_one hcard he_gt he_even he_ten))
  have hfun :
      (fun x : L ↦
        (houPoly L 4 (1 + 2 * 4 ^ 1 + 2 * 4 ^ 2 + 4 ^ e + 2 * 4 ^ (e + 2))).eval x) =
      fun x : L ↦
        (X ^ 2 + traceSumPoly L 4 e ^ 2 + traceSumPoly L 4 3 * traceSumPoly L 4 e +
          X ^ 8 * traceSumPoly L 4 e ^ 3 : L[X]).eval x :=
    funext (eval_houPoly_four_family_one hcard)
  rwa [hfun]

/-- Desirable-triple formulation of `isPermutation_houPoly_four_family_one` assuming
`¬ 10 ∣ e`. -/
theorem isDesirable_four_family_one {L : Type*} [Field L] [Fintype L] {e : ℕ}
    (hcard : Fintype.card L = 4 ^ e) (he_gt : 2 < e) (he_even : Even e) (he_ten : ¬ 10 ∣ e) :
    IsDesirable L (1 + 2 * 4 ^ 1 + 2 * 4 ^ 2 + 4 ^ e + 2 * 4 ^ (e + 2)) e 4 :=
  ⟨hcard, isPermutation_houPoly_four_family_one hcard he_gt he_even he_ten⟩

/-- Modulo-residue formulation of `isDesirable_four_family_one` assuming `e % 10 ≠ 0`. -/
theorem isDesirable_four_family_one_of_mod_ne_zero {L : Type*} [Field L] [Fintype L] {e : ℕ}
    (hcard : Fintype.card L = 4 ^ e) (he_gt : 2 < e) (he_even : Even e) (he_mod : e % 10 ≠ 0) :
    IsDesirable L (1 + 2 * 4 ^ 1 + 2 * 4 ^ 2 + 4 ^ e + 2 * 4 ^ (e + 2)) e 4 :=
  isDesirable_four_family_one hcard he_gt he_even
    (fun hdvd ↦ he_mod (Nat.mod_eq_zero_of_dvd hdvd))

/-- Base-$4$ expansion $135209 = 1 + 2 \cdot 4^1 + 2 \cdot 4^2 + 4^6 + 2 \cdot 4^8$ for
$e = 6$. -/
theorem family_one_exp_six :
    135209 = 1 + 2 * 4 ^ 1 + 2 * 4 ^ 2 + 4 ^ 6 + 2 * 4 ^ 8 := by
  norm_num

/-- Concrete instantiation on $\mathbb{F}_{2^{12}} \cong \mathbb{F}_{4^6}$ ($q = 4$, $e = 6$,
$n = 135209$): `houPoly (GaloisField 2 12) 4 135209` is a permutation polynomial. -/
theorem isPermutation_houPoly_galoisField_two_twelve_135209 :
    (houPoly (GaloisField 2 12) 4 135209).IsPermutation := by
  let _ : Fintype (GaloisField 2 12) := Fintype.ofFinite (GaloisField 2 12)
  have hcard : Fintype.card (GaloisField 2 12) = 4 ^ 6 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 12 (by decide)]
    norm_num
  rw [family_one_exp_six]
  exact isPermutation_houPoly_four_family_one hcard (by decide) (by decide) (by decide)

/-- Concrete desirability witness `(135209, 6; 4)` on `GaloisField 2 12`. -/
theorem isDesirable_galoisField_two_twelve_135209 :
    let _ : Fintype (GaloisField 2 12) := Fintype.ofFinite (GaloisField 2 12)
    IsDesirable (GaloisField 2 12) 135209 6 4 := by
  let _ : Fintype (GaloisField 2 12) := Fintype.ofFinite (GaloisField 2 12)
  refine ⟨?_, isPermutation_houPoly_galoisField_two_twelve_135209⟩
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 12 (by decide)]
  norm_num

end FirstInfiniteFamily

/-! ### 4. Second Infinite Family (`Theorem 3.4` and `Example 3.5`) -/

section SecondInfiniteFamily

/-- Over any finite field $L$ of cardinality $4^e$ ($e \ge 1$), for
$n = 1 + 2 \cdot 4^2 + 2 \cdot 4^{e-1} + 4^e + 2 \cdot 4^{e+2}$ and every $x \in L$,
$g_{n,4}(x) = \bigl(S_e S_3 + (S_e^3 (X + X^4) + (S_e^3 + 1) X^{4^{e-1}})^2 + S_e^2\bigr)(x)$. -/
theorem eval_houPoly_four_family_two {L : Type*} [Field L] [Fintype L] {e : ℕ}
    (hcard : Fintype.card L = 4 ^ e) (he : 1 ≤ e) (x : L) :
    (houPoly L 4 (1 + 2 * 4 ^ 2 + 2 * 4 ^ (e - 1) + 4 ^ e + 2 * 4 ^ (e + 2))).eval x =
      (traceSumPoly L 4 e * traceSumPoly L 4 3 +
        (traceSumPoly L 4 e ^ 3 * (X + X ^ 4) +
          (traceSumPoly L 4 e ^ 3 + 1) * X ^ (4 ^ (e - 1))) ^ 2 +
        traceSumPoly L 4 e ^ 2 : L[X]).eval x := by
  have : CharP L 2 := charP_two_of_card_eq_four_pow L hcard
  rw [houPoly_four_five_term 2 (e - 1) e (e + 2)]
  set s := (traceSumPoly L 4 e).eval x
  set z := x ^ (4 ^ (e - 1))
  have hs4 : s ^ 4 = s := eval_traceSumPoly_four_pow_four_self hcard x
  have hs5 : s ^ 5 = s ^ 2 := by
    calc s ^ 5 = s ^ 4 * s := by ring
      _ = s * s := by rw [hs4]
      _ = s ^ 2 := by ring
  have hs6 : s ^ 6 = s ^ 3 := by
    calc s ^ 6 = s ^ 4 * s ^ 2 := by ring
      _ = s * s ^ 2 := by rw [hs4]
      _ = s ^ 3 := by ring
  have hSe2 : (traceSumPoly L 4 (e + 2)).eval x = s + (traceSumPoly L 4 2).eval x := by
    rw [traceSumPoly_add L 4 e 2, eval_add, eval_comp, eval_pow, eval_X,
      pow_four_pow_eq_self hcard x]
  have hSem1 : (traceSumPoly L 4 (e - 1)).eval x = s + z := by
    have hsucc : s = (traceSumPoly L 4 (e - 1)).eval x + z := by
      dsimp only [s, z]
      conv_lhs => rw [show e = (e - 1) + 1 by omega, traceSumPoly_succ]
      simp
    calc (traceSumPoly L 4 (e - 1)).eval x
        = ((traceSumPoly L 4 (e - 1)).eval x + z) + z := by
            rw [add_assoc, add_self_charTwo, add_zero]
      _ = s + z := by rw [← hsucc]
  have hS2 : (traceSumPoly L 4 2).eval x = x + x ^ 4 := by simp [traceSumPoly_two]
  have hS3 : (traceSumPoly L 4 3).eval x = x + x ^ 4 + x ^ 16 := by simp [traceSumPoly_three]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, hSe2, hSem1, hS2, hS3]
  change ((x + x ^ 4) ^ 2 * (s + z) ^ 2 + (x + x ^ 4) ^ 2 * (s + (x + x ^ 4)) ^ 2 +
      (s + z) ^ 2 * (s + (x + x ^ 4)) ^ 2) * s +
      ((x + x ^ 4) ^ 2 + (s + z) ^ 2 + (s + (x + x ^ 4)) ^ 2) + x * s =
    s * (x + x ^ 4 + x ^ 16) + (s ^ 3 * (x + x ^ 4) + (s ^ 3 + 1) * z) ^ 2 + s ^ 2
  have h1 : (x + x ^ 4) ^ 2 = x ^ 2 + x ^ 8 := by rw [sq_add_charTwo, ← pow_mul]
  have h2 : (s + z) ^ 2 = s ^ 2 + z ^ 2 := sq_add_charTwo s z
  have h3 : (s + (x + x ^ 4)) ^ 2 = s ^ 2 + (x ^ 2 + x ^ 8) := by rw [sq_add_charTwo, h1]
  have h4 : (s ^ 3 * (x + x ^ 4) + (s ^ 3 + 1) * z) ^ 2 =
      s ^ 6 * (x ^ 2 + x ^ 8) + (s ^ 6 + 1) * z ^ 2 := by
    rw [sq_add_charTwo, mul_pow, mul_pow, h1, sq_add_charTwo, ← pow_mul, one_pow]
  rw [h1, h2, h3, h4]
  have h5 : (x ^ 2 + x ^ 8) * (x ^ 2 + x ^ 8) = x ^ 4 + x ^ 16 := by
    rw [← sq, sq_add_charTwo, ← pow_mul, ← pow_mul]
  have hexp :
      ((x ^ 2 + x ^ 8) * (s ^ 2 + z ^ 2) + (x ^ 2 + x ^ 8) * (s ^ 2 + (x ^ 2 + x ^ 8)) +
          (s ^ 2 + z ^ 2) * (s ^ 2 + (x ^ 2 + x ^ 8))) * s +
        (x ^ 2 + x ^ 8 + (s ^ 2 + z ^ 2) + (s ^ 2 + (x ^ 2 + x ^ 8))) + x * s =
      ((x ^ 2 + x ^ 8) * (x ^ 2 + x ^ 8) * s + x * s + s ^ 5 +
          s ^ 3 * (x ^ 2 + x ^ 8) + (s ^ 3 + 1) * z ^ 2) +
        ((x ^ 2 * s ^ 3 + x ^ 2 * s ^ 3) + (x ^ 8 * s ^ 3 + x ^ 8 * s ^ 3) +
          (x ^ 2 * z ^ 2 * s + x ^ 2 * z ^ 2 * s) + (x ^ 8 * z ^ 2 * s + x ^ 8 * z ^ 2 * s) +
          (x ^ 2 + x ^ 2) + (x ^ 8 + x ^ 8) + (s ^ 2 + s ^ 2)) := by
    ring
  rw [hexp]
  simp only [add_self_charTwo, add_zero, h5, hs5, hs6]
  ring

/-- **Second even-characteristic permutation family**: over any finite field $L$ of cardinality
$4^e$ where $e > 3$ is even and $10 \nmid e$, for
$n = 1 + 2 \cdot 4^2 + 2 \cdot 4^{e-1} + 4^e + 2 \cdot 4^{e+2}$, `houPoly L 4 n` is a
permutation polynomial of $L$. -/
theorem isPermutation_houPoly_four_family_two {L : Type*} [Field L] [Fintype L] {e : ℕ}
    (hcard : Fintype.card L = 4 ^ e) (he_gt : 3 < e) (he_even : Even e) (he_ten : ¬ 10 ∣ e) :
    (houPoly L 4 (1 + 2 * 4 ^ 2 + 2 * 4 ^ (e - 1) + 4 ^ e + 2 * 4 ^ (e + 2))).IsPermutation := by
  classical
  have : CharP L 2 := charP_two_of_card_eq_four_pow L hcard
  let F₀ := ZMod 2
  let _ : Algebra F₀ L := ZMod.algebra L 2
  have hfin_L : Module.finrank F₀ L = 2 * e := finrank_zmod_two_of_card_eq_four_pow L hcard
  have hdvd2 : 2 ∣ Module.finrank F₀ L := by rw [hfin_L]; exact dvd_mul_right 2 e
  let K_sub : IntermediateField F₀ L := IntermediateField.frobeniusPow F₀ L 2
  let K := ↥K_sub
  let _ : Fintype K := Fintype.ofFinite K
  have hm : Module.finrank F₀ K = 2 := IntermediateField.finrank_frobeniusPow_of_dvd hdvd2
  have hq_nat : Nat.card K = 4 := by
    rw [IntermediateField.natCard_frobeniusPow_of_dvd hdvd2, Nat.card_zmod]
    decide
  have hq : Fintype.card K = 4 := Nat.card_eq_fintype_card.symm.trans hq_nat
  have hr : Fintype.card F₀ = 2 := ZMod.card 2
  have hr_nat : Nat.card F₀ = 2 := Nat.card_zmod 2
  have he_fin : Module.finrank K L = e := by
    have hmul := Module.finrank_mul_finrank F₀ K L
    rw [hm, hfin_L] at hmul
    omega
  have : CharP K 2 :=
    (RingHom.charP_iff (algebraMap K L) (algebraMap K L).injective 2).mpr inferInstance
  set n := 1 + 2 * 4 ^ 2 + 2 * 4 ^ (e - 1) + 4 ^ e + 2 * 4 ^ (e + 2)
  have hP_eval : ∀ x : L, (houPoly L 4 n).eval x =
      (traceSumPoly L 4 e).eval x * (traceSumPoly L 4 3).eval x +
        (((traceSumPoly L 4 e).eval x) ^ 3 * (x + x ^ 4) +
          (((traceSumPoly L 4 e).eval x) ^ 3 + 1) * x ^ (4 ^ (e - 1))) ^ 2 +
        ((traceSumPoly L 4 e).eval x) ^ 2 := fun x ↦ by
    simpa [n] using eval_houPoly_four_family_two hcard (by omega) x
  let fc : K → Fin (Module.finrank F₀ K) → F₀[X] := fun c i ↦
    if i.1 = 0 then X + X ^ 4 + X ^ 16
    else if c = 0 then X ^ (4 ^ (e - 1)) else X + X ^ 4
  let ac : K → Fin (Module.finrank F₀ K) → K := fun c i ↦
    if i.1 = 0 then c else 1
  let bc : K → L := fun c ↦ algebraMap K L (c ^ 2)
  refine isPermutation_of_traceSumPoly_fiber F₀ K fc ac bc ?_ ?_ ?_ ?_
  · refine ⟨X ^ 2, ?_, fun x ↦ ?_⟩
    · rw [FiniteField.isPermutation_X_pow_iff (by decide : 0 < 2), hq_nat]
      decide
    · rw [hq, he_fin, Polynomial.map_pow, Polynomial.map_X, eval_pow, eval_X, hP_eval x]
      set s := (traceSumPoly L 4 e).eval x
      have hs4 : s ^ 4 = s := eval_traceSumPoly_four_pow_four_self hcard x
      have hs2_4 : (s ^ 2) ^ 4 = s ^ 2 := by
        calc (s ^ 2) ^ 4 = (s ^ 4) ^ 2 := by ring
          _ = s ^ 2 := by rw [hs4]
      have hs3_4 : (s ^ 3) ^ 4 = s ^ 3 := by
        calc (s ^ 3) ^ 4 = (s ^ 4) ^ 3 := by ring
          _ = s ^ 3 := by rw [hs4]
      have hs31_4 : (s ^ 3 + 1) ^ 4 = s ^ 3 + 1 := by
        rw [pow_four_add_charTwo, hs3_4, one_pow]
      rw [eval_traceSumPoly_four_add, eval_traceSumPoly_four_add,
        eval_traceSumPoly_four_of_pow_four_of_even hs2_4 he_even, add_zero,
        eval_traceSumPoly_four_mul_of_pow_four hs4, eval_traceSumPoly_four_sq,
        eval_traceSumPoly_four_add, eval_traceSumPoly_four_mul_of_pow_four hs3_4,
        eval_traceSumPoly_four_add, eval_traceSumPoly_four_arg_pow_four hcard x,
        add_self_charTwo, mul_zero, zero_add,
        eval_traceSumPoly_four_mul_of_pow_four hs31_4]
      have hz_tr : (traceSumPoly L 4 e).eval (x ^ (4 ^ (e - 1))) = s := by
        have hz4 : (x ^ (4 ^ (e - 1))) ^ 4 = x := by
          rw [← pow_mul, ← pow_succ, show e - 1 + 1 = e by omega]
          exact pow_four_pow_eq_self hcard x
        rw [← eval_traceSumPoly_four_arg_pow_four hcard (x ^ (4 ^ (e - 1))), hz4]
      have hquad0 : (s ^ 3 + 1) * s = 0 := by
        calc (s ^ 3 + 1) * s = s ^ 4 + s := by ring
          _ = s + s := by rw [hs4]
          _ = 0 := add_self_charTwo s
      have hS3_tr : (traceSumPoly L 4 e).eval ((traceSumPoly L 4 3).eval x) = s := by
        simp only [traceSumPoly_three, eval_add, eval_pow, eval_X]
        rw [eval_traceSumPoly_four_add, eval_traceSumPoly_four_add,
          eval_traceSumPoly_four_arg_pow_four hcard x,
          show x ^ (4 ^ 2) = (x ^ 4) ^ 4 by ring,
          eval_traceSumPoly_four_arg_pow_four hcard (x ^ 4),
          eval_traceSumPoly_four_arg_pow_four hcard x, add_self_charTwo, zero_add]
      rw [hz_tr, hquad0, zero_pow (by decide), add_zero, hS3_tr, sq]
  · intro c i
    rw [hq]
    dsimp only [fc]
    split_ifs
    · have h4 : (X ^ 4 : F₀[X]) = X ^ 4 ^ 1 := by norm_num
      have h16 : (X ^ 16 : F₀[X]) = X ^ 4 ^ 2 := by norm_num
      rw [h4, h16]
      exact ((IsQLinearized.X 4).add (IsQLinearized.X_pow 4 1)).add (IsQLinearized.X_pow 4 2)
    · exact IsQLinearized.X_pow 4 (e - 1)
    · have h4 : (X ^ 4 : F₀[X]) = X ^ 4 ^ 1 := by norm_num
      rw [h4]
      exact (IsQLinearized.X 4).add (IsQLinearized.X_pow 4 1)
  · intro c x htr
    rw [hq, he_fin] at htr
    rw [hP_eval x, htr, hr]
    rw [sum_fin_two_of_eq hm]
    dsimp only [ac, fc, bc]
    simp only [ite_true, show ¬ (1 : ℕ) = 0 by decide, ite_false, pow_zero, pow_one, map_one,
      one_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, eval_add, eval_pow,
      eval_X, traceSumPoly_three, show (4 ^ 2 : ℕ) = 16 by decide]
    by_cases hc0 : c = 0
    · subst hc0
      simp
    · have hc3 : c ^ 3 = 1 := by
        simpa [hq] using FiniteField.pow_card_sub_one_eq_one c hc0
      rw [ite_eq_right hc0, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, eval_add,
        eval_pow, eval_X, ← map_pow, hc3, map_one, one_mul, add_self_charTwo, zero_mul,
        add_zero, map_pow]
  · intro c
    rw [he_fin, det_linearizedFiberMatrix_two F₀ K hm, hq_nat, hr_nat]
    dsimp only [ac, fc]
    simp only [ite_true, show ¬ (1 : ℕ) = 0 by decide, ite_false, qAssociate_four_S3,
      Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, Polynomial.map_pow, C_1,
      one_pow, one_mul]
    have : CharP K[X] 2 := charP_poly_two K
    by_cases hc0 : c = 0
    · subst hc0
      simp only [ite_true, Polynomial.qAssociate_X_pow (by decide : 1 < 4) (e - 1),
        Polynomial.map_pow, Polynomial.map_X, C_0, zero_pow (by decide : 2 ≠ 0), zero_mul,
        sub_eq_add_charTwo, zero_add]
      have hpow_eq : (X ^ (e - 1) * (X ^ (e - 1) * X) : K[X]) = X ^ (2 * e - 1) := by
        rw [← mul_assoc, ← pow_add, ← pow_succ, show (e - 1) + (e - 1) + 1 = 2 * e - 1 by omega]
      rw [hpow_eq]
      exact FiniteField.isCoprime_X_pow_geomSum (K := K) (2 * e - 1) (by omega : 0 < e)
    · rw [ite_eq_right hc0, qAssociate_four_S2]
      simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_X]
      have hc3 : c ^ 3 = 1 := by simpa [hq] using FiniteField.pow_card_sub_one_eq_one c hc0
      rw [det_four_fiber_ne_zero hc3]
      exact FiniteField.isCoprime_one_add_X_pow_four_geomSum_of_charTwo
        (not_five_dvd_of_even_of_not_ten_dvd he_even he_ten)

/-- Desirable-triple formulation of `isPermutation_houPoly_four_family_two` assuming
`¬ 10 ∣ e`. -/
theorem isDesirable_four_family_two {L : Type*} [Field L] [Fintype L] {e : ℕ}
    (hcard : Fintype.card L = 4 ^ e) (he_gt : 3 < e) (he_even : Even e) (he_ten : ¬ 10 ∣ e) :
    IsDesirable L (1 + 2 * 4 ^ 2 + 2 * 4 ^ (e - 1) + 4 ^ e + 2 * 4 ^ (e + 2)) e 4 :=
  ⟨hcard, isPermutation_houPoly_four_family_two hcard he_gt he_even he_ten⟩

/-- Modulo-residue formulation of `isDesirable_four_family_two` assuming `e % 10 ≠ 0`. -/
theorem isDesirable_four_family_two_of_mod_ne_zero {L : Type*} [Field L] [Fintype L] {e : ℕ}
    (hcard : Fintype.card L = 4 ^ e) (he_gt : 3 < e) (he_even : Even e) (he_mod : e % 10 ≠ 0) :
    IsDesirable L (1 + 2 * 4 ^ 2 + 2 * 4 ^ (e - 1) + 4 ^ e + 2 * 4 ^ (e + 2)) e 4 :=
  isDesirable_four_family_two hcard he_gt he_even
    (fun hdvd ↦ he_mod (Nat.mod_eq_zero_of_dvd hdvd))

/-- Base-$4$ expansion $137249 = 1 + 2 \cdot 4^2 + 2 \cdot 4^5 + 4^6 + 2 \cdot 4^8$ for
$e = 6$. -/
theorem family_two_exp_six :
    137249 = 1 + 2 * 4 ^ 2 + 2 * 4 ^ 5 + 4 ^ 6 + 2 * 4 ^ 8 := by
  norm_num

/-- Concrete instantiation on $\mathbb{F}_{2^{12}} \cong \mathbb{F}_{4^6}$ ($q = 4$, $e = 6$,
$n = 137249$): `houPoly (GaloisField 2 12) 4 137249` is a permutation polynomial. -/
theorem isPermutation_houPoly_galoisField_two_twelve_137249 :
    (houPoly (GaloisField 2 12) 4 137249).IsPermutation := by
  let _ : Fintype (GaloisField 2 12) := Fintype.ofFinite (GaloisField 2 12)
  have hcard : Fintype.card (GaloisField 2 12) = 4 ^ 6 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 12 (by decide)]
    norm_num
  rw [family_two_exp_six]
  exact isPermutation_houPoly_four_family_two hcard (by decide) (by decide) (by decide)

/-- Concrete desirability witness `(137249, 6; 4)` on `GaloisField 2 12`. -/
theorem isDesirable_galoisField_two_twelve_137249 :
    let _ : Fintype (GaloisField 2 12) := Fintype.ofFinite (GaloisField 2 12)
    IsDesirable (GaloisField 2 12) 137249 6 4 := by
  let _ : Fintype (GaloisField 2 12) := Fintype.ofFinite (GaloisField 2 12)
  refine ⟨?_, isPermutation_houPoly_galoisField_two_twelve_137249⟩
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 12 (by decide)]
  norm_num

end SecondInfiniteFamily

/-! ### 5. Characteristic-2 Factorization and $e = 5$ Sporadic Case (`Proposition 3.6`) -/

section SporadicFiveCase

private lemma houPoly_four_add_three_mul_pow_one {R : Type*} [CommRing R] [CharP R 2] (k : ℕ) :
    houPoly R 4 (1 + 3 * 4 ^ k) = traceSumPoly R 4 k := by
  rw [houPoly_add_mul_pow Nat.prime_two (by decide : 4 = 2 ^ 2) (by decide) 1 3 k]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num only [Nat.reduceSub, Nat.reduceAdd]
  rw [houPoly_four_four R, houPoly_four_three R, houPoly_of_lt (n := 2) (by decide),
    houPoly_of_lt (n := 1) (by decide)]
  have h3 : ((Nat.choose 3 1 : ℕ) : R[X]) = 1 := by
    have hc : Nat.choose 3 1 = 2 + 1 := by decide
    have h2 : ((2 : ℕ) : R[X]) = 0 := by
      rw [← C_eq_natCast, (CharP.cast_eq_zero_iff R 2 2).mpr dvd_rfl, map_zero]
    rw [hc, Nat.cast_add, h2, zero_add, Nat.cast_one]
  rw [h3]
  simp

private lemma houPoly_four_add_three_mul_pow_two {R : Type*} [CommRing R] [CharP R 2] (k : ℕ) :
    houPoly R 4 (2 + 3 * 4 ^ k) = traceSumPoly R 4 k ^ 2 := by
  rw [houPoly_add_mul_pow Nat.prime_two (by decide : 4 = 2 ^ 2) (by decide) 2 3 k]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num only [Nat.reduceSub, Nat.reduceAdd]
  rw [houPoly_four_five R, houPoly_four_four R, houPoly_four_three R,
    houPoly_of_lt (n := 2) (by decide)]
  have h3 : ((Nat.choose 3 2 : ℕ) : R[X]) = 1 := by
    have hc : Nat.choose 3 2 = 2 + 1 := by decide
    have h2 : ((2 : ℕ) : R[X]) = 0 := by
      rw [← C_eq_natCast, (CharP.cast_eq_zero_iff R 2 2).mpr dvd_rfl, map_zero]
    rw [hc, Nat.cast_add, h2, zero_add, Nat.cast_one]
  rw [h3]
  simp

/-- In any commutative ring $R$ of characteristic $2$ and $e > 2$, for
$n = 1 + 3 \cdot 4^{e-2} + 4^{e+1}$, $g_{n,4} = S_3^{4^{e-2}} S_{e-2}$ in $R[X]$. -/
theorem houPoly_four_sporadic_eq_mul (R : Type*) [CommRing R] [CharP R 2] {e : ℕ} (he : 2 < e) :
    houPoly R 4 (1 + 3 * 4 ^ (e - 2) + 4 ^ (e + 1)) =
      traceSumPoly R 4 3 ^ (4 ^ (e - 2)) * traceSumPoly R 4 (e - 2) := by
  have : CharP R[X] 2 := charP_poly_two R
  rw [houPoly_four_add_pow, show 1 + 3 * 4 ^ (e - 2) + 1 = 2 + 3 * 4 ^ (e - 2) by omega,
    houPoly_four_add_three_mul_pow_two, houPoly_four_add_three_mul_pow_one]
  have hdiff := traceSumPoly_sub_eq_pow (R := R) Nat.prime_two (by decide : 4 = 2 ^ 2)
    (by omega : e - 2 ≤ e + 1)
  rw [sub_eq_add_charTwo, show e + 1 - (e - 2) = 3 by omega] at hdiff
  calc traceSumPoly R 4 (e - 2) ^ 2 + traceSumPoly R 4 (e + 1) * traceSumPoly R 4 (e - 2)
      = (traceSumPoly R 4 (e + 1) + traceSumPoly R 4 (e - 2)) * traceSumPoly R 4 (e - 2) := by
          ring
    _ = traceSumPoly R 4 3 ^ (4 ^ (e - 2)) * traceSumPoly R 4 (e - 2) := by rw [hdiff]

/-- Expanded characteristic-$2$ identity $g_{n,4} = S_e S_3^{4^{e-2}} + (S_2 S_3)^{4^{e-2}}$ for
$n = 1 + 3 \cdot 4^{e-2} + 4^{e+1}$ ($e > 2$). -/
theorem houPoly_four_sporadic_eq_add (R : Type*) [CommRing R] [CharP R 2] {e : ℕ} (he : 2 < e) :
    houPoly R 4 (1 + 3 * 4 ^ (e - 2) + 4 ^ (e + 1)) =
      traceSumPoly R 4 e * traceSumPoly R 4 3 ^ (4 ^ (e - 2)) +
        (traceSumPoly R 4 2 * traceSumPoly R 4 3) ^ (4 ^ (e - 2)) := by
  have : CharP R[X] 2 := charP_poly_two R
  rw [houPoly_four_sporadic_eq_mul R he]
  have hSe :
      traceSumPoly R 4 e = traceSumPoly R 4 (e - 2) + traceSumPoly R 4 2 ^ (4 ^ (e - 2)) := by
    conv_lhs => rw [show e = (e - 2) + 2 by omega]
    exact traceSumPoly_add_eq_add_pow Nat.prime_two (by decide : 4 = 2 ^ 2) (e - 2) 2
  have hSem2 :
      traceSumPoly R 4 (e - 2) = traceSumPoly R 4 e + traceSumPoly R 4 2 ^ (4 ^ (e - 2)) := by
    rw [hSe, add_assoc, add_self_charTwo, add_zero]
  rw [hSem2, mul_pow]
  ring

/-- Base-$4$ expansion $4289 = 1 + 3 \cdot 4^3 + 4^6$ for $e = 5$. -/
theorem sporadic_exp_five : 4289 = 1 + 3 * 4 ^ (5 - 2) + 4 ^ (5 + 1) := by
  norm_num

private lemma isPermutation_traceSumPoly_four_three_of_card_eq_1024 {L : Type*} [Field L]
    [Fintype L] [CharP L 2] (hcard : Fintype.card L = 4 ^ 5) :
    (traceSumPoly L 4 3).IsPermutation := by
  rw [Polynomial.isPermutation_iff_injective]
  intro x₁ x₂ hx
  dsimp only at hx
  have hy0 : (traceSumPoly L 4 3).eval (x₁ + x₂) = 0 := by
    rw [eval_traceSumPoly_four_add, hx, add_self_charTwo]
  set y := x₁ + x₂
  simp only [traceSumPoly_three, eval_add, eval_pow, eval_X,
    show (4 ^ 2 : ℕ) = 16 by norm_num] at hy0
  have hy4 : y ^ 4 + y ^ 16 + y ^ 64 = 0 := by
    have h := congrArg (· ^ 4) hy0
    rw [zero_pow (by decide), pow_four_add_charTwo, pow_four_add_charTwo, ← pow_mul,
      ← pow_mul, show 4 * 4 = 16 by norm_num, show 16 * 4 = 64 by norm_num] at h
    exact h
  have hy64 : y ^ 64 = y := by
    have hsum : (y + y ^ 4 + y ^ 16) + (y ^ 4 + y ^ 16 + y ^ 64) = 0 := by
      rw [hy0, hy4, add_zero]
    have hsimp : (y + y ^ 4 + y ^ 16) + (y ^ 4 + y ^ 16 + y ^ 64) = y + y ^ 64 := by
      calc (y + y ^ 4 + y ^ 16) + (y ^ 4 + y ^ 16 + y ^ 64)
          = y + (y ^ 4 + y ^ 4) + (y ^ 16 + y ^ 16) + y ^ 64 := by ring
        _ = y + y ^ 64 := by simp only [add_self_charTwo, add_zero]
    rw [hsimp] at hsum
    calc y ^ 64 = (y + y ^ 64) + y := by
          rw [add_comm y (y ^ 64), add_assoc, add_self_charTwo, add_zero]
      _ = y := by rw [hsum, zero_add]
  have hy16 : y ^ 16 = y := by
    have hy1024 : y ^ 1024 = y := by
      simpa [show 4 ^ 5 = 1024 by norm_num] using pow_four_pow_eq_self hcard y
    calc y ^ 16 = (y ^ 64) ^ 16 := by rw [hy64]
      _ = y ^ 1024 := by rw [← pow_mul, show 64 * 16 = 1024 by norm_num]
      _ = y := hy1024
  have hy4_0 : y ^ 4 = 0 := by
    rw [hy16] at hy0
    calc y ^ 4 = (y + y) + y ^ 4 := by rw [add_self_charTwo, zero_add]
      _ = y + y ^ 4 + y := by ring
      _ = 0 := hy0
  have hy_eq0 : y = 0 := eq_zero_of_pow_eq_zero hy4_0
  calc x₁ = x₁ + (x₂ + x₂) := by rw [add_self_charTwo, add_zero]
    _ = y + x₂ := by ring
    _ = x₂ := by rw [hy_eq0, zero_add]

/-- Over any finite field $L$ of cardinality $4^5 = 1024$, `houPoly L 4 4289` is a permutation
polynomial of $L$. -/
theorem isPermutation_houPoly_four_4289 {L : Type*} [Field L] [Fintype L]
    (hcard : Fintype.card L = 4 ^ 5) :
    (houPoly L 4 4289).IsPermutation := by
  have : CharP L 2 := charP_two_of_card_eq_four_pow L hcard
  rw [sporadic_exp_five, houPoly_four_sporadic_eq_mul L (by norm_num : 2 < 5)]
  have hcomp :
      traceSumPoly L 4 3 ^ (4 ^ (5 - 2)) * traceSumPoly L 4 (5 - 2) =
        (X ^ 65 : L[X]).comp (traceSumPoly L 4 3) := by
    rw [show 5 - 2 = 3 by norm_num, show 4 ^ 3 = 64 by norm_num, ← pow_succ, pow_comp, X_comp]
  rw [hcomp]
  refine Polynomial.IsPermutation.comp ?_
    (isPermutation_traceSumPoly_four_three_of_card_eq_1024 hcard)
  rw [FiniteField.isPermutation_X_pow_iff (by norm_num : 0 < 65), Nat.card_eq_fintype_card, hcard]
  norm_num

/-- Over any finite field $L$ of cardinality $4^5$, `(4289, 5; 4)` is a desirable triple. -/
theorem isDesirable_four_4289 {L : Type*} [Field L] [Fintype L]
    (hcard : Fintype.card L = 4 ^ 5) :
    IsDesirable L 4289 5 4 :=
  ⟨hcard, isPermutation_houPoly_four_4289 hcard⟩

/-- Concrete instantiation on $\mathbb{F}_{2^{10}} \cong \mathbb{F}_{4^5}$ ($q = 4$, $e = 5$,
$n = 4289$): `houPoly (GaloisField 2 10) 4 4289` is a permutation polynomial. -/
theorem isPermutation_houPoly_galoisField_two_ten_4289 :
    (houPoly (GaloisField 2 10) 4 4289).IsPermutation := by
  let _ : Fintype (GaloisField 2 10) := Fintype.ofFinite (GaloisField 2 10)
  have hcard : Fintype.card (GaloisField 2 10) = 4 ^ 5 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 10 (by decide)]
    norm_num
  exact isPermutation_houPoly_four_4289 hcard

/-- Concrete desirability witness `(4289, 5; 4)` on `GaloisField 2 10`. -/
theorem isDesirable_galoisField_two_ten_4289 :
    let _ : Fintype (GaloisField 2 10) := Fintype.ofFinite (GaloisField 2 10)
    IsDesirable (GaloisField 2 10) 4289 5 4 := by
  let _ : Fintype (GaloisField 2 10) := Fintype.ofFinite (GaloisField 2 10)
  refine ⟨?_, isPermutation_houPoly_galoisField_two_ten_4289⟩
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 10 (by decide)]
  norm_num

end SporadicFiveCase

end Papers.arxiv_2606_01037
