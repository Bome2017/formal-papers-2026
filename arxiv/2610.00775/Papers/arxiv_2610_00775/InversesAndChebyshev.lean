module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Yaqubi and Madjid Mirzavaziri,
   "Riordan Arrays and Shifted Hankel Determinants of OEIS A005773", arXiv:2610.00775 (v1,
   2026-09-30), https://arxiv.org/abs/2610.00775. Original paper copyright (c) 2026 Daniel Yaqubi
   and Madjid Mirzavaziri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2610_00775.ProductionAndPeriodThree

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Explicit Riordan Entries, Inverse Riordan Arrays, J-Fractions, and Chebyshev Row Polynomials

Lagrange-inversion and trinomial/multinomial formulas for the entries of $\widehat{D}$, closed
generating series and entry recurrences for the inverse Riordan arrays $D_{\mathcal{MP}}^{-1}$ and
$\widehat{D}^{-1}$, the period-$3$ first column of $D_{\mathcal{MP}}^{-1}$, formal orthogonality
and Jacobi continued-fraction (J-fraction) structure of the row polynomials $Q_n(t)$ of
$D_{\mathcal{MP}}^{-1}$, their expression as differences of Chebyshev polynomials of the second
kind, and non-tridiagonality / non-orthogonality for $\widehat{D}^{-1}$ studied in Section 2 of
Yaqubi and Mirzavaziri (`arXiv:2610.00775v1`). All results are proved under standard Lean axioms.

## Main definitions

- `motzkinPrefixInvRowPoly`: monic row polynomial
  $Q_n(t) = \sum_{k=0}^n (D_{\mathcal{MP}}^{-1})_{n,k} t^k$.
- `perfectLatticeInvRowPoly`: monic row polynomial
  $P_n(t) = \sum_{k=0}^n (\widehat{D}^{-1})_{n,k} t^k$.
- `motzkinJFractionTail`, `motzkinPrefixJFractionApprox`: formal Jacobi continued-fraction
  approximants of $M(X)$ and $g(X)$.

## Main results

- `perfectLatticeRiordan_rat_entry_eq_sum_coeff`,
  `perfectLatticeRiordan_rat_entry_eq_sum_multinomial`,
  `mul_perfectLatticeEntry_eq_sum_coeff`, `mul_perfectLatticeEntry_eq_sum_multinomial`:
  explicit Lagrange-inversion and multinomial formulas for $\widehat{d}_{n,k}$.
- `inv_motzkinPrefixRiordan_g`, `inv_motzkinPrefixRiordan_f`,
  `inv_perfectLatticeRiordan_eq_mul`, `inv_perfectLatticeRiordan_g`,
  `inv_perfectLatticeRiordan_f`: inverse Riordan arrays $D_{\mathcal{MP}}^{-1}$ and
  $\widehat{D}^{-1}$.
- `mk_inv_motzkinPrefixRiordan_entry_zero`, `inv_motzkinPrefixRiordan_entry_zero`:
  generating function and period-$3$ sequence of column $0$ of $D_{\mathcal{MP}}^{-1}$.
- `motzkinPrefixInvRowPoly_succ_of_pos`, `motzkinPrefixInvRowPoly_eq_monicThreeTerm`,
  `isOrthogonalFamily_motzkinPrefixInvRowPoly`,
  `one_sub_two_X_sub_X_sq_mul_motzkinSeries_mul_motzkinPrefixSeries`,
  `coeff_motzkinPrefixJFractionApprox_eq`, `det_hankelMatrix_motzkinPrefixSeries_eq_jFraction`:
  three-term recurrence, formal orthogonality, and J-fraction expansion and Hankel determinant
  product identity.
- `motzkinPrefixInvRowPoly_eq_chebyshevS`, `motzkinPrefixInvRowPoly_eq_chebyshevU`,
  `eval_motzkinPrefixInvRowPoly_eq_chebyshevU`: Chebyshev representations of $Q_n(t)$.
- `not_isTridiagonal_leadPrincipalSubmatrix_productionMatrix_perfectLatticeRiordan`,
  `not_exists_isOrthogonalFamily_perfectLatticeInvRowPoly`: non-tridiagonality of
  $P_{\widehat{D}}$ and non-orthogonality of $\widehat{D}^{-1}$.

## Source correspondence

Source:
`Generating_functions_for_I_m_n_,_D_m_n,k_,_and_D_n_n,n_.tex`
(`arXiv:2610.00775v1`, Section 2, lines 571–675):
- Theorem 2.21 (`\label{thm:explicit-c}`, lines 571–585):
  `motzkinMultiplierSeries_eq_lagrangeSeries`, `nsmul_coeff_motzkinMultiplierSeries_pow`,
  `mul_coeff_motzkinMultiplierSeries_nat_pow`, `coeff_trinomial_pow_eq_sum_multinomial`,
  `coeff_trinomial_pow_eq_sum_list_multinomial`, `perfectLatticeEntry_eq_sum_Icc_coeff_pow`,
  `mul_perfectLatticeEntry_eq_sum_coeff`, `mul_perfectLatticeEntry_eq_sum_multinomial`,
  `perfectLatticeRiordan_entry_eq_sum_coeff`, `perfectLatticeRiordan_entry_eq_sum_multinomial`,
  `perfectLatticeRiordan_rat_entry_eq_sum_coeff`,
  `perfectLatticeRiordan_rat_entry_eq_sum_multinomial`,
  `perfectLatticeRiordan_rat_entry_eq_sum_list_multinomial`.
- Proposition 2.22 (`\label{prop:inverse-riordan}`, lines 587–628):
  `inv_motzkinPrefixRiordan_g`, `inv_motzkinPrefixRiordan_f`,
  `inv_perfectLatticeRiordan_eq_mul`, `inv_perfectLatticeRiordan_g`,
  `inv_perfectLatticeRiordan_f`, `inv_perfectLatticeRiordan_entry_zero`,
  `inv_perfectLatticeRiordan_entry_succ_succ`,
  `leadPrincipal_inv_motzkinPrefixRiordan_four`,
  `leadPrincipal_inv_perfectLatticeRiordan_four`.
- Corollary 2.23 (`\label{cor:first-column-inverse-MP}`, lines 629–648):
  `mk_inv_motzkinPrefixRiordan_entry_zero`, `inv_motzkinPrefixRiordan_entry_zero`.
- Row polynomials and Remark 2.24 (`\label{rem:MP-jfraction}`, lines 649–665):
  `motzkinPrefixInvRowPoly`, `motzkinPrefixInvRowPoly_zero`, `motzkinPrefixInvRowPoly_one`,
  `motzkinPrefixInvRowPoly_succ_of_pos`, `motzkinPrefixInvRowPoly_eq_monicThreeTerm`,
  `isOrthogonalFamily_motzkinPrefixInvRowPoly`,
  `one_sub_two_X_sub_X_sq_mul_motzkinSeries_mul_motzkinPrefixSeries`,
  `coeff_motzkinPrefixJFractionApprox_eq`, `det_hankelMatrix_motzkinPrefixSeries_eq_jFraction`.
- Corollary 2.25 (`\label{cor:cheb}`, lines 667–670):
  `motzkinPrefixInvRowPoly_eq_chebyshevS`, `motzkinPrefixInvRowPoly_eq_chebyshevU`,
  `motzkinPrefixInvRowPoly_rat_eq_chebyshevU`, `motzkinPrefixInvRowPoly_real_eq_chebyshevU`,
  `eval_motzkinPrefixInvRowPoly_eq_chebyshevU`.
- Remark 2.26 (`\label{rem:C-not-orthogonal}`, lines 672–675):
  `perfectLatticeInvRowPoly`,
  `not_isTridiagonal_leadPrincipalSubmatrix_productionMatrix_perfectLatticeRiordan`,
  `not_exists_isOrthogonalFamily_perfectLatticeInvRowPoly`.

## Formalization Notes

None.
-/

public section

namespace Polynomial
export PaperLib.Polynomial (monicThreeTerm hankelMatrix seriesFunctional IsOrthogonalFamily)
end Polynomial

namespace Papers.arxiv_2610_00775

open Combinatorics Matrix PowerSeries
open scoped PowerSeries

/-! ### 1. Explicit Formula for $\widehat{d}_{n, k}$ via Lagrange Inversion -/

private theorem isUnit_constantCoeff_trinomial (R : Type*) [CommRing R] :
    IsUnit (constantCoeff (1 + X + X ^ 2 : R⟦X⟧)) := by
  simp

/-- The Motzkin multiplier series $f(X) = X M(X)$ is the formal Lagrange solution series $T_\phi$
for $\phi(X) = 1 + X + X^2$. -/
theorem motzkinMultiplierSeries_eq_lagrangeSeries (R : Type*) [CommRing R]
    (hφ : IsUnit (constantCoeff (1 + X + X ^ 2 : R⟦X⟧))) :
    motzkinMultiplierSeries R = PowerSeries.lagrangeSeries (1 + X + X ^ 2 : R⟦X⟧) hφ := by
  rw [PowerSeries.eq_lagrangeSeries_iff]
  have hf : PowerSeries.HasSubst (motzkinMultiplierSeries R) :=
    (motzkinPrefixRiordan R).hasSubst_f
  refine ⟨constantCoeff_motzkinMultiplierSeries, ?_⟩
  rw [PowerSeries.subst_add hf, PowerSeries.subst_add hf, PowerSeries.subst_one,
    PowerSeries.subst_X hf, PowerSeries.subst_pow hf, PowerSeries.subst_X hf]
  exact motzkinMultiplierSeries_eq R

private theorem coe_trinomial_pow (R : Type*) [Semiring R] (n : ℕ) :
    (((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial R) ^ n : Polynomial R) : R⟦X⟧) =
      (1 + X + X ^ 2 : R⟦X⟧) ^ n := by
  rw [Polynomial.coe_pow]
  simp [Polynomial.coe_add, Polynomial.coe_pow]

/-- Division-free Lagrange inversion for powers of $f(X)$: for $1 \le m \le n$,
$n \cdot [X^n] f(X)^m = m \cdot [t^{n - m}](1 + t + t^2)^n$ over any commutative ring `R`. -/
theorem nsmul_coeff_motzkinMultiplierSeries_pow (R : Type*) [CommRing R] {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    n • coeff n (motzkinMultiplierSeries R ^ m) =
      m • ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial R) ^ n).coeff (n - m) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (hm.trans hmn)
  rw [motzkinMultiplierSeries_eq_lagrangeSeries R (isUnit_constantCoeff_trinomial R),
    PowerSeries.nsmul_coeff_succ_lagrangeSeries_pow _ _ hm hmn, ← Polynomial.coeff_coe,
    coe_trinomial_pow]

/-- Natural-number Lagrange inversion for powers of $f(X)$: for $1 \le m \le n$,
$n [X^n] f(X)^m = m [t^{n - m}](1 + t + t^2)^n$. -/
theorem mul_coeff_motzkinMultiplierSeries_nat_pow {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    n * coeff n (motzkinMultiplierSeries ℕ ^ m) =
      m * ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff (n - m) := by
  have h := nsmul_coeff_motzkinMultiplierSeries_pow ℤ hm hmn
  have hcastL : coeff n (motzkinMultiplierSeries ℤ ^ m) =
      (PowerSeries.coeff (R := ℕ) n (motzkinMultiplierSeries ℕ ^ m) : ℤ) := by
    have hm_map : PowerSeries.map (Nat.castRingHom ℤ) (motzkinMultiplierSeries ℕ ^ m) =
        motzkinMultiplierSeries ℤ ^ m := by
      rw [map_pow, map_motzkinMultiplierSeries]
    rw [← hm_map, coeff_map, eq_natCast]
  have hcastR : ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) ^ n).coeff (n - m) =
      (((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff (n - m) : ℤ) := by
    have hp : Polynomial.map (Nat.castRingHom ℤ)
        ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n) =
        (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) ^ n := by
      simp [Polynomial.map_pow]
    rw [← hp, Polynomial.coeff_map, eq_natCast]
  rw [hcastL, hcastR, nsmul_eq_mul, nsmul_eq_mul] at h
  exact_mod_cast h

/-- Rational-algebra Lagrange inversion $[X^n] f(X)^m = \frac{m}{n} [t^{n-m}](1 + t + t^2)^n$
for $1 \le m \le n$. -/
theorem coeff_motzkinMultiplierSeries_pow (R : Type*) [CommRing R] [Algebra ℚ R] {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    coeff n (motzkinMultiplierSeries R ^ m) =
      algebraMap ℚ R ((m : ℚ) / (n : ℚ)) *
        ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial R) ^ n).coeff (n - m) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (hm.trans hmn)
  rw [motzkinMultiplierSeries_eq_lagrangeSeries R (isUnit_constantCoeff_trinomial R),
    PowerSeries.coeff_succ_lagrangeSeries_pow _ _ hm hmn, ← Polynomial.coeff_coe,
    coe_trinomial_pow, Nat.cast_add, Nat.cast_one]

private theorem multinomial_fin3_eq_choose (a b c : ℕ) :
    Nat.multinomial Finset.univ ![a, b, c] = (a + (b + c)).choose a * (b + c).choose b := by
  have huniv : (Finset.univ : Finset (Fin 3)) = insert 0 (insert 1 {2}) := by decide
  have hs1 : ∑ i ∈ (insert 1 {2} : Finset (Fin 3)), (![a, b, c] : Fin 3 → ℕ) i = b + c := by
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]; rfl
  have hs2 : ∑ i ∈ ({2} : Finset (Fin 3)), (![a, b, c] : Fin 3 → ℕ) i = c := by simp
  rw [huniv, Nat.multinomial_insert (by decide), Nat.multinomial_insert (by decide),
    Nat.multinomial_singleton, mul_one, hs1, hs2]
  rfl

private theorem list_multinomial_three_eq (a b c : ℕ) :
    ([a, b, c] : List ℕ).multinomial = Nat.multinomial Finset.univ ![a, b, c] := by
  have hnil : ([] : List ℕ).multinomial = 1 := by simp [List.multinomial, Finsupp.multinomial_eq]
  rw [multinomial_fin3_eq_choose]
  simp [List.multinomial_cons, hnil]

/-- Trinomial-to-multinomial expansion: for $m \le n$,
$[t^{n - m}](1 + t + t^2)^n = \sum_{j = 0}^{\lfloor (n - m)/2 \rfloor}
\binom{n}{j,\, n - m - 2j,\, m + j}$. -/
theorem coeff_trinomial_pow_eq_sum_multinomial {m n : ℕ} (hmn : m ≤ n) :
    ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff (n - m) =
      ∑ j ∈ Finset.range ((n - m) / 2 + 1),
        Nat.multinomial Finset.univ ![j, n - m - 2 * j, m + j] := by
  have hrew : (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) =
      Polynomial.X ^ 2 + (1 + Polynomial.X) := by ring
  rw [hrew, Commute.add_pow (Commute.all _ _) n, Polynomial.finsetSum_coeff]
  have hsub : Finset.range ((n - m) / 2 + 1) ⊆ Finset.range (n + 1) := by
    intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hj2 : 2 * j ≤ n - m := by omega
    rw [← pow_mul, Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow_mul',
      ite_eq_left_iff.mpr fun h ↦ absurd hj2 h, Polynomial.coeff_one_add_X_pow,
      mul_comm, multinomial_fin3_eq_choose]
    simp only [Nat.cast_id]
    have h1 : n - m - 2 * j + (m + j) = n - j := by omega
    have h2 : j + (n - j) = n := by omega
    rw [h1, h2]
  · intro j hj hnot
    rw [Finset.mem_range] at hj hnot
    have hj2 : ¬ 2 * j ≤ n - m := by omega
    rw [← pow_mul, Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow_mul',
      ite_eq_right_iff.mpr fun h ↦ absurd h hj2, zero_mul]

/-- List-multinomial formulation of the trinomial coefficient $[t^{n - m}](1 + t + t^2)^n$. -/
theorem coeff_trinomial_pow_eq_sum_list_multinomial {m n : ℕ} (hmn : m ≤ n) :
    ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff (n - m) =
      ∑ j ∈ Finset.range ((n - m) / 2 + 1),
        ([j, n - m - 2 * j, m + j] : List ℕ).multinomial := by
  rw [coeff_trinomial_pow_eq_sum_multinomial hmn]
  exact Finset.sum_congr rfl fun j _ ↦ (list_multinomial_three_eq _ _ _).symm

private theorem perfectLatticeSeries_mul_pow_decomp (R : Type*) [CommSemiring R] (k r : ℕ) :
    perfectLatticeSeries R * motzkinMultiplierSeries R ^ k =
      (∑ m ∈ Finset.Ico k (k + r), motzkinMultiplierSeries R ^ m) +
        perfectLatticeSeries R * motzkinMultiplierSeries R ^ (k + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : perfectLatticeSeries R * motzkinMultiplierSeries R ^ (k + r) =
        motzkinMultiplierSeries R ^ (k + r) +
          perfectLatticeSeries R * motzkinMultiplierSeries R ^ (k + r + 1) := by
      conv_lhs => rw [perfectLatticeSeries_eq_one_add_motzkinMultiplierSeries_mul R]
      rw [add_mul, one_mul, mul_comm (motzkinMultiplierSeries R), mul_assoc, ← pow_succ']
    rw [ih, hstep, ← add_assoc, ← Finset.sum_Ico_succ_top (Nat.le_add_right k r),
      show k + (r + 1) = k + r + 1 by omega]

/-- Geometric-series expansion $\widehat{d}_{n, k} = \sum_{m = k}^n [X^n] f(X)^m$ for
$k \le n$. -/
theorem perfectLatticeEntry_eq_sum_Icc_coeff_pow {n k : ℕ} (hkn : k ≤ n) :
    perfectLatticeEntry n k =
      ∑ m ∈ Finset.Icc k n, coeff n (motzkinMultiplierSeries ℕ ^ m) := by
  rw [perfectLatticeEntry_def, perfectLatticeSeries_mul_pow_decomp ℕ k (n + 1 - k)]
  have hkadd : k + (n + 1 - k) = n + 1 := by omega
  have hIco : Finset.Ico k (n + 1) = Finset.Icc k n := by
    ext m; simp [Finset.mem_Ico, Finset.mem_Icc]
  have htail : coeff n (perfectLatticeSeries ℕ * motzkinMultiplierSeries ℕ ^ (n + 1)) = 0 := by
    rw [motzkinMultiplierSeries_def, mul_pow, ← mul_assoc,
      mul_comm (perfectLatticeSeries ℕ) (X ^ (n + 1)), mul_assoc, coeff_X_pow_mul']
    exact ite_eq_right_iff.mpr (by omega)
  rw [hkadd, hIco, map_add, htail, add_zero, map_sum]

/-- Commutative-ring form of $\widehat{d}_{n, k} = \sum_{m = k}^n [X^n] f(X)^m$ for $k \le n$. -/
theorem perfectLatticeRiordan_entry_eq_sum_Icc_coeff_pow (R : Type*) [CommRing R] {n k : ℕ}
    (hkn : k ≤ n) :
    (perfectLatticeRiordan R).entry n k =
      ∑ m ∈ Finset.Icc k n, coeff n (motzkinMultiplierSeries R ^ m) := by
  rw [perfectLatticeRiordan_entry_eq_natCast, perfectLatticeEntry_eq_sum_Icc_coeff_pow hkn,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm_map : PowerSeries.map (Nat.castRingHom R) (motzkinMultiplierSeries ℕ ^ m) =
      motzkinMultiplierSeries R ^ m := by
    rw [map_pow, map_motzkinMultiplierSeries]
  rw [← hm_map, coeff_map, eq_natCast]

/-- **Division-free explicit Lagrange-inversion formula for $\widehat{d}_{n, k}$:** for $n \ge 1$
and $0 \le k \le n$, $n \widehat{d}_{n, k} = \sum_{m = k}^n m [t^{n - m}](1 + t + t^2)^n$. -/
theorem mul_perfectLatticeEntry_eq_sum_coeff {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    n * perfectLatticeEntry n k =
      ∑ m ∈ Finset.Icc k n,
        m * ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff (n - m) := by
  rw [perfectLatticeEntry_eq_sum_Icc_coeff_pow hkn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [coeff_one, show n ≠ 0 by omega]
  · exact mul_coeff_motzkinMultiplierSeries_nat_pow (Nat.pos_of_ne_zero hm0) hm.2

/-- **Division-free multinomial formula for $\widehat{d}_{n, k}$:** for $n \ge 1$ and
$0 \le k \le n$,
$n \widehat{d}_{n, k} = \sum_{m = k}^n m \sum_{j = 0}^{\lfloor (n - m)/2 \rfloor}
\binom{n}{j,\, n - m - 2j,\, m + j}$. -/
theorem mul_perfectLatticeEntry_eq_sum_multinomial {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    n * perfectLatticeEntry n k =
      ∑ m ∈ Finset.Icc k n,
        m * ∑ j ∈ Finset.range ((n - m) / 2 + 1),
          Nat.multinomial Finset.univ ![j, n - m - 2 * j, m + j] := by
  rw [mul_perfectLatticeEntry_eq_sum_coeff hn hkn]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [coeff_trinomial_pow_eq_sum_multinomial (Finset.mem_Icc.mp hm).2]

/-- **Explicit trinomial-coefficient formula for $\widehat{d}_{n, k}$ over
$\mathbb{Q}$-algebras:** for $n \ge 1$ and $0 \le k \le n$,
$\widehat{d}_{n, k} = \frac{1}{n} \sum_{m = k}^n m [t^{n - m}](1 + t + t^2)^n$. -/
theorem perfectLatticeRiordan_entry_eq_sum_coeff (R : Type*) [CommRing R] [Algebra ℚ R]
    {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    (perfectLatticeRiordan R).entry n k =
      algebraMap ℚ R (1 / (n : ℚ)) *
        ∑ m ∈ Finset.Icc k n,
          (m : R) * ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial R) ^ n).coeff (n - m) := by
  have hnat := congrArg (fun x : ℕ ↦ (x : R)) (mul_perfectLatticeEntry_eq_sum_coeff hn hkn)
  have hsum : ((∑ m ∈ Finset.Icc k n,
      m * ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff (n - m) : ℕ) : R) =
        ∑ m ∈ Finset.Icc k n,
          (m : R) * ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial R) ^ n).coeff (n - m) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hp : Polynomial.map (Nat.castRingHom R)
        ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n) =
        (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial R) ^ n := by
      simp [Polynomial.map_pow]
    have hc : (((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).coeff (n - m) : R) =
        ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial R) ^ n).coeff (n - m) := by
      rw [← hp, Polynomial.coeff_map]; rfl
    rw [Nat.cast_mul, hc]
  rw [Nat.cast_mul, hsum] at hnat
  have hn_cast : (n : R) = algebraMap ℚ R (n : ℚ) := by simp
  rw [perfectLatticeRiordan_entry_eq_natCast, ← hnat, hn_cast, ← mul_assoc, ← map_mul,
    one_div_mul_cancel (by positivity), map_one, one_mul]

/-- **Explicit multinomial formula for $\widehat{d}_{n, k}$ over $\mathbb{Q}$-algebras:** for
$n \ge 1$ and $0 \le k \le n$, $\widehat{d}_{n, k} = \frac{1}{n} \sum_{m = k}^n m
\sum_{j = 0}^{\lfloor (n - m)/2 \rfloor} \binom{n}{j,\, n - m - 2j,\, m + j}$. -/
theorem perfectLatticeRiordan_entry_eq_sum_multinomial (R : Type*) [CommRing R] [Algebra ℚ R]
    {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    (perfectLatticeRiordan R).entry n k =
      algebraMap ℚ R (1 / (n : ℚ)) *
        ∑ m ∈ Finset.Icc k n, (m : R) *
          ∑ j ∈ Finset.range ((n - m) / 2 + 1),
            (Nat.multinomial Finset.univ ![j, n - m - 2 * j, m + j] : R) := by
  have hnat := congrArg (fun x : ℕ ↦ (x : R)) (mul_perfectLatticeEntry_eq_sum_multinomial hn hkn)
  simp only [Nat.cast_mul, Nat.cast_sum] at hnat
  have hn_cast : (n : R) = algebraMap ℚ R (n : ℚ) := by simp
  rw [perfectLatticeRiordan_entry_eq_natCast, ← hnat, hn_cast, ← mul_assoc, ← map_mul,
    one_div_mul_cancel (by positivity), map_one, one_mul]

/-- Rational specialization $\widehat{d}_{n, k} = \frac{1}{n} \sum_{m = k}^n m
[t^{n - m}](1 + t + t^2)^n$ over $\mathbb{Q}$. -/
theorem perfectLatticeRiordan_rat_entry_eq_sum_coeff {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    (perfectLatticeRiordan ℚ).entry n k =
      (1 / (n : ℚ)) *
        ∑ m ∈ Finset.Icc k n,
          (m : ℚ) * ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℚ) ^ n).coeff (n - m) := by
  simpa using perfectLatticeRiordan_entry_eq_sum_coeff ℚ hn hkn

/-- Rational specialization $\widehat{d}_{n, k} = \frac{1}{n} \sum_{m = k}^n m
\sum_{j = 0}^{\lfloor (n - m)/2 \rfloor} \binom{n}{j,\, n - m - 2j,\, m + j}$ over
$\mathbb{Q}$. -/
theorem perfectLatticeRiordan_rat_entry_eq_sum_multinomial {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    (perfectLatticeRiordan ℚ).entry n k =
      (1 / (n : ℚ)) *
        ∑ m ∈ Finset.Icc k n, (m : ℚ) *
          ∑ j ∈ Finset.range ((n - m) / 2 + 1),
            (Nat.multinomial Finset.univ ![j, n - m - 2 * j, m + j] : ℚ) := by
  simpa using perfectLatticeRiordan_entry_eq_sum_multinomial ℚ hn hkn

/-- List-multinomial rational specialization for $\widehat{d}_{n, k}$ over $\mathbb{Q}$. -/
theorem perfectLatticeRiordan_rat_entry_eq_sum_list_multinomial {n k : ℕ} (hn : 1 ≤ n)
    (hkn : k ≤ n) :
    (perfectLatticeRiordan ℚ).entry n k =
      (1 / (n : ℚ)) *
        ∑ m ∈ Finset.Icc k n, (m : ℚ) *
          ∑ j ∈ Finset.range ((n - m) / 2 + 1),
            (([j, n - m - 2 * j, m + j] : List ℕ).multinomial : ℚ) := by
  rw [perfectLatticeRiordan_rat_entry_eq_sum_multinomial hn hkn]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [list_multinomial_three_eq]

/-! ### 2. Inverse Riordan Arrays and Period-3 First Column -/

private noncomputable def motzkinPrefixRiordanInvCand (R : Type*) [CommRing R] :
    RiordanArray R where
  g := (1 - X) * (boundaryRiordan R).g
  f := X * (boundaryRiordan R).g
  isUnit_constantCoeff_g := by simp
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by simp

private theorem inv_motzkinPrefixRiordan_eq_cand (R : Type*) [CommRing R] :
    (motzkinPrefixRiordan R)⁻¹ = motzkinPrefixRiordanInvCand R := by
  refine inv_eq_of_mul_eq_one_right ?_
  have hf : PowerSeries.HasSubst (motzkinMultiplierSeries R) :=
    (motzkinPrefixRiordan R).hasSubst_f
  have hu : ((boundaryRiordan R).g).subst (motzkinMultiplierSeries R) *
      (1 + motzkinMultiplierSeries R + motzkinMultiplierSeries R ^ 2) = 1 := by
    have hsub := congrArg (fun φ : R⟦X⟧ ↦ φ.subst (motzkinMultiplierSeries R))
      (boundaryRiordan_g_mul_one_add_X_add_X_sq R)
    rw [PowerSeries.subst_mul hf, PowerSeries.subst_add hf, PowerSeries.subst_add hf,
      PowerSeries.subst_one, PowerSeries.subst_X hf, PowerSeries.subst_pow hf,
      PowerSeries.subst_X hf] at hsub
    exact hsub
  have hfu : motzkinMultiplierSeries R *
      ((boundaryRiordan R).g).subst (motzkinMultiplierSeries R) = X := by
    calc
      motzkinMultiplierSeries R * ((boundaryRiordan R).g).subst (motzkinMultiplierSeries R)
          = (X * (1 + motzkinMultiplierSeries R + motzkinMultiplierSeries R ^ 2)) *
              ((boundaryRiordan R).g).subst (motzkinMultiplierSeries R) := by
            conv_lhs => lhs; rw [motzkinMultiplierSeries_eq R]
      _ = X * (((boundaryRiordan R).g).subst (motzkinMultiplierSeries R) *
            (1 + motzkinMultiplierSeries R + motzkinMultiplierSeries R ^ 2)) := by ring
      _ = X := by rw [hu, mul_one]
  have hgu : (1 - motzkinMultiplierSeries R) *
      ((boundaryRiordan R).g).subst (motzkinMultiplierSeries R) =
      1 - 2 * X - X * motzkinMultiplierSeries R := by
    let f := motzkinMultiplierSeries R
    let u := ((boundaryRiordan R).g).subst (motzkinMultiplierSeries R)
    calc
      (1 - f) * u = u * (1 + f + f ^ 2) - 2 * (f * u) - (f * u) * f := by ring
      _ = 1 - 2 * X - X * f := by rw [hu, hfu]
  ext : 1
  · rw [RiordanArray.mul_g, RiordanArray.one_g, motzkinPrefixRiordan_g, motzkinPrefixRiordan_f]
    change motzkinPrefixSeries R *
      (((1 - X) * (boundaryRiordan R).g).subst (motzkinMultiplierSeries R)) = 1
    rw [PowerSeries.subst_mul hf, PowerSeries.subst_sub hf, PowerSeries.subst_one,
      PowerSeries.subst_X hf, hgu]
    exact motzkinPrefixSeries_mul_one_sub_two_X_sub_X_mul_motzkinMultiplierSeries R
  · rw [RiordanArray.mul_f, RiordanArray.one_f, motzkinPrefixRiordan_f]
    change (X * (boundaryRiordan R).g).subst (motzkinMultiplierSeries R) = X
    rw [PowerSeries.subst_mul hf, PowerSeries.subst_X hf]
    exact hfu

/-- First generating series $D_{\mathcal{MP}}^{-1}.g = (1 - X)(1 + X + X^2)^{-1}$. -/
@[simp, grind =]
theorem inv_motzkinPrefixRiordan_g (R : Type*) [CommRing R] :
    (motzkinPrefixRiordan R)⁻¹.g = (1 - X) * (boundaryRiordan R).g := by
  rw [inv_motzkinPrefixRiordan_eq_cand]; rfl

/-- Second generating series $D_{\mathcal{MP}}^{-1}.f = X (1 + X + X^2)^{-1}$. -/
@[grind =]
theorem inv_motzkinPrefixRiordan_f (R : Type*) [CommRing R] :
    (motzkinPrefixRiordan R)⁻¹.f = X * (boundaryRiordan R).g := by
  rw [inv_motzkinPrefixRiordan_eq_cand]; rfl

/-- Clearing the trinomial denominator in $D_{\mathcal{MP}}^{-1}.g$:
$D_{\mathcal{MP}}^{-1}.g \cdot (1 + X + X^2) = 1 - X$. -/
theorem inv_motzkinPrefixRiordan_g_mul_trinomial (R : Type*) [CommRing R] :
    (motzkinPrefixRiordan R)⁻¹.g * (1 + X + X ^ 2) = 1 - X := by
  rw [inv_motzkinPrefixRiordan_g, mul_assoc, boundaryRiordan_g_mul_one_add_X_add_X_sq, mul_one]

/-- Clearing the trinomial denominator in $D_{\mathcal{MP}}^{-1}.f$:
$D_{\mathcal{MP}}^{-1}.f \cdot (1 + X + X^2) = X$. -/
theorem inv_motzkinPrefixRiordan_f_mul_trinomial (R : Type*) [CommRing R] :
    (motzkinPrefixRiordan R)⁻¹.f * (1 + X + X ^ 2) = X := by
  rw [inv_motzkinPrefixRiordan_f, mul_assoc, boundaryRiordan_g_mul_one_add_X_add_X_sq, mul_one]

/-- Compositional-inverse denominator simplification
$1 - 2 \bar{f}(X) - X \bar{f}(X) = (1 - X)(1 + X + X^2)^{-1}$. -/
theorem one_sub_two_inv_f_sub_X_mul_inv_f (R : Type*) [CommRing R] :
    1 - 2 * (motzkinPrefixRiordan R)⁻¹.f - X * (motzkinPrefixRiordan R)⁻¹.f =
      (1 - X) * (boundaryRiordan R).g := by
  rw [inv_motzkinPrefixRiordan_f]
  calc
    1 - 2 * (X * (boundaryRiordan R).g) - X * (X * (boundaryRiordan R).g)
        = (1 + X + X ^ 2) * (boundaryRiordan R).g - 2 * (X * (boundaryRiordan R).g) -
            X * (X * (boundaryRiordan R).g) := by
          rw [one_add_X_add_X_sq_mul_boundaryRiordan_g]
    _ = (1 - X) * (boundaryRiordan R).g := by ring

/-- Inverse boundary factorization $\widehat{D}^{-1} = R^{-1} D_{\mathcal{MP}}^{-1}$. -/
theorem inv_perfectLatticeRiordan_eq_mul (R : Type*) [CommRing R] :
    (perfectLatticeRiordan R)⁻¹ = (boundaryRiordan R)⁻¹ * (motzkinPrefixRiordan R)⁻¹ := by
  rw [perfectLatticeRiordan_eq_mul_boundaryRiordan R, _root_.mul_inv_rev]

/-- First generating series $\widehat{D}^{-1}.g = 1 - X$. -/
@[simp, grind =]
theorem inv_perfectLatticeRiordan_g (R : Type*) [CommRing R] :
    (perfectLatticeRiordan R)⁻¹.g = 1 - X := by
  rw [inv_perfectLatticeRiordan_eq_mul, RiordanArray.mul_g, inv_boundaryRiordan_g,
    inv_boundaryRiordan_f, inv_motzkinPrefixRiordan_g, PowerSeries.X_subst]
  calc
    (1 + X + X ^ 2) * ((1 - X) * (boundaryRiordan R).g)
        = (1 - X) * ((1 + X + X ^ 2) * (boundaryRiordan R).g) := by ring
    _ = 1 - X := by rw [one_add_X_add_X_sq_mul_boundaryRiordan_g, mul_one]

/-- Second generating series $\widehat{D}^{-1}.f = X (1 + X + X^2)^{-1}$. -/
@[grind =]
theorem inv_perfectLatticeRiordan_f (R : Type*) [CommRing R] :
    (perfectLatticeRiordan R)⁻¹.f = X * (boundaryRiordan R).g := by
  rw [inv_perfectLatticeRiordan_eq_mul, RiordanArray.mul_f, inv_boundaryRiordan_f,
    inv_motzkinPrefixRiordan_f, PowerSeries.X_subst]

/-- Clearing the trinomial denominator in $\widehat{D}^{-1}.f$:
$\widehat{D}^{-1}.f \cdot (1 + X + X^2) = X$. -/
theorem inv_perfectLatticeRiordan_f_mul_trinomial (R : Type*) [CommRing R] :
    (perfectLatticeRiordan R)⁻¹.f * (1 + X + X ^ 2) = X := by
  rw [inv_perfectLatticeRiordan_f, mul_assoc, boundaryRiordan_g_mul_one_add_X_add_X_sq, mul_one]

/-- Column-`0` formula for $\widehat{D}^{-1}$: $1$ at $n = 0$, $-1$ at $n = 1$, and $0$ for
$n \ge 2$. -/
theorem inv_perfectLatticeRiordan_entry_zero (R : Type*) [CommRing R] (n : ℕ) :
    ((perfectLatticeRiordan R)⁻¹).entry n 0 =
      if n = 0 then 1 else if n = 1 then -1 else 0 := by
  rw [RiordanArray.entry_def, pow_zero, mul_one, inv_perfectLatticeRiordan_g, map_sub, coeff_one,
    coeff_X]
  rcases n with _ | _ | m <;> simp

/-- Submatrix shift identity $(\widehat{D}^{-1})_{n + 1, k + 1} = (D_{\mathcal{MP}}^{-1})_{n, k}$
between the two inverse Riordan arrays. -/
@[simp]
theorem inv_perfectLatticeRiordan_entry_succ_succ (R : Type*) [CommRing R] (n k : ℕ) :
    ((perfectLatticeRiordan R)⁻¹).entry (n + 1) (k + 1) =
      ((motzkinPrefixRiordan R)⁻¹).entry n k := by
  rw [RiordanArray.entry_def, RiordanArray.entry_def, inv_perfectLatticeRiordan_g,
    inv_perfectLatticeRiordan_f, inv_motzkinPrefixRiordan_g, inv_motzkinPrefixRiordan_f,
    pow_succ', ← mul_assoc, mul_left_comm (1 - X : R⟦X⟧) X (boundaryRiordan R).g, mul_assoc,
    coeff_succ_X_mul]

/-- Generating series of the zeroth column of $D_{\mathcal{MP}}^{-1}$:
$\sum_{n \ge 0} (D_{\mathcal{MP}}^{-1})_{n, 0} X^n = (1 - X)(1 + X + X^2)^{-1}$. -/
theorem mk_inv_motzkinPrefixRiordan_entry_zero (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ ((motzkinPrefixRiordan R)⁻¹).entry n 0) =
      (1 - X) * (boundaryRiordan R).g := by
  ext n
  rw [coeff_mk, RiordanArray.entry_def, pow_zero, mul_one, inv_motzkinPrefixRiordan_g]

/-- Cyclotomic factorization $(1 - X)(1 + X + X^2)^{-1} (1 - X^3) = (1 - X)^2$. -/
theorem inv_motzkinPrefixRiordan_g_mul_one_sub_X_cube (R : Type*) [CommRing R] :
    (motzkinPrefixRiordan R)⁻¹.g * (1 - X ^ 3) = (1 - X) ^ 2 := by
  have h3 : (1 - X ^ 3 : R⟦X⟧) = (1 + X + X ^ 2) * (1 - X) := by ring
  rw [inv_motzkinPrefixRiordan_g, h3]
  calc
    (1 - X) * (boundaryRiordan R).g * ((1 + X + X ^ 2) * (1 - X))
        = ((boundaryRiordan R).g * (1 + X + X ^ 2)) * (1 - X) ^ 2 := by ring
    _ = (1 - X) ^ 2 := by rw [boundaryRiordan_g_mul_one_add_X_add_X_sq, one_mul]

/-- **Period-$3$ first column of $D_{\mathcal{MP}}^{-1}$:**
$(D_{\mathcal{MP}}^{-1})_{n, 0}$ equals $1$ for $n \equiv 0 \pmod 3$, $-2$ for
$n \equiv 1 \pmod 3$, and $1$ for $n \equiv 2 \pmod 3$. -/
theorem inv_motzkinPrefixRiordan_entry_zero (R : Type*) [CommRing R] (n : ℕ) :
    ((motzkinPrefixRiordan R)⁻¹).entry n 0 =
      if n % 3 = 0 then 1 else if n % 3 = 1 then -2 else 1 := by
  rw [RiordanArray.entry_def, pow_zero, mul_one, inv_motzkinPrefixRiordan_g, sub_mul, one_mul,
    map_sub, coeff_boundaryRiordan_g]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ m =>
    rw [coeff_succ_X_mul, coeff_boundaryRiordan_g]
    rcases (show m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 by omega) with h | h | h
    · have h1 : (m + 1) % 3 = 1 := by omega
      simp [boundaryCoeff_def, h, h1]
      ring
    · have h1 : (m + 1) % 3 = 2 := by omega
      simp [boundaryCoeff_def, h, h1]
    · have h1 : (m + 1) % 3 = 0 := by omega
      simp [boundaryCoeff_def, h, h1]

/-! ### 3. Row Polynomials $Q_n(t)$, Orthogonality, and Jacobi Continued Fraction -/

private theorem coeff_add_two_one_add_X_add_X_sq_mul {R : Type*} [CommRing R] (φ : R⟦X⟧)
    (n : ℕ) :
    coeff (n + 2) ((1 + X + X ^ 2) * φ) = coeff (n + 2) φ + coeff (n + 1) φ + coeff n φ := by
  have hexp : (1 + X + X ^ 2) * φ = φ + X * φ + X ^ 2 * φ := by ring
  rw [hexp, map_add, map_add, coeff_succ_X_mul, coeff_X_pow_mul',
    ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel]

/-- Unit main diagonal of $D_{\mathcal{MP}}^{-1}$. -/
theorem inv_motzkinPrefixRiordan_entry_diag (R : Type*) [CommRing R] (n : ℕ) :
    ((motzkinPrefixRiordan R)⁻¹).entry n n = 1 := by
  rw [RiordanArray.entry_diag, inv_motzkinPrefixRiordan_g, inv_motzkinPrefixRiordan_f,
    coeff_succ_X_mul 0]
  simp

/-- Unit main diagonal of $\widehat{D}^{-1}$. -/
theorem inv_perfectLatticeRiordan_entry_diag (R : Type*) [CommRing R] (n : ℕ) :
    ((perfectLatticeRiordan R)⁻¹).entry n n = 1 := by
  rw [RiordanArray.entry_diag, inv_perfectLatticeRiordan_g, inv_perfectLatticeRiordan_f,
    coeff_succ_X_mul 0]
  simp

/-- Column-`0` three-term recurrence for $D_{\mathcal{MP}}^{-1}$:
$(D_{\mathcal{MP}}^{-1})_{n+2, 0} = -(D_{\mathcal{MP}}^{-1})_{n+1, 0} -
(D_{\mathcal{MP}}^{-1})_{n, 0}$. -/
theorem inv_motzkinPrefixRiordan_entry_add_two_zero (R : Type*) [CommRing R] (n : ℕ) :
    ((motzkinPrefixRiordan R)⁻¹).entry (n + 2) 0 =
      -((motzkinPrefixRiordan R)⁻¹).entry (n + 1) 0 - ((motzkinPrefixRiordan R)⁻¹).entry n 0 := by
  have h := congrArg (coeff (n + 2))
    (show (1 + X + X ^ 2) * (motzkinPrefixRiordan R)⁻¹.g = 1 - X by
      rw [mul_comm, inv_motzkinPrefixRiordan_g_mul_trinomial])
  rw [coeff_add_two_one_add_X_add_X_sq_mul, map_sub, coeff_one, coeff_X] at h
  simp only [RiordanArray.entry_def, pow_zero, mul_one, show n + 2 ≠ 0 by omega,
    show n + 2 ≠ 1 by omega, ↓reduceIte, sub_zero] at h ⊢
  linear_combination h

/-- Positive-column three-term recurrence for $D_{\mathcal{MP}}^{-1}$:
$(D_{\mathcal{MP}}^{-1})_{n+2, k+1} = (D_{\mathcal{MP}}^{-1})_{n+1, k} -
(D_{\mathcal{MP}}^{-1})_{n+1, k+1} - (D_{\mathcal{MP}}^{-1})_{n, k+1}$. -/
theorem inv_motzkinPrefixRiordan_entry_add_two_succ (R : Type*) [CommRing R] (n k : ℕ) :
    ((motzkinPrefixRiordan R)⁻¹).entry (n + 2) (k + 1) =
      ((motzkinPrefixRiordan R)⁻¹).entry (n + 1) k -
        ((motzkinPrefixRiordan R)⁻¹).entry (n + 1) (k + 1) -
        ((motzkinPrefixRiordan R)⁻¹).entry n (k + 1) := by
  have hmul : (1 + X + X ^ 2) *
      ((motzkinPrefixRiordan R)⁻¹.g * (motzkinPrefixRiordan R)⁻¹.f ^ (k + 1)) =
      X * ((motzkinPrefixRiordan R)⁻¹.g * (motzkinPrefixRiordan R)⁻¹.f ^ k) := by
    calc
      (1 + X + X ^ 2) * ((motzkinPrefixRiordan R)⁻¹.g * (motzkinPrefixRiordan R)⁻¹.f ^ (k + 1))
          = ((motzkinPrefixRiordan R)⁻¹.f * (1 + X + X ^ 2)) *
              ((motzkinPrefixRiordan R)⁻¹.g * (motzkinPrefixRiordan R)⁻¹.f ^ k) := by
            rw [pow_succ]; ring
      _ = X * ((motzkinPrefixRiordan R)⁻¹.g * (motzkinPrefixRiordan R)⁻¹.f ^ k) := by
            rw [inv_motzkinPrefixRiordan_f_mul_trinomial]
  have h := congrArg (coeff (n + 2)) hmul
  rw [coeff_add_two_one_add_X_add_X_sq_mul, coeff_succ_X_mul] at h
  simp only [RiordanArray.entry_def]
  linear_combination h

/-- The `n`-th **row polynomial** $Q_n(t) = \sum_{k = 0}^n (D_{\mathcal{MP}}^{-1})_{n, k} t^k$ of
the inverse Motzkin-prefix Riordan array $D_{\mathcal{MP}}^{-1}$ over a commutative ring `R`. -/
noncomputable def motzkinPrefixInvRowPoly (R : Type*) [CommRing R] (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (((motzkinPrefixRiordan R)⁻¹).entry n k)

/-- Unfolding formula for `motzkinPrefixInvRowPoly`. -/
theorem motzkinPrefixInvRowPoly_def (R : Type*) [CommRing R] (n : ℕ) :
    motzkinPrefixInvRowPoly R n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.monomial k (((motzkinPrefixRiordan R)⁻¹).entry n k) := by
  rfl

/-- Coefficient extraction `[t^k] Q_n(t) = (D_{\mathcal{MP}}^{-1})_{n, k}` for all `n, k : ℕ`. -/
@[simp, grind =]
theorem coeff_motzkinPrefixInvRowPoly (R : Type*) [CommRing R] (n k : ℕ) :
    (motzkinPrefixInvRowPoly R n).coeff k = ((motzkinPrefixRiordan R)⁻¹).entry n k := by
  rw [motzkinPrefixInvRowPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp only [Finsupp.single_apply]
      split_ifs <;> first | rfl | (exfalso; omega)
    · intro hk
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hk
  · rw [Finset.sum_eq_zero]
    · exact (((motzkinPrefixRiordan R)⁻¹).entry_eq_zero_of_lt (not_le.mp hkn)).symm
    · intro j hj
      rw [Finset.mem_range] at hj
      simp only [Finsupp.single_apply]
      split_ifs <;> first | rfl | (exfalso; omega)

/-- Initial row polynomial $Q_0(t) = 1$. -/
@[simp]
theorem motzkinPrefixInvRowPoly_zero (R : Type*) [CommRing R] :
    motzkinPrefixInvRowPoly R 0 = 1 := by
  ext k
  rw [coeff_motzkinPrefixInvRowPoly, Polynomial.coeff_one]
  cases k with
  | zero => rw [inv_motzkinPrefixRiordan_entry_zero]; simp
  | succ k => simpa using ((motzkinPrefixRiordan R)⁻¹).entry_eq_zero_of_lt (Nat.zero_lt_succ k)

/-- First row polynomial $Q_1(t) = t - 2$. -/
@[simp]
theorem motzkinPrefixInvRowPoly_one (R : Type*) [CommRing R] :
    motzkinPrefixInvRowPoly R 1 = Polynomial.X - 2 := by
  ext k
  rw [coeff_motzkinPrefixInvRowPoly, Polynomial.coeff_sub, Polynomial.coeff_X,
    show (2 : Polynomial R) = Polynomial.C 2 from rfl, Polynomial.coeff_C]
  rcases k with _ | _ | k
  · rw [inv_motzkinPrefixRiordan_entry_zero]; simp
  · rw [inv_motzkinPrefixRiordan_entry_diag]; simp
  · simpa using ((motzkinPrefixRiordan R)⁻¹).entry_eq_zero_of_lt (by omega : 1 < k + 2)

/-- **Three-term recurrence for $Q_n(t)$:**
$Q_{n + 2}(t) = (t - 1) Q_{n + 1}(t) - Q_n(t)$ for all $n \in \mathbb{N}$. -/
theorem motzkinPrefixInvRowPoly_add_two (R : Type*) [CommRing R] (n : ℕ) :
    motzkinPrefixInvRowPoly R (n + 2) =
      (Polynomial.X - 1) * motzkinPrefixInvRowPoly R (n + 1) - motzkinPrefixInvRowPoly R n := by
  ext k
  have hexp : (Polynomial.X - 1) * motzkinPrefixInvRowPoly R (n + 1) -
      motzkinPrefixInvRowPoly R n =
      Polynomial.X * motzkinPrefixInvRowPoly R (n + 1) - motzkinPrefixInvRowPoly R (n + 1) -
        motzkinPrefixInvRowPoly R n := by ring
  rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_sub, coeff_motzkinPrefixInvRowPoly,
    coeff_motzkinPrefixInvRowPoly, coeff_motzkinPrefixInvRowPoly]
  cases k with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, zero_sub, inv_motzkinPrefixRiordan_entry_add_two_zero]
  | succ m =>
    rw [Polynomial.coeff_X_mul, coeff_motzkinPrefixInvRowPoly,
      inv_motzkinPrefixRiordan_entry_add_two_succ]

/-- Positive-index form $Q_{n + 1}(t) = (t - 1) Q_n(t) - Q_{n - 1}(t)$ for $n \ge 1$. -/
theorem motzkinPrefixInvRowPoly_succ_of_pos (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    motzkinPrefixInvRowPoly R (n + 1) =
      (Polynomial.X - 1) * motzkinPrefixInvRowPoly R n - motzkinPrefixInvRowPoly R (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using motzkinPrefixInvRowPoly_add_two R m

/-- Second row polynomial $Q_2(t) = t^2 - 3t + 1$. -/
theorem motzkinPrefixInvRowPoly_two (R : Type*) [CommRing R] :
    motzkinPrefixInvRowPoly R 2 = Polynomial.X ^ 2 - 3 * Polynomial.X + 1 := by
  rw [motzkinPrefixInvRowPoly_add_two R 0, motzkinPrefixInvRowPoly_one,
    motzkinPrefixInvRowPoly_zero]
  ring

/-- Identification of $Q_n$ with the canonical monic three-term recurrence sequence
`Polynomial.monicThreeTerm` with parameters $\alpha_0 = 2$, $\alpha_k = 1$ ($k \ge 1$), and
$\beta_k = 1$. -/
theorem motzkinPrefixInvRowPoly_eq_monicThreeTerm (R : Type*) [CommRing R] (n : ℕ) :
    motzkinPrefixInvRowPoly R n =
      Polynomial.monicThreeTerm (fun k ↦ if k = 0 then 2 else 1) (fun _ ↦ 1) n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [motzkinPrefixInvRowPoly_zero, PaperLib.Polynomial.monicThreeTerm_def]
  | one =>
    rw [motzkinPrefixInvRowPoly_one, PaperLib.Polynomial.monicThreeTerm_def]
    simp [Polynomial.C_ofNat]
  | more m ih0 ih1 =>
    rw [motzkinPrefixInvRowPoly_add_two, PaperLib.Polynomial.monicThreeTerm_def, ih0, ih1]
    simp

/-- Every row polynomial $Q_n(t)$ of $D_{\mathcal{MP}}^{-1}$ is monic. -/
theorem monic_motzkinPrefixInvRowPoly (R : Type*) [CommRing R] (n : ℕ) :
    (motzkinPrefixInvRowPoly R n).Monic := by
  rw [motzkinPrefixInvRowPoly_eq_monicThreeTerm]
  exact PaperLib.Polynomial.monic_monicThreeTerm _ _ n

/-- Degree bound $\deg Q_n \le n$ over any commutative ring `R`. -/
theorem natDegree_motzkinPrefixInvRowPoly_le (R : Type*) [CommRing R] (n : ℕ) :
    (motzkinPrefixInvRowPoly R n).natDegree ≤ n := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_motzkinPrefixInvRowPoly]
  exact ((motzkinPrefixRiordan R)⁻¹).entry_eq_zero_of_lt hk

/-- Exact degree $\deg Q_n = n$ over any nontrivial commutative ring `R`. -/
@[simp]
theorem natDegree_motzkinPrefixInvRowPoly (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    (motzkinPrefixInvRowPoly R n).natDegree = n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_motzkinPrefixInvRowPoly_le R n) ?_
  rw [coeff_motzkinPrefixInvRowPoly, inv_motzkinPrefixRiordan_entry_diag]
  exact one_ne_zero

/-- Every leading principal submatrix of $P_{\mathcal{MP}}$ is tridiagonal. -/
theorem isTridiagonal_leadPrincipalSubmatrix_productionMatrix_motzkinPrefixRiordan (R : Type*)
    [CommRing R] (n : ℕ) :
    ((motzkinPrefixRiordan R).productionMatrix.val.leadPrincipalSubmatrix n).IsTridiagonal := by
  rw [Matrix.isTridiagonal_iff]
  intro i j hij
  simp only [leadPrincipalSubmatrix_apply, productionMatrix_motzkinPrefixRiordan_apply]
  rcases hij with hij | hij <;> (split_ifs <;> first | rfl | omega)

private theorem seriesFunctional_X_pow {R : Type*} [CommRing R] (g : R⟦X⟧) (k : ℕ) :
    PaperLib.Polynomial.seriesFunctional g (Polynomial.X ^ k) = g.coeff k := by
  rw [PaperLib.Polynomial.seriesFunctional_def, PaperLib.Polynomial.momentFunctional_apply]
  nontriviality R
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hbk
    rw [Polynomial.coeff_X_pow, ite_eq_right hbk, zero_mul]
  · intro hk
    exfalso
    exact hk (Polynomial.mem_support_iff.mpr (by simp))

/-- Hankel matrix of the formal moment functional of `motzkinPrefixSeries R`. -/
theorem hankelMatrix_seriesFunctional_motzkinPrefixSeries (R : Type*) [CommRing R] (n : ℕ) :
    Polynomial.hankelMatrix (Polynomial.seriesFunctional (motzkinPrefixSeries R)) n =
      Matrix.of fun i j : Fin n ↦ (motzkinPrefixCount (i.val + j.val) : R) := by
  rw [PaperLib.Polynomial.hankelMatrix_def]
  ext i j
  rw [of_apply, of_apply, seriesFunctional_X_pow, coeff_motzkinPrefixSeries]

/-- Orthonormality pairing $\mathcal{L}(Q_i \cdot Q_j) = \delta_{i, j}$ of
`motzkinPrefixInvRowPoly` with respect to the formal moment functional of
$g(X) = \sum_{n \ge 0} \mathcal{MP}_n X^n$. -/
theorem seriesFunctional_motzkinPrefixSeries_mul_invRowPoly (R : Type*) [CommRing R] (i j : ℕ) :
    Polynomial.seriesFunctional (motzkinPrefixSeries R)
      (motzkinPrefixInvRowPoly R i * motzkinPrefixInvRowPoly R j) =
      if i = j then 1 else 0 := by
  let m := max i j + 1
  let ii : Fin m := ⟨i, by omega⟩
  let jj : Fin m := ⟨j, by omega⟩
  let L := Polynomial.seriesFunctional (motzkinPrefixSeries R)
  have hpair := PaperLib.Polynomial.coeffPrefixMatrix_mul_hankelMatrix_mul_transpose_apply L
    (P := motzkinPrefixInvRowPoly R) (n := m)
    (fun k _ ↦ natDegree_motzkinPrefixInvRowPoly_le R k) ii jj
  have hQ : PaperLib.Polynomial.coeffPrefixMatrix (motzkinPrefixInvRowPoly R) m =
      (motzkinPrefixRiordan R)⁻¹.toMatrix.leadPrincipalSubmatrix m := by
    rw [PaperLib.Polynomial.coeffPrefixMatrix_def]
    ext a b
    simp
  have hH : Polynomial.hankelMatrix L m =
      ((motzkinPrefixRiordan R).toMatrix.leadPrincipalSubmatrix m) *
        ((motzkinPrefixRiordan R).toMatrix.leadPrincipalSubmatrix m)ᵀ := by
    rw [hankelMatrix_seriesFunctional_motzkinPrefixSeries,
      show (Matrix.of fun a b : Fin m ↦ (motzkinPrefixCount (a.val + b.val) : R)) =
        ((motzkinPrefixRiordan R).toMatrix.finsumMul
          (motzkinPrefixRiordan R).toMatrixᵀ).leadPrincipalSubmatrix m by
        rw [motzkinPrefixRiordan_finsumMul_transpose R]; ext a b; rfl,
      (motzkinPrefixRiordan R).isLowerTriangular_toMatrix.leadPrincipalSubmatrix_finsumMul _ m,
      leadPrincipalSubmatrix_transpose]
  have hQD : ((motzkinPrefixRiordan R)⁻¹.toMatrix.leadPrincipalSubmatrix m) *
      ((motzkinPrefixRiordan R).toMatrix.leadPrincipalSubmatrix m) = 1 := by
    rw [← (motzkinPrefixRiordan R)⁻¹.isLowerTriangular_toMatrix.leadPrincipalSubmatrix_finsumMul
        _ m,
      (motzkinPrefixRiordan R)⁻¹.isLowerTriangular_toMatrix.finsumMul_eq_ltMul,
      (motzkinPrefixRiordan R).toMatrix_inv_mul]
    ext a b
    rw [leadPrincipalSubmatrix_apply]
    by_cases hab : a = b
    · subst hab; simp
    · have hv : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
      simp [hab, hv]
  have hmat : PaperLib.Polynomial.coeffPrefixMatrix (motzkinPrefixInvRowPoly R) m *
      Polynomial.hankelMatrix L m *
      (PaperLib.Polynomial.coeffPrefixMatrix (motzkinPrefixInvRowPoly R) m)ᵀ = 1 := by
    rw [hQ, hH]
    calc
      ((motzkinPrefixRiordan R)⁻¹.toMatrix.leadPrincipalSubmatrix m) *
          (((motzkinPrefixRiordan R).toMatrix.leadPrincipalSubmatrix m) *
            ((motzkinPrefixRiordan R).toMatrix.leadPrincipalSubmatrix m)ᵀ) *
          ((motzkinPrefixRiordan R)⁻¹.toMatrix.leadPrincipalSubmatrix m)ᵀ
          = (((motzkinPrefixRiordan R)⁻¹.toMatrix.leadPrincipalSubmatrix m) *
              ((motzkinPrefixRiordan R).toMatrix.leadPrincipalSubmatrix m)) *
              (((motzkinPrefixRiordan R)⁻¹.toMatrix.leadPrincipalSubmatrix m) *
                ((motzkinPrefixRiordan R).toMatrix.leadPrincipalSubmatrix m))ᵀ := by
            simp only [Matrix.mul_assoc, transpose_mul]
      _ = 1 := by rw [hQD, transpose_one, mul_one]
  have h1 := congrArg (fun M : Matrix (Fin m) (Fin m) R ↦ M ii jj) hmat
  rw [hpair, Matrix.one_apply] at h1
  simpa [ii, jj, Fin.ext_iff] using h1

/-- **Formal orthogonality of the row polynomials $Q_n(t)$:** over any nontrivial commutative ring
`R`, `motzkinPrefixInvRowPoly R` is an orthogonal polynomial sequence for the moment functional of
$g(X) = \sum_{n \ge 0} \mathcal{MP}_n X^n$. -/
theorem isOrthogonalFamily_motzkinPrefixInvRowPoly (R : Type*) [CommRing R] [Nontrivial R] :
    Polynomial.IsOrthogonalFamily (Polynomial.seriesFunctional (motzkinPrefixSeries R))
      (motzkinPrefixInvRowPoly R) := by
  rw [PaperLib.Polynomial.isOrthogonalFamily_def]
  refine ⟨fun i ↦ ⟨natDegree_motzkinPrefixInvRowPoly R i,
      (monic_motzkinPrefixInvRowPoly R i).ne_zero⟩,
    fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [seriesFunctional_motzkinPrefixSeries_mul_invRowPoly,
      ite_eq_right_iff.mpr fun h ↦ absurd h hij]
  · rw [sq, seriesFunctional_motzkinPrefixSeries_mul_invRowPoly]
    simp

/-- Self-similar continued-fraction fixed-point equation $(1 - X - X^2 M(X)) M(X) = 1$ for the
inner tail of the Motzkin-prefix Jacobi continued fraction. -/
theorem one_sub_X_sub_X_sq_mul_motzkinSeries_mul_motzkinSeries (R : Type*) [CommRing R] :
    (1 - X - X ^ 2 * motzkinSeries R) * motzkinSeries R = 1 := by
  linear_combination -(PowerSeries.motzkinSeries_eq (R := R))

/-- **Jacobi continued-fraction equation for $g(X)$:**
$(1 - 2X - X^2 M(X)) g(X) = 1$, where $M(X)$ satisfies $(1 - X - X^2 M(X)) M(X) = 1$. -/
theorem one_sub_two_X_sub_X_sq_mul_motzkinSeries_mul_motzkinPrefixSeries (R : Type*)
    [CommRing R] :
    (1 - 2 * X - X ^ 2 * motzkinSeries R) * motzkinPrefixSeries R = 1 := by
  have hrew : (1 - 2 * X - X ^ 2 * motzkinSeries R) =
      1 - 2 * X - X * motzkinMultiplierSeries R := by
    rw [motzkinMultiplierSeries_def]; ring
  rw [hrew, mul_comm]
  exact motzkinPrefixSeries_mul_one_sub_two_X_sub_X_mul_motzkinMultiplierSeries R

/-- Depth-`d` formal power series tail $T_d(X) \in R\llbracket X \rrbracket$ of the Motzkin Jacobi
continued fraction, defined by $T_0 = 1$ and $T_{d + 1} = (1 - X - X^2 T_d)^{-1}$. -/
noncomputable def motzkinJFractionTail (R : Type*) [CommRing R] : ℕ → R⟦X⟧
  | 0 => 1
  | d + 1 => PowerSeries.invOfUnit (1 - X - X ^ 2 * motzkinJFractionTail R d) 1

/-- Unfolding formula for `motzkinJFractionTail`. -/
theorem motzkinJFractionTail_def (R : Type*) [CommRing R] (d : ℕ) :
    motzkinJFractionTail R d = match d with
      | 0 => 1
      | m + 1 => PowerSeries.invOfUnit (1 - X - X ^ 2 * motzkinJFractionTail R m) 1 := by
  cases d <;> rfl

/-- Initial Jacobi continued-fraction tail $T_0(X) = 1$. -/
@[simp]
theorem motzkinJFractionTail_zero (R : Type*) [CommRing R] :
    motzkinJFractionTail R 0 = 1 := by rfl

/-- Step formula $T_{d + 1}(X) = (1 - X - X^2 T_d(X))^{-1}$ for `motzkinJFractionTail`. -/
@[simp]
theorem motzkinJFractionTail_succ (R : Type*) [CommRing R] (d : ℕ) :
    motzkinJFractionTail R (d + 1) =
      PowerSeries.invOfUnit (1 - X - X ^ 2 * motzkinJFractionTail R d) 1 := by rfl

/-- Depth-`d` formal Jacobi continued-fraction approximant
$g_d(X) = (1 - 2X - X^2 T_d(X))^{-1} \in R\llbracket X \rrbracket$ of `motzkinPrefixSeries R`. -/
noncomputable def motzkinPrefixJFractionApprox (R : Type*) [CommRing R] (d : ℕ) : R⟦X⟧ :=
  PowerSeries.invOfUnit (1 - 2 * X - X ^ 2 * motzkinJFractionTail R d) 1

/-- Unfolding formula for `motzkinPrefixJFractionApprox`. -/
theorem motzkinPrefixJFractionApprox_def (R : Type*) [CommRing R] (d : ℕ) :
    motzkinPrefixJFractionApprox R d =
      PowerSeries.invOfUnit (1 - 2 * X - X ^ 2 * motzkinJFractionTail R d) 1 := by rfl

private theorem coeff_eq_zero_of_unit_mul_eq_X_sq_mul {R : Type*} [CommRing R] {u Δ δ : R⟦X⟧}
    (hu : constantCoeff u = 1) {m : ℕ} (hδ : ∀ j < m, coeff j δ = 0)
    (heq : u * Δ = X ^ 2 * δ) :
    ∀ k < m + 2, coeff k Δ = 0 := by
  let v := PowerSeries.invOfUnit u 1
  have hvu : v * u = 1 := PowerSeries.invOfUnit_mul u 1 (by simp [hu])
  have hΔ : Δ = X ^ 2 * (v * δ) := by
    calc
      Δ = (v * u) * Δ := by rw [hvu, one_mul]
      _ = v * (u * Δ) := by rw [mul_assoc]
      _ = X ^ 2 * (v * δ) := by rw [heq]; ring
  intro k hk
  rw [hΔ, coeff_X_pow_mul']
  by_cases hk2 : 2 ≤ k
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk2 h, coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [hδ p.2 (by omega), mul_zero]
  · exact ite_eq_right_iff.mpr fun h ↦ absurd h hk2

private theorem coeff_motzkinJFractionTail_sub_eq_zero (R : Type*) [CommRing R] (d : ℕ) :
    ∀ k < 2 * d + 1, coeff k (motzkinJFractionTail R d - motzkinSeries R) = 0 := by
  induction d with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simp [coeff_zero_eq_constantCoeff]
  | succ d ih =>
    have hT : (1 - X - X ^ 2 * motzkinJFractionTail R d) *
        motzkinJFractionTail R (d + 1) = 1 := by
      rw [motzkinJFractionTail_succ, mul_comm]
      exact PowerSeries.invOfUnit_mul _ 1 (by simp)
    have hM := one_sub_X_sub_X_sq_mul_motzkinSeries_mul_motzkinSeries R
    have hrel : (1 - X - X ^ 2 * motzkinJFractionTail R d) *
        (motzkinJFractionTail R (d + 1) - motzkinSeries R) =
        X ^ 2 * ((motzkinJFractionTail R d - motzkinSeries R) * motzkinSeries R) := by
      linear_combination hT - hM
    refine coeff_eq_zero_of_unit_mul_eq_X_sq_mul (by simp) (m := 2 * d + 1) (fun j hj ↦ ?_) hrel
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [ih p.1 (by omega), zero_mul]

/-- **Coefficient convergence of the Jacobi continued fraction:** the depth-`d` J-fraction
approximant `motzkinPrefixJFractionApprox R d` agrees with `motzkinPrefixSeries R` on all
coefficients up to degree `2 * d + 2`. -/
theorem coeff_motzkinPrefixJFractionApprox_eq (R : Type*) [CommRing R] (d : ℕ) {k : ℕ}
    (hk : k ≤ 2 * d + 2) :
    coeff k (motzkinPrefixJFractionApprox R d) = (motzkinPrefixCount k : R) := by
  have hg_approx : (1 - 2 * X - X ^ 2 * motzkinJFractionTail R d) *
      motzkinPrefixJFractionApprox R d = 1 := by
    rw [motzkinPrefixJFractionApprox_def, mul_comm]
    exact PowerSeries.invOfUnit_mul _ 1 (by simp)
  have hg := one_sub_two_X_sub_X_sq_mul_motzkinSeries_mul_motzkinPrefixSeries R
  have hrel : (1 - 2 * X - X ^ 2 * motzkinJFractionTail R d) *
      (motzkinPrefixJFractionApprox R d - motzkinPrefixSeries R) =
      X ^ 2 * ((motzkinJFractionTail R d - motzkinSeries R) * motzkinPrefixSeries R) := by
    linear_combination hg_approx - hg
  have hzero := coeff_eq_zero_of_unit_mul_eq_X_sq_mul (by simp) (m := 2 * d + 1)
    (fun j hj ↦ by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [coeff_motzkinJFractionTail_sub_eq_zero R d p.1 (by omega), zero_mul])
    hrel k (by omega)
  rw [map_sub, sub_eq_zero] at hzero
  rw [hzero, coeff_motzkinPrefixSeries]

private theorem prod_range_prod_range_eq_prod_Ico_pow {R : Type*} [CommMonoid R] (b : ℕ → R)
    {n : ℕ} (hn : 1 ≤ n) :
    (∏ i ∈ Finset.range n, ∏ k ∈ Finset.range i, b (k + 1)) =
      ∏ j ∈ Finset.Ico 1 n, b j ^ (n - j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih (Nat.succ_pos m)]
    have hshift : (∏ k ∈ Finset.range (m + 1), b (k + 1)) =
        ∏ j ∈ Finset.Ico 1 (m + 2), b j := by
      rw [Finset.prod_Ico_eq_prod_range]
      simp [add_comm]
    rw [hshift, Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1),
      Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1), Nat.add_sub_cancel_left, pow_one,
      ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hexp : m + 1 + 1 - j = (m + 1 - j) + 1 := by omega
    rw [hexp, pow_succ]

/-- **J-fraction Hankel determinant formula:** derived via formal orthogonal polynomial
squared-norm products (`apply_sq_monicThreeTerm_eq_prod` and
`prod_leadingCoeff_sq_mul_det_hankelMatrix`), for $n \ge 1$,
$\det_{0 \le i, j < n} (\mathcal{MP}_{i + j}) = \mathcal{MP}_0^n \prod_{j = 1}^{n - 1}
\beta_j^{n - j}$ with $\beta_j = 1$. -/
theorem det_hankelMatrix_motzkinPrefixSeries_eq_jFraction (R : Type*) [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) :
    (Polynomial.hankelMatrix (Polynomial.seriesFunctional (motzkinPrefixSeries R)) n).det =
      (motzkinPrefixCount 0 : R) ^ n * ∏ j ∈ Finset.Ico 1 n, (1 : R) ^ (n - j) := by
  let α : ℕ → ℚ := fun k ↦ if k = 0 then 2 else 1
  let β : ℕ → ℚ := fun _ ↦ 1
  let L := Polynomial.seriesFunctional (motzkinPrefixSeries ℚ)
  have hO : Polynomial.IsOrthogonalFamily L (Polynomial.monicThreeTerm α β) := by
    have h := isOrthogonalFamily_motzkinPrefixInvRowPoly ℚ
    rwa [show motzkinPrefixInvRowPoly ℚ = Polynomial.monicThreeTerm α β by
      ext i k; rw [motzkinPrefixInvRowPoly_eq_monicThreeTerm]] at h
  have horth : ∀ i, ∀ j < i, L (Polynomial.X ^ j * Polynomial.monicThreeTerm α β i) = 0 :=
    fun i j hji ↦ hO.apply_X_pow_mul_eq_zero_of_lt hji
  have hdetQ := hO.prod_leadingCoeff_sq_mul_det_hankelMatrix n
  have hlead : (∏ i : Fin n, (Polynomial.monicThreeTerm α β i.val).leadingCoeff) = 1 :=
    Finset.prod_eq_one fun i _ ↦
      (PaperLib.Polynomial.monic_monicThreeTerm α β i.val).leadingCoeff
  rw [hlead, one_pow, one_mul, Fin.prod_univ_eq_prod_range
    (fun i ↦ L (Polynomial.monicThreeTerm α β i ^ 2))] at hdetQ
  have hprod : (∏ i ∈ Finset.range n, L (Polynomial.monicThreeTerm α β i ^ 2)) =
      (motzkinPrefixCount 0 : ℚ) ^ n * ∏ j ∈ Finset.Ico 1 n, β j ^ (n - j) := by
    have hterm : ∀ i ∈ Finset.range n, L (Polynomial.monicThreeTerm α β i ^ 2) =
        (motzkinPrefixCount 0 : ℚ) * ∏ k ∈ Finset.range i, β (k + 1) := by
      intro i _
      rw [PaperLib.Polynomial.apply_sq_monicThreeTerm_eq_prod horth i,
        show (1 : Polynomial ℚ) = Polynomial.X ^ 0 from (pow_zero _).symm,
        seriesFunctional_X_pow, coeff_motzkinPrefixSeries]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, prod_range_prod_range_eq_prod_Ico_pow β hn]
  rw [hprod] at hdetQ
  have hint : (Matrix.of fun i j : Fin n ↦ (motzkinPrefixCount (i.val + j.val) : ℤ)).det =
      (motzkinPrefixCount 0 : ℤ) ^ n * ∏ j ∈ Finset.Ico 1 n, (1 : ℤ) ^ (n - j) := by
    apply Int.cast_injective (α := ℚ)
    rw [hankelMatrix_seriesFunctional_motzkinPrefixSeries] at hdetQ
    have hmap : (((Matrix.of fun i j : Fin n ↦
        (motzkinPrefixCount (i.val + j.val) : ℤ)).det : ℤ) : ℚ) =
        (Matrix.of fun i j : Fin n ↦ (motzkinPrefixCount (i.val + j.val) : ℚ)).det := by
      rw [← eq_intCast (Int.castRingHom ℚ), RingHom.map_det]
      congr 1
    simpa [β] using hmap.trans hdetQ
  rw [hankelMatrix_seriesFunctional_motzkinPrefixSeries]
  have hR := congrArg (Int.castRingHom R) hint
  rw [RingHom.map_det] at hR
  have hmatR : (Int.castRingHom R).mapMatrix
      (Matrix.of fun i j : Fin n ↦ (motzkinPrefixCount (i.val + j.val) : ℤ)) =
      Matrix.of fun i j : Fin n ↦ (motzkinPrefixCount (i.val + j.val) : R) := by
    ext i j; simp
  rw [hmatR] at hR
  simpa using hR

/-- Orthogonal-polynomial / J-fraction evaluation
$\det_{0 \le i, j < n} (\mathcal{MP}_{i + j}) = 1$ for $n \ge 1$. -/
theorem det_hankelMatrix_motzkinPrefixSeries_eq_one_of_jFraction (R : Type*) [CommRing R]
    {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.hankelMatrix (Polynomial.seriesFunctional (motzkinPrefixSeries R)) n).det =
      1 := by
  rw [det_hankelMatrix_motzkinPrefixSeries_eq_jFraction R hn]
  simp

/-! ### 4. Chebyshev Representation of $Q_n(t)$ -/

/-- Rescaled Chebyshev-`S` representation valid for all $n \in \mathbb{N}$:
$Q_n(t) = S_n(t - 1) - S_{n - 1}(t - 1)$ over any commutative ring `R`. -/
theorem motzkinPrefixInvRowPoly_eq_chebyshevS_int (R : Type*) [CommRing R] (n : ℕ) :
    motzkinPrefixInvRowPoly R n =
      (Polynomial.Chebyshev.S R n).comp (Polynomial.X - 1) -
        (Polynomial.Chebyshev.S R ((n : ℤ) - 1)).comp (Polynomial.X - 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Polynomial.Chebyshev.S_zero, Polynomial.Chebyshev.S_neg_one]
  | one =>
    simp only [Nat.cast_one, sub_self, Polynomial.Chebyshev.S_one, Polynomial.Chebyshev.S_zero,
      Polynomial.X_comp, Polynomial.one_comp, motzkinPrefixInvRowPoly_one]
    ring
  | more m ih0 ih1 =>
    have hs1 : (Polynomial.Chebyshev.S R ((m : ℤ) + 2)).comp (Polynomial.X - 1) =
        (Polynomial.X - 1) * (Polynomial.Chebyshev.S R ((m : ℤ) + 1)).comp (Polynomial.X - 1) -
          (Polynomial.Chebyshev.S R m).comp (Polynomial.X - 1) := by
      rw [Polynomial.Chebyshev.S_add_two, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.X_comp]
    have hs0 : (Polynomial.Chebyshev.S R ((m : ℤ) + 1)).comp (Polynomial.X - 1) =
        (Polynomial.X - 1) * (Polynomial.Chebyshev.S R m).comp (Polynomial.X - 1) -
          (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).comp (Polynomial.X - 1) := by
      have hidx1 : (m : ℤ) + 1 = ((m : ℤ) - 1) + 2 := by omega
      have hidx2 : (m : ℤ) = ((m : ℤ) - 1) + 1 := by omega
      conv_lhs => rw [hidx1]
      rw [Polynomial.Chebyshev.S_add_two, ← hidx2, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.X_comp]
    rw [motzkinPrefixInvRowPoly_add_two, ih0, ih1]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have h21 : (m : ℤ) + 2 - 1 = (m : ℤ) + 1 := by omega
    have h11 : (m : ℤ) + 1 - 1 = (m : ℤ) := by omega
    rw [h21, h11, hs1]
    linear_combination hs0

/-- **Integral Chebyshev-`S` representation of $Q_n(t)$:** for $n \ge 1$ over any commutative
ring `R`, $Q_n(t) = S_n(t - 1) - S_{n - 1}(t - 1)$. -/
theorem motzkinPrefixInvRowPoly_eq_chebyshevS (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    motzkinPrefixInvRowPoly R n =
      (Polynomial.Chebyshev.S R n).comp (Polynomial.X - 1) -
        (Polynomial.Chebyshev.S R (n - 1 : ℕ)).comp (Polynomial.X - 1) := by
  rw [motzkinPrefixInvRowPoly_eq_chebyshevS_int R n, Int.ofNat_sub hn]
  rfl

/-- **Chebyshev-`U` polynomial representation of $Q_n(t)$ over $\mathbb{Q}$-algebras:** for
$n \ge 1$, $Q_n(t) = U_n\bigl(\frac{t - 1}{2}\bigr) - U_{n - 1}\bigl(\frac{t - 1}{2}\bigr)$. -/
theorem motzkinPrefixInvRowPoly_eq_chebyshevU (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ}
    (hn : 1 ≤ n) :
    motzkinPrefixInvRowPoly R n =
      (Polynomial.Chebyshev.U R n).comp (algebraMap ℚ R (1 / 2) • (Polynomial.X - 1)) -
        (Polynomial.Chebyshev.U R (n - 1 : ℕ)).comp
          (algebraMap ℚ R (1 / 2) • (Polynomial.X - 1)) := by
  have hUS : ∀ m : ℤ, (Polynomial.Chebyshev.U R m).comp
      (algebraMap ℚ R (1 / 2) • (Polynomial.X - 1)) =
      (Polynomial.Chebyshev.S R m).comp (Polynomial.X - 1) := fun m ↦ by
    rw [← Polynomial.Chebyshev.S_comp_two_mul_X R m, Polynomial.comp_assoc]
    congr 1
    have h2 : (2 : Polynomial R) = Polynomial.C (algebraMap ℚ R 2) := by
      rw [map_ofNat, Polynomial.C_ofNat]
    rw [Polynomial.mul_comp, h2, Polynomial.C_comp, Polynomial.X_comp, Polynomial.smul_eq_C_mul,
      ← mul_assoc, ← Polynomial.C_mul, ← map_mul, mul_one_div_cancel (by norm_num), map_one,
      Polynomial.C_1, one_mul]
  rw [hUS, hUS, motzkinPrefixInvRowPoly_eq_chebyshevS R hn]

/-- Rational polynomial specialization $Q_n(t) = U_n((t - 1)/2) - U_{n - 1}((t - 1)/2)$ over
$\mathbb{Q}[X]$ for $n \ge 1$. -/
theorem motzkinPrefixInvRowPoly_rat_eq_chebyshevU {n : ℕ} (hn : 1 ≤ n) :
    motzkinPrefixInvRowPoly ℚ n =
      (Polynomial.Chebyshev.U ℚ n).comp (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X - 1)) -
        (Polynomial.Chebyshev.U ℚ (n - 1 : ℕ)).comp
          (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X - 1)) := by
  simpa [Polynomial.smul_eq_C_mul] using motzkinPrefixInvRowPoly_eq_chebyshevU ℚ hn

/-- Real polynomial specialization $Q_n(t) = U_n((t - 1)/2) - U_{n - 1}((t - 1)/2)$ over
$\mathbb{R}[X]$ for $n \ge 1$. -/
theorem motzkinPrefixInvRowPoly_real_eq_chebyshevU {n : ℕ} (hn : 1 ≤ n) :
    motzkinPrefixInvRowPoly ℝ n =
      (Polynomial.Chebyshev.U ℝ n).comp (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X - 1)) -
        (Polynomial.Chebyshev.U ℝ (n - 1 : ℕ)).comp
          (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X - 1)) := by
  simpa [Polynomial.smul_eq_C_mul] using motzkinPrefixInvRowPoly_eq_chebyshevU ℝ hn

/-- Pointwise Chebyshev-`U` evaluation formula over any field `K` with `2 ≠ 0`: for $n \ge 1$ and
$t \in K$, $Q_n(t) = U_n((t - 1)/2) - U_{n - 1}((t - 1)/2)$. -/
theorem eval_motzkinPrefixInvRowPoly_eq_chebyshevU {K : Type*} [Field K] [NeZero (2 : K)]
    {n : ℕ} (hn : 1 ≤ n) (t : K) :
    (motzkinPrefixInvRowPoly K n).eval t =
      (Polynomial.Chebyshev.U K n).eval ((t - 1) / 2) -
        (Polynomial.Chebyshev.U K (n - 1 : ℕ)).eval ((t - 1) / 2) := by
  have heval : ∀ m : ℤ, (Polynomial.Chebyshev.U K m).eval ((t - 1) / 2) =
      (Polynomial.Chebyshev.S K m).eval (t - 1) := fun m ↦ by
    rw [← Polynomial.Chebyshev.S_comp_two_mul_X K m, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, mul_div_cancel₀ _ (NeZero.ne (2 : K))]
  rw [motzkinPrefixInvRowPoly_eq_chebyshevS K hn, Polynomial.eval_sub, Polynomial.eval_comp,
    Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, heval,
    heval]

/-! ### 5. Non-Tridiagonality of $P_{\widehat{D}}$ and Non-Orthogonality of $\widehat{D}^{-1}$ -/

/-- The `n`-th **row polynomial** $P_n(t) = \sum_{k = 0}^n (\widehat{D}^{-1})_{n, k} t^k$ of the
inverse OEIS A005773 Riordan array $\widehat{D}^{-1}$ over a commutative ring `R`. -/
noncomputable def perfectLatticeInvRowPoly (R : Type*) [CommRing R] (n : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (((perfectLatticeRiordan R)⁻¹).entry n k)

/-- Unfolding formula for `perfectLatticeInvRowPoly`. -/
theorem perfectLatticeInvRowPoly_def (R : Type*) [CommRing R] (n : ℕ) :
    perfectLatticeInvRowPoly R n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.monomial k (((perfectLatticeRiordan R)⁻¹).entry n k) := by
  rfl

/-- Coefficient extraction `[t^k] P_n(t) = (\widehat{D}^{-1})_{n, k}` for all `n, k : ℕ`. -/
@[simp, grind =]
theorem coeff_perfectLatticeInvRowPoly (R : Type*) [CommRing R] (n k : ℕ) :
    (perfectLatticeInvRowPoly R n).coeff k = ((perfectLatticeRiordan R)⁻¹).entry n k := by
  rw [perfectLatticeInvRowPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp only [Finsupp.single_apply]
      split_ifs <;> first | rfl | (exfalso; omega)
    · intro hk
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hk
  · rw [Finset.sum_eq_zero]
    · exact (((perfectLatticeRiordan R)⁻¹).entry_eq_zero_of_lt (not_le.mp hkn)).symm
    · intro j hj
      rw [Finset.mem_range] at hj
      simp only [Finsupp.single_apply]
      split_ifs <;> first | rfl | (exfalso; omega)

/-- Initial row polynomial $P_0(t) = 1$ of $\widehat{D}^{-1}$. -/
@[simp]
theorem perfectLatticeInvRowPoly_zero (R : Type*) [CommRing R] :
    perfectLatticeInvRowPoly R 0 = 1 := by
  ext k
  rw [coeff_perfectLatticeInvRowPoly, Polynomial.coeff_one]
  cases k with
  | zero => rw [inv_perfectLatticeRiordan_entry_zero]; simp
  | succ k => simpa using ((perfectLatticeRiordan R)⁻¹).entry_eq_zero_of_lt (Nat.zero_lt_succ k)

/-- First row polynomial $P_1(t) = t - 1$ of $\widehat{D}^{-1}$. -/
@[simp]
theorem perfectLatticeInvRowPoly_one (R : Type*) [CommRing R] :
    perfectLatticeInvRowPoly R 1 = Polynomial.X - 1 := by
  ext k
  rw [coeff_perfectLatticeInvRowPoly, Polynomial.coeff_sub, Polynomial.coeff_X,
    Polynomial.coeff_one]
  rcases k with _ | _ | k
  · rw [inv_perfectLatticeRiordan_entry_zero]; simp
  · rw [inv_perfectLatticeRiordan_entry_diag]; simp
  · simpa using ((perfectLatticeRiordan R)⁻¹).entry_eq_zero_of_lt (by omega : 1 < k + 2)

/-- Higher row-polynomial shift $P_{n + 2}(t) = t Q_{n + 1}(t)$ for all $n \in \mathbb{N}$. -/
theorem perfectLatticeInvRowPoly_add_two (R : Type*) [CommRing R] (n : ℕ) :
    perfectLatticeInvRowPoly R (n + 2) = Polynomial.X * motzkinPrefixInvRowPoly R (n + 1) := by
  ext k
  rw [coeff_perfectLatticeInvRowPoly]
  cases k with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, inv_perfectLatticeRiordan_entry_zero]
    simp
  | succ m =>
    rw [Polynomial.coeff_X_mul, coeff_motzkinPrefixInvRowPoly,
      inv_perfectLatticeRiordan_entry_succ_succ]

/-- Second row polynomial $P_2(t) = t^2 - 2t$ of $\widehat{D}^{-1}$. -/
theorem perfectLatticeInvRowPoly_two (R : Type*) [CommRing R] :
    perfectLatticeInvRowPoly R 2 = Polynomial.X ^ 2 - 2 * Polynomial.X := by
  rw [perfectLatticeInvRowPoly_add_two R 0, motzkinPrefixInvRowPoly_one]
  ring

/-- Third row polynomial $P_3(t) = t^3 - 3t^2 + t$ of $\widehat{D}^{-1}$. -/
theorem perfectLatticeInvRowPoly_three (R : Type*) [CommRing R] :
    perfectLatticeInvRowPoly R 3 = Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + Polynomial.X := by
  rw [perfectLatticeInvRowPoly_add_two R 1, motzkinPrefixInvRowPoly_two]
  ring

private theorem motzkinPrefixInvRowPoly_three (R : Type*) [CommRing R] :
    motzkinPrefixInvRowPoly R 3 =
      Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 + 3 * Polynomial.X + 1 := by
  rw [motzkinPrefixInvRowPoly_add_two R 1, motzkinPrefixInvRowPoly_two,
    motzkinPrefixInvRowPoly_one]
  ring

private theorem motzkinPrefixInvRowPoly_four (R : Type*) [CommRing R] :
    motzkinPrefixInvRowPoly R 4 =
      Polynomial.X ^ 4 - 5 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 + Polynomial.X - 2 := by
  rw [motzkinPrefixInvRowPoly_add_two R 2, motzkinPrefixInvRowPoly_three,
    motzkinPrefixInvRowPoly_two]
  ring

private theorem perfectLatticeInvRowPoly_four (R : Type*) [CommRing R] :
    perfectLatticeInvRowPoly R 4 =
      Polynomial.X ^ 4 - 4 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + Polynomial.X := by
  rw [perfectLatticeInvRowPoly_add_two R 2, motzkinPrefixInvRowPoly_three]
  ring

/-- Explicit $5 \times 5$ leading principal submatrix of $D_{\mathcal{MP}}^{-1}$. -/
theorem leadPrincipal_inv_motzkinPrefixRiordan_four (R : Type*) [CommRing R] :
    ((motzkinPrefixRiordan R)⁻¹).leadPrincipal 4 =
      !![(1 : R), 0, 0, 0, 0;
         -2, 1, 0, 0, 0;
         1, -3, 1, 0, 0;
         1, 3, -4, 1, 0;
         -2, 1, 6, -5, 1] := by
  ext i j
  rw [RiordanArray.leadPrincipal_apply, ← coeff_motzkinPrefixInvRowPoly]
  fin_cases i <;> fin_cases j <;>
    simp [motzkinPrefixInvRowPoly_zero, motzkinPrefixInvRowPoly_one, motzkinPrefixInvRowPoly_two,
      motzkinPrefixInvRowPoly_three, motzkinPrefixInvRowPoly_four, Polynomial.coeff_one,
      Polynomial.coeff_X]

/-- Explicit $5 \times 5$ leading principal submatrix of $\widehat{D}^{-1}$. -/
theorem leadPrincipal_inv_perfectLatticeRiordan_four (R : Type*) [CommRing R] :
    ((perfectLatticeRiordan R)⁻¹).leadPrincipal 4 =
      !![(1 : R), 0, 0, 0, 0;
         -1, 1, 0, 0, 0;
         0, -2, 1, 0, 0;
         0, 1, -3, 1, 0;
         0, 1, 3, -4, 1] := by
  ext i j
  rw [RiordanArray.leadPrincipal_apply, ← coeff_perfectLatticeInvRowPoly]
  fin_cases i <;> fin_cases j <;>
    simp [perfectLatticeInvRowPoly_zero, perfectLatticeInvRowPoly_one,
      perfectLatticeInvRowPoly_two, perfectLatticeInvRowPoly_three,
      perfectLatticeInvRowPoly_four, Polynomial.coeff_one, Polynomial.coeff_X]

/-- Every row polynomial $P_n(t)$ of $\widehat{D}^{-1}$ is monic. -/
theorem monic_perfectLatticeInvRowPoly (R : Type*) [CommRing R] (n : ℕ) :
    (perfectLatticeInvRowPoly R n).Monic := by
  rcases n with _ | _ | m
  · rw [perfectLatticeInvRowPoly_zero]; exact Polynomial.monic_one
  · rw [perfectLatticeInvRowPoly_one]
    simpa using Polynomial.monic_X_sub_C (1 : R)
  · rw [perfectLatticeInvRowPoly_add_two]
    exact Polynomial.monic_X.mul (monic_motzkinPrefixInvRowPoly R (m + 1))

/-- Exact degree $\deg P_n = n$ of `perfectLatticeInvRowPoly R n` over any nontrivial commutative
ring `R`. -/
@[simp]
theorem natDegree_perfectLatticeInvRowPoly (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    (perfectLatticeInvRowPoly R n).natDegree = n := by
  have hdeg : ∀ k > n, (perfectLatticeInvRowPoly R n).coeff k = 0 := fun k hk ↦ by
    rw [coeff_perfectLatticeInvRowPoly]
    exact ((perfectLatticeRiordan R)⁻¹).entry_eq_zero_of_lt hk
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ hdeg k hk) ?_
  rw [coeff_perfectLatticeInvRowPoly, inv_perfectLatticeRiordan_entry_diag]
  exact one_ne_zero

/-- Four-term multiplication relation $t P_2(t) = P_3(t) + P_2(t) + P_1(t) + P_0(t)$ reflecting
the nonzero `(2, 0)`-entry of the non-tridiagonal production matrix $P_{\widehat{D}}$. -/
theorem X_mul_perfectLatticeInvRowPoly_two (R : Type*) [CommRing R] :
    Polynomial.X * perfectLatticeInvRowPoly R 2 =
      perfectLatticeInvRowPoly R 3 + perfectLatticeInvRowPoly R 2 +
        perfectLatticeInvRowPoly R 1 + perfectLatticeInvRowPoly R 0 := by
  rw [perfectLatticeInvRowPoly_zero, perfectLatticeInvRowPoly_one, perfectLatticeInvRowPoly_two,
    perfectLatticeInvRowPoly_three]
  ring

/-- **Non-tridiagonality of $P_{\widehat{D}}$:** for every $n \ge 3$ over a nontrivial commutative
ring `R`, the `n × n` principal submatrix of $P_{\widehat{D}}$ is not tridiagonal because
$(P_{\widehat{D}})_{2, 0} = 1 \ne 0$. -/
theorem not_isTridiagonal_leadPrincipalSubmatrix_productionMatrix_perfectLatticeRiordan (R : Type*)
    [CommRing R] [Nontrivial R] {n : ℕ} (hn : 3 ≤ n) :
    ¬ ((perfectLatticeRiordan R).productionMatrix.val.leadPrincipalSubmatrix n).IsTridiagonal :=
  fun htri ↦ by
  have h20 := Matrix.isTridiagonal_iff.mp htri ⟨2, by omega⟩ ⟨0, by omega⟩ (Or.inr (by simp))
  simp [leadPrincipalSubmatrix_apply, productionMatrix_perfectLatticeRiordan_apply] at h20

/-- **Non-orthogonality of $\widehat{D}^{-1}$:** over *every* commutative ring `R`, there exists
no linear functional `L : R[X] →ₗ[R] R` for which the row polynomials `perfectLatticeInvRowPoly R`
of $\widehat{D}^{-1}$ form an orthogonal polynomial sequence. -/
theorem not_exists_isOrthogonalFamily_perfectLatticeInvRowPoly (R : Type*) [CommRing R] :
    ¬ ∃ L : Polynomial R →ₗ[R] R,
        Polynomial.IsOrthogonalFamily L (perfectLatticeInvRowPoly R) := by
  rintro ⟨L, hO⟩
  let P := perfectLatticeInvRowPoly R
  have hX0 : Polynomial.X * P 0 = P 1 + P 0 := by
    dsimp [P]
    rw [perfectLatticeInvRowPoly_zero, perfectLatticeInvRowPoly_one]
    ring
  have hprod : (P 3 + P 2 + P 1 + P 0) * P 0 = P 2 * (P 1 + P 0) := by
    calc
      (P 3 + P 2 + P 1 + P 0) * P 0 = (Polynomial.X * P 2) * P 0 := by
        rw [← X_mul_perfectLatticeInvRowPoly_two R]
      _ = P 2 * (Polynomial.X * P 0) := by ring
      _ = P 2 * (P 1 + P 0) := by rw [hX0]
  have hL_lhs : L ((P 3 + P 2 + P 1 + P 0) * P 0) = L (P 0 ^ 2) := by
    rw [add_mul, add_mul, add_mul, map_add, map_add, map_add,
      hO.apply_mul_eq_zero (by decide : 3 ≠ 0), hO.apply_mul_eq_zero (by decide : 2 ≠ 0),
      hO.apply_mul_eq_zero (by decide : 1 ≠ 0), ← sq]
    simp
  have hL_rhs : L (P 2 * (P 1 + P 0)) = 0 := by
    rw [mul_add, map_add, hO.apply_mul_eq_zero (by decide : 2 ≠ 1),
      hO.apply_mul_eq_zero (by decide : 2 ≠ 0), add_zero]
  have hzero : L (P 0 ^ 2) = 0 := by
    rw [← hL_lhs, hprod, hL_rhs]
  exact hO.apply_sq_ne_zero 0 hzero

end Papers.arxiv_2610_00775
