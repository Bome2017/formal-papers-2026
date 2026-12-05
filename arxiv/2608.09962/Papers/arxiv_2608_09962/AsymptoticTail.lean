module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Singh, "Fixed-Lowering
   $\mathfrak{sl}_2$-Triples for Laurent-Shift Operators: Exact Stencil Endpoints and Recurrence
   Locality", arXiv:2608.09962, https://arxiv.org/abs/2608.09962. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09962.RecurrenceFiltration
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Asymptotic Tail of the Degree Recurrence

This module formalizes Section 5.2 (`thm:tail`) of Kyle Singh, *Fixed-lowering
$\mathfrak{sl}_2$-triples for Laurent-shift operators: exact stencil endpoints and recurrence
locality* (`arXiv:2608.09962`).

## Main definitions

* `Papers.«arxiv-2608.09962».tailPoly`: the canonical tail profile polynomial $P_g(t) \in
  \mathbb{K}[t]$ encoding the Laurent terms of $g(S)$ of exponent $j \le -2$.
* `Papers.«arxiv-2608.09962».eigenPolyCoeff`: the coordinate functional $[p_m] v$ in the
  polynomial eigenbasis $\{p_m\}_{m \ge 0}$.

## Main statements

* `Papers.«arxiv-2608.09962».tailPoly_eq_sum_Icc` and
  `Papers.«arxiv-2608.09962».tailPoly_eval_natCast`: binomial-polynomial evaluation formula
  for $P_g(k)$.
* `Papers.«arxiv-2608.09962».laurentToSeriesD_T_add_one_of_le_neg_two` and
  `Papers.«arxiv-2608.09962».coeff_laurentToSeriesD_T_add_one_of_le_neg_two`: negative-binomial
  power series expansion of $(1 + D)^{j+1}$ for $j \le -2$.
* `Papers.«arxiv-2608.09962».degreeRecurrenceCoeff_eq_tailPoly_eval`: asymptotic polynomial
  law $h_k = (-1)^k P_g(k)$ for $k > \max\{q+1, 0\}$ (`eq:tail-coefficients`).
* `Papers.«arxiv-2608.09962».tailPoly_ne_zero_and_leading`: degree $-p - 2$ and leading
  coefficient $c_p / (-p - 2)!$ of $P_g$ (`eq:tail-leading`).
* `Papers.«arxiv-2608.09962».eigenPolyCoeff_mul_X_eigenPoly` and
  `Papers.«arxiv-2608.09962».eigenPoly_eq_sum_eigenPolyCoeff`: basis extraction of lag-$k$
  recurrence coefficients `[p_{n-k}](x p_n)`.
* `Papers.«arxiv-2608.09962».tail_recurrence_theorem`: complete Section 5.2 theorem combining
  tail coefficients, leading term, recurrence coefficient formula
  (`eq:tail-recurrence-coefficient`), eventual nonvanishing, infinite lower bandwidth, and
  converse recovery of the lowest Laurent term (`thm:tail`).

## Source correspondence

* `thm:tail`, `eq:tail-coefficients`, `eq:tail-leading`, `eq:tail-recurrence-coefficient` in
  `main-3.tex` (`arXiv:2608.09962`).
-/

public noncomputable section

namespace Papers.arxiv_2608_09962

open Polynomial LaurentPolynomial
open scoped PowerSeries

section TailProfilePolynomial

variable {K : Type*} [Field K]

/-- Canonical tail profile polynomial $P_g(t) \in \mathbb{K}[t]$ encoding the Laurent terms of
$g(S)$ of exponent $j \le -2$ (`eq:tail-coefficients`). -/
@[expose] def tailPoly (g : K[T;T⁻¹]) : K[X] :=
  ∑ j ∈ g.coeff.support.filter (· ≤ -2),
    (g.coeff j / (((-j - 2).toNat).factorial : K)) •
      (descPochhammer K (-j - 2).toNat).comp
        (Polynomial.X - Polynomial.C ((j + 2 : ℤ) : K))

theorem tailPoly_def (g : K[T;T⁻¹]) :
    tailPoly g = ∑ j ∈ g.coeff.support.filter (· ≤ -2),
      (g.coeff j / (((-j - 2).toNat).factorial : K)) •
        (descPochhammer K (-j - 2).toNat).comp
          (Polynomial.X - Polynomial.C ((j + 2 : ℤ) : K)) :=
  rfl

@[simp]
theorem tailPoly_zero : tailPoly (0 : K[T;T⁻¹]) = 0 := by
  simp [tailPoly_def]

/-- Restriction of the tail profile polynomial sum to `Finset.Icc p (min q (-2))` when
$\mathrm{supp}(g) \subseteq [p, q]$. -/
theorem tailPoly_eq_sum_Icc {g : K[T;T⁻¹]} {p q : ℤ}
    (hsupp : g.coeff.support ⊆ Finset.Icc p q) :
    tailPoly g = ∑ j ∈ Finset.Icc p (min q (-2)),
      (g.coeff j / (((-j - 2).toNat).factorial : K)) •
        (descPochhammer K (-j - 2).toNat).comp
          (Polynomial.X - Polynomial.C ((j + 2 : ℤ) : K)) := by
  rw [tailPoly_def]
  refine Finset.sum_subset (fun j hj ↦ ?_) fun j hj hnot ↦ ?_
  · rw [Finset.mem_filter] at hj
    have hij := Finset.mem_Icc.mp (hsupp hj.1)
    exact Finset.mem_Icc.mpr ⟨hij.1, le_min hij.2 hj.2⟩
  · rw [Finset.mem_Icc] at hj
    rw [Finset.mem_filter, not_and] at hnot
    have hnot_supp : j ∉ g.coeff.support := fun hmem ↦
      hnot hmem (le_trans hj.2 (min_le_right _ _))
    have hc0 : g.coeff j = 0 := by simpa using Finsupp.notMem_support_iff.mp hnot_supp
    rw [hc0, zero_div, zero_smul]

private lemma toNat_sub_sub_two {j : ℤ} (hj : j ≤ -2) (k : ℕ) :
    ((k : ℤ) - j - 2).toNat = k + (-j - 2).toNat := by
  have hm : ((-j - 2).toNat : ℤ) = -j - 2 := Int.toNat_of_nonneg (by omega)
  have hk : (((k : ℤ) - j - 2).toNat : ℤ) = (k : ℤ) - j - 2 := Int.toNat_of_nonneg (by omega)
  omega

/-- Evaluation of the normalized descending Pochhammer summand at a nonnegative integer $k$
gives the binomial coefficient $\binom{k + m}{m}$ for $m = -j - 2$. -/
lemma descPochhammer_eval_sub_int_div_factorial [CharZero K]
    {j : ℤ} (hj : j ≤ -2) (k : ℕ) :
    (descPochhammer K (-j - 2).toNat).eval ((k : K) - ((j + 2 : ℤ) : K)) /
        (((-j - 2).toNat).factorial : K) =
      (Nat.choose (k + (-j - 2).toNat) (-j - 2).toNat : K) := by
  set m : ℕ := (-j - 2).toNat
  have hm_int : (m : ℤ) = -j - 2 := Int.toNat_of_nonneg (by omega)
  have harg : (k : K) - ((j + 2 : ℤ) : K) = ((k + m : ℕ) : K) := by
    have hz : -(j + 2 : ℤ) = (m : ℤ) := by omega
    have hcast : -((j + 2 : ℤ) : K) = (m : K) := by
      rw [← Int.cast_neg, hz, Int.cast_natCast]
    rw [sub_eq_add_neg, hcast, Nat.cast_add]
  rw [harg, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]

/-- Evaluation of $P_g$ at any $k \in \mathbb{N}$ in binomial-coefficient form. -/
theorem tailPoly_eval_natCast [CharZero K] (g : K[T;T⁻¹]) (k : ℕ) :
    (tailPoly g).eval (k : K) =
      ∑ j ∈ g.coeff.support.filter (· ≤ -2),
        g.coeff j * (Nat.choose ((k : ℤ) - j - 2).toNat (-j - 2).toNat : K) := by
  rw [tailPoly_def]
  change Polynomial.evalRingHom (k : K) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_filter] at hj
  change Polynomial.eval (k : K) _ = _
  rw [Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc,
    descPochhammer_eval_sub_int_div_factorial hj.2 k, toNat_sub_sub_two hj.2 k]

/-- Binomial-coefficient evaluation of $P_g(k)$ over `Finset.Icc p (min q (-2))`
(`eq:tail-coefficients`). -/
theorem tailPoly_eval_natCast_eq_sum_Icc [CharZero K] {g : K[T;T⁻¹]} {p q : ℤ}
    (hsupp : g.coeff.support ⊆ Finset.Icc p q) (k : ℕ) :
    (tailPoly g).eval (k : K) =
      ∑ j ∈ Finset.Icc p (min q (-2)),
        g.coeff j * (Nat.choose ((k : ℤ) - j - 2).toNat (-j - 2).toNat : K) := by
  rw [tailPoly_eq_sum_Icc hsupp]
  change Polynomial.evalRingHom (k : K) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hj2 : j ≤ -2 := le_trans hj.2 (min_le_right _ _)
  change Polynomial.eval (k : K) _ = _
  rw [Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc,
    descPochhammer_eval_sub_int_div_factorial hj2 k, toNat_sub_sub_two hj2 k]

end TailProfilePolynomial

section NegativeBinomialSeries

variable {K : Type*} [CommRing K]

private lemma laurentPolynomial_T_neg_natCast (n : ℕ) :
    (LaurentPolynomial.T (-(n : ℤ)) : K[T;T⁻¹]) = (LaurentPolynomial.T (-1 : ℤ)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) + (-1 : ℤ) := by omega
    rw [h1, LaurentPolynomial.T_add, pow_succ, ih]

private lemma invOneSubPow_one_pow (n : ℕ) :
    (PowerSeries.invOneSubPow K 1) ^ n = PowerSeries.invOneSubPow K n := by
  induction n with
  | zero => rw [pow_zero, PowerSeries.invOneSubPow_zero]
  | succ n ih => rw [pow_succ, ih, PowerSeries.invOneSubPow_add]

/-- Negative-binomial power series identity for $(1 + D)^{j+1}$ with $j \le -2$. -/
theorem laurentToSeriesD_T_add_one_of_le_neg_two {j : ℤ} (hj : j ≤ -2) :
    laurentToSeriesD (LaurentPolynomial.T (j + 1) : K[T;T⁻¹]) =
      PowerSeries.rescale (-1 : K) (PowerSeries.invOneSubPow K ((-j - 2).toNat + 1)).val := by
  set m : ℕ := (-j - 2).toNat
  have hm : (m : ℤ) = -j - 2 := Int.toNat_of_nonneg (by omega)
  have hj1 : j + 1 = -((m + 1 : ℕ) : ℤ) := by omega
  rw [hj1, laurentPolynomial_T_neg_natCast, map_pow, laurentToSeriesD_T_neg_one, ← map_pow,
    ← Units.val_pow_eq_pow_val, invOneSubPow_one_pow]

/-- Exact Taylor coefficient $[D^k](1 + D)^{j+1} = (-1)^k \binom{k - j - 2}{-j - 2}$ for
$j \le -2$. -/
theorem coeff_laurentToSeriesD_T_add_one_of_le_neg_two {j : ℤ} (hj : j ≤ -2) (k : ℕ) :
    PowerSeries.coeff k (laurentToSeriesD (LaurentPolynomial.T (j + 1) : K[T;T⁻¹])) =
      (-1 : K) ^ k * (Nat.choose ((k : ℤ) - j - 2).toNat (-j - 2).toNat : K) := by
  have hm : ((-j - 2).toNat : ℤ) = -j - 2 := Int.toNat_of_nonneg (by omega)
  have htoNat : ((k : ℤ) - j - 2).toNat = (-j - 2).toNat + k := by
    have hk : (((k : ℤ) - j - 2).toNat : ℤ) = (k : ℤ) - j - 2 := Int.toNat_of_nonneg (by omega)
    omega
  rw [laurentToSeriesD_T_add_one_of_le_neg_two hj, PowerSeries.coeff_rescale,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk, htoNat,
    Nat.choose_symm_add]

/-- Vanishing of $[D^k](1 + D)^{j+1}$ for $j \ge -1$ when $k > j + 1$. -/
theorem coeff_laurentToSeriesD_T_add_one_of_neg_one_le {j : ℤ} (hj : -1 ≤ j) {k : ℕ}
    (hk : j + 1 < (k : ℤ)) :
    PowerSeries.coeff k (laurentToSeriesD (LaurentPolynomial.T (j + 1) : K[T;T⁻¹])) = 0 := by
  set d : ℕ := (j + 1).toNat
  have hd : (d : ℤ) = j + 1 := Int.toNat_of_nonneg (by omega)
  have hTd : (LaurentPolynomial.T (j + 1) : K[T;T⁻¹]) = (LaurentPolynomial.T 1) ^ d := by
    rw [← hd]
    induction d with
    | zero => simp
    | succ d ih => rw [Nat.cast_succ, LaurentPolynomial.T_add, pow_succ, ih]
  have hser : ((1 + PowerSeries.X : PowerSeries K) ^ d) =
      (((1 + Polynomial.X : K[X]) ^ d : K[X]) : PowerSeries K) := by
    rw [← Polynomial.coe_X, ← Polynomial.coe_one, ← Polynomial.coe_add, ← Polynomial.coe_pow]
  rw [hTd, map_pow, laurentToSeriesD_T_one, hser, Polynomial.coeff_coe,
    Polynomial.coeff_one_add_X_pow, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private lemma laurent_eq_sum_Icc {g : K[T;T⁻¹]} {p q : ℤ}
    (hsupp : g.coeff.support ⊆ Finset.Icc p q) :
    g = ∑ j ∈ Finset.Icc p q, LaurentPolynomial.C (g.coeff j) * LaurentPolynomial.T j := by
  ext m
  rw [laurent_coeff_finset_sum]
  simp only [← LaurentPolynomial.single_eq_C_mul_T]
  change g.coeff m = ∑ j ∈ Finset.Icc p q, (Finsupp.single j (g.coeff j)) m
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · by_contra hne
    exact hm (hsupp (Finsupp.mem_support_iff.mpr hne))

end NegativeBinomialSeries

section TailCoefficientsAndLeading

variable {K : Type*} [Field K] [CharZero K]

/-- Asymptotic tail formula $h_k = (-1)^k P_g(k)$ for $k > \max\{q + 1, 0\}$
(`eq:tail-coefficients`). -/
theorem degreeRecurrenceCoeff_eq_tailPoly_eval {g : K[T;T⁻¹]} {p q : ℤ}
    (hsupp : g.coeff.support ⊆ Finset.Icc p q) {k : ℕ} (hk : max (q + 1) 0 < (k : ℤ)) :
    degreeRecurrenceCoeff g k = (-1 : K) ^ k * (tailPoly g).eval (k : K) := by
  have hg_sum := laurent_eq_sum_Icc hsupp
  have hTg : LaurentPolynomial.T 1 * g =
      ∑ j ∈ Finset.Icc p q, g.coeff j • LaurentPolynomial.T (j + 1) := by
    conv_lhs => rw [hg_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LaurentPolynomial.C_eq_algebraMap, ← Algebra.smul_def, Algebra.mul_smul_comm,
      ← LaurentPolynomial.T_add, add_comm 1 j]
  rw [degreeRecurrenceCoeff_apply, degreeRecurrenceSeries_def, hTg, map_sum, map_sum]
  simp_rw [map_smul, smul_eq_mul]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc p q) (· ≤ -2)]
  have hpos_zero : ∑ j ∈ (Finset.Icc p q).filter (fun j ↦ ¬j ≤ -2),
      g.coeff j *
        PowerSeries.coeff k (laurentToSeriesD (LaurentPolynomial.T (j + 1) : K[T;T⁻¹])) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    have hq_lt : q + 1 < (k : ℤ) := lt_of_le_of_lt (le_max_left _ _) hk
    rw [coeff_laurentToSeriesD_T_add_one_of_neg_one_le (by omega) (by omega), mul_zero]
  have hfilt : (Finset.Icc p q).filter (· ≤ -2) = Finset.Icc p (min q (-2)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hpos_zero, add_zero, hfilt, tailPoly_eval_natCast_eq_sum_Icc hsupp k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [coeff_laurentToSeriesD_T_add_one_of_le_neg_two (le_trans hj.2 (min_le_right _ _))]
  ring

/-- Nonvanishing, exact degree $-p - 2$, and leading coefficient $c_p / (-p - 2)!$ of the
tail profile polynomial $P_g$ when $p < -1$ and $c_p \ne 0$ (`eq:tail-leading`). -/
theorem tailPoly_ne_zero_and_leading {g : K[T;T⁻¹]} {p q : ℤ}
    (hsupp : g.coeff.support ⊆ Finset.Icc p q) (hp : g.coeff p ≠ 0) (hp_lt : p < -1) :
    tailPoly g ≠ 0 ∧
      (tailPoly g).natDegree = (-p - 2).toNat ∧
      ((tailPoly g).natDegree : ℤ) = -p - 2 ∧
      (tailPoly g).leadingCoeff = g.coeff p / (((-p - 2).toNat).factorial : K) := by
  set d : ℕ := (-p - 2).toNat
  have hd_int : (d : ℤ) = -p - 2 := Int.toNat_of_nonneg (by omega)
  have hpq : p ≤ q := (Finset.mem_Icc.mp (hsupp (Finsupp.mem_support_iff.mpr hp))).2
  have hp_mem : p ∈ Finset.Icc p (min q (-2)) :=
    Finset.mem_Icc.mpr ⟨le_rfl, le_min hpq (by omega)⟩
  let term : ℤ → K[X] := fun j ↦
    (g.coeff j / (((-j - 2).toNat).factorial : K)) •
      (descPochhammer K (-j - 2).toNat).comp
        (Polynomial.X - Polynomial.C ((j + 2 : ℤ) : K))
  have hsum : tailPoly g = ∑ j ∈ Finset.Icc p (min q (-2)), term j := tailPoly_eq_sum_Icc hsupp
  have hcomp_deg : ∀ j : ℤ,
      ((descPochhammer K (-j - 2).toNat).comp
        (Polynomial.X - Polynomial.C ((j + 2 : ℤ) : K))).natDegree = (-j - 2).toNat := by
    intro j
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one, descPochhammer_natDegree]
  have hcomp_lead : ∀ j : ℤ,
      ((descPochhammer K (-j - 2).toNat).comp
        (Polynomial.X - Polynomial.C ((j + 2 : ℤ) : K))).leadingCoeff = 1 := by
    intro j
    rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero),
      (monic_descPochhammer K (-j - 2).toNat).leadingCoeff,
      Polynomial.leadingCoeff_X_sub_C, one_pow, mul_one]
  have hcoeff_gt : ∀ n : ℕ, d < n → (tailPoly g).coeff n = 0 := by
    intro n hn
    rw [hsum, poly_coeff_finset_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hm_le : (-j - 2).toNat ≤ d := by
      have hm1 : ((-j - 2).toNat : ℤ) = -j - 2 := Int.toNat_of_nonneg (by omega)
      omega
    rw [AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hcomp_deg]; omega), smul_zero]
  have hcoeff_d : (tailPoly g).coeff d = g.coeff p / (d.factorial : K) := by
    rw [hsum, poly_coeff_finset_sum, Finset.sum_eq_single p]
    · have hcd : ((descPochhammer K d).comp
          (Polynomial.X - Polynomial.C ((p + 2 : ℤ) : K))).coeff d = 1 := by
        have h := hcomp_lead p
        rwa [Polynomial.leadingCoeff, hcomp_deg p] at h
      dsimp only [term]
      rw [AddMonoidAlgebra.coeff_smul_apply, show (-p - 2).toNat = d from rfl, hcd,
        smul_eq_mul, mul_one]
    · intro j hj hne
      rw [Finset.mem_Icc] at hj
      have hm_lt : (-j - 2).toNat < d := by
        have hm1 : ((-j - 2).toNat : ℤ) = -j - 2 := Int.toNat_of_nonneg (by omega)
        omega
      simp only [term, AddMonoidAlgebra.coeff_smul_apply,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hcomp_deg]; exact hm_lt), smul_zero]
    · intro hnot; exact False.elim (hnot hp_mem)
  have hcoeff_ne : (tailPoly g).coeff d ≠ 0 := by
    rw [hcoeff_d]
    exact div_ne_zero hp (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  have hne0 : tailPoly g ≠ 0 := fun h0 ↦ hcoeff_ne (by rw [h0, Polynomial.coeff_zero])
  have hdeg : (tailPoly g).natDegree = d :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt)
      (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
  refine ⟨hne0, hdeg, by rw [hdeg, hd_int], ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, hcoeff_d]

/-- Any nonzero polynomial over a characteristic-zero field is nonzero at all sufficiently large
nonnegative integers. -/
lemma poly_eventually_ne_zero_natCast {P : K[X]} (hP : P ≠ 0) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → P.eval (k : K) ≠ 0 := by
  classical
  let S : Finset ℕ := P.roots.toFinset.preimage Nat.cast Nat.cast_injective.injOn
  refine ⟨S.sup id + 1, fun k hk hev ↦ ?_⟩
  have hmem : (k : K) ∈ P.roots := (Polynomial.mem_roots hP).mpr hev
  have hkS : k ∈ S := Finset.mem_preimage.mpr (Multiset.mem_toFinset.mpr hmem)
  have hle : k ≤ S.sup id := Finset.le_sup (f := id) hkS
  omega

/-- Two polynomials over a characteristic-zero field agreeing at all sufficiently large
nonnegative integers are equal. -/
lemma poly_eq_of_eventually_eq_natCast {P Q : K[X]}
    (h : ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → P.eval (k : K) = Q.eval (k : K)) :
    P = Q := by
  obtain ⟨K₀, hK₀⟩ := h
  by_contra hne
  obtain ⟨K₁, hK₁⟩ := poly_eventually_ne_zero_natCast (sub_ne_zero.mpr hne)
  have h1 := hK₀ (max K₀ K₁) (le_max_left _ _)
  have h2 := hK₁ (max K₀ K₁) (le_max_right _ _)
  rw [Polynomial.eval_sub, h1, sub_self] at h2
  exact h2 rfl

/-- Eventual nonvanishing of $P_g(k)$ over `k : ℕ` when $p < -1$ and $c_p \ne 0$. -/
theorem tailPoly_eventually_ne_zero {g : K[T;T⁻¹]} {p q : ℤ}
    (hsupp : g.coeff.support ⊆ Finset.Icc p q) (hp : g.coeff p ≠ 0) (hp_lt : p < -1) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → (tailPoly g).eval (k : K) ≠ 0 :=
  poly_eventually_ne_zero_natCast (tailPoly_ne_zero_and_leading hsupp hp hp_lt).1

end TailCoefficientsAndLeading

section EigenbasisCoefficientExtraction

variable {K : Type*} [Field K] [CharZero K]

/-- The $m$th coordinate functional $[p_m]$ with respect to the polynomial eigenbasis
$\{p_m\}_{m \ge 0}$. -/
@[expose] def eigenPolyCoeff (g : K[T;T⁻¹]) (m : ℕ) : K[X] →ₗ[K] K :=
  (m.factorial : K)⁻¹ •
    ((Polynomial.leval (0 : K)).comp
      (((evalPolyHom (opD : LaurentShiftAlg K) ^ m : Module.End K K[X])).comp
        (shearSimilarityOp g).symm.toLinearMap))

theorem eigenPolyCoeff_def (g : K[T;T⁻¹]) (m : ℕ) :
    eigenPolyCoeff g m =
      (m.factorial : K)⁻¹ •
        ((Polynomial.leval (0 : K)).comp
          (((evalPolyHom (opD : LaurentShiftAlg K) ^ m : Module.End K K[X])).comp
            (shearSimilarityOp g).symm.toLinearMap)) :=
  rfl

theorem eigenPolyCoeff_apply (g : K[T;T⁻¹]) (m : ℕ) (f : K[X]) :
    eigenPolyCoeff g m f =
      (m.factorial : K)⁻¹ *
        ((((evalPolyHom (opD : LaurentShiftAlg K)) ^ m) ((shearSimilarityOp g).symm f)).eval 0) :=
  rfl

/-- Biorthogonality $[p_m] p_j = \delta_{m, j}$. -/
@[simp]
theorem eigenPolyCoeff_eigenPoly (g : K[T;T⁻¹]) (m j : ℕ) :
    eigenPolyCoeff g m (eigenPoly g j) = if j = m then 1 else 0 := by
  rw [eigenPolyCoeff_apply, eigenPoly_def, LinearEquiv.symm_apply_apply]
  rcases lt_trichotomy j m with hlt | rfl | hgt
  · rw [ite_eq_right_iff.mpr (by omega), evalPolyHom_opD_pow_eq_zero_of_lt
      (by rw [descPochhammer_natDegree]; exact hlt), Polynomial.eval_zero, mul_zero]
  · simp only [↓reduceIte]
    rw [evalPolyHom_opD_pow_descPochhammer_self, Polynomial.eval_C,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]
  · rw [ite_eq_right_iff.mpr (by omega), evalPolyHom_opD_pow_descPochhammer_of_le (le_of_lt hgt),
      Polynomial.eval_smul, descPochhammer_ne_zero_eval_zero K (by omega), smul_zero, mul_zero]

/-- Coordinate extraction from a finite linear combination of eigenpolynomials. -/
theorem eigenPolyCoeff_sum_eigenPoly (g : K[T;T⁻¹]) (s : Finset ℕ) (a : ℕ → K) (m : ℕ) :
    eigenPolyCoeff g m (∑ j ∈ s, a j • eigenPoly g j) = if m ∈ s then a m else 0 := by
  classical
  rw [map_sum]
  simp only [map_smul, eigenPolyCoeff_eigenPoly, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq']

private lemma sub_top_eigenPoly_natDegree_le (g : K[T;T⁻¹]) {d : ℕ} {v : K[X]}
    (hv : v.natDegree = d + 1) :
    (v - v.coeff (d + 1) • eigenPoly g (d + 1)).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
  rw [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with rfl | hgt
  · have hlead : (eigenPoly g (d + 1)).coeff (d + 1) = 1 := by
      have h := (eigenPoly_monic g (d + 1)).coeff_natDegree
      rwa [eigenPoly_natDegree] at h
    simp [hlead]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hv.trans_lt hgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt ((eigenPoly_natDegree g (d + 1)).trans_lt hgt),
      smul_zero, sub_zero]

private lemma exists_eigenPoly_expansion (g : K[T;T⁻¹]) :
    ∀ (d : ℕ) (v : K[X]), v.natDegree ≤ d →
      ∃ c : ℕ → K, v = ∑ m ∈ Finset.range (d + 1), c m • eigenPoly g m
  | 0, v, hv => by
    obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hv)
    refine ⟨fun _ ↦ a, ?_⟩
    rw [Finset.range_one, Finset.sum_singleton, eigenPoly_zero,
      Polynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one]
  | d + 1, v, hv => by
    by_cases hvd : v.natDegree ≤ d
    · obtain ⟨c, hc⟩ := exists_eigenPoly_expansion g d v hvd
      refine ⟨fun m ↦ if m ≤ d then c m else 0, ?_⟩
      rw [Finset.sum_range_succ]; dsimp only
      rw [ite_eq_right_iff.mpr (by omega), zero_smul, add_zero, hc]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      rw [ite_eq_left_iff.mpr (by omega)]
    · have hdeg : v.natDegree = d + 1 := by omega
      let top : K := v.coeff (d + 1)
      obtain ⟨c, hc⟩ := exists_eigenPoly_expansion g d
        (v - top • eigenPoly g (d + 1)) (sub_top_eigenPoly_natDegree_le g hdeg)
      refine ⟨fun m ↦ if m = d + 1 then top else c m, ?_⟩
      rw [Finset.sum_range_succ]; dsimp only
      simp only [↓reduceIte]
      have hsub : ∑ m ∈ Finset.range (d + 1),
          (if m = d + 1 then top else c m) • eigenPoly g m =
          v - top • eigenPoly g (d + 1) := by
        rw [hc]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        rw [ite_eq_right_iff.mpr (by omega)]
      rw [hsub, sub_add_cancel]

/-- Every polynomial expands in the eigenpolynomial basis $\{p_m\}_{m \ge 0}$ with coefficients
extracted by `eigenPolyCoeff g m`. -/
theorem eigenPoly_eq_sum_eigenPolyCoeff (g : K[T;T⁻¹]) (v : K[X]) :
    v = ∑ m ∈ Finset.range (v.natDegree + 1), eigenPolyCoeff g m v • eigenPoly g m := by
  obtain ⟨c, hc⟩ := exists_eigenPoly_expansion g v.natDegree v le_rfl
  conv_lhs => rw [hc]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [hc, eigenPolyCoeff_sum_eigenPoly, ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]

/-- Explicit extraction of the lag-$k$ recurrence coefficient
$[p_{n-k}](x p_n) = -h_k n^{\underline{k}}$ for $1 \le k \le n$. -/
theorem eigenPolyCoeff_mul_X_eigenPoly (g : K[T;T⁻¹]) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    eigenPolyCoeff g (n - k) (Polynomial.X * eigenPoly g n) =
      -(degreeRecurrenceCoeff g k * (n.descFactorial k : K)) := by
  rw [eigenPoly_mul_X g n, map_sub, map_add, map_smul, eigenPolyCoeff_eigenPoly,
    eigenPolyCoeff_eigenPoly]
  have h1 : n + 1 ≠ n - k := by omega
  have h2 : n ≠ n - k := by omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h2), smul_zero, add_zero, zero_sub]
  congr 1
  rw [map_sum]
  simp_rw [map_smul, eigenPolyCoeff_eigenPoly, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j hj hne
    rw [Finset.mem_Icc] at hj
    have hneq : n - j ≠ n - k := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneq), mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_Icc.mpr ⟨hk, hkn⟩))

end EigenbasisCoefficientExtraction

section TailRecurrenceTheorem

variable {K : Type*} [Field K] [CharZero K]

/-- Asymptotic tail theorem (`thm:tail`, `eq:tail-coefficients`, `eq:tail-leading`,
`eq:tail-recurrence-coefficient`): when the lowest Laurent exponent $p$ of $g \ne 0$ satisfies
$p < -1$, the Taylor coefficients $h_k$ for $k > \max\{q + 1, 0\}$ equal $(-1)^k P_g(k)$ where
$P_g$ is a nonzero polynomial of degree $-p - 2$ and leading coefficient $c_p / (-p - 2)!$; the
lag-$k$ recurrence coefficient $[p_{n-k}](x p_n)$ equals $-(-1)^k P_g(k) n^{\underline{k}}$ and
is eventually nonzero; the lower bandwidth is infinite; and the lowest Laurent term $c_p S^p$
is uniquely recovered from any polynomial matching the eventual signed coefficients. -/
theorem tail_recurrence_theorem {g : K[T;T⁻¹]} {p q : ℤ}
    (hsupp : g.coeff.support ⊆ Finset.Icc p q) (hp : g.coeff p ≠ 0) (hp_lt : p < -1) :
    (∀ k : ℕ, max (q + 1) 0 < (k : ℤ) →
      degreeRecurrenceCoeff g k = (-1 : K) ^ k * (tailPoly g).eval (k : K) ∧
      (tailPoly g).eval (k : K) =
        ∑ j ∈ Finset.Icc p (min q (-2)),
          g.coeff j * (Nat.choose ((k : ℤ) - j - 2).toNat (-j - 2).toNat : K)) ∧
    (tailPoly g ≠ 0 ∧
      ((tailPoly g).natDegree : ℤ) = -p - 2 ∧
      (tailPoly g).leadingCoeff = g.coeff p / (((-p - 2).toNat).factorial : K)) ∧
    (∀ k : ℕ, max (q + 1) 0 < (k : ℤ) → ∀ n : ℕ, k ≤ n →
      eigenPolyCoeff g (n - k) (Polynomial.X * eigenPoly g n) =
        -((-1 : K) ^ k * (tailPoly g).eval (k : K) * (n.descFactorial k : K))) ∧
    (∃ K₀ : ℕ, max (q + 1) 0 < (K₀ : ℤ) ∧
      ∀ k : ℕ, K₀ ≤ k →
        (tailPoly g).eval (k : K) ≠ 0 ∧
        ∀ n : ℕ, k ≤ n → eigenPolyCoeff g (n - k) (Polynomial.X * eigenPoly g n) ≠ 0) ∧
    exactLowerBandwidth (eigenPoly g) = ⊤ ∧
    (∀ Q : K[X],
      (∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
        Q.eval (k : K) = (-1 : K) ^ k * degreeRecurrenceCoeff g k) →
      Q = tailPoly g ∧
      p = -((Q.natDegree : ℤ)) - 2 ∧
      g.coeff p = (((-p - 2).toNat).factorial : K) * Q.leadingCoeff) := by
  obtain ⟨hne0, _, hdeg_int, hlead⟩ := tailPoly_ne_zero_and_leading hsupp hp hp_lt
  obtain ⟨K₁, hK₁⟩ := tailPoly_eventually_ne_zero hsupp hp hp_lt
  let K₀ : ℕ := max K₁ ((max (q + 1) 0).toNat + 1)
  have hK₀_gt : max (q + 1) 0 < (K₀ : ℤ) := by
    have hm : ((max (q + 1) 0).toNat : ℤ) = max (q + 1) 0 :=
      Int.toNat_of_nonneg (le_max_right _ _)
    have hle : (max (q + 1) 0).toNat + 1 ≤ K₀ := le_max_right _ _
    omega
  have hrec : ∀ k : ℕ, max (q + 1) 0 < (k : ℤ) → ∀ n : ℕ, k ≤ n →
      eigenPolyCoeff g (n - k) (Polynomial.X * eigenPoly g n) =
        -((-1 : K) ^ k * (tailPoly g).eval (k : K) * (n.descFactorial k : K)) := by
    intro k hk n hkn
    have hk1 : 1 ≤ k := by
      have h0 : (0 : ℤ) < (k : ℤ) := lt_of_le_of_lt (le_max_right _ _) hk
      omega
    rw [eigenPolyCoeff_mul_X_eigenPoly g hk1 hkn, degreeRecurrenceCoeff_eq_tailPoly_eval hsupp hk]
  have hevent : ∀ k : ℕ, K₀ ≤ k →
      (tailPoly g).eval (k : K) ≠ 0 ∧
      ∀ n : ℕ, k ≤ n → eigenPolyCoeff g (n - k) (Polynomial.X * eigenPoly g n) ≠ 0 := by
    intro k hk
    have hPk : (tailPoly g).eval (k : K) ≠ 0 := hK₁ k (le_trans (le_max_left _ _) hk)
    refine ⟨hPk, fun n hkn ↦ ?_⟩
    have hkq : max (q + 1) 0 < (k : ℤ) := lt_of_lt_of_le hK₀_gt (Int.ofNat_le.mpr hk)
    rw [hrec k hkq n hkn]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero))
      hPk) (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkn).ne'))
  have hbw : exactLowerBandwidth (eigenPoly g) = ⊤ := by
    rw [exactLowerBandwidth_eq_top_iff]
    intro r hr
    let k : ℕ := max K₀ (r + 1)
    have hkq : max (q + 1) 0 < (k : ℤ) :=
      lt_of_lt_of_le hK₀_gt (Int.ofNat_le.mpr (le_max_left _ _))
    have hcoeff_ne : degreeRecurrenceCoeff g k ≠ 0 := by
      rw [degreeRecurrenceCoeff_eq_tailPoly_eval hsupp hkq]
      exact mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero))
        (hevent k (le_max_left _ _)).1
    exact hcoeff_ne ((hasLowerBandwidthBound_eigenPoly_iff g r).mp hr k (by omega))
  refine ⟨fun k hk ↦ ⟨degreeRecurrenceCoeff_eq_tailPoly_eval hsupp hk,
      tailPoly_eval_natCast_eq_sum_Icc hsupp k⟩,
    ⟨hne0, hdeg_int, hlead⟩, hrec, ⟨K₀, hK₀_gt, hevent⟩, hbw, fun Q ⟨K₂, hQ⟩ ↦ ?_⟩
  have hQ_eq : Q = tailPoly g := by
    refine poly_eq_of_eventually_eq_natCast ⟨max K₂ ((max (q + 1) 0).toNat + 1), fun k hk ↦ ?_⟩
    have hkq : max (q + 1) 0 < (k : ℤ) := by
      have hm : ((max (q + 1) 0).toNat : ℤ) = max (q + 1) 0 :=
        Int.toNat_of_nonneg (le_max_right _ _)
      have hle : (max (q + 1) 0).toNat + 1 ≤ k := le_trans (le_max_right _ _) hk
      omega
    rw [hQ k (le_trans (le_max_left _ _) hk), degreeRecurrenceCoeff_eq_tailPoly_eval hsupp hkq,
      ← mul_assoc, ← mul_pow, neg_mul, one_mul, neg_neg, one_pow, one_mul]
  refine ⟨hQ_eq, ?_, ?_⟩
  · rw [hQ_eq, hdeg_int]; omega
  · rw [hQ_eq, hlead, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

end TailRecurrenceTheorem

end Papers.arxiv_2608_09962
