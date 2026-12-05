module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanxin Liu, Jianxi Mao, "Preservation of
   log-concavity under Hadamard products", arXiv:2609.11589, https://arxiv.org/abs/2609.11589.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.11589/README.md.
-/

public import PaperLib.Analysis.SignRegularity.Order
public import Mathlib.RingTheory.Polynomial.HilbertPoly
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Papers.arxiv_2609_11589.Defs

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The $\mathcal{W}$-Polynomial Transform, Binomial Kernel, and Diagonal Criterion

This module develops the generating-function numerator $\mathcal{W}(p)$, its binomial basis
expansion, the Hadamard-product coefficient formula via the binomial kernel matrix $H^{d_1, d_2}$,
total positivity of order two for Toeplitz matrices of LC-NIZ sequences, Cauchy–Binet composition
closure for $\mathrm{TP}_2$ and $\mathrm{RR}_2$ matrices, reverse regularity of order two for
$H^{d_1, d_2}$, and the diagonal LC-NIZ criterion for $\mathrm{RR}_2$ matrices in Liu and Mao's
paper *Preservation of log-concavity under Hadamard products* (`arXiv:2609.11589`).

## Main declarations

* `Papers.«arxiv-2609.11589».WPolyAt`, `Papers.«arxiv-2609.11589».WPoly`: the generating-function
  numerator $\mathcal{W}(p)$ of degree at most $d$ (respectively $\deg p$) satisfying
  $(1 - X)^{d + 1} \sum_{n \ge 0} p(n) X^n = \mathcal{W}(p)(X)$.
* `Papers.«arxiv-2609.11589».one_sub_X_pow_mul_mk_eval_eq_WPoly`,
  `Papers.«arxiv-2609.11589».WPoly_unique`,
  `Papers.«arxiv-2609.11589».eq_sum_WPoly_coeff_mul_preHilbertPoly`: rational generating-function
  characterization, uniqueness, and binomial basis expansion of $p$ in terms of $\mathcal{W}(p)$.
* `Papers.«arxiv-2609.11589».hasLogConcaveCoeffsAt_iff_of_natDegree_le`: trailing-zero invariance
  of `Polynomial.HasLogConcaveCoeffsAt` above `natDegree`.
* `Papers.«arxiv-2609.11589».preHilbertPoly_mul_preHilbertPoly`,
  `Papers.«arxiv-2609.11589».coeff_WPoly_mul_eq_sum`,
  `Papers.«arxiv-2609.11589».coeff_WPoly_mul_eq_sum_HMatrix`,
  `Papers.«arxiv-2609.11589».toeplitzMat_mul_HMatrix_mul_transpose_apply`: product expansion in the
  binomial basis, Hadamard-product coefficient formulas, and $T_a H T_b^{\mathsf{T}}$ factorization.
* `Papers.«arxiv-2609.11589».IsLCNIZFin.toeplitzMat_isTotallyNonnegOfOrder_two`,
  `Papers.«arxiv-2609.11589».toeplitzMat_square_isTotallyNonnegOfOrder_two_iff`: characterization of
  LC-NIZ sequences via $\mathrm{TP}_2$ Toeplitz matrices.
* `Papers.«arxiv-2609.11589».isTotallyNonnegOfOrder_two_mul`,
  `Papers.«arxiv-2609.11589».isTotallyNonnegOfOrder_two_mul_rr2`,
  `Papers.«arxiv-2609.11589».rr2_mul_isTotallyNonnegOfOrder_two`,
  `Papers.«arxiv-2609.11589».convolve_isLCNIZFin`,
  `Papers.«arxiv-2609.11589».toeplitzMat_mulVec_isLCNIZFin`: $\mathrm{TP}_2$ / $\mathrm{RR}_2$
  product closure and Cauchy convolution stability of LC-NIZ sequences.
* `Papers.«arxiv-2609.11589».HMatrix_isStrictlySignRegularOfOrderWith_two`,
  `Papers.«arxiv-2609.11589».HMatrix_isSignRegularOfOrderWith_two`: strict and non-strict reverse
  regularity of order two for the binomial kernel $H^{d_1, d_2}$.
* `Papers.«arxiv-2609.11589».diagonal_isLCNIZFin_of_rr2`,
  `Papers.«arxiv-2609.11589».diagonal_isLCNIZ_of_rr2`: finite and $\mathbb{N} \times \mathbb{N}$
  diagonal LC-NIZ criteria for $\mathrm{RR}_2$ matrices with log-concave rows and columns and
  internal-zero-free diagonal.

## Source correspondence

* `PLC_Hadamard.tex`:
  - `\label{eq:W-definition}` -> `WPolyAt`, `WPoly`, `one_sub_X_pow_mul_mk_eval_eq_WPolyAt`,
    `one_sub_X_pow_mul_mk_eval_eq_WPoly`, `WPoly_unique`,
    `hasLogConcaveCoeffsAt_iff_of_natDegree_le`
  - `\label{eq:binomial-expansion}` -> `one_sub_X_pow_mul_preHilbertPoly_series`,
    `exists_eq_sum_preHilbertPoly`, `WPolyAt_preHilbertPoly`, `WPoly_preHilbertPoly`,
    `eq_sum_WPolyAt_coeff_mul_preHilbertPoly`, `eq_sum_WPoly_coeff_mul_preHilbertPoly`
  - `\label{coefficients}`, `\label{eq:c-original}`, `\label{eq:C}`, `\label{eq:Ck}` ->
    `preHilbertPoly_mul_preHilbertPoly`, `coeff_WPolyAt_mul_eq_sum`, `coeff_WPoly_mul_eq_sum`,
    `coeff_WPolyAt_mul_eq_sum_HMatrix`, `coeff_WPoly_mul_eq_sum_HMatrix`,
    `toeplitzMat_mul_HMatrix_mul_transpose_apply`, `coeff_WPoly_mul_eq_diag_toeplitz_HMatrix`
  - `\label{lem:toeplitz}` -> `IsLCNIZFin.toeplitzMat_isTotallyNonnegOfOrder_two`,
    `toeplitzMat_square_isTotallyNonnegOfOrder_two_iff`
  - `\label{lem:composition}` -> `isTotallyNonnegOfOrder_two_mul`,
    `isTotallyNonnegOfOrder_two_mul_rr2`, `rr2_mul_isTotallyNonnegOfOrder_two`,
    `convolve_isLCNIZFin`, `toeplitzMat_mulVec_isLCNIZFin`
  - `\label{lem:H-RR}` -> `HMatrix_isStrictlySignRegularOfOrderWith_two`,
    `HMatrix_isSignRegularOfOrderWith_two`
  - `\label{lem:diagonal}` -> `diagonal_isLCNIZFin_of_rr2`, `diagonal_isLCNIZ_of_rr2`
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2609_11589

/-! ### 1. The $\mathcal{W}$-polynomial numerator and binomial basis expansion -/

/-- Degree-$\le d$ numerator polynomial of $(1 - X)^{d + 1} \sum_{n \ge 0} p(n) X^n$. -/
noncomputable def WPolyAt (d : ℕ) (p : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (d + 1),
    Polynomial.C (PowerSeries.coeff j
      ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
        PowerSeries.mk (fun n : ℕ ↦ p.eval (n : ℝ)))) * Polynomial.X ^ j

/-- Definitional equation for `WPolyAt`. -/
theorem WPolyAt_def (d : ℕ) (p : ℝ[X]) :
    WPolyAt d p =
      ∑ j ∈ Finset.range (d + 1),
        Polynomial.C (PowerSeries.coeff j
          ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
            PowerSeries.mk (fun n : ℕ ↦ p.eval (n : ℝ)))) * Polynomial.X ^ j := rfl

/-- The generating-function numerator $\mathcal{W}(p)$, defined at $d = \mathrm{natDegree}(p)$. -/
noncomputable def WPoly (p : ℝ[X]) : ℝ[X] :=
  WPolyAt p.natDegree p

/-- Definitional equation for `WPoly`. -/
theorem WPoly_def (p : ℝ[X]) : WPoly p = WPolyAt p.natDegree p := rfl

/-- For $j \le d$, the $j$-th coefficient of `WPolyAt d p` agrees with the $j$-th power-series
coefficient of $(1 - X)^{d + 1} \sum_{n \ge 0} p(n) X^n$. -/
theorem coeff_WPolyAt_of_le (d : ℕ) (p : ℝ[X]) {j : ℕ} (hj : j ≤ d) :
    (WPolyAt d p).coeff j =
      PowerSeries.coeff j
        ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
          PowerSeries.mk (fun n : ℕ ↦ p.eval (n : ℝ))) := by
  rw [WPolyAt_def, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij.symm]
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hmem

/-- For $j > d$, the $j$-th coefficient of `WPolyAt d p` vanishes. -/
theorem coeff_WPolyAt_of_gt (d : ℕ) (p : ℝ[X]) {j : ℕ} (hj : d < j) :
    (WPolyAt d p).coeff j = 0 := by
  rw [WPolyAt_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' : i < d + 1 := Finset.mem_range.mp hi
  simp [show j ≠ i by omega]

/-- The natural degree of `WPolyAt d p` is at most $d$. -/
theorem natDegree_WPolyAt_le (d : ℕ) (p : ℝ[X]) : (WPolyAt d p).natDegree ≤ d :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hj ↦ coeff_WPolyAt_of_gt d p hj

/-- The degree of `WPolyAt d p` is at most $d$. -/
theorem degree_WPolyAt_le (d : ℕ) (p : ℝ[X]) : (WPolyAt d p).degree ≤ d :=
  Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (natDegree_WPolyAt_le d p))

/-- The natural degree of `WPoly p` is at most `p.natDegree`. -/
theorem natDegree_WPoly_le (p : ℝ[X]) : (WPoly p).natDegree ≤ p.natDegree :=
  natDegree_WPolyAt_le p.natDegree p

/-- The degree of `WPoly p` is at most `p.natDegree`. -/
theorem degree_WPoly_le (p : ℝ[X]) : (WPoly p).degree ≤ p.natDegree :=
  degree_WPolyAt_le p.natDegree p

@[simp]
theorem WPolyAt_zero (d : ℕ) : WPolyAt d 0 = 0 := by
  ext j
  by_cases hj : j ≤ d
  · rw [coeff_WPolyAt_of_le d 0 hj, Polynomial.coeff_zero]
    have hmk : PowerSeries.mk (fun n : ℕ ↦ (0 : ℝ[X]).eval (n : ℝ)) = 0 := by ext n; simp
    rw [hmk, mul_zero, map_zero]
  · rw [coeff_WPolyAt_of_gt d 0 (Nat.lt_of_not_ge hj), Polynomial.coeff_zero]

@[simp]
theorem WPoly_zero : WPoly 0 = 0 := WPolyAt_zero 0

/-- Additivity of `WPolyAt d` in the polynomial argument. -/
theorem WPolyAt_add (d : ℕ) (p q : ℝ[X]) : WPolyAt d (p + q) = WPolyAt d p + WPolyAt d q := by
  ext j
  by_cases hj : j ≤ d
  · rw [coeff_WPolyAt_of_le d (p + q) hj, Polynomial.coeff_add,
      coeff_WPolyAt_of_le d p hj, coeff_WPolyAt_of_le d q hj]
    have hmk : PowerSeries.mk (fun n : ℕ ↦ (p + q).eval (n : ℝ)) =
        PowerSeries.mk (fun n : ℕ ↦ p.eval (n : ℝ)) +
          PowerSeries.mk (fun n : ℕ ↦ q.eval (n : ℝ)) := by ext n; simp
    rw [hmk, mul_add, map_add]
  · have hgt := Nat.lt_of_not_ge hj
    rw [coeff_WPolyAt_of_gt d (p + q) hgt, Polynomial.coeff_add,
      coeff_WPolyAt_of_gt d p hgt, coeff_WPolyAt_of_gt d q hgt, add_zero]

/-- Scalar linearity of `WPolyAt d` under `Polynomial.C c * ·`. -/
theorem WPolyAt_C_mul (d : ℕ) (c : ℝ) (p : ℝ[X]) :
    WPolyAt d (Polynomial.C c * p) = Polynomial.C c * WPolyAt d p := by
  ext j
  by_cases hj : j ≤ d
  · rw [coeff_WPolyAt_of_le d _ hj, Polynomial.coeff_C_mul, coeff_WPolyAt_of_le d p hj]
    have hmk : PowerSeries.mk (fun n : ℕ ↦ (Polynomial.C c * p).eval (n : ℝ)) =
        PowerSeries.C c * PowerSeries.mk (fun n : ℕ ↦ p.eval (n : ℝ)) := by ext n; simp
    rw [hmk, mul_left_comm, PowerSeries.coeff_C_mul]
  · have hgt := Nat.lt_of_not_ge hj
    rw [coeff_WPolyAt_of_gt d _ hgt, Polynomial.coeff_C_mul,
      coeff_WPolyAt_of_gt d p hgt, mul_zero]

/-- Finite-sum linearity of `WPolyAt d`. -/
theorem WPolyAt_sum {ι : Type*} (d : ℕ) (s : Finset ι) (f : ι → ℝ[X]) :
    WPolyAt d (∑ i ∈ s, f i) = ∑ i ∈ s, WPolyAt d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, WPolyAt_add, ih, Finset.sum_insert ha]

private lemma preHilbertPoly_eval_nat_eq_choose (d j n : ℕ) (hj : j ≤ d) :
    (Polynomial.preHilbertPoly ℝ d j).eval (n : ℝ) = ((n + d - j).choose d : ℝ) :=
  Polynomial.preHilbertPoly_eq_choose_add_sub ℝ d (hj.trans (Nat.le_add_left d n))

/-- Generating-function identity $(1 - X)^{d + 1} \sum_{n \ge 0} \binom{n + d - j}{d} X^n = X^j$
for $0 \le j \le d$, expressed via `Polynomial.preHilbertPoly`. -/
theorem one_sub_X_pow_mul_preHilbertPoly_series (d j : ℕ) (hj : j ≤ d) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
      PowerSeries.mk (fun n : ℕ ↦ (Polynomial.preHilbertPoly ℝ d j).eval (n : ℝ)) =
      PowerSeries.X ^ j := by
  have hfun : (fun n : ℕ ↦ (Polynomial.preHilbertPoly ℝ d j).eval (n : ℝ)) =
      fun n : ℕ ↦ ((n + d - j).choose d : ℝ) :=
    funext fun n ↦ preHilbertPoly_eval_nat_eq_choose d j n hj
  rw [hfun]
  have hshift : PowerSeries.mk (fun n : ℕ ↦ ((n + d - j).choose d : ℝ)) =
      PowerSeries.X ^ j * (PowerSeries.invOneSubPow ℝ (d + 1)).val := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
    split_ifs with hjn
    · rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
        show d + (n - j) = n + d - j by omega]
    · simp [Nat.choose_eq_zero_of_lt (show n + d - j < d by omega)]
  rw [hshift, ← mul_assoc, mul_comm ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1)),
    mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℝ (d + 1), Units.inv_val, mul_one]

/-- Every real polynomial $p$ of natural degree at most $d$ expands in the shifted binomial basis
$\{\binom{t + d - j}{d}\}_{0 \le j \le d}$. -/
theorem exists_eq_sum_preHilbertPoly {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) :
    ∃ c : ℕ → ℝ,
      p = ∑ j ∈ Finset.range (d + 1), Polynomial.C (c j) * Polynomial.preHilbertPoly ℝ d j := by
  have hbasis_indep : LinearIndependent ℝ (fun j : Fin (d + 1) ↦
      (⟨Polynomial.preHilbertPoly ℝ d j.val,
        Polynomial.mem_degreeLT.mpr (lt_of_le_of_lt
          (Polynomial.degree_le_natDegree.trans
            (WithBot.coe_le_coe.mpr (Polynomial.natDegree_preHilbertPoly ℝ d j.val).le))
          (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d)))⟩ :
        Polynomial.degreeLT ℝ (d + 1))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hpoly : ∑ j : Fin (d + 1), c j • Polynomial.preHilbertPoly ℝ d j.val = 0 := by
      simpa using congrArg Subtype.val hc
    have hser : (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
        PowerSeries.mk (fun n : ℕ ↦
          (∑ j : Fin (d + 1), c j • Polynomial.preHilbertPoly ℝ d j.val).eval (n : ℝ)) =
        ∑ j : Fin (d + 1), PowerSeries.C (c j) * PowerSeries.X ^ j.val := by
      have hmk : PowerSeries.mk (fun n : ℕ ↦
          (∑ j : Fin (d + 1), c j • Polynomial.preHilbertPoly ℝ d j.val).eval (n : ℝ)) =
          ∑ j : Fin (d + 1), PowerSeries.C (c j) *
            PowerSeries.mk (fun n : ℕ ↦ (Polynomial.preHilbertPoly ℝ d j.val).eval (n : ℝ)) := by
        ext n; simp [Polynomial.eval_finsetSum]
      rw [hmk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_left_comm,
        one_sub_X_pow_mul_preHilbertPoly_series d j.val (Nat.le_of_lt_succ j.isLt)]
    rw [hpoly] at hser
    have hzero : (∑ j : Fin (d + 1), PowerSeries.C (c j) * PowerSeries.X ^ j.val) = 0 := by
      have h0 : PowerSeries.mk (fun _ : ℕ ↦ (0 : ℝ)) = 0 := by ext n; simp
      simpa [h0] using hser.symm
    intro i
    have hci := congrArg (PowerSeries.coeff i.val) hzero
    rw [map_sum, map_zero, Finset.sum_eq_single i] at hci
    · simpa using hci
    · intro j _ hji
      simp [show i.val ≠ j.val from fun h ↦ hji (Fin.ext h.symm)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hfin : Module.finrank ℝ (Polynomial.degreeLT ℝ (d + 1)) = Fintype.card (Fin (d + 1)) := by
    rw [LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv ℝ (d + 1)),
      Module.finrank_fintype_fun_eq_card]
  let b := basisOfLinearIndependentOfCardEqFinrank hbasis_indep hfin.symm
  have hp_mem : p ∈ Polynomial.degreeLT ℝ (d + 1) :=
    Polynomial.mem_degreeLT.mpr (lt_of_le_of_lt
      (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hp))
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d)))
  refine ⟨fun j ↦ if hj : j < d + 1 then b.repr ⟨p, hp_mem⟩ ⟨j, hj⟩ else 0, ?_⟩
  rw [← Fin.sum_univ_eq_sum_range]
  have hrepr : p = ∑ j : Fin (d + 1),
      Polynomial.C (b.repr ⟨p, hp_mem⟩ j) * Polynomial.preHilbertPoly ℝ d j.val := by
    simpa [b, Polynomial.C_mul'] using (congrArg Subtype.val (b.sum_repr ⟨p, hp_mem⟩)).symm
  refine hrepr.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp [j.isLt]

/-- Uniqueness of `WPolyAt d p`: any polynomial $w$ of natural degree at most $d$ satisfying
$(1 - X)^{d + 1} \sum_{n \ge 0} p(n) X^n = w(X)$ equals `WPolyAt d p`. -/
theorem WPolyAt_unique {d : ℕ} {p w : ℝ[X]} (hw : w.natDegree ≤ d)
    (hser : (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
      PowerSeries.mk (fun n : ℕ ↦ p.eval (n : ℝ)) = (w : PowerSeries ℝ)) :
    w = WPolyAt d p := by
  ext j
  by_cases hj : j ≤ d
  · rw [coeff_WPolyAt_of_le d p hj, hser, Polynomial.coeff_coe]
  · rw [coeff_WPolyAt_of_gt d p (Nat.lt_of_not_ge hj),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hw (Nat.lt_of_not_ge hj))]

/-- Rational generating-function identity $(1 - X)^{d + 1} \sum_{n \ge 0} p(n) X^n =
\mathrm{WPolyAt}\, d\, p$ whenever $\mathrm{natDegree}(p) \le d$. -/
theorem one_sub_X_pow_mul_mk_eval_eq_WPolyAt {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
      PowerSeries.mk (fun n : ℕ ↦ p.eval (n : ℝ)) = (WPolyAt d p : PowerSeries ℝ) := by
  obtain ⟨c, rfl⟩ := exists_eq_sum_preHilbertPoly hp
  let w : ℝ[X] := ∑ j ∈ Finset.range (d + 1), Polynomial.C (c j) * Polynomial.X ^ j
  have hw : w.natDegree ≤ d :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_X_pow_le j).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hser : (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) *
      PowerSeries.mk (fun n : ℕ ↦
        (∑ j ∈ Finset.range (d + 1),
          Polynomial.C (c j) * Polynomial.preHilbertPoly ℝ d j).eval (n : ℝ)) =
      (w : PowerSeries ℝ) := by
    have hmk : PowerSeries.mk (fun n : ℕ ↦
        (∑ j ∈ Finset.range (d + 1),
          Polynomial.C (c j) * Polynomial.preHilbertPoly ℝ d j).eval (n : ℝ)) =
        ∑ j ∈ Finset.range (d + 1), PowerSeries.C (c j) *
          PowerSeries.mk (fun n : ℕ ↦ (Polynomial.preHilbertPoly ℝ d j).eval (n : ℝ)) := by
      ext n; simp [Polynomial.eval_finsetSum]
    have hcoe : (w : PowerSeries ℝ) =
        ∑ j ∈ Finset.range (d + 1), PowerSeries.C (c j) * PowerSeries.X ^ j := by
      ext k; simp [w]
    rw [hmk, Finset.mul_sum, hcoe]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mul_left_comm,
      one_sub_X_pow_mul_preHilbertPoly_series d j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  rw [← WPolyAt_unique hw hser]
  exact hser

/-- Rational generating-function identity
$(1 - X)^{\mathrm{natDegree}(p) + 1} \sum_{n \ge 0} p(n) X^n = \mathcal{W}(p)(X)$. -/
theorem one_sub_X_pow_mul_mk_eval_eq_WPoly (p : ℝ[X]) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ (p.natDegree + 1) *
      PowerSeries.mk (fun n : ℕ ↦ p.eval (n : ℝ)) = (WPoly p : PowerSeries ℝ) :=
  one_sub_X_pow_mul_mk_eval_eq_WPolyAt le_rfl

/-- Uniqueness of $\mathcal{W}(p)$: any polynomial $w$ of natural degree at most `p.natDegree`
satisfying $(1 - X)^{\mathrm{natDegree}(p) + 1} \sum_{n \ge 0} p(n) X^n = w(X)$ equals `WPoly p`. -/
theorem WPoly_unique {p w : ℝ[X]} (hw : w.natDegree ≤ p.natDegree)
    (hser : (1 - PowerSeries.X : PowerSeries ℝ) ^ (p.natDegree + 1) *
      PowerSeries.mk (fun n : ℕ ↦ p.eval (n : ℝ)) = (w : PowerSeries ℝ)) :
    w = WPoly p :=
  WPolyAt_unique hw hser

/-- `WPolyAt d` maps the $j$-th shifted binomial basis polynomial $\binom{t + d - j}{d}$ ($j \le d$)
to $X^j$. -/
theorem WPolyAt_preHilbertPoly (d j : ℕ) (hj : j ≤ d) :
    WPolyAt d (Polynomial.preHilbertPoly ℝ d j) = Polynomial.X ^ j := by
  symm
  refine WPolyAt_unique ((Polynomial.natDegree_X_pow_le j).trans hj) ?_
  simpa using one_sub_X_pow_mul_preHilbertPoly_series d j hj

/-- `WPoly` maps $\binom{t + d - j}{d}$ ($j \le d$) to $X^j$. -/
theorem WPoly_preHilbertPoly (d j : ℕ) (hj : j ≤ d) :
    WPoly (Polynomial.preHilbertPoly ℝ d j) = Polynomial.X ^ j := by
  rw [WPoly_def, Polynomial.natDegree_preHilbertPoly, WPolyAt_preHilbertPoly d j hj]

/-- Binomial basis expansion of $p$ in terms of the coefficients of `WPolyAt d p` whenever
$\mathrm{natDegree}(p) \le d$. -/
theorem eq_sum_WPolyAt_coeff_mul_preHilbertPoly {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) :
    p = ∑ i ∈ Finset.range (d + 1),
      Polynomial.C ((WPolyAt d p).coeff i) * Polynomial.preHilbertPoly ℝ d i := by
  obtain ⟨c, hc⟩ := exists_eq_sum_preHilbertPoly hp
  have hw : WPolyAt d p = ∑ i ∈ Finset.range (d + 1), Polynomial.C (c i) * Polynomial.X ^ i := by
    conv_lhs => rw [hc]
    rw [WPolyAt_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [WPolyAt_C_mul,
      WPolyAt_preHilbertPoly d i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  refine hc.trans (Finset.sum_congr rfl fun i hi ↦ ?_)
  have hi' : i < d + 1 := Finset.mem_range.mp hi
  have hci : (WPolyAt d p).coeff i = c i := by
    rw [hw, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · exact fun hmem ↦ absurd hi hmem
  rw [hci]

/-- Binomial basis expansion $p(t) = \sum_{i = 0}^{\deg p} (\mathcal{W}(p))_i \binom{t + \deg p - i}
{\deg p}$. -/
theorem eq_sum_WPoly_coeff_mul_preHilbertPoly (p : ℝ[X]) :
    p = ∑ i ∈ Finset.range (p.natDegree + 1),
      Polynomial.C ((WPoly p).coeff i) * Polynomial.preHilbertPoly ℝ p.natDegree i :=
  eq_sum_WPolyAt_coeff_mul_preHilbertPoly le_rfl

/-- Trailing zeros above `w.natDegree` do not affect `Polynomial.HasLogConcaveCoeffsAt`. -/
theorem hasLogConcaveCoeffsAt_iff_of_natDegree_le {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {d : ℕ} {w : R[X]} (hd : w.natDegree ≤ d) :
    w.HasLogConcaveCoeffsAt d ↔ w.HasLogConcaveCoeffsAt w.natDegree := by
  simp only [Polynomial.hasLogConcaveCoeffsAt_iff, hasNoInternalZerosFin_iff, isLogConcaveFin_iff]
  refine ⟨fun ⟨_, h0, hnoz, hlc⟩ ↦
    ⟨Polynomial.degree_le_natDegree, fun i ↦ h0 ⟨i.1, by omega⟩,
      fun i j k hij hjk hai hak ↦
        hnoz (i := ⟨i.1, by omega⟩) (j := ⟨j.1, by omega⟩) (k := ⟨k.1, by omega⟩)
          (Fin.mk_le_mk.mpr hij) (Fin.mk_le_mk.mpr hjk) hai hak,
      fun k hk ↦ hlc k (by omega)⟩,
    fun ⟨_, h0, hnoz, hlc⟩ ↦ ?_⟩
  have h0' : ∀ n : ℕ, 0 ≤ w.coeff n := fun n ↦ by
    by_cases hn : n ≤ w.natDegree
    · exact h0 ⟨n, by omega⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hn)]
  refine ⟨Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hd),
    fun i ↦ h0' i.1, fun i j k hij hjk hai hak ↦ ?_, fun k hk ↦ ?_⟩
  · have hkw : k.1 ≤ w.natDegree := by
      by_contra hgt
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hgt)] at hak
      exact lt_irrefl 0 hak
    exact hnoz (i := ⟨i.1, by omega⟩) (j := ⟨j.1, by omega⟩) (k := ⟨k.1, by omega⟩)
      (Fin.mk_le_mk.mpr hij) (Fin.mk_le_mk.mpr hjk) hai hak
  · by_cases hkw : k + 2 ≤ w.natDegree
    · exact hlc k (by omega)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : w.natDegree < k + 2),
        mul_zero, sq]
      exact mul_nonneg (h0' (k + 1)) (h0' (k + 1))

/-! ### 2. Hadamard-product coefficient formulas and $T_a H T_b^{\mathsf{T}}$ factorization -/

private lemma vandermonde_pascal_choose :
    ∀ a b x y : ℕ,
      (y + a).choose x * (x + b).choose y =
        ∑ m ∈ Finset.range (y + 1),
          if m ≤ x then a.choose (x - m) * b.choose (y - m) * (m + a + b).choose m else 0
  | a, 0, x, y => by
    rw [Finset.sum_eq_single y]
    · simp only [Nat.sub_self, Nat.choose_zero_right, mul_one, add_zero]
      by_cases hyx : y ≤ x
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hyx h]
        have hmul := Nat.choose_mul (n := y + a) (k := x) (s := y) hyx
        rw [Nat.add_sub_cancel_left] at hmul
        exact hmul.trans (mul_comm _ _)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyx,
          Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hyx), mul_zero]
    · intro m hm hmy
      have hpos : 0 < y - m := by rw [Finset.mem_range] at hm; omega
      rcases e : y - m with _ | k
      · omega
      · simp
    · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self y)) h
  | a, b + 1, x, 0 => by simp
  | a, b + 1, x, y + 1 => by
    rw [← add_assoc x b 1, Nat.choose_succ_succ (x + b) y, mul_add]
    have ih1 := vandermonde_pascal_choose a b x (y + 1)
    have ih2 := vandermonde_pascal_choose (a + 1) b x y
    rw [ih1, show y + 1 + a = y + (a + 1) by omega, ih2,
      add_comm (∑ m ∈ Finset.range (y + 1), _)]
    have hsplit : ∀ m : ℕ,
        (if m ≤ x then (a + 1).choose (x - m) * b.choose (y - m) * (m + (a + 1) + b).choose m
          else 0) =
        (if m ≤ x then a.choose (x - m) * b.choose (y - m) * (m + a + b + 1).choose m else 0) +
        (if m + 1 ≤ x then
          a.choose (x - (m + 1)) * b.choose (y - m) * (m + a + b + 1).choose m else 0) := by
      intro m
      have heq_top : m + (a + 1) + b = m + a + b + 1 := by omega
      rw [heq_top]
      rcases lt_trichotomy m x with hlt | rfl | hgt
      · have h1 : m ≤ x := hlt.le
        have h2 : m + 1 ≤ x := hlt
        have hsub : x - m = (x - (m + 1)) + 1 := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
          hsub, Nat.choose_succ_succ a (x - (m + 1))]
        ring
      · simp
      · have h1 : ¬ m ≤ x := by omega
        have h2 : ¬ m + 1 ≤ x := by omega
        simp [h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    let f1 : ℕ → ℕ := fun m ↦
      if m ≤ x then a.choose (x - m) * b.choose (y + 1 - m) * (m + a + b).choose m else 0
    let f2A : ℕ → ℕ := fun m ↦
      if m ≤ x then a.choose (x - m) * b.choose (y - m) * (m + a + b + 1).choose m else 0
    let f2B : ℕ → ℕ := fun m ↦
      if m + 1 ≤ x then a.choose (x - (m + 1)) * b.choose (y - m) * (m + a + b + 1).choose m else 0
    change ∑ m ∈ Finset.range (y + 2), f1 m +
        (∑ m ∈ Finset.range (y + 1), f2A m + ∑ m ∈ Finset.range (y + 1), f2B m) = _
    have hcomb1 : ∑ m ∈ Finset.range (y + 2), f1 m + ∑ m ∈ Finset.range (y + 1), f2B m =
        ∑ m ∈ Finset.range (y + 2),
          (if m ≤ x then a.choose (x - m) * b.choose (y + 1 - m) * (m + a + b + 1).choose m
            else 0) := by
      rw [Finset.sum_range_succ' f1 (y + 1), add_right_comm, ← Finset.sum_add_distrib]
      have hf10 : f1 0 =
          (if 0 ≤ x then a.choose (x - 0) * b.choose (y + 1 - 0) * (0 + a + b + 1).choose 0
            else 0) := by simp [f1]
      rw [hf10, Finset.sum_range_succ'
        (fun m ↦ if m ≤ x then a.choose (x - m) * b.choose (y + 1 - m) * (m + a + b + 1).choose m
          else 0) (y + 1)]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [f1, f2B]
      rw [show y + 1 - (m + 1) = y - m by omega,
        show m + 1 + a + b = m + a + b + 1 by omega]
      split_ifs with hmx
      · rw [← mul_add, Nat.add_comm ((m + a + b + 1).choose (m + 1)),
          ← Nat.choose_succ_succ (m + a + b + 1) m]
      · rfl
    rw [← add_assoc, add_right_comm (∑ m ∈ Finset.range (y + 2), f1 m), hcomb1]
    rw [Finset.sum_range_succ _ (y + 1), Finset.sum_range_succ _ (y + 1)]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmy : m ≤ y := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      dsimp only [f2A]
      split_ifs with hmx
      · have hsub : y + 1 - m = (y - m) + 1 := by omega
        rw [show m + a + (b + 1) = m + a + b + 1 by omega, hsub,
          Nat.choose_succ_succ b (y - m)]
        ring
      · rfl
    · simp [add_assoc]

private lemma choose_mul_choose_shifted_nat {d₁ d₂ i j n : ℕ} (hi : i ≤ d₁) (hj : j ≤ d₂)
    (hn : d₁ + d₂ ≤ n) :
    (n + d₁ - i).choose d₁ * (n + d₂ - j).choose d₂ =
      ∑ k ∈ Finset.range (d₁ + d₂ + 1),
        (if i ≤ k ∧ j ≤ k then
          (d₁ - i + j).choose (k - i) * (d₂ - j + i).choose (k - j) else 0) *
          (n + (d₁ + d₂) - k).choose (d₁ + d₂) := by
  let a := d₁ - i + j
  let b := d₂ - j + i
  let x := n - i
  let y := n - j
  have h1 : (n + d₁ - i).choose d₁ = (y + a).choose x := by
    rw [show n + d₁ - i = d₁ + x by omega, Nat.choose_symm_add, show d₁ + x = y + a by omega]
  have h2 : (n + d₂ - j).choose d₂ = (x + b).choose y := by
    rw [show n + d₂ - j = d₂ + y by omega, Nat.choose_symm_add, show d₂ + y = x + b by omega]
  rw [h1, h2, vandermonde_pascal_choose a b x y]
  have hab : ∀ m : ℕ, m + a + b = m + (d₁ + d₂) := fun m ↦ by omega
  simp_rw [hab]
  have hext1 : ∑ m ∈ Finset.range (y + 1),
        (if m ≤ x then a.choose (x - m) * b.choose (y - m) * (m + (d₁ + d₂)).choose m else 0) =
      ∑ m ∈ Finset.range (n + 1),
        (if m ≤ x ∧ m ≤ y then a.choose (x - m) * b.choose (y - m) * (m + (d₁ + d₂)).choose m
          else 0) := by
    have hcongr : ∑ m ∈ Finset.range (y + 1),
          (if m ≤ x then a.choose (x - m) * b.choose (y - m) * (m + (d₁ + d₂)).choose m else 0) =
        ∑ m ∈ Finset.range (y + 1),
          (if m ≤ x ∧ m ≤ y then a.choose (x - m) * b.choose (y - m) * (m + (d₁ + d₂)).choose m
            else 0) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmy : m ≤ y := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      simp [hmy]
    rw [hcongr]
    refine Finset.sum_subset (fun m hm ↦ by
        rw [Finset.mem_range] at hm ⊢; omega) fun m hm hnot ↦ ?_
    rw [Finset.mem_range] at hm hnot
    have hny : ¬ m ≤ y := by omega
    simp [hny]
  rw [hext1]
  have hbij : ∑ m ∈ Finset.range (n + 1),
        (if m ≤ x ∧ m ≤ y then a.choose (x - m) * b.choose (y - m) * (m + (d₁ + d₂)).choose m
          else 0) =
      ∑ k ∈ Finset.range (n + 1),
        (if i ≤ k ∧ j ≤ k then a.choose (k - i) * b.choose (k - j) else 0) *
          (n + (d₁ + d₂) - k).choose (d₁ + d₂) := by
    refine Finset.sum_nbij' (fun m ↦ n - m) (fun k ↦ n - k)
      (fun m hm ↦ by rw [Finset.mem_range] at hm ⊢; omega)
      (fun k hk ↦ by rw [Finset.mem_range] at hk ⊢; omega)
      (fun m hm ↦ by rw [Finset.mem_range] at hm; omega)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; omega)
      fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hcond : (m ≤ x ∧ m ≤ y) ↔ (i ≤ n - m ∧ j ≤ n - m) := by omega
    by_cases h : m ≤ x ∧ m ≤ y
    · have h' : i ≤ n - m ∧ j ≤ n - m := hcond.mp h
      rw [ite_eq_left_iff.mpr fun hn' ↦ absurd h hn',
        ite_eq_left_iff.mpr fun hn' ↦ absurd h' hn',
        show x - m = n - m - i by omega, show y - m = n - m - j by omega,
        Nat.choose_symm_add, show m + (d₁ + d₂) = n + (d₁ + d₂) - (n - m) by omega]
    · have h' : ¬ (i ≤ n - m ∧ j ≤ n - m) := fun hc ↦ h (hcond.mpr hc)
      simp [h, h']
  rw [hbij]
  symm
  refine Finset.sum_subset (fun k hk ↦ by
      rw [Finset.mem_range] at hk ⊢; omega) fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hk hnot
  split_ifs with hik
  · rw [Nat.choose_eq_zero_of_lt (show a < k - i by omega), zero_mul, zero_mul]
  · rw [zero_mul]

/-- Product linearization identity for shifted binomial polynomials: for $i \le d_1$ and
$j \le d_2$, $\binom{t + d_1 - i}{d_1} \binom{t + d_2 - j}{d_2} = \sum_{k = 0}^{d_1 + d_2}
\binom{d_1 - i + j}{k - i} \binom{d_2 - j + i}{k - j} \binom{t + d_1 + d_2 - k}{d_1 + d_2}$. -/
theorem preHilbertPoly_mul_preHilbertPoly {d₁ d₂ i j : ℕ} (hi : i ≤ d₁) (hj : j ≤ d₂) :
    Polynomial.preHilbertPoly ℝ d₁ i * Polynomial.preHilbertPoly ℝ d₂ j =
      ∑ k ∈ Finset.range (d₁ + d₂ + 1),
        Polynomial.C (if i ≤ k ∧ j ≤ k then
          ((d₁ - i + j).choose (k - i) : ℝ) * ((d₂ - j + i).choose (k - j) : ℝ) else 0) *
        Polynomial.preHilbertPoly ℝ (d₁ + d₂) k := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine ((Set.Ici_infinite (d₁ + d₂)).image Nat.cast_injective.injOn).mono ?_
  rintro _ ⟨n, hn, rfl⟩
  rw [Set.mem_Ici] at hn
  rw [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_finsetSum,
    preHilbertPoly_eval_nat_eq_choose d₁ i n hi, preHilbertPoly_eval_nat_eq_choose d₂ j n hj]
  have hrhs : ∑ k ∈ Finset.range (d₁ + d₂ + 1),
        (Polynomial.C (if i ≤ k ∧ j ≤ k then
            ((d₁ - i + j).choose (k - i) : ℝ) * ((d₂ - j + i).choose (k - j) : ℝ) else 0) *
          Polynomial.preHilbertPoly ℝ (d₁ + d₂) k).eval (n : ℝ) =
      ∑ k ∈ Finset.range (d₁ + d₂ + 1),
        (if i ≤ k ∧ j ≤ k then
            ((d₁ - i + j).choose (k - i) : ℝ) * ((d₂ - j + i).choose (k - j) : ℝ) else 0) *
          ((n + (d₁ + d₂) - k).choose (d₁ + d₂) : ℝ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C,
      preHilbertPoly_eval_nat_eq_choose (d₁ + d₂) k n
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  rw [hrhs]
  have hnat := congrArg (Nat.cast (R := ℝ)) (choose_mul_choose_shifted_nat hi hj hn)
  push_cast at hnat
  refine hnat.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  split_ifs <;> simp

/-- Binomial expansion of the $k$-th coefficient of `WPolyAt (d₁ + d₂) (p * q)` in terms of the
coefficients of `WPolyAt d₁ p` and `WPolyAt d₂ q`. -/
theorem coeff_WPolyAt_mul_eq_sum {d₁ d₂ : ℕ} {p q : ℝ[X]}
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) {k : ℕ} (hk : k ≤ d₁ + d₂) :
    (WPolyAt (d₁ + d₂) (p * q)).coeff k =
      ∑ i ∈ Finset.range (d₁ + 1), ∑ j ∈ Finset.range (d₂ + 1),
        (WPolyAt d₁ p).coeff i * (WPolyAt d₂ q).coeff j *
          (if i ≤ k ∧ j ≤ k then
            ((d₁ - i + j).choose (k - i) : ℝ) * ((d₂ - j + i).choose (k - j) : ℝ)
          else 0) := by
  let a : ℕ → ℝ := fun i ↦ (WPolyAt d₁ p).coeff i
  let b : ℕ → ℝ := fun j ↦ (WPolyAt d₂ q).coeff j
  have hp_eq := eq_sum_WPolyAt_coeff_mul_preHilbertPoly hp
  have hq_eq := eq_sum_WPolyAt_coeff_mul_preHilbertPoly hq
  have hpq : p * q = ∑ m ∈ Finset.range (d₁ + d₂ + 1),
      Polynomial.C (∑ i ∈ Finset.range (d₁ + 1), ∑ j ∈ Finset.range (d₂ + 1),
        a i * b j * (if i ≤ m ∧ j ≤ m then
          ((d₁ - i + j).choose (m - i) : ℝ) * ((d₂ - j + i).choose (m - j) : ℝ) else 0)) *
      Polynomial.preHilbertPoly ℝ (d₁ + d₂) m := by
    conv_lhs => rw [hp_eq, hq_eq]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hprod : ∀ i ∈ Finset.range (d₁ + 1),
        (∑ j ∈ Finset.range (d₂ + 1),
          (Polynomial.C (a i) * Polynomial.preHilbertPoly ℝ d₁ i) *
            (Polynomial.C (b j) * Polynomial.preHilbertPoly ℝ d₂ j)) =
        ∑ m ∈ Finset.range (d₁ + d₂ + 1),
          ∑ j ∈ Finset.range (d₂ + 1),
            Polynomial.C (a i * b j * (if i ≤ m ∧ j ≤ m then
              ((d₁ - i + j).choose (m - i) : ℝ) * ((d₂ - j + i).choose (m - j) : ℝ) else 0)) *
            Polynomial.preHilbertPoly ℝ (d₁ + d₂) m := by
      intro i hi
      have hid : i ≤ d₁ := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [← Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjd : j ≤ d₂ := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hmul : (Polynomial.C (a i) * Polynomial.preHilbertPoly ℝ d₁ i) *
          (Polynomial.C (b j) * Polynomial.preHilbertPoly ℝ d₂ j) =
          Polynomial.C (a i * b j) *
            (Polynomial.preHilbertPoly ℝ d₁ i * Polynomial.preHilbertPoly ℝ d₂ j) := by
        rw [Polynomial.C_mul]; ring
      rw [hmul, preHilbertPoly_mul_preHilbertPoly hid hjd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← mul_assoc, ← Polynomial.C_mul]
    rw [Finset.sum_congr rfl hprod, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum]
    rw [Finset.sum_comm]
  rw [hpq, WPolyAt_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · rw [WPolyAt_C_mul, WPolyAt_preHilbertPoly (d₁ + d₂) k hk, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_self, mul_one]
  · intro m hm hmk
    rw [WPolyAt_C_mul,
      WPolyAt_preHilbertPoly (d₁ + d₂) m (Nat.le_of_lt_succ (Finset.mem_range.mp hm)),
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hmk, mul_zero]
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hmem

/-- Binomial expansion of the $k$-th coefficient of $\mathcal{W}(p q)$ for nonzero polynomials
$p, q \in \mathbb{R}[X]$. -/
theorem coeff_WPoly_mul_eq_sum {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) {k : ℕ}
    (hk : k ≤ p.natDegree + q.natDegree) :
    (WPoly (p * q)).coeff k =
      ∑ i ∈ Finset.range (p.natDegree + 1), ∑ j ∈ Finset.range (q.natDegree + 1),
        (WPoly p).coeff i * (WPoly q).coeff j *
          (if i ≤ k ∧ j ≤ k then
            ((p.natDegree - i + j).choose (k - i) : ℝ) *
              ((q.natDegree - j + i).choose (k - j) : ℝ)
          else 0) := by
  rw [WPoly_def, Polynomial.natDegree_mul hp hq, WPoly_def, WPoly_def]
  exact coeff_WPolyAt_mul_eq_sum le_rfl le_rfl hk

/-- Representation of the $k$-th coefficient of `WPolyAt (d₁ + d₂) (p * q)` via the binomial kernel
matrix $H^{d_1, d_2}$. -/
theorem coeff_WPolyAt_mul_eq_sum_HMatrix {d₁ d₂ : ℕ} {p q : ℝ[X]}
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) (k : Fin (d₁ + d₂ + 1)) :
    (WPolyAt (d₁ + d₂) (p * q)).coeff k.1 =
      ∑ i : Fin (d₂ + 1), ∑ j : Fin (d₁ + 1),
        HMatrix d₁ d₂ i j *
          zeroExtendFin (fun r : Fin (d₁ + 1) ↦ (WPolyAt d₁ p).coeff r.1)
            ((k.1 : ℤ) - (i.1 : ℤ)) *
          zeroExtendFin (fun s : Fin (d₂ + 1) ↦ (WPolyAt d₂ q).coeff s.1)
            ((k.1 : ℤ) - (j.1 : ℤ)) := by
  rw [coeff_WPolyAt_mul_eq_sum hp hq (Nat.le_of_lt_succ k.isLt)]
  let a : Fin (d₁ + 1) → ℝ := fun r ↦ (WPolyAt d₁ p).coeff r.1
  let b : Fin (d₂ + 1) → ℝ := fun s ↦ (WPolyAt d₂ q).coeff s.1
  let K := k.1
  let fL : ℕ × ℕ → ℝ := fun u ↦
    (WPolyAt d₁ p).coeff u.1 * (WPolyAt d₂ q).coeff u.2 *
      (if u.1 ≤ K ∧ u.2 ≤ K then
        ((d₁ - u.1 + u.2).choose (K - u.1) : ℝ) * ((d₂ - u.2 + u.1).choose (K - u.2) : ℝ)
      else 0)
  let fR : ℕ × ℕ → ℝ := fun v ↦
    (((d₁ + v.1 - v.2).choose v.1 : ℝ) * ((d₂ + v.2 - v.1).choose v.2 : ℝ)) *
      zeroExtendFin a ((K : ℤ) - (v.1 : ℤ)) *
      zeroExtendFin b ((K : ℤ) - (v.2 : ℤ))
  have hLHS : (∑ i ∈ Finset.range (d₁ + 1), ∑ j ∈ Finset.range (d₂ + 1), fL (i, j)) =
      ∑ u ∈ (Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1)).filter
        (fun u ↦ u.1 ≤ K ∧ u.2 ≤ K ∧ K - u.1 ≤ d₂ ∧ K - u.2 ≤ d₁), fL u := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot ↦ ?_
    simp only [Finset.mem_product, Finset.mem_range] at hu
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hnot
    dsimp only [fL]
    by_cases hle : u.1 ≤ K ∧ u.2 ≤ K
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      by_cases h1 : K - u.1 ≤ d₂
      · have h2 : d₁ < K - u.2 := by omega
        rw [Nat.choose_eq_zero_of_lt (show d₁ - u.1 + u.2 < K - u.1 by omega)]
        simp
      · rw [Nat.choose_eq_zero_of_lt (show d₂ - u.2 + u.1 < K - u.2 by omega)]
        simp
    · simp [hle]
  have hRHS : (∑ i : Fin (d₂ + 1), ∑ j : Fin (d₁ + 1),
        HMatrix d₁ d₂ i j * zeroExtendFin a ((K : ℤ) - (i.1 : ℤ)) *
          zeroExtendFin b ((K : ℤ) - (j.1 : ℤ))) =
      ∑ v ∈ (Finset.range (d₂ + 1) ×ˢ Finset.range (d₁ + 1)).filter
        (fun v ↦ v.1 ≤ K ∧ v.2 ≤ K ∧ K - v.1 ≤ d₁ ∧ K - v.2 ≤ d₂), fR v := by
    have hrange : (∑ i : Fin (d₂ + 1), ∑ j : Fin (d₁ + 1),
          HMatrix d₁ d₂ i j * zeroExtendFin a ((K : ℤ) - (i.1 : ℤ)) *
            zeroExtendFin b ((K : ℤ) - (j.1 : ℤ))) =
        ∑ i ∈ Finset.range (d₂ + 1), ∑ j ∈ Finset.range (d₁ + 1), fR (i, j) := by
      simp only [HMatrix_apply]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Fin.sum_univ_eq_sum_range]
    rw [hrange, ← Finset.sum_product']
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnot ↦ ?_
    simp only [Finset.mem_product, Finset.mem_range] at hv
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hnot
    dsimp only [fR]
    by_cases hv1 : v.1 ≤ K
    · by_cases hv1' : K - v.1 ≤ d₁
      · by_cases hv2 : v.2 ≤ K
        · have hv2' : d₂ < K - v.2 := by omega
          rw [zeroExtendFin_of_le b (show ((d₂ + 1 : ℕ) : ℤ) ≤ (K : ℤ) - (v.2 : ℤ) by omega),
            mul_zero]
        · rw [zeroExtendFin_of_neg b (show (K : ℤ) - (v.2 : ℤ) < 0 by omega), mul_zero]
      · rw [zeroExtendFin_of_le a (show ((d₁ + 1 : ℕ) : ℤ) ≤ (K : ℤ) - (v.1 : ℤ) by omega),
          mul_zero, zero_mul]
    · rw [zeroExtendFin_of_neg a (show (K : ℤ) - (v.1 : ℤ) < 0 by omega), mul_zero, zero_mul]
  change (∑ i ∈ Finset.range (d₁ + 1), ∑ j ∈ Finset.range (d₂ + 1), fL (i, j)) = _
  rw [hLHS, hRHS]
  refine Finset.sum_nbij' (fun u ↦ (K - u.1, K - u.2)) (fun v ↦ (K - v.1, K - v.2))
    (fun u hu ↦ by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hu ⊢
                   omega)
    (fun v hv ↦ by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hv ⊢
                   omega)
    (fun u hu ↦ by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hu
                   ext <;> dsimp <;> omega)
    (fun v hv ↦ by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hv
                   ext <;> dsimp <;> omega)
    fun u hu ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hu
  dsimp only [fL, fR]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hu.2.1, hu.2.2.1⟩ h,
    show ((K : ℤ) - ((K - u.1 : ℕ) : ℤ)) = (u.1 : ℤ) by omega,
    show ((K : ℤ) - ((K - u.2 : ℕ) : ℤ)) = (u.2 : ℤ) by omega,
    zeroExtendFin_natCast a hu.1.1, zeroExtendFin_natCast b hu.1.2,
    show d₁ + (K - u.1) - (K - u.2) = d₁ - u.1 + u.2 by omega,
    show d₂ + (K - u.2) - (K - u.1) = d₂ - u.2 + u.1 by omega]
  dsimp only [a, b]
  ring

/-- Representation of the $k$-th coefficient of $\mathcal{W}(p q)$ for nonzero polynomials
$p, q \in \mathbb{R}[X]$ via the binomial kernel matrix $H^{\deg p, \deg q}$. -/
theorem coeff_WPoly_mul_eq_sum_HMatrix {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (k : Fin (p.natDegree + q.natDegree + 1)) :
    (WPoly (p * q)).coeff k.1 =
      ∑ i : Fin (q.natDegree + 1), ∑ j : Fin (p.natDegree + 1),
        HMatrix p.natDegree q.natDegree i j *
          zeroExtendFin (fun r : Fin (p.natDegree + 1) ↦ (WPoly p).coeff r.1)
            ((k.1 : ℤ) - (i.1 : ℤ)) *
          zeroExtendFin (fun s : Fin (q.natDegree + 1) ↦ (WPoly q).coeff s.1)
            ((k.1 : ℤ) - (j.1 : ℤ)) := by
  rw [WPoly_def, Polynomial.natDegree_mul hp hq, WPoly_def, WPoly_def]
  exact coeff_WPolyAt_mul_eq_sum_HMatrix le_rfl le_rfl k

/-- Entrywise expansion of the bilinear matrix product $T_a H^{d_1, d_2} T_b^{\mathsf{T}}$. -/
theorem toeplitzMat_mul_HMatrix_mul_transpose_apply {m n d₁ d₂ m₁ m₂ : ℕ}
    (a : Fin m₁ → ℝ) (b : Fin m₂ → ℝ) (r : Fin m) (s : Fin n) :
    (toeplitzMat m (d₂ + 1) a * HMatrix d₁ d₂ * (toeplitzMat n (d₁ + 1) b)ᵀ) r s =
      ∑ i : Fin (d₂ + 1), ∑ j : Fin (d₁ + 1),
        HMatrix d₁ d₂ i j * zeroExtendFin a ((r.1 : ℤ) - (i.1 : ℤ)) *
          zeroExtendFin b ((s.1 : ℤ) - (j.1 : ℤ)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, toeplitzMat_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Identification of the $k$-th coefficient of $\mathcal{W}(p q)$ with the $k$-th diagonal entry
of $T_a H^{\deg p, \deg q} T_b^{\mathsf{T}}$. -/
theorem coeff_WPoly_mul_eq_diag_toeplitz_HMatrix {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (k : Fin (p.natDegree + q.natDegree + 1)) :
    (WPoly (p * q)).coeff k.1 =
      (toeplitzMat (p.natDegree + q.natDegree + 1) (q.natDegree + 1)
          (fun r : Fin (p.natDegree + 1) ↦ (WPoly p).coeff r.1) *
        HMatrix p.natDegree q.natDegree *
        (toeplitzMat (p.natDegree + q.natDegree + 1) (p.natDegree + 1)
          (fun s : Fin (q.natDegree + 1) ↦ (WPoly q).coeff s.1))ᵀ) k k := by
  rw [coeff_WPoly_mul_eq_sum_HMatrix hp hq k, toeplitzMat_mul_HMatrix_mul_transpose_apply]

/-! ### 3. Toeplitz $\mathrm{TP}_2$ characterization of LC-NIZ sequences -/

private lemma zeroExtendFin_shift_mul_le {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {d : ℕ} {w : Fin d → R} (hw : IsLCNIZFin w)
    {x y : ℤ} (hxy : x ≤ y) :
    ∀ t : ℕ, zeroExtendFin w (x - t) * zeroExtendFin w (y + t) ≤
      zeroExtendFin w x * zeroExtendFin w y
  | 0 => by simp
  | t + 1 => by
    have hstep := hw.2.2.zeroExtendFin_mul_le hw.1 hw.2.1
      (show x - (t : ℤ) ≤ y + (t : ℤ) by omega)
    rw [show (x - (t : ℤ)) - 1 = x - ((t + 1 : ℕ) : ℤ) by omega,
      show (y + (t : ℤ)) + 1 = y + ((t + 1 : ℕ) : ℤ) by omega] at hstep
    exact hstep.trans (zeroExtendFin_shift_mul_le hw hxy t)

/-- If $w$ is LC-NIZ, then every finite Toeplitz matrix $[w_{i - j}]_{i, j}$ associated to $w$ is
totally nonnegative of order $2$ ($\mathrm{TP}_2$). -/
theorem IsLCNIZFin.toeplitzMat_isTotallyNonnegOfOrder_two {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (m n : ℕ) {d : ℕ} {w : Fin d → R} (hw : IsLCNIZFin w) :
    (toeplitzMat m n w).IsTotallyNonnegOfOrder 2 := by
  intro k hk rows cols hrows hcols
  interval_cases k
  · simp [Matrix.det_isEmpty]
  · rw [Matrix.det_fin_one]
    exact zeroExtendFin_nonneg hw.1 _
  · rw [Matrix.det_fin_two, sub_nonneg]
    simp only [Matrix.submatrix_apply, toeplitzMat_apply]
    have hr : ((rows 0).1 : ℤ) < ((rows 1).1 : ℤ) :=
      Int.ofNat_lt.mpr (hrows (show (0 : Fin 2) < 1 by decide))
    have hc : ((cols 0).1 : ℤ) < ((cols 1).1 : ℤ) :=
      Int.ofNat_lt.mpr (hcols (show (0 : Fin 2) < 1 by decide))
    let u : ℤ := ((rows 0).1 : ℤ) - ((cols 0).1 : ℤ)
    let v : ℤ := ((rows 1).1 : ℤ) - ((cols 1).1 : ℤ)
    let p : ℤ := ((rows 0).1 : ℤ) - ((cols 1).1 : ℤ)
    let q : ℤ := ((rows 1).1 : ℤ) - ((cols 0).1 : ℤ)
    change zeroExtendFin w p * zeroExtendFin w q ≤ zeroExtendFin w u * zeroExtendFin w v
    rcases le_total u v with huv | hvu
    · obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ u - p by dsimp [u, p]; omega)
      have hp : p = u - (t : ℤ) := by omega
      have hq : q = v + (t : ℤ) := by dsimp [u, v, p, q] at ht ⊢; omega
      rw [hp, hq]
      exact zeroExtendFin_shift_mul_le hw huv t
    · obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ v - p by dsimp [v, p]; omega)
      have hp : p = v - (t : ℤ) := by omega
      have hq : q = u + (t : ℤ) := by dsimp [u, v, p, q] at ht ⊢; omega
      rw [hp, hq, mul_comm (zeroExtendFin w u)]
      exact zeroExtendFin_shift_mul_le hw hvu t

/-- A finite sequence $w : \mathrm{Fin}\, d \to R$ is LC-NIZ if and only if its $d \times d$
Toeplitz matrix is totally nonnegative of order $2$ ($\mathrm{TP}_2$). -/
theorem toeplitzMat_square_isTotallyNonnegOfOrder_two_iff {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {d : ℕ} {w : Fin d → R} :
    (toeplitzMat d d w).IsTotallyNonnegOfOrder 2 ↔ IsLCNIZFin w := by
  refine ⟨fun hT ↦ ⟨fun i ↦ ?_, fun i j k hij hjk hwi hwk ↦ ?_, fun k hk ↦ ?_⟩,
    fun hw ↦ hw.toeplitzMat_isTotallyNonnegOfOrder_two d d⟩
  · have hnn := hT.entry_nonneg (by decide : 1 ≤ 2) i ⟨0, Nat.zero_lt_of_lt i.isLt⟩
    simpa [toeplitzMat_apply] using hnn
  · rcases eq_or_lt_of_le hij with rfl | hij_lt
    · exact hwi
    · rcases eq_or_lt_of_le hjk with rfl | hjk_lt
      · exact hwk
      · have hij' : i.1 < j.1 := hij_lt
        have hjk' : j.1 < k.1 := hjk_lt
        let c₀ : Fin d := ⟨0, by omega⟩
        let c₁ : Fin d := ⟨j.1 - i.1, by omega⟩
        have hc : c₀ < c₁ := by change 0 < j.1 - i.1; omega
        have hminor := hT.pairMinor_nonneg le_rfl hjk_lt hc
        have he1 : toeplitzMat d d w j c₁ = w i := by
          rw [toeplitzMat_apply, show (j.1 : ℤ) - (c₁.1 : ℤ) = (i.1 : ℤ) by dsimp [c₁]; omega,
            zeroExtendFin_natCast w i.isLt]
        have he2 : toeplitzMat d d w k c₀ = w k := by
          rw [toeplitzMat_apply, show (k.1 : ℤ) - (c₀.1 : ℤ) = (k.1 : ℤ) by dsimp [c₀]; omega,
            zeroExtendFin_natCast w k.isLt]
        have he3 : toeplitzMat d d w j c₀ = w j := by
          rw [toeplitzMat_apply, show (j.1 : ℤ) - (c₀.1 : ℤ) = (j.1 : ℤ) by dsimp [c₀]; omega,
            zeroExtendFin_natCast w j.isLt]
        rw [he1, he2, he3] at hminor
        exact pos_of_mul_pos_left ((mul_pos hwi hwk).trans_le hminor)
          (hT.entry_nonneg (by decide : 1 ≤ 2) k c₁)
  · let r₀ : Fin d := ⟨k + 1, by omega⟩
    let r₁ : Fin d := ⟨k + 2, hk⟩
    let c₀ : Fin d := ⟨0, by omega⟩
    let c₁ : Fin d := ⟨1, by omega⟩
    have hminor := hT.pairMinor_nonneg le_rfl (show r₀ < r₁ by change k + 1 < k + 2; omega)
      (show c₀ < c₁ by change 0 < 1; omega)
    have he1 : toeplitzMat d d w r₀ c₁ = w ⟨k, by omega⟩ := by
      rw [toeplitzMat_apply, show (r₀.1 : ℤ) - (c₁.1 : ℤ) = (k : ℤ) by dsimp [r₀, c₁]; omega,
        zeroExtendFin_natCast w (by omega)]
    have he2 : toeplitzMat d d w r₁ c₀ = w ⟨k + 2, hk⟩ := by
      rw [toeplitzMat_apply, show (r₁.1 : ℤ) - (c₀.1 : ℤ) = ((k + 2 : ℕ) : ℤ) by
        dsimp [r₁, c₀]; omega, zeroExtendFin_natCast w hk]
    have he3 : toeplitzMat d d w r₀ c₀ = w ⟨k + 1, by omega⟩ := by
      rw [toeplitzMat_apply, show (r₀.1 : ℤ) - (c₀.1 : ℤ) = ((k + 1 : ℕ) : ℤ) by
        dsimp [r₀, c₀]; omega, zeroExtendFin_natCast w (by omega)]
    have he4 : toeplitzMat d d w r₁ c₁ = w ⟨k + 1, by omega⟩ := by
      rw [toeplitzMat_apply, show (r₁.1 : ℤ) - (c₁.1 : ℤ) = ((k + 1 : ℕ) : ℤ) by
        dsimp [r₁, c₁]; omega, zeroExtendFin_natCast w (by omega)]
    rw [he1, he2, he3, he4, ← sq] at hminor
    exact hminor

/-! ### 4. Composition closure for $\mathrm{TP}_2$, $\mathrm{RR}_2$, and LC-NIZ convolution -/

/-- The product of two $\mathrm{TP}_2$ matrices is $\mathrm{TP}_2$. -/
theorem isTotallyNonnegOfOrder_two_mul {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {p : ℕ}
    {A : Matrix ι (Fin p) R} {B : Matrix (Fin p) κ R}
    (hA : A.IsTotallyNonnegOfOrder 2) (hB : B.IsTotallyNonnegOfOrder 2) :
    (A * B).IsTotallyNonnegOfOrder 2 :=
  hA.mul hB

/-- Left-multiplying an $\mathrm{RR}_2$ matrix by a $\mathrm{TP}_2$ matrix yields an $\mathrm{RR}_2$
matrix. -/
theorem isTotallyNonnegOfOrder_two_mul_rr2 {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {p : ℕ}
    {A : Matrix ι (Fin p) R} {B : Matrix (Fin p) κ R}
    (hA : A.IsTotallyNonnegOfOrder 2) (hB : B.IsSignRegularOfOrderWith 2 rr2Sign) :
    (A * B).IsSignRegularOfOrderWith 2 rr2Sign :=
  hA.mul_isSignRegularOfOrderWith hB

/-- Right-multiplying an $\mathrm{RR}_2$ matrix by a $\mathrm{TP}_2$ matrix yields an
$\mathrm{RR}_2$ matrix. -/
theorem rr2_mul_isTotallyNonnegOfOrder_two {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {p : ℕ}
    {A : Matrix ι (Fin p) R} {B : Matrix (Fin p) κ R}
    (hA : A.IsSignRegularOfOrderWith 2 rr2Sign) (hB : B.IsTotallyNonnegOfOrder 2) :
    (A * B).IsSignRegularOfOrderWith 2 rr2Sign :=
  hA.mul_isTotallyNonnegOfOrder hB

private lemma polyOfFin_hasLogConcaveCoeffsAt {R : Type*} [CommRing R] [Preorder R] {d : ℕ}
    {w : Fin (d + 1) → R} (hw : IsLCNIZFin w) :
    (∑ i : Fin (d + 1), Polynomial.C (w i) * Polynomial.X ^ i.1).HasLogConcaveCoeffsAt d := by
  let p : R[X] := ∑ i : Fin (d + 1), Polynomial.C (w i) * Polynomial.X ^ i.1
  have hcoeff : ∀ i : Fin (d + 1), p.coeff i.1 = w i := fun i ↦ by
    dsimp only [p]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro j _ hji
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr fun h : i.1 = j.1 ↦ absurd (Fin.ext h.symm) hji, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hdeg : p.degree ≤ d := by
    refine Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr ?_)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_X_pow_le i.1).trans (Nat.le_of_lt_succ i.isLt))
  rw [hasLogConcaveCoeffsAt_iff_isLCNIZFin]
  refine ⟨hdeg, ?_⟩
  have hfun : (fun i : Fin (d + 1) ↦ p.coeff i.1) = w := funext hcoeff
  rwa [hfun]

/-- Cauchy convolution of two finite LC-NIZ sequences over a linearly ordered commutative ring is
LC-NIZ. -/
theorem convolve_isLCNIZFin {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {d₁ d₂ : ℕ} {a : Fin (d₁ + 1) → R} {b : Fin (d₂ + 1) → R}
    (ha : IsLCNIZFin a) (hb : IsLCNIZFin b) :
    IsLCNIZFin (fun k : Fin (d₁ + d₂ + 1) ↦
      ∑ i : Fin (d₁ + 1), a i * zeroExtendFin b ((k.1 : ℤ) - (i.1 : ℤ))) := by
  let p : R[X] := ∑ i : Fin (d₁ + 1), Polynomial.C (a i) * Polynomial.X ^ i.1
  let q : R[X] := ∑ j : Fin (d₂ + 1), Polynomial.C (b j) * Polynomial.X ^ j.1
  have hpq := (polyOfFin_hasLogConcaveCoeffsAt ha).mul (polyOfFin_hasLogConcaveCoeffsAt hb)
  have hlc := (hasLogConcaveCoeffsAt_iff_isLCNIZFin.mp hpq).2
  have heq : (fun k : Fin (d₁ + d₂ + 1) ↦ (p * q).coeff k.1) =
      fun k : Fin (d₁ + d₂ + 1) ↦
        ∑ i : Fin (d₁ + 1), a i * zeroExtendFin b ((k.1 : ℤ) - (i.1 : ℤ)) := by
    ext k
    have hexpand : p * q = ∑ i : Fin (d₁ + 1), ∑ j : Fin (d₂ + 1),
        Polynomial.C (a i * b j) * Polynomial.X ^ (i.1 + j.1) := by
      dsimp only [p, q]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.C_mul, pow_add]
      ring
    rw [hexpand, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.finsetSum_coeff]
    by_cases hik : i.1 ≤ k.1
    · by_cases hkd : k.1 - i.1 < d₂ + 1
      · let j₀ : Fin (d₂ + 1) := ⟨k.1 - i.1, hkd⟩
        rw [Finset.sum_eq_single j₀]
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_left_iff.mpr fun h ↦ absurd (show k.1 = i.1 + j₀.1 by dsimp [j₀]; omega) h,
            mul_one, show ((k.1 : ℤ) - (i.1 : ℤ)) = (j₀.1 : ℤ) by dsimp [j₀]; omega,
            zeroExtendFin_natCast b hkd]
        · intro j _ hjj₀
          have hne : k.1 ≠ i.1 + j.1 := fun h ↦ hjj₀ (Fin.ext (by dsimp [j₀]; omega))
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
        · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
      · rw [zeroExtendFin_of_le b (show ((d₂ + 1 : ℕ) : ℤ) ≤ (k.1 : ℤ) - (i.1 : ℤ) by omega),
          mul_zero]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : k.1 ≠ i.1 + j.1 := by have := j.isLt; omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
    · rw [zeroExtendFin_of_neg b (show (k.1 : ℤ) - (i.1 : ℤ) < 0 by omega), mul_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : k.1 ≠ i.1 + j.1 := by omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
  rwa [heq] at hlc

/-- Multiplying the rectangular Toeplitz matrix `toeplitzMat (d₁ + d₂ + 1) (d₂ + 1) a` of an
LC-NIZ sequence $a$ by an LC-NIZ vector $b$ yields an LC-NIZ vector. -/
theorem toeplitzMat_mulVec_isLCNIZFin {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {d₁ d₂ : ℕ} {a : Fin (d₁ + 1) → R} {b : Fin (d₂ + 1) → R}
    (ha : IsLCNIZFin a) (hb : IsLCNIZFin b) :
    IsLCNIZFin (toeplitzMat (d₁ + d₂ + 1) (d₂ + 1) a *ᵥ b) := by
  have hconv := convolve_isLCNIZFin hb ha
  let e : Fin (d₁ + d₂ + 1) → Fin (d₂ + d₁ + 1) :=
    Fin.cast (show d₁ + d₂ + 1 = d₂ + d₁ + 1 by omega)
  have hsub : IsLCNIZFin (fun k : Fin (d₁ + d₂ + 1) ↦
      ∑ j : Fin (d₂ + 1), b j * zeroExtendFin a (((e k).1 : ℤ) - (j.1 : ℤ))) := by
    refine ⟨fun k ↦ hconv.1 (e k), fun i j k hij hjk hi hk ↦
      hconv.2.1 (show (e i).1 ≤ (e j).1 from hij) (show (e j).1 ≤ (e k).1 from hjk) hi hk,
      fun k hk ↦ ?_⟩
    simpa [e] using hconv.2.2 k (by omega)
  have heq : (fun k : Fin (d₁ + d₂ + 1) ↦
      ∑ j : Fin (d₂ + 1), b j * zeroExtendFin a (((e k).1 : ℤ) - (j.1 : ℤ))) =
      toeplitzMat (d₁ + d₂ + 1) (d₂ + 1) a *ᵥ b := by
    ext k
    simp only [Matrix.mulVec, dotProduct, toeplitzMat_apply, e, Fin.val_cast]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rwa [heq] at hsub

/-! ### 5. Reverse regularity of order two for the binomial kernel $H^{d_1, d_2}$ -/

private lemma choose_add_mul_lt_step_both (a b' : ℕ) :
    (a + (b' + 1)).choose a * (a + 1 + b').choose (a + 1) <
      (a + b').choose a * (a + 1 + (b' + 1)).choose (a + 1) := by
  let n := a + b'
  rw [show a + (b' + 1) = n + 1 by omega, show a + 1 + b' = n + 1 by omega,
    show a + 1 + (b' + 1) = n + 2 by omega]
  change (n + 1).choose a * (n + 1).choose (a + 1) < n.choose a * (n + 2).choose (a + 1)
  refine Nat.lt_of_mul_lt_mul_right (a := a + 1) ?_
  have h1 := (Nat.add_one_mul_choose_eq n a).symm
  have h2 := (Nat.add_one_mul_choose_eq (n + 1) a).symm
  have hpos : 0 < n.choose a * (n + 1).choose a :=
    Nat.mul_pos (Nat.choose_pos (Nat.le_add_right a b'))
      (Nat.choose_pos (Nat.le_succ_of_le (Nat.le_add_right a b')))
  calc
    (n + 1).choose a * (n + 1).choose (a + 1) * (a + 1)
      = (n + 1).choose a * ((n + 1).choose (a + 1) * (a + 1)) := by ring
    _ = (n + 1).choose a * ((n + 1) * n.choose a) := by rw [h1]
    _ = (n + 1) * (n.choose a * (n + 1).choose a) := by ring
    _ < (n + 2) * (n.choose a * (n + 1).choose a) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (n + 1)) hpos
    _ = n.choose a * ((n + 2) * (n + 1).choose a) := by ring
    _ = n.choose a * ((n + 2).choose (a + 1) * (a + 1)) := by rw [← h2]
    _ = n.choose a * (n + 2).choose (a + 1) * (a + 1) := by ring

private lemma choose_add_mul_lt_step_left (a : ℕ) {b' b : ℕ} (hb : b' < b) :
    (a + b).choose a * (a + 1 + b').choose (a + 1) <
      (a + b').choose a * (a + 1 + b).choose (a + 1) := by
  have hle : b' + 1 ≤ b := hb
  clear hb
  induction b, hle using Nat.le_induction with
  | base => exact choose_add_mul_lt_step_both a b'
  | succ m hm ih =>
    have hstep := choose_add_mul_lt_step_both a m
    refine Nat.lt_of_mul_lt_mul_right (a := (a + m).choose a * (a + 1 + m).choose (a + 1)) ?_
    calc
      (a + (m + 1)).choose a * (a + 1 + b').choose (a + 1) *
          ((a + m).choose a * (a + 1 + m).choose (a + 1))
        = ((a + m).choose a * (a + 1 + b').choose (a + 1)) *
            ((a + (m + 1)).choose a * (a + 1 + m).choose (a + 1)) := by ring
      _ < ((a + b').choose a * (a + 1 + m).choose (a + 1)) *
            ((a + m).choose a * (a + 1 + (m + 1)).choose (a + 1)) :=
        Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt ih) hstep
          (Nat.mul_pos (Nat.choose_pos (Nat.le_add_right a b'))
            (Nat.choose_pos (Nat.le_add_right (a + 1) m)))
      _ = (a + b').choose a * (a + 1 + (m + 1)).choose (a + 1) *
            ((a + m).choose a * (a + 1 + m).choose (a + 1)) := by ring

private lemma choose_add_mul_lt {a a' b' b : ℕ} (ha : a < a') (hb : b' < b) :
    (a + b).choose a * (a' + b').choose a' < (a + b').choose a * (a' + b).choose a' := by
  have hle : a + 1 ≤ a' := ha
  clear ha
  induction a', hle using Nat.le_induction with
  | base => exact choose_add_mul_lt_step_left a hb
  | succ m hm ih =>
    have hstep := choose_add_mul_lt_step_left m hb
    refine Nat.lt_of_mul_lt_mul_right (a := (m + b').choose m * (m + b).choose m) ?_
    calc
      (a + b).choose a * (m + 1 + b').choose (m + 1) * ((m + b').choose m * (m + b).choose m)
        = ((a + b).choose a * (m + b').choose m) *
            ((m + b).choose m * (m + 1 + b').choose (m + 1)) := by ring
      _ < ((a + b').choose a * (m + b).choose m) *
            ((m + b').choose m * (m + 1 + b).choose (m + 1)) :=
        Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt ih) hstep
          (Nat.mul_pos (Nat.choose_pos (Nat.le_add_right a b'))
            (Nat.choose_pos (Nat.le_add_right m b)))
      _ = (a + b').choose a * (m + 1 + b).choose (m + 1) *
            ((m + b').choose m * (m + b).choose m) := by ring

/-- The binomial kernel matrix $H^{d_1, d_2}$ is strictly sign-regular of order $2$ with sign
pattern `rr2Sign` (strictly positive entries and strictly negative $2 \times 2$ minors). -/
theorem HMatrix_isStrictlySignRegularOfOrderWith_two (d₁ d₂ : ℕ) :
    (HMatrix d₁ d₂).IsStrictlySignRegularOfOrderWith 2 rr2Sign := by
  intro r hr1 hr2 rows cols hrows hcols
  interval_cases r
  · rw [rr2Sign_one, Matrix.det_fin_one]
    simpa using HMatrix_pos d₁ d₂ (rows 0) (cols 0)
  · rw [rr2Sign_two, Matrix.det_fin_two]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_sub,
      sub_pos, Matrix.submatrix_apply, HMatrix_apply]
    let i₁ := rows 0
    let i₂ := rows 1
    let j₁ := cols 0
    let j₂ := cols 1
    have hi : i₁.1 < i₂.1 := hrows (show (0 : Fin 2) < 1 by decide)
    have hj : j₁.1 < j₂.1 := hcols (show (0 : Fin 2) < 1 by decide)
    have hi2_le : i₂.1 ≤ d₂ := Nat.le_of_lt_succ i₂.isLt
    have hj2_le : j₂.1 ≤ d₁ := Nat.le_of_lt_succ j₂.isLt
    have hfac1 : (d₁ + i₁.1 - j₁.1).choose i₁.1 * (d₁ + i₂.1 - j₂.1).choose i₂.1 <
        (d₁ + i₁.1 - j₂.1).choose i₁.1 * (d₁ + i₂.1 - j₁.1).choose i₂.1 := by
      have h := choose_add_mul_lt hi (show d₁ - j₂.1 < d₁ - j₁.1 by omega)
      rwa [show i₁.1 + (d₁ - j₁.1) = d₁ + i₁.1 - j₁.1 by omega,
        show i₂.1 + (d₁ - j₂.1) = d₁ + i₂.1 - j₂.1 by omega,
        show i₁.1 + (d₁ - j₂.1) = d₁ + i₁.1 - j₂.1 by omega,
        show i₂.1 + (d₁ - j₁.1) = d₁ + i₂.1 - j₁.1 by omega] at h
    have hfac2 : (d₂ + j₁.1 - i₁.1).choose j₁.1 * (d₂ + j₂.1 - i₂.1).choose j₂.1 <
        (d₂ + j₁.1 - i₂.1).choose j₁.1 * (d₂ + j₂.1 - i₁.1).choose j₂.1 := by
      have h := choose_add_mul_lt hj (show d₂ - i₂.1 < d₂ - i₁.1 by omega)
      rwa [show j₁.1 + (d₂ - i₁.1) = d₂ + j₁.1 - i₁.1 by omega,
        show j₂.1 + (d₂ - i₂.1) = d₂ + j₂.1 - i₂.1 by omega,
        show j₁.1 + (d₂ - i₂.1) = d₂ + j₁.1 - i₂.1 by omega,
        show j₂.1 + (d₂ - i₁.1) = d₂ + j₂.1 - i₁.1 by omega] at h
    have hprod_nat :
        ((d₁ + i₁.1 - j₁.1).choose i₁.1 * (d₁ + i₂.1 - j₂.1).choose i₂.1) *
          ((d₂ + j₁.1 - i₁.1).choose j₁.1 * (d₂ + j₂.1 - i₂.1).choose j₂.1) <
        ((d₁ + i₁.1 - j₂.1).choose i₁.1 * (d₁ + i₂.1 - j₁.1).choose i₂.1) *
          ((d₂ + j₁.1 - i₂.1).choose j₁.1 * (d₂ + j₂.1 - i₁.1).choose j₂.1) :=
      Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt hfac1) hfac2
        (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
    have hprod_real :
        (((d₁ + i₁.1 - j₁.1).choose i₁.1 : ℝ) * ((d₁ + i₂.1 - j₂.1).choose i₂.1 : ℝ)) *
          (((d₂ + j₁.1 - i₁.1).choose j₁.1 : ℝ) * ((d₂ + j₂.1 - i₂.1).choose j₂.1 : ℝ)) <
        (((d₁ + i₁.1 - j₂.1).choose i₁.1 : ℝ) * ((d₁ + i₂.1 - j₁.1).choose i₂.1 : ℝ)) *
          (((d₂ + j₁.1 - i₂.1).choose j₁.1 : ℝ) * ((d₂ + j₂.1 - i₁.1).choose j₂.1 : ℝ)) := by
      exact_mod_cast hprod_nat
    change ((d₁ + i₁.1 - j₁.1).choose i₁.1 : ℝ) * ((d₂ + j₁.1 - i₁.1).choose j₁.1 : ℝ) *
        (((d₁ + i₂.1 - j₂.1).choose i₂.1 : ℝ) * ((d₂ + j₂.1 - i₂.1).choose j₂.1 : ℝ)) <
      ((d₁ + i₁.1 - j₂.1).choose i₁.1 : ℝ) * ((d₂ + j₂.1 - i₁.1).choose j₂.1 : ℝ) *
        (((d₁ + i₂.1 - j₁.1).choose i₂.1 : ℝ) * ((d₂ + j₁.1 - i₂.1).choose j₁.1 : ℝ))
    linarith

/-- The binomial kernel matrix $H^{d_1, d_2}$ is reverse regular of order $2$ ($\mathrm{RR}_2$). -/
theorem HMatrix_isSignRegularOfOrderWith_two (d₁ d₂ : ℕ) :
    (HMatrix d₁ d₂).IsSignRegularOfOrderWith 2 rr2Sign :=
  (HMatrix_isStrictlySignRegularOfOrderWith_two d₁ d₂).isSignRegularOfOrderWith

/-! ### 6. Diagonal LC-NIZ criterion for $\mathrm{RR}_2$ matrices -/

private lemma rr2_entry_nonneg {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ]
    [CommRing R] [PartialOrder R] {A : Matrix ι κ R}
    (hA : A.IsSignRegularOfOrderWith 2 rr2Sign) (i : ι) (j : κ) :
    0 ≤ A i j := by
  simpa [rr2Sign_one] using hA.entry_sign (by decide : 1 ≤ 2) i j

private lemma rr2_pairMinor_le {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {A : Matrix ι κ R}
    (hA : A.IsSignRegularOfOrderWith 2 rr2Sign) {i₁ i₂ : ι} {j₁ j₂ : κ}
    (hi : i₁ < i₂) (hj : j₁ < j₂) :
    A i₁ j₁ * A i₂ j₂ ≤ A i₁ j₂ * A i₂ j₁ := by
  have hrow : StrictMono (fun u : Fin 2 ↦ if u = 0 then i₁ else i₂) := fun u v huv ↦ by
    fin_cases u <;> fin_cases v <;> simp_all
  have hcol : StrictMono (fun u : Fin 2 ↦ if u = 0 then j₁ else j₂) := fun u v huv ↦ by
    fin_cases u <;> fin_cases v <;> simp_all
  have h2 := hA (r := 2) (by decide) le_rfl hrow hcol
  rw [rr2Sign_two, Matrix.det_fin_two] at h2
  simpa [sub_nonneg] using h2

/-- If a square $\mathrm{RR}_2$ matrix $C$ has log-concave rows, log-concave columns, and an
internal-zero-free diagonal, then its diagonal sequence $(C_{k, k})_k$ is LC-NIZ. -/
theorem diagonal_isLCNIZFin_of_rr2 {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {C : Matrix (Fin n) (Fin n) R}
    (hRR : C.IsSignRegularOfOrderWith 2 rr2Sign)
    (hrow : ∀ i, IsLogConcaveFin (fun j ↦ C i j))
    (hcol : ∀ j, IsLogConcaveFin (fun i ↦ C i j))
    (hnoz : HasNoInternalZerosFin (fun k ↦ C k k)) :
    IsLCNIZFin (fun k ↦ C k k) := by
  have hnn : ∀ i j, 0 ≤ C i j := rr2_entry_nonneg hRR
  refine ⟨fun k ↦ hnn k k, hnoz, fun m hm ↦ ?_⟩
  let k₀ : Fin n := ⟨m, by omega⟩
  let k₁ : Fin n := ⟨m + 1, by omega⟩
  let k₂ : Fin n := ⟨m + 2, hm⟩
  change C k₀ k₀ * C k₂ k₂ ≤ C k₁ k₁ ^ 2
  rcases eq_or_lt_of_le (mul_nonneg (hnn k₀ k₀) (hnn k₂ k₂)) with hzero | hpos
  · rw [← hzero]
    exact sq_nonneg (C k₁ k₁)
  · have hpivot : C k₀ k₀ * C k₂ k₂ ≤ C k₀ k₂ * C k₂ k₀ :=
      rr2_pairMinor_le hRR (show k₀ < k₂ by change m < m + 2; omega)
        (show k₀ < k₂ by change m < m + 2; omega)
    have hpos_k2k0 : 0 < C k₂ k₀ :=
      pos_of_mul_pos_right (hpos.trans_le hpivot) (hnn k₀ k₂)
    have hcol_le : C k₀ k₀ * C k₂ k₀ ≤ C k₁ k₀ ^ 2 := hcol k₀ m hm
    have hrow_le : C k₂ k₀ * C k₂ k₂ ≤ C k₂ k₁ ^ 2 := hrow k₂ m hm
    have hprod_le : (C k₀ k₀ * C k₂ k₂) * C k₂ k₀ ^ 2 ≤ (C k₁ k₀ * C k₂ k₁) ^ 2 := by
      calc
        (C k₀ k₀ * C k₂ k₂) * C k₂ k₀ ^ 2
          = (C k₀ k₀ * C k₂ k₀) * (C k₂ k₀ * C k₂ k₂) := by ring
        _ ≤ C k₁ k₀ ^ 2 * C k₂ k₁ ^ 2 :=
          mul_le_mul hcol_le hrow_le (mul_nonneg (hnn k₂ k₀) (hnn k₂ k₂)) (sq_nonneg _)
        _ = (C k₁ k₀ * C k₂ k₁) ^ 2 := by ring
    have hrr_adj : C k₁ k₀ * C k₂ k₁ ≤ C k₁ k₁ * C k₂ k₀ :=
      rr2_pairMinor_le hRR (show k₁ < k₂ by change m + 1 < m + 2; omega)
        (show k₀ < k₁ by change m < m + 1; omega)
    have hsq_le : (C k₁ k₀ * C k₂ k₁) ^ 2 ≤ C k₁ k₁ ^ 2 * C k₂ k₀ ^ 2 := by
      calc
        (C k₁ k₀ * C k₂ k₁) ^ 2
          ≤ (C k₁ k₁ * C k₂ k₀) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (hnn k₁ k₀) (hnn k₂ k₁)) hrr_adj 2
        _ = C k₁ k₁ ^ 2 * C k₂ k₀ ^ 2 := by ring
    exact le_of_mul_le_mul_right (hprod_le.trans hsq_le) (pow_pos hpos_k2k0 2)

/-- Infinite $\mathbb{N} \times \mathbb{N}$ diagonal LC-NIZ criterion: if an $\mathrm{RR}_2$ matrix
$C : \mathrm{Matrix}\, \mathbb{N}\, \mathbb{N}\, R$ has log-concave rows, log-concave columns, and
no internal zeros along its diagonal, then $(C_{k, k})_{k \ge 0}$ is nonnegative,
internal-zero-free, and log-concave. -/
theorem diagonal_isLCNIZ_of_rr2 {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {C : Matrix ℕ ℕ R}
    (hRR : C.IsSignRegularOfOrderWith 2 rr2Sign)
    (hrow : ∀ i k, C i k * C i (k + 2) ≤ C i (k + 1) ^ 2)
    (hcol : ∀ j k, C k j * C (k + 2) j ≤ C (k + 1) j ^ 2)
    (hnoz : ∀ i j k, i ≤ j → j ≤ k → 0 < C i i → 0 < C k k → 0 < C j j) :
    (∀ k, 0 ≤ C k k) ∧
      (∀ i j k, i ≤ j → j ≤ k → 0 < C i i → 0 < C k k → 0 < C j j) ∧
      (∀ k, C k k * C (k + 2) (k + 2) ≤ C (k + 1) (k + 1) ^ 2) := by
  refine ⟨fun k ↦ rr2_entry_nonneg hRR k k, hnoz, fun k ↦ ?_⟩
  let C' : Matrix (Fin (k + 3)) (Fin (k + 3)) R := C.submatrix Fin.val Fin.val
  have hdiag := diagonal_isLCNIZFin_of_rr2 (C := C')
    (hRR.submatrix Fin.val_strictMono Fin.val_strictMono)
    (fun i m _ ↦ hrow i.1 m) (fun j m _ ↦ hcol j.1 m)
    (fun i j l hij hjl hi hl ↦ hnoz i.1 j.1 l.1 hij hjl hi hl)
  exact hdiag.2.2 k (Nat.lt_succ_self (k + 2))

end Papers.arxiv_2609_11589
