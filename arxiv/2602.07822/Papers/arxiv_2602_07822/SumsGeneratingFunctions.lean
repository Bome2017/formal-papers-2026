module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kruchinin, Vladimir Kruchinin, "A
   Family of Generating Functions for Reciprocal Binomial Coefficients and Its Applications",
   arXiv:2602.07822, https://arxiv.org/abs/2602.07822. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07822.IntegralFamily
public import Papers.arxiv_2602_07822.ParityFamily

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Generating Functions for Weighted Row and Diagonal Sums of Reciprocal Binomials

Formalization of Section 4.1 (general lifting approach, weighted row sums `A_row`, and diagonal
sums `A_diag`) of Dmitry Kruchinin and Vladimir Kruchinin, *"A Family of Generating Functions for
Reciprocal Binomial Coefficients and Its Applications"* (`arXiv:2602.07822`,
`ReciprecalBinomial_26_AAM_v3_engl.tex`), covering:
1. Univariate formal division `psDivX` by $x$ and polynomial-in-$y$ lifting helpers connecting
   finite-$y$-degree bivariate series `MvPowerSeries (Fin 2) ℚ` to `PowerSeries.evalY`;
2. The weighted row sum generating function $A_{\mathrm{row}}(x; a, b)$, its
   cleared polynomial equation over all $a, b \in \mathbb{Q}$, its repaired `Ring.inverse` closed
   form for $a + b \ne 0$, and the full row-sum specialization $a = b = 1$;
3. The diagonal sum generating function $A_{\mathrm{diag}}(x) = A(x, x)$ and its repaired
   rational-logarithmic closed form;
4. Explicit coefficient disproofs of the compiled-source denominator and prefactor typos in
   $A_{\mathrm{row}}$ and $A_{\mathrm{diag}}$ (Errata 5--6; the parity sums $S_1, \dots, S_8$ and
   integral-modification sums $S_9, \dots, S_{14}$ are formalized in
   `Papers.arxiv_2602_07822.ParityAndIntegralSums`).

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Univariate shift and `polyY` lifting helpers**:
  `Papers.arxiv_2602_07822.psDivX`, `psDivX_def`, `coeff_psDivX`, `X_mul_psDivX_eq`,
  `psDivX_X_mul`, `mkPolyY`, `polyYToMv_mkPolyY`, `evalSecond`, `polyYToMv_logOf`,
  `evalY_logOf`, `polyYToMv_psDivX`, `evalY_psDivX`, `diagSubst_formalLog`,
  `diagSubst_ringInverse`, `diagSubst_X_zero_mul_divX`, `isUnit_ps_of_constantCoeff_ne_zero`,
  `ring_inverse_ps_neg`, `logOf_ps_sq`.
- **Weighted row sum and diagonal sum**:
  `Papers.arxiv_2602_07822.rowSumWeightedSeries`, `rowSumWeightedSeries_def`,
  `coeff_rowSumWeightedSeries`, `rowSumWeightedSeries_cleared_eq`, `rowSumWeightedSeries_eq`,
  `rowSumFullSeries_eq`, `Papers.arxiv_2602_07822.diagSumSeries`, `diagSumSeries_def`,
  `coeff_diagSumSeries`, `diagSumSeries_eq`.
- **Compiled-source discrepancy disproofs (Errata 5--6)**:
  `erratum_printed_A_row_ne`, `erratum_printed_A_diag_ne`.
-/

public section

open scoped PowerSeries

namespace Papers.arxiv_2602_07822

/-! ### Univariate Formal Shift `psDivX` and Finite-`y`-Degree Lifting Helpers -/

section PsDivXAndPolyYLift

open scoped Polynomial

/-- Formal division by $X$ on univariate power series: shifts coefficients down by one index,
sending $\sum_{n \ge 0} c_n X^n$ to $\sum_{n \ge 0} c_{n + 1} X^n$. -/
noncomputable def psDivX {R : Type*} [Semiring R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) f

/-- Definitional unfolding of `Papers.arxiv_2602_07822.psDivX`. -/
theorem psDivX_def {R : Type*} [Semiring R] (f : PowerSeries R) :
    psDivX f = PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) f := by rfl

@[simp, grind =]
theorem coeff_psDivX {R : Type*} [Semiring R] (n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff n (psDivX f) = PowerSeries.coeff (n + 1) f := by
  rw [psDivX_def, PowerSeries.coeff_mk]

/-- When `constantCoeff f = 0`, multiplying `psDivX f` on the left by `X` recovers `f`. -/
theorem X_mul_psDivX_eq {R : Type*} [Semiring R] {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) :
    PowerSeries.X * psDivX f = f := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul,
      hf]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_psDivX]

/-- Left multiplication by `X` is cancelled by `psDivX`. -/
@[simp, grind =]
theorem psDivX_X_mul {R : Type*} [Semiring R] (f : PowerSeries R) :
    psDivX (PowerSeries.X * f) = f := by
  ext n
  rw [coeff_psDivX, PowerSeries.coeff_succ_X_mul]

/-- Construct an element of `R[Y]⟦X⟧` from a bivariate formal power series `F` whose `n`-th row
vanishes above `y`-degree `d n`. -/
noncomputable def mkPolyY {R : Type*} [CommSemiring R] (d : ℕ → ℕ)
    (F : MvPowerSeries (Fin 2) R) : R[X]⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ m ∈ Finset.range (d n + 1), Polynomial.C (bivCoeff n m F) * Polynomial.X ^ m

/-- Definitional unfolding of `Papers.arxiv_2602_07822.mkPolyY`. -/
theorem mkPolyY_def {R : Type*} [CommSemiring R] (d : ℕ → ℕ) (F : MvPowerSeries (Fin 2) R) :
    mkPolyY d F =
      PowerSeries.mk fun n ↦
        ∑ m ∈ Finset.range (d n + 1), Polynomial.C (bivCoeff n m F) * Polynomial.X ^ m := by
  rfl

@[simp]
theorem coeff_mkPolyY {R : Type*} [CommSemiring R] (d : ℕ → ℕ) (F : MvPowerSeries (Fin 2) R)
    (n : ℕ) :
    PowerSeries.coeff n (mkPolyY d F) =
      ∑ m ∈ Finset.range (d n + 1), Polynomial.C (bivCoeff n m F) * Polynomial.X ^ m := by
  rw [mkPolyY_def, PowerSeries.coeff_mk]

/-- Embedding `mkPolyY d F` via `polyYToMv` recovers `F` whenever `bivCoeff n m F = 0` for
`d n < m`. -/
theorem polyYToMv_mkPolyY {R : Type*} [CommSemiring R] {d : ℕ → ℕ}
    {F : MvPowerSeries (Fin 2) R} (hd : ∀ n m, d n < m → bivCoeff n m F = 0) :
    polyYToMv R (mkPolyY d F) = F := by
  refine bivExt fun n m ↦ ?_
  rw [bivCoeff_polyYToMv, coeff_mkPolyY, ← Polynomial.lcoeff_apply (R := R) m, map_sum]
  by_cases hm : m ≤ d n
  · rw [Finset.sum_eq_single m]
    · simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro k _ hkm
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hkm.symm]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hmem
  · rw [Finset.sum_eq_zero]
    · exact (hd n m (Nat.lt_of_not_ge hm)).symm
    · intro k hk
      have hkm : m ≠ k := by
        have hk' := Finset.mem_range.mp hk
        omega
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hkm]

/-- Specializing `mkPolyY d F` at `y = a` yields the weighted row sum
`∑ m ∈ range (d n + 1), bivCoeff n m F * a ^ m`. -/
theorem coeff_evalY_mkPolyY {R : Type*} [CommSemiring R] (a : R) (d : ℕ → ℕ)
    (F : MvPowerSeries (Fin 2) R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.evalY a (mkPolyY d F)) =
      ∑ m ∈ Finset.range (d n + 1), bivCoeff n m F * a ^ m := by
  rw [PowerSeries.evalY_def, PowerSeries.coeff_map, coeff_mkPolyY, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [Polynomial.coe_evalRingHom]

/-- Evaluate a finite-`y`-degree bivariate series `F` at `y = a` via `PowerSeries.evalY a`. -/
noncomputable def evalSecond {R : Type*} [CommSemiring R] (a : R) (d : ℕ → ℕ)
    (F : MvPowerSeries (Fin 2) R) : PowerSeries R :=
  PowerSeries.evalY a (mkPolyY d F)

/-- Definitional unfolding of `Papers.arxiv_2602_07822.evalSecond`. -/
theorem evalSecond_def {R : Type*} [CommSemiring R] (a : R) (d : ℕ → ℕ)
    (F : MvPowerSeries (Fin 2) R) :
    evalSecond a d F = PowerSeries.evalY a (mkPolyY d F) := by rfl

@[simp]
theorem coeff_evalSecond {R : Type*} [CommSemiring R] (a : R) (d : ℕ → ℕ)
    (F : MvPowerSeries (Fin 2) R) (n : ℕ) :
    PowerSeries.coeff n (evalSecond a d F) =
      ∑ m ∈ Finset.range (d n + 1), bivCoeff n m F * a ^ m :=
  coeff_evalY_mkPolyY a d F n

/-- Compatibility of `polyYToMv` with `PowerSeries.logOf` when `constantCoeff U = 1`. -/
theorem polyYToMv_logOf {A : Type*} [CommRing A] [Algebra ℚ A] {U : A[X]⟦X⟧}
    (hU : PowerSeries.constantCoeff U = 1) :
    polyYToMv A (PowerSeries.logOf U) = MvPowerSeries.formalLog (polyYToMv A U) := by
  have hU0 : PowerSeries.constantCoeff (U - 1) = 0 := by
    rw [map_sub, map_one, hU, sub_self]
  rw [PowerSeries.logOf_eq, MvPowerSeries.formalLog_def,
    ← PowerSeries.map_log (Polynomial.C : A →+* A[X]),
    polyYToMv_subst_polyY (PowerSeries.log A) hU0, map_sub, map_one]

/-- Compatibility of `PowerSeries.evalY` with `PowerSeries.logOf` when `constantCoeff U = 1`. -/
theorem evalY_logOf {A : Type*} [CommRing A] [Algebra ℚ A] (a : A) {U : A[X]⟦X⟧}
    (hU : PowerSeries.constantCoeff U = 1) :
    PowerSeries.evalY a (PowerSeries.logOf U) = PowerSeries.logOf (PowerSeries.evalY a U) := by
  have hU0 : PowerSeries.HasSubst (U - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by rw [map_sub, map_one, hU, sub_self])
  rw [PowerSeries.logOf_eq, PowerSeries.logOf_eq, PowerSeries.evalY_subst a _ hU0,
    PowerSeries.evalY_def a (PowerSeries.log A[X]), PowerSeries.map_log, map_sub, map_one]

/-- Compatibility of `polyYToMv` with `psDivX` and bivariate `divX`. -/
theorem polyYToMv_psDivX {R : Type*} [CommSemiring R] (F : R[X]⟦X⟧) :
    polyYToMv R (psDivX F) = divX (polyYToMv R F) := by
  refine bivExt fun n m ↦ ?_
  rw [bivCoeff_polyYToMv, coeff_psDivX, bivCoeff_divX, bivCoeff_polyYToMv]

/-- Commutation of `PowerSeries.evalY` with `psDivX`. -/
theorem evalY_psDivX {R : Type*} [CommSemiring R] (a : R) (F : R[X]⟦X⟧) :
    PowerSeries.evalY a (psDivX F) = psDivX (PowerSeries.evalY a F) := by
  ext n
  rw [PowerSeries.coeff_evalY, coeff_psDivX, coeff_psDivX, PowerSeries.coeff_evalY]

/-- Diagonal substitution maps `MvPowerSeries.formalLog` to `PowerSeries.logOf`. -/
theorem diagSubst_formalLog {u : MvPowerSeries (Fin 2) ℚ}
    (hu : MvPowerSeries.constantCoeff u = 1) :
    diagSubst (MvPowerSeries.formalLog u) = PowerSeries.logOf (diagSubst u) := by
  have hs :
      MvPowerSeries.HasSubst (σ := Fin 2) ![(PowerSeries.X : PowerSeries ℚ), PowerSeries.X] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
      fin_cases s <;> exact PowerSeries.constantCoeff_X
  have hu_nil : IsNilpotent (MvPowerSeries.constantCoeff (u - 1)) := by
    rw [map_sub, map_one, hu, sub_self]
    exact IsNilpotent.zero
  rw [diagSubst_def, MvPowerSeries.formalLog_def,
    MvPowerSeries.subst_powerSeriesSubst hs hu_nil, PowerSeries.logOf_eq]
  congr 1
  rw [← MvPowerSeries.coe_substAlgHom hs, map_sub, map_one, MvPowerSeries.coe_substAlgHom hs,
    ← diagSubst_def]

/-- Diagonal substitution commutes with `Ring.inverse` on units. -/
theorem diagSubst_ringInverse {u : MvPowerSeries (Fin 2) ℚ} (hu : IsUnit u) :
    diagSubst (Ring.inverse u) = Ring.inverse (diagSubst u) := by
  have h1 : diagSubst u * diagSubst (Ring.inverse u) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel u hu, map_one]
  have hu' : IsUnit (diagSubst u) := isUnit_iff_exists_inv.mpr ⟨diagSubst (Ring.inverse u), h1⟩
  exact hu'.mul_left_cancel (h1.trans (Ring.mul_inverse_cancel _ hu').symm)

/-- Diagonal substitution identity `X * diagSubst (divX f) = diagSubst f` when `f` vanishes along
`x = 0`. -/
theorem diagSubst_X_zero_mul_divX {f : MvPowerSeries (Fin 2) ℚ}
    (hf : ∀ m, bivCoeff 0 m f = 0) :
    PowerSeries.X * diagSubst (divX f) = diagSubst f := by
  have h := congrArg diagSubst (X_zero_mul_divX_eq hf)
  rwa [map_mul, diagSubst_X_zero] at h

/-- A rational univariate power series with nonzero constant coefficient is a unit. -/
theorem isUnit_ps_of_constantCoeff_ne_zero {f : PowerSeries ℚ}
    (hf : PowerSeries.constantCoeff f ≠ 0) : IsUnit f :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.mk0 _ hf)

/-- Negation rule for `Ring.inverse` on units of `PowerSeries ℚ`. -/
theorem ring_inverse_ps_neg {u : PowerSeries ℚ} (hu : IsUnit u) :
    Ring.inverse (-u) = -Ring.inverse u := by
  have h : (-u) * (-Ring.inverse u) = 1 := by
    rw [neg_mul_neg, Ring.mul_inverse_cancel u hu]
  exact hu.neg.mul_left_cancel ((Ring.mul_inverse_cancel (-u) hu.neg).trans h.symm)

/-- Square rule `logOf (u ^ 2) = 2 * logOf u` for unit-constant univariate series. -/
theorem logOf_ps_sq {u : PowerSeries ℚ} (hu : PowerSeries.constantCoeff u = 1) :
    PowerSeries.logOf (u ^ 2) = 2 * PowerSeries.logOf u := by
  rw [sq, PowerSeries.logOf_mul hu hu, two_mul]

end PsDivXAndPolyYLift

/-! ### Weighted Row Sum `A_row` and Diagonal Sum `A_diag` -/

section RowAndDiagSums

open scoped Polynomial

/-- Weighted row-sum generating function
$A_{\mathrm{row}}(x; a, b) = \sum_{n \ge 0} \bigl(\sum_{m=0}^n \binom{n}{m}^{-1} a^{n-m} b^m\bigr)
x^n$. -/
noncomputable def rowSumWeightedSeries (a b : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ ∑ m ∈ Finset.range (n + 1), recipBinom n m * a ^ (n - m) * b ^ m

/-- Definitional unfolding of `Papers.arxiv_2602_07822.rowSumWeightedSeries`. -/
theorem rowSumWeightedSeries_def (a b : ℚ) :
    rowSumWeightedSeries a b =
      PowerSeries.mk fun n ↦
        ∑ m ∈ Finset.range (n + 1), recipBinom n m * a ^ (n - m) * b ^ m := by rfl

@[simp, grind =]
theorem coeff_rowSumWeightedSeries (a b : ℚ) (n : ℕ) :
    PowerSeries.coeff n (rowSumWeightedSeries a b) =
      ∑ m ∈ Finset.range (n + 1), recipBinom n m * a ^ (n - m) * b ^ m := by
  rw [rowSumWeightedSeries_def, PowerSeries.coeff_mk]

private lemma genFunA_cleared_eq :
    (1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) ^ 2 *
        (1 - MvPowerSeries.X 0) * (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) * genFunA =
      -(MvPowerSeries.X 1 *
          MvPowerSeries.formalLog
            ((1 - MvPowerSeries.X 0) * (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1))) *
          (1 - MvPowerSeries.X 0) * (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2 *
          (1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) *
          (1 - MvPowerSeries.X 0) +
        (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) *
          (1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) ^ 2 := by
  let d1 : MvPowerSeries (Fin 2) ℚ := 1 - MvPowerSeries.X 0
  let d2 : MvPowerSeries (Fin 2) ℚ := 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1
  let d3 : MvPowerSeries (Fin 2) ℚ :=
    1 + MvPowerSeries.X 1 - MvPowerSeries.X 0 * MvPowerSeries.X 1
  have hd1 : d1 * Ring.inverse d1 = 1 := Ring.mul_inverse_cancel d1 isUnit_one_sub_X_zero
  have hd3sq : d3 ^ 2 * Ring.inverse (d3 ^ 2) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_one_add_X_one_sub_mul.pow 2)
  have hd23 : (d2 * d3) * Ring.inverse (d2 * d3) = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_one_sub_X_zero_mul_X_one.mul isUnit_one_add_X_one_sub_mul)
  let L : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.formalLog (d1 * d2)
  rw [genFunA_def]
  change d3 ^ 2 * d1 * d2 *
      (-(MvPowerSeries.X 1 * L) * Ring.inverse (d3 ^ 2) +
        (MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2) * Ring.inverse (d2 * d3) +
        Ring.inverse d1) =
    -(MvPowerSeries.X 1 * L) * d1 * d2 +
      MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2 * d3 * d1 + d2 * d3 ^ 2
  calc
    d3 ^ 2 * d1 * d2 *
        (-(MvPowerSeries.X 1 * L) * Ring.inverse (d3 ^ 2) +
          (MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2) * Ring.inverse (d2 * d3) +
          Ring.inverse d1)
      = -(MvPowerSeries.X 1 * L) * d1 * d2 * (d3 ^ 2 * Ring.inverse (d3 ^ 2)) +
          MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2 * d3 * d1 *
            ((d2 * d3) * Ring.inverse (d2 * d3)) +
          d2 * d3 ^ 2 * (d1 * Ring.inverse d1) := by ring
    _ = -(MvPowerSeries.X 1 * L) * d1 * d2 +
          MvPowerSeries.X 0 * MvPowerSeries.X 1 ^ 2 * d3 * d1 + d2 * d3 ^ 2 := by
        rw [hd3sq, hd23, hd1, mul_one, mul_one, mul_one]

/-- Cleared-denominator generating-function identity for `rowSumWeightedSeries a b`, holding for
**all** $a, b \in \mathbb{Q}$ (including the degenerate locus $a = 0$ or $a + b = 0$):
$((a + b) - abx)^2 (1 - ax) (1 - bx) A_{\mathrm{row}}(x; a, b) =
-ab \log((1 - ax)(1 - bx)) (1 - ax)(1 - bx) + b^2 x ((a + b) - abx)(1 - ax) +
(1 - bx)((a + b) - abx)^2$. -/
theorem rowSumWeightedSeries_cleared_eq (a b : ℚ) :
    ((PowerSeries.C (a + b) - PowerSeries.C (a * b) * PowerSeries.X) ^ 2 *
        (1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X)) *
        rowSumWeightedSeries a b =
      -((PowerSeries.C (a * b) *
            PowerSeries.logOf
              ((1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X))) *
          (1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X)) +
        PowerSeries.C (b ^ 2) * PowerSeries.X *
          (PowerSeries.C (a + b) - PowerSeries.C (a * b) * PowerSeries.X) *
          (1 - PowerSeries.C a * PowerSeries.X) +
        (1 - PowerSeries.C b * PowerSeries.X) *
          (PowerSeries.C (a + b) - PowerSeries.C (a * b) * PowerSeries.X) ^ 2 := by
  let F_hom : MvPowerSeries (Fin 2) ℚ :=
    mkBiv fun n m ↦ recipBinom n m * a ^ (n - m) * b ^ m
  have hdeg_hom : ∀ n m, n < m → bivCoeff n m F_hom = 0 := by
    intro n m hnm
    rw [bivCoeff_mkBiv, recipBinom_of_lt hnm, zero_mul, zero_mul]
  have heval_hom : evalSecond 1 (fun n ↦ n) F_hom = rowSumWeightedSeries a b := by
    ext n
    rw [coeff_evalSecond, coeff_rowSumWeightedSeries]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [bivCoeff_mkBiv, one_pow, mul_one]
  by_cases ha : a = 0
  · subst ha
    have hrow0 : rowSumWeightedSeries 0 b = Ring.inverse (1 - PowerSeries.C b * PowerSeries.X) := by
      have hmul : (1 - PowerSeries.C b * PowerSeries.X) * rowSumWeightedSeries 0 b = 1 := by
        ext n
        have hc : ∀ k, PowerSeries.coeff k (rowSumWeightedSeries 0 b) = b ^ k := by
          intro k
          rw [coeff_rowSumWeightedSeries, Finset.sum_eq_single k]
          · simp
          · intro m hm hmk
            have hlt : m < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hmk
            rw [zero_pow (by omega : k - m ≠ 0), mul_zero, zero_mul]
          · intro hmem
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hmem
        cases n with
        | zero =>
          rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, hc 0, pow_zero,
            PowerSeries.coeff_one, ite_eq_left rfl]
        | succ k =>
          rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_succ_X_mul, hc (k + 1), hc k, PowerSeries.coeff_one,
            ite_eq_right (Nat.succ_ne_zero k), pow_succ']
          ring
      have hu : IsUnit (1 - PowerSeries.C b * PowerSeries.X) :=
        isUnit_ps_of_constantCoeff_ne_zero (by simp)
      exact hu.mul_left_cancel (hmul.trans (Ring.mul_inverse_cancel _ hu).symm)
    have hu : IsUnit (1 - PowerSeries.C b * PowerSeries.X) :=
      isUnit_ps_of_constantCoeff_ne_zero (by simp)
    rw [hrow0]
    simp only [zero_add, zero_mul, map_zero, sub_zero, one_mul, mul_one, neg_zero, zero_add]
    calc
      (PowerSeries.C b ^ 2 * (1 - PowerSeries.C b * PowerSeries.X)) *
          Ring.inverse (1 - PowerSeries.C b * PowerSeries.X)
        = PowerSeries.C b ^ 2 *
            ((1 - PowerSeries.C b * PowerSeries.X) *
              Ring.inverse (1 - PowerSeries.C b * PowerSeries.X)) := by ring
      _ = PowerSeries.C b ^ 2 := by rw [Ring.mul_inverse_cancel _ hu, mul_one]
      _ = PowerSeries.C (b ^ 2) * PowerSeries.X * PowerSeries.C b +
            (1 - PowerSeries.C b * PowerSeries.X) * PowerSeries.C b ^ 2 := by
          rw [map_pow]
          ring
  · let r : ℚ := b / a
    let sub_ar : Fin 2 → MvPowerSeries (Fin 2) ℚ :=
      ![MvPowerSeries.C a * MvPowerSeries.X 0, MvPowerSeries.C r * MvPowerSeries.X 1]
    have har : a * r = b := mul_div_cancel₀ b ha
    have hs : MvPowerSeries.HasSubst sub_ar :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp [sub_ar]
    have hsub_A : MvPowerSeries.subst sub_ar genFunA = F_hom := by
      refine bivExt fun n m ↦ ?_
      rw [bivCoeff_subst_finTwo_trunc (by simp) (by simp) genFunA (N := n + m) le_rfl,
        bivCoeff_mkBiv]
      have hmon (i j : ℕ) :
          bivCoeff n m
            ((MvPowerSeries.C a * MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ i *
              (MvPowerSeries.C r * MvPowerSeries.X 1) ^ j) =
            if n = i ∧ m = j then a ^ i * r ^ j else 0 := by
        have hp :
            (MvPowerSeries.C a * MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) ^ i *
              (MvPowerSeries.C r * MvPowerSeries.X 1) ^ j =
              MvPowerSeries.C (a ^ i * r ^ j) *
                (MvPowerSeries.X 0 ^ i * MvPowerSeries.X 1 ^ j) := by
          rw [mul_pow, mul_pow, ← map_pow, ← map_pow]
          calc
            ((MvPowerSeries.C (a ^ i) : MvPowerSeries (Fin 2) ℚ) * MvPowerSeries.X 0 ^ i) *
                (MvPowerSeries.C (r ^ j) * MvPowerSeries.X 1 ^ j)
              = ((MvPowerSeries.C (a ^ i) : MvPowerSeries (Fin 2) ℚ) * MvPowerSeries.C (r ^ j)) *
                  (MvPowerSeries.X 0 ^ i * MvPowerSeries.X 1 ^ j) := by ring
            _ = MvPowerSeries.C (a ^ i * r ^ j) *
                  (MvPowerSeries.X 0 ^ i * MvPowerSeries.X 1 ^ j) := by rw [← map_mul]
        rw [hp, bivCoeff_def, MvPowerSeries.coeff_C_mul, ← bivCoeff_def,
          bivCoeff_X_zero_pow_mul_X_one_pow]
        split_ifs <;> simp
      simp_rw [hmon, bivCoeff_genFunA]
      rw [Finset.sum_eq_single n]
      · rw [Finset.sum_eq_single m]
        · simp only [and_self, ↓reduceIte]
          by_cases hmn : m ≤ n
          · have han : a ^ n = a ^ (n - m) * a ^ m := by
              rw [← pow_add, Nat.sub_add_cancel hmn]
            rw [han, mul_assoc (recipBinom n m), mul_assoc _ (a ^ m), ← mul_pow, har]
          · rw [recipBinom_of_lt (Nat.lt_of_not_ge hmn), zero_mul, zero_mul, zero_mul]
        · intro j _ hjm; simp [hjm.symm]
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · intro i _ hin
        exact Finset.sum_eq_zero fun j _ ↦ by simp [hin.symm]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    have hcl := congrArg (MvPowerSeries.substAlgHom hs) genFunA_cleared_eq
    simp only [MvPowerSeries.coe_substAlgHom, map_add, map_sub, map_mul, map_neg, map_pow, map_one,
      MvPowerSeries.subst_X hs] at hcl
    rw [hsub_A] at hcl
    have hlog_sub :
        MvPowerSeries.subst sub_ar
          (MvPowerSeries.formalLog
            ((1 - MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) *
              (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1))) =
        MvPowerSeries.formalLog
          ((1 - MvPowerSeries.C a * MvPowerSeries.X 0) *
            (1 - (MvPowerSeries.C a * MvPowerSeries.X 0) *
              (MvPowerSeries.C r * MvPowerSeries.X 1))) := by
      rw [MvPowerSeries.subst_formalLog hs (by simp), ← MvPowerSeries.coe_substAlgHom hs,
        map_mul, map_sub, map_sub, map_one, map_mul, MvPowerSeries.coe_substAlgHom hs,
        MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
      rfl
    rw [hlog_sub] at hcl
    simp only [sub_ar, Matrix.cons_val_zero, Matrix.cons_val_one] at hcl
    let Xv : (ℚ[X])⟦X⟧ := PowerSeries.X
    let Yv : (ℚ[X])⟦X⟧ := PowerSeries.C Polynomial.X
    let cP (q : ℚ) : (ℚ[X])⟦X⟧ := PowerSeries.C (Polynomial.C q)
    let U1 : (ℚ[X])⟦X⟧ := 1 - cP a * Xv
    let U2 : (ℚ[X])⟦X⟧ := 1 - (cP a * Xv) * (cP r * Yv)
    let D3 : (ℚ[X])⟦X⟧ := 1 + cP r * Yv - (cP a * Xv) * (cP r * Yv)
    let P_hom : (ℚ[X])⟦X⟧ := mkPolyY (fun n ↦ n) F_hom
    have hU_cc : PowerSeries.constantCoeff (U1 * U2) = 1 := by simp [U1, U2, Xv, Yv, cP]
    have hpoly_eq :
        D3 ^ 2 * U1 * U2 * P_hom =
          -(cP r * Yv * PowerSeries.logOf (U1 * U2)) * U1 * U2 +
            (cP a * Xv) * (cP r * Yv) ^ 2 * D3 * U1 + U2 * D3 ^ 2 := by
      apply polyYToMv_injective ℚ
      simp only [D3, U1, U2, P_hom, Xv, Yv, cP, map_add, map_sub, map_mul, map_neg, map_pow,
        map_one, polyYToMv_X, polyYToMv_C_X, polyYToMv_C_C, polyYToMv_logOf hU_cc]
      rw [polyYToMv_mkPolyY hdeg_hom]
      exact hcl
    have hev := congrArg (PowerSeries.evalY (1 : ℚ)) hpoly_eq
    have hev_log : PowerSeries.evalY 1 (PowerSeries.logOf (U1 * U2)) =
        PowerSeries.logOf ((1 - PowerSeries.C a * PowerSeries.X) *
          (1 - PowerSeries.C b * PowerSeries.X)) := by
      rw [evalY_logOf 1 hU_cc]
      congr 1
      simp only [U1, U2, Xv, Yv, cP, map_mul, map_sub, map_one, PowerSeries.evalY_C,
        PowerSeries.evalY_X, Polynomial.eval_C, Polynomial.eval_X, mul_one]
      have hcr : PowerSeries.C a * PowerSeries.X * PowerSeries.C r =
          PowerSeries.C b * PowerSeries.X := by
        rw [mul_right_comm, ← map_mul, har]
      rw [hcr]
    simp only [D3, U1, U2, P_hom, Xv, Yv, cP, map_add, map_sub, map_mul, map_neg, map_pow,
      map_one, PowerSeries.evalY_C, PowerSeries.evalY_X, Polynomial.eval_C, Polynomial.eval_X,
      mul_one, hev_log] at hev
    change _ * evalSecond 1 (fun n ↦ n) F_hom = _ at hev
    rw [heval_hom] at hev
    have hmul_a2 := congrArg (PowerSeries.C a ^ 2 * ·) hev
    have har_C : PowerSeries.C a * PowerSeries.C r = PowerSeries.C b := by rw [← map_mul, har]
    have ha2_d3 : PowerSeries.C a * (1 + PowerSeries.C r - PowerSeries.C b * PowerSeries.X) =
        PowerSeries.C (a + b) - PowerSeries.C (a * b) * PowerSeries.X := by
      calc
        PowerSeries.C a * (1 + PowerSeries.C r - PowerSeries.C b * PowerSeries.X)
          = PowerSeries.C a + PowerSeries.C a * PowerSeries.C r -
              (PowerSeries.C a * PowerSeries.C b) * PowerSeries.X := by ring
        _ = PowerSeries.C (a + b) - PowerSeries.C (a * b) * PowerSeries.X := by
            rw [har_C, ← map_add, ← map_mul]
    have hu2_simp : PowerSeries.C a * PowerSeries.X * PowerSeries.C r =
        PowerSeries.C b * PowerSeries.X := by
      rw [mul_right_comm, har_C]
    have har2 : PowerSeries.C a ^ 2 * PowerSeries.C r ^ 2 = PowerSeries.C (b ^ 2) := by
      rw [← mul_pow, har_C, ← map_pow]
    have hab_r : PowerSeries.C a ^ 2 * PowerSeries.C r = PowerSeries.C (a * b) := by
      rw [sq, mul_assoc, har_C, ← map_mul]
    rw [hu2_simp] at hmul_a2
    calc
      ((PowerSeries.C (a + b) - PowerSeries.C (a * b) * PowerSeries.X) ^ 2 *
          (1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X)) *
          rowSumWeightedSeries a b
        = (PowerSeries.C a * (1 + PowerSeries.C r - PowerSeries.C b * PowerSeries.X)) ^ 2 *
            (1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X) *
            rowSumWeightedSeries a b := by
            rw [ha2_d3]
      _ = PowerSeries.C a ^ 2 *
            ((1 + PowerSeries.C r - PowerSeries.C b * PowerSeries.X) ^ 2 *
              (1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X) *
              rowSumWeightedSeries a b) := by ring
      _ = PowerSeries.C a ^ 2 *
            (-(PowerSeries.C r *
                  PowerSeries.logOf
                    ((1 - PowerSeries.C a * PowerSeries.X) *
                      (1 - PowerSeries.C b * PowerSeries.X))) *
                (1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X) +
              PowerSeries.C a * PowerSeries.X * PowerSeries.C r ^ 2 *
                (1 + PowerSeries.C r - PowerSeries.C b * PowerSeries.X) *
                (1 - PowerSeries.C a * PowerSeries.X) +
              (1 - PowerSeries.C b * PowerSeries.X) *
                (1 + PowerSeries.C r - PowerSeries.C b * PowerSeries.X) ^ 2) := hmul_a2
      _ = -((PowerSeries.C a ^ 2 * PowerSeries.C r) *
              PowerSeries.logOf
                ((1 - PowerSeries.C a * PowerSeries.X) *
                  (1 - PowerSeries.C b * PowerSeries.X)) *
              (1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X)) +
            (PowerSeries.C a ^ 2 * PowerSeries.C r ^ 2) * PowerSeries.X *
              (PowerSeries.C a *
                (1 + PowerSeries.C r - PowerSeries.C b * PowerSeries.X)) *
              (1 - PowerSeries.C a * PowerSeries.X) +
            (1 - PowerSeries.C b * PowerSeries.X) *
              (PowerSeries.C a *
                (1 + PowerSeries.C r - PowerSeries.C b * PowerSeries.X)) ^ 2 := by ring
      _ = -((PowerSeries.C (a * b) *
              PowerSeries.logOf
                ((1 - PowerSeries.C a * PowerSeries.X) *
                  (1 - PowerSeries.C b * PowerSeries.X))) *
            (1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X)) +
          PowerSeries.C (b ^ 2) * PowerSeries.X *
            (PowerSeries.C (a + b) - PowerSeries.C (a * b) * PowerSeries.X) *
            (1 - PowerSeries.C a * PowerSeries.X) +
          (1 - PowerSeries.C b * PowerSeries.X) *
            (PowerSeries.C (a + b) - PowerSeries.C (a * b) * PowerSeries.X) ^ 2 := by
            rw [hab_r, har2, ha2_d3]

/-- Repaired closed-form generating function for the weighted row sums, valid
whenever $a + b \ne 0$:
$A_{\mathrm{row}}(x; a, b) = -\frac{ab \log((1 - ax)(1 - bx))}{(a + b - abx)^2} +
\frac{b^2 x}{(1 - bx)(a + b - abx)} + \frac{1}{1 - ax}$. -/
theorem rowSumWeightedSeries_eq {a b : ℚ} (hab : a + b ≠ 0) :
    rowSumWeightedSeries a b =
      -((PowerSeries.C (a * b) *
            PowerSeries.logOf
              ((1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X))) *
          Ring.inverse ((PowerSeries.C (a + b) - PowerSeries.C (a * b) * PowerSeries.X) ^ 2)) +
        PowerSeries.C (b ^ 2) * PowerSeries.X *
          Ring.inverse
            ((1 - PowerSeries.C b * PowerSeries.X) *
              (PowerSeries.C (a + b) - PowerSeries.C (a * b) * PowerSeries.X)) +
        Ring.inverse (1 - PowerSeries.C a * PowerSeries.X) := by
  let d1 : PowerSeries ℚ := 1 - PowerSeries.C a * PowerSeries.X
  let d2 : PowerSeries ℚ := 1 - PowerSeries.C b * PowerSeries.X
  let d3 : PowerSeries ℚ := PowerSeries.C (a + b) - PowerSeries.C (a * b) * PowerSeries.X
  have hu1 : IsUnit d1 := isUnit_ps_of_constantCoeff_ne_zero (by simp [d1])
  have hu2 : IsUnit d2 := isUnit_ps_of_constantCoeff_ne_zero (by simp [d2])
  have hu3 : IsUnit d3 := isUnit_ps_of_constantCoeff_ne_zero (by simp [d3, hab])
  have hu : IsUnit (d3 ^ 2 * d1 * d2) := ((hu3.pow 2).mul hu1).mul hu2
  have hd1 : d1 * Ring.inverse d1 = 1 := Ring.mul_inverse_cancel d1 hu1
  have hd3sq : d3 ^ 2 * Ring.inverse (d3 ^ 2) = 1 := Ring.mul_inverse_cancel _ (hu3.pow 2)
  have hd23 : (d2 * d3) * Ring.inverse (d2 * d3) = 1 := Ring.mul_inverse_cancel _ (hu2.mul hu3)
  let L : PowerSeries ℚ := PowerSeries.logOf (d1 * d2)
  refine hu.mul_left_cancel ?_
  have hcl : (d3 ^ 2 * d1 * d2) * rowSumWeightedSeries a b =
      -((PowerSeries.C (a * b) * L) * d1 * d2) +
        PowerSeries.C (b ^ 2) * PowerSeries.X * d3 * d1 + d2 * d3 ^ 2 :=
    rowSumWeightedSeries_cleared_eq a b
  rw [hcl]
  symm
  calc
    (d3 ^ 2 * d1 * d2) *
        (-((PowerSeries.C (a * b) * L) * Ring.inverse (d3 ^ 2)) +
          PowerSeries.C (b ^ 2) * PowerSeries.X * Ring.inverse (d2 * d3) +
          Ring.inverse d1)
      = -((PowerSeries.C (a * b) * L) * d1 * d2) * (d3 ^ 2 * Ring.inverse (d3 ^ 2)) +
          PowerSeries.C (b ^ 2) * PowerSeries.X * d3 * d1 *
            ((d2 * d3) * Ring.inverse (d2 * d3)) +
          d2 * d3 ^ 2 * (d1 * Ring.inverse d1) := by ring
    _ = -((PowerSeries.C (a * b) * L) * d1 * d2) +
          PowerSeries.C (b ^ 2) * PowerSeries.X * d3 * d1 + d2 * d3 ^ 2 := by
        rw [hd3sq, hd23, hd1, mul_one, mul_one, mul_one]

/-- Full-triangle unweighted row-sum specialization $a = b = 1$:
$\sum_{n \ge 0} \bigl(\sum_{m=0}^n \binom{n}{m}^{-1}\bigr) x^n =
-\frac{2 \log(1 - x)}{(2 - x)^2} + \frac{x}{(1 - x)(2 - x)} + \frac{1}{1 - x}$. -/
theorem rowSumFullSeries_eq :
    rowSumWeightedSeries 1 1 =
      -(2 * PowerSeries.logOf (1 - PowerSeries.X)) *
          Ring.inverse ((2 - PowerSeries.X) ^ 2) +
        PowerSeries.X * Ring.inverse ((1 - PowerSeries.X) * (2 - PowerSeries.X)) +
        Ring.inverse (1 - PowerSeries.X) := by
  have h := rowSumWeightedSeries_eq (a := 1) (b := 1) (by norm_num)
  have hlog :
      PowerSeries.logOf
          ((1 - PowerSeries.C (1 : ℚ) * PowerSeries.X) *
            (1 - PowerSeries.C (1 : ℚ) * PowerSeries.X)) =
        2 * PowerSeries.logOf (1 - PowerSeries.X) := by
    simp only [map_one, one_mul, ← sq]
    exact logOf_ps_sq (by simp)
  have h2 : PowerSeries.C ((1 : ℚ) + 1) = (2 : PowerSeries ℚ) := by
    rw [map_add, map_one, one_add_one_eq_two]
  rw [h, hlog, h2]
  simp only [mul_one, one_pow, map_one, one_mul]
  ring

/-- Diagonal-sum generating function $A_{\mathrm{diag}}(x) = A(x, x) =
\sum_{n \ge 0} \bigl(\sum_{m=0}^{\lfloor n/2 \rfloor} \binom{n - m}{m}^{-1}\bigr) x^n$. -/
noncomputable def diagSumSeries : PowerSeries ℚ :=
  diagSubst genFunA

/-- Definitional unfolding of `Papers.arxiv_2602_07822.diagSumSeries`. -/
theorem diagSumSeries_def : diagSumSeries = diagSubst genFunA := by rfl

@[simp, grind =]
theorem coeff_diagSumSeries (n : ℕ) :
    PowerSeries.coeff n diagSumSeries =
      ∑ m ∈ Finset.range (n / 2 + 1), recipBinom (n - m) m := by
  rw [diagSumSeries_def, coeff_diagSubst]
  have hsub : Finset.range (n / 2 + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m _ ↦ bivCoeff_genFunA (n - m) m
  · intro m hm hnot
    simp only [Finset.mem_range, not_lt] at hm hnot
    rw [bivCoeff_genFunA, recipBinom_of_lt (by omega)]

/-- Repaired closed-form identity for the diagonal sum generating function $A_{\mathrm{diag}}(x)$:
$A_{\mathrm{diag}}(x) = \frac{2x + 1}{(x - 1)(x + 1)(x^2 - x - 1)} -
\frac{x \log((1 - x)^2 (1 + x))}{(1 + x - x^2)^2}$. -/
theorem diagSumSeries_eq :
    diagSumSeries =
      (2 * PowerSeries.X + 1) *
          Ring.inverse
            ((PowerSeries.X - 1) * (PowerSeries.X + 1) *
              (PowerSeries.X ^ 2 - PowerSeries.X - 1)) -
        PowerSeries.X *
          PowerSeries.logOf ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)) *
          Ring.inverse ((1 + PowerSeries.X - PowerSeries.X ^ 2) ^ 2) := by
  rw [diagSumSeries_def, genFunA_def, map_add, map_add, map_mul, map_neg, map_mul, map_mul,
    map_mul, map_pow, diagSubst_X_zero, diagSubst_X_one,
    diagSubst_formalLog (by simp),
    diagSubst_ringInverse (isUnit_one_add_X_one_sub_mul.pow 2),
    diagSubst_ringInverse
      (isUnit_one_sub_X_zero_mul_X_one.mul isUnit_one_add_X_one_sub_mul),
    diagSubst_ringInverse isUnit_one_sub_X_zero]
  simp only [map_mul, map_sub, map_add, map_pow, map_one, diagSubst_X_zero, diagSubst_X_one]
  let X : PowerSeries ℚ := PowerSeries.X
  have hlog_arg : (1 - X) * (1 - X * X) = (1 - X) ^ 2 * (1 + X) := by ring
  have hd3_arg : 1 + X - X * X = 1 + X - X ^ 2 := by ring
  rw [hlog_arg, hd3_arg]
  let u1 : PowerSeries ℚ := 1 - X
  let u2 : PowerSeries ℚ := 1 - X * X
  let u3 : PowerSeries ℚ := 1 + X - X ^ 2
  let den : PowerSeries ℚ := (X - 1) * (X + 1) * (X ^ 2 - X - 1)
  have hu1 : IsUnit u1 := isUnit_ps_of_constantCoeff_ne_zero (by simp [u1, X])
  have hu2 : IsUnit u2 := isUnit_ps_of_constantCoeff_ne_zero (by simp [u2, X])
  have hu3 : IsUnit u3 := isUnit_ps_of_constantCoeff_ne_zero (by simp [u3, X])
  have hden_eq : den = u2 * u3 := by dsimp only [den, u2, u3]; ring
  have hrat :
      (X * X ^ 2) * Ring.inverse (u2 * u3) + Ring.inverse u1 =
        (2 * X + 1) * Ring.inverse den := by
    rw [hden_eq]
    have hu_all : IsUnit (u1 * (u2 * u3)) := hu1.mul (hu2.mul hu3)
    refine hu_all.mul_left_cancel ?_
    have h1 : u1 * Ring.inverse u1 = 1 := Ring.mul_inverse_cancel u1 hu1
    have h23 : (u2 * u3) * Ring.inverse (u2 * u3) = 1 :=
      Ring.mul_inverse_cancel _ (hu2.mul hu3)
    calc
      u1 * (u2 * u3) * ((X * X ^ 2) * Ring.inverse (u2 * u3) + Ring.inverse u1)
        = u1 * (X * X ^ 2) * ((u2 * u3) * Ring.inverse (u2 * u3)) +
            (u2 * u3) * (u1 * Ring.inverse u1) := by ring
      _ = u1 * (X * X ^ 2) + u2 * u3 := by rw [h23, h1, mul_one, mul_one]
      _ = u1 * (2 * X + 1) := by dsimp only [u1, u2, u3]; ring
      _ = u1 * (2 * X + 1) * ((u2 * u3) * Ring.inverse (u2 * u3)) := by rw [h23, mul_one]
      _ = u1 * (u2 * u3) * ((2 * X + 1) * Ring.inverse (u2 * u3)) := by ring
  change -(X * PowerSeries.logOf ((1 - X) ^ 2 * (1 + X))) * Ring.inverse (u3 ^ 2) +
      (X * X ^ 2) * Ring.inverse (u2 * u3) + Ring.inverse u1 =
    (2 * X + 1) * Ring.inverse den -
      X * PowerSeries.logOf ((1 - X) ^ 2 * (1 + X)) * Ring.inverse (u3 ^ 2)
  linear_combination hrat

end RowAndDiagSums

/-! ### Compiled-Source Discrepancy Disproofs for `A_row` and `A_diag` -/

section CompiledSourceErrata

/-- **Erratum 5 (`A_row`, lines 687--690)**: at $a = 2, b = 1$, the printed formula
$-\frac{b \log((1 - ax)(1 - bx))}{(1 - abx + b)^2} + \frac{b^2 x}{(1 - bx)(1 - abx + b)} +
\frac{1}{1 - ax}$ differs from `rowSumWeightedSeries 2 1` (already at $x^1$: $13/4 \ne 3$). -/
theorem erratum_printed_A_row_ne :
    -(PowerSeries.logOf ((1 - 2 * PowerSeries.X) * (1 - PowerSeries.X)) *
          Ring.inverse ((2 - 2 * PowerSeries.X : PowerSeries ℚ) ^ 2)) +
        PowerSeries.X *
          Ring.inverse ((1 - PowerSeries.X) * (2 - 2 * PowerSeries.X : PowerSeries ℚ)) +
        Ring.inverse (1 - 2 * PowerSeries.X : PowerSeries ℚ) ≠
      rowSumWeightedSeries 2 1 := by
  intro h
  have hr := rowSumWeightedSeries_eq (a := 2) (b := 1) (by norm_num)
  have heq := h.trans hr
  let X : PowerSeries ℚ := PowerSeries.X
  let L : PowerSeries ℚ := PowerSeries.logOf ((1 - 2 * X) * (1 - X))
  have hc2 : PowerSeries.C (2 : ℚ) = 2 := map_ofNat PowerSeries.C 2
  have hc3 : PowerSeries.C ((2 : ℚ) + 1) = 3 := by
    rw [map_add, map_ofNat, map_one]; norm_num
  simp only [mul_one, one_pow, map_one, one_mul, hc2, hc3] at heq
  have hu1 : IsUnit (1 - X) := isUnit_ps_of_constantCoeff_ne_zero (by simp [X])
  have hu2 : IsUnit (2 - 2 * X) :=
    isUnit_ps_of_constantCoeff_ne_zero (by simp [X, map_ofNat])
  have hu3 : IsUnit (3 - 2 * X) :=
    isUnit_ps_of_constantCoeff_ne_zero (by simp [X, map_ofNat])
  have hcl := congrArg ((1 - X) * (2 - 2 * X) ^ 2 * (3 - 2 * X) ^ 2 * ·) heq
  have hi2sq : (2 - 2 * X) ^ 2 * Ring.inverse ((2 - 2 * X) ^ 2) = 1 :=
    Ring.mul_inverse_cancel _ (hu2.pow 2)
  have hi3sq : (3 - 2 * X) ^ 2 * Ring.inverse ((3 - 2 * X) ^ 2) = 1 :=
    Ring.mul_inverse_cancel _ (hu3.pow 2)
  have hi12 : ((1 - X) * (2 - 2 * X)) * Ring.inverse ((1 - X) * (2 - 2 * X)) = 1 :=
    Ring.mul_inverse_cancel _ (hu1.mul hu2)
  have hi13 : ((1 - X) * (3 - 2 * X)) * Ring.inverse ((1 - X) * (3 - 2 * X)) = 1 :=
    Ring.mul_inverse_cancel _ (hu1.mul hu3)
  have hdiff :
      (1 - X) * (2 - 2 * X) ^ 2 * (3 - 2 * X) ^ 2 *
          (-(L * Ring.inverse ((2 - 2 * X) ^ 2)) +
            X * Ring.inverse ((1 - X) * (2 - 2 * X)) -
            (-((2 * L) * Ring.inverse ((3 - 2 * X) ^ 2)) +
              X * Ring.inverse ((1 - X) * (3 - 2 * X)))) = 0 := by
    dsimp only [X, L]
    linear_combination hcl
  have hsimp :
      -(L * (1 - X) * (3 - 2 * X) ^ 2) + X * (2 - 2 * X) * (3 - 2 * X) ^ 2 +
          2 * L * (1 - X) * (2 - 2 * X) ^ 2 - X * (3 - 2 * X) * (2 - 2 * X) ^ 2 = 0 := by
    calc
      -(L * (1 - X) * (3 - 2 * X) ^ 2) + X * (2 - 2 * X) * (3 - 2 * X) ^ 2 +
            2 * L * (1 - X) * (2 - 2 * X) ^ 2 - X * (3 - 2 * X) * (2 - 2 * X) ^ 2
        = -(L * (1 - X) * (3 - 2 * X) ^ 2) * ((2 - 2 * X) ^ 2 * Ring.inverse ((2 - 2 * X) ^ 2)) +
            X * (2 - 2 * X) * (3 - 2 * X) ^ 2 *
              (((1 - X) * (2 - 2 * X)) * Ring.inverse ((1 - X) * (2 - 2 * X))) +
            2 * L * (1 - X) * (2 - 2 * X) ^ 2 *
              ((3 - 2 * X) ^ 2 * Ring.inverse ((3 - 2 * X) ^ 2)) -
            X * (3 - 2 * X) * (2 - 2 * X) ^ 2 *
              (((1 - X) * (3 - 2 * X)) * Ring.inverse ((1 - X) * (3 - 2 * X))) := by
            rw [hi2sq, hi12, hi3sq, hi13, mul_one, mul_one, mul_one, mul_one]
      _ = (1 - X) * (2 - 2 * X) ^ 2 * (3 - 2 * X) ^ 2 *
            (-(L * Ring.inverse ((2 - 2 * X) ^ 2)) +
              X * Ring.inverse ((1 - X) * (2 - 2 * X)) -
              (-((2 * L) * Ring.inverse ((3 - 2 * X) ^ 2)) +
                X * Ring.inverse ((1 - X) * (3 - 2 * X)))) := by ring
      _ = 0 := hdiff
  have hpoly : L * (-1 - 3 * X + 8 * X ^ 2 - 4 * X ^ 3) +
      X * (6 - 10 * X + 4 * X ^ 2) = 0 := by
    linear_combination hsimp
  have hc1 := congrArg (PowerSeries.coeff 1) hpoly
  have hL1 : PowerSeries.coeff 1 L = -3 := by
    have hmul : L = PowerSeries.logOf (1 - 2 * X) + PowerSeries.logOf (1 - X) :=
      PowerSeries.logOf_mul (by simp [X]) (by simp [X])
    rw [hmul, map_add, PowerSeries.logOf_eq, PowerSeries.logOf_eq, sub_sub_cancel_left,
      sub_sub_cancel_left,
      PowerSeries.coeff_one_subst (by simp [X]) (PowerSeries.log ℚ),
      PowerSeries.coeff_one_subst (by simp [X]) (PowerSeries.log ℚ),
      PowerSeries.coeff_log]
    simp [X]
    norm_num
  have hL0 : PowerSeries.constantCoeff L = 0 := by
    dsimp only [L]; exact PowerSeries.constantCoeff_logOf (by simp [X])
  have h1 : PowerSeries.coeff 1 (L * (-1 - 3 * X + 8 * X ^ 2 - 4 * X ^ 3)) = 3 := by
    rw [PowerSeries.coeff_one_mul, hL1, hL0]
    simp [X]
  have h2 : PowerSeries.coeff 1 (X * (6 - 10 * X + 4 * X ^ 2)) = 6 := by
    rw [show X = PowerSeries.X from rfl, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_zero_eq_constantCoeff]
    simp [map_ofNat]
  rw [map_add, h1, h2, map_zero] at hc1
  norm_num at hc1

/-- **Erratum 6 (`A_diag`, line 708)**: the printed denominator $(1 - x - x^2)^2$ on the
logarithmic term of $A_{\mathrm{diag}}(x)$ differs from $(1 + x - x^2)^2 = (x^2 - x - 1)^2$
(disproved at $x^3$). -/
theorem erratum_printed_A_diag_ne :
    (2 * PowerSeries.X + 1) *
          Ring.inverse
            ((PowerSeries.X - 1) * (PowerSeries.X + 1) *
              (PowerSeries.X ^ 2 - PowerSeries.X - 1)) -
        PowerSeries.X *
          PowerSeries.logOf ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)) *
          Ring.inverse ((1 - PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries ℚ) ^ 2) ≠
      diagSumSeries := by
  intro h
  let X : PowerSeries ℚ := PowerSeries.X
  let L : PowerSeries ℚ := PowerSeries.logOf ((1 - X) ^ 2 * (1 + X))
  let d_ok : PowerSeries ℚ := (1 + X - X ^ 2) ^ 2
  let d_bad : PowerSeries ℚ := (1 - X - X ^ 2) ^ 2
  have heq := h.trans diagSumSeries_eq
  have hdiff : X * L * Ring.inverse d_bad = X * L * Ring.inverse d_ok := by
    dsimp only [X, L, d_ok, d_bad]; linear_combination -heq
  have hu_ok : IsUnit d_ok := by
    dsimp only [d_ok]; exact (isUnit_ps_of_constantCoeff_ne_zero (by simp [X])).pow 2
  have hu_bad : IsUnit d_bad := by
    dsimp only [d_bad]; exact (isUnit_ps_of_constantCoeff_ne_zero (by simp [X])).pow 2
  have hcl : X * L * d_ok = X * L * d_bad := by
    calc
      X * L * d_ok
        = X * L * (d_bad * Ring.inverse d_bad) * d_ok := by
            rw [Ring.mul_inverse_cancel _ hu_bad, mul_one]
      _ = (X * L * Ring.inverse d_bad) * d_bad * d_ok := by ring
      _ = (X * L * Ring.inverse d_ok) * d_bad * d_ok := by rw [hdiff]
      _ = X * L * d_bad * (d_ok * Ring.inverse d_ok) := by ring
      _ = X * L * d_bad := by rw [Ring.mul_inverse_cancel _ hu_ok, mul_one]
  have hsub : X * L * (d_ok - d_bad) = 0 := by linear_combination hcl
  have h4 : d_ok - d_bad = 4 * X * (1 - X ^ 2) := by dsimp only [d_ok, d_bad]; ring
  rw [h4] at hsub
  have hmul : X * (X * (PowerSeries.C 4 * (L * (1 - X ^ 2)))) = 0 := by
    rw [map_ofNat]; linear_combination hsub
  have hc3 := congrArg (PowerSeries.coeff 3) hmul
  rw [show X = PowerSeries.X from rfl, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, map_zero] at hc3
  have hL0 : PowerSeries.constantCoeff L = 0 := by
    dsimp only [L]; exact PowerSeries.constantCoeff_logOf (by simp [X])
  have hL1 : PowerSeries.coeff 1 L = -1 := by
    have hsplit : L = PowerSeries.C 2 * PowerSeries.logOf (1 - X) + PowerSeries.logOf (1 + X) := by
      dsimp only [L]
      rw [map_ofNat, PowerSeries.logOf_mul (by simp [X]) (by simp [X]), logOf_ps_sq (by simp [X])]
    rw [hsplit, map_add, PowerSeries.coeff_C_mul, PowerSeries.logOf_eq, PowerSeries.logOf_eq,
      sub_sub_cancel_left, add_sub_cancel_left,
      PowerSeries.coeff_one_subst (by simp [X]) (PowerSeries.log ℚ),
      PowerSeries.coeff_one_subst (by simp [X]) (PowerSeries.log ℚ),
      PowerSeries.coeff_log]
    simp [X]
    norm_num
  have hprod : PowerSeries.coeff 1 (L * (1 - PowerSeries.X ^ 2)) = -1 := by
    rw [PowerSeries.coeff_one_mul, hL1, hL0]
    simp
  rw [hprod] at hc3
  norm_num at hc3

end CompiledSourceErrata

end Papers.arxiv_2602_07822
