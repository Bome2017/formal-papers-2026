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
public import PaperLib.Analysis.OrthogonalPolynomials.Charlier
public import PaperLib.Analysis.OrthogonalPolynomials.CharlierZeros
public import PaperLib.Analysis.OrthogonalPolynomials.CharlierPoisson
public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
public import PaperLib.Probability.Moments.Hamburger
public import TauCeti.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Exponential

/-!
# Positive Orthogonality and the Charlier Locus

This module formalizes Section 6 of Kyle Singh, *Fixed-lowering $\mathfrak{sl}_2$-triples for
Laurent-shift operators: exact stencil endpoints and recurrence locality* (`arXiv:2608.09962`).

## Main definitions

* `Papers.«arxiv-2608.09962».charlierShear`: the affine-rational shear
  $g(S) = -a + (a + \beta) S^{-1} \in \mathcal{L}_1$.
* `Papers.«arxiv-2608.09962».monicCharlierPoly`: the classical monic Charlier polynomials
  $C_n(x; a)$ of parameter $a$.
* `Papers.«arxiv-2608.09962».poissonWeight` and
  `Papers.«arxiv-2608.09962».translatedPoissonMeasure`: the Poisson weights $e^{-a} a^k / k!$ and
  translated Poisson measure supported at $x = k - a - \beta$ ($k \ge 0$).
* `Papers.«arxiv-2608.09962».IsOrthogonalMeasure`: orthogonality of a polynomial sequence with
  respect to a positive Borel measure on $\mathbb{R}$ having infinite support and finite moments
  of all orders.

## Main statements

* `Papers.«arxiv-2608.09962».monicCharlierPoly_egf`,
  `Papers.«arxiv-2608.09962».monicCharlierPoly_eq_sum_descPochhammer`,
  `Papers.«arxiv-2608.09962».monicCharlierPoly_eq_smul_charlierPoly`, and
  `Papers.«arxiv-2608.09962».eigenPoly_charlierShear_eq_comp` (`eq:charlier-egf`,
  `eq:charlier-identification`).
* `Papers.«arxiv-2608.09962».charlier_normalH_half`,
  `Papers.«arxiv-2608.09962».charlier_eigenvalue_iff_difference_eq`,
  `Papers.«arxiv-2608.09962».charlier_translated_difference_eq`,
  `Papers.«arxiv-2608.09962».monicCharlierPoly_difference_eq`,
  `Papers.«arxiv-2608.09962».eigenPoly_charlierShear_recurrence`, and
  `Papers.«arxiv-2608.09962».monicCharlierPoly_recurrence` (`cor:charlier-equation`,
  `eq:translated-charlier-equation`, `eq:charlier-recurrence`).
* `Papers.«arxiv-2608.09962».translatedPoissonMeasure_eq_map_poissonMeasure`,
  `Papers.«arxiv-2608.09962».isOrthogonalMeasure_eigenPoly_charlierShear`,
  `Papers.«arxiv-2608.09962».charlier_measure_unique`,
  `Papers.«arxiv-2608.09962».positive_orthogonality_iff`, and
  `Papers.«arxiv-2608.09962».charlier_positive_orthogonality_summary` (`thm:positive`).

## Source correspondence

* `thm:positive`, `eq:charlier-g`, `eq:charlier-egf`, `eq:charlier-recurrence`,
  `eq:charlier-identification`, `cor:charlier-equation`, `eq:translated-charlier-equation` in
  `main-3.tex` (`arXiv:2608.09962`).
-/

public noncomputable section

namespace Papers.arxiv_2608_09962

open Polynomial LaurentPolynomial MeasureTheory
open scoped ENNReal NNReal PowerSeries Topology Nat

section Definitions

/-- The Charlier-locus shear $g(S) = -a + (a + \beta) S^{-1} \in \mathbb{R}[S, S^{-1}]$
(`eq:charlier-g`). -/
@[expose] def charlierShear (a β : ℝ) : ℝ[T;T⁻¹] :=
  LaurentPolynomial.C (-a) + LaurentPolynomial.C (a + β) * LaurentPolynomial.T (-1)

lemma charlierShear_def (a β : ℝ) :
    charlierShear a β =
      LaurentPolynomial.C (-a) + LaurentPolynomial.C (a + β) * LaurentPolynomial.T (-1) := rfl

/-- The classical monic Charlier polynomial $C_n(x; a)$ of degree $n$ and parameter $a$,
realized as the eigenpolynomial of the pure-constant shear $g(S) = -a$. -/
@[expose] def monicCharlierPoly (a : ℝ) (n : ℕ) : ℝ[X] :=
  eigenPoly (charlierShear a (-a)) n

lemma monicCharlierPoly_def (a : ℝ) (n : ℕ) :
    monicCharlierPoly a n = eigenPoly (charlierShear a (-a)) n := rfl

/-- The Poisson probability weight $e^{-a} a^k / k!$ at $k \in \mathbb{N}$. -/
@[expose] def poissonWeight (a : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-a) * a ^ k / (k.factorial : ℝ)

lemma poissonWeight_def (a : ℝ) (k : ℕ) :
    poissonWeight a k = Real.exp (-a) * a ^ k / (k.factorial : ℝ) := rfl

/-- The translated Poisson measure
$\sum_{k=0}^{\infty} \frac{e^{-a} a^k}{k!} \delta_{k - a - \beta}$ on $\mathbb{R}$
(`thm:positive`). -/
@[expose] def translatedPoissonMeasure (a β : ℝ) : Measure ℝ :=
  Measure.sum fun k : ℕ ↦
    ENNReal.ofReal (poissonWeight a k) • Measure.dirac ((k : ℝ) - a - β)

lemma translatedPoissonMeasure_def (a β : ℝ) :
    translatedPoissonMeasure a β =
      Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (poissonWeight a k) • Measure.dirac ((k : ℝ) - a - β) := rfl

/-- Positive Borel orthogonality of a polynomial sequence $\{p_n\}_{n \ge 0}$ on $\mathbb{R}$
with infinite support and finite moments of all orders (`thm:positive`). -/
def IsOrthogonalMeasure (p : ℕ → ℝ[X]) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧
  (∀ s : Finset ℝ, μ (↑s)ᶜ ≠ 0) ∧
  (∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) μ) ∧
  (∀ m n : ℕ, m ≠ n → ∫ x, (p m).eval x * (p n).eval x ∂μ = 0) ∧
  (∀ n : ℕ, 0 < ∫ x, ((p n).eval x) ^ 2 ∂μ)

lemma isOrthogonalMeasure_iff (p : ℕ → ℝ[X]) (μ : Measure ℝ) :
    IsOrthogonalMeasure p μ ↔
      IsFiniteMeasure μ ∧
      (∀ s : Finset ℝ, μ (↑s)ᶜ ≠ 0) ∧
      (∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) μ) ∧
      (∀ m n : ℕ, m ≠ n → ∫ x, (p m).eval x * (p n).eval x ∂μ = 0) ∧
      (∀ n : ℕ, 0 < ∫ x, ((p n).eval x) ^ 2 ∂μ) := Iff.rfl

end Definitions

section CharlierPolynomials

private lemma laurentToSeriesD_C (r : ℝ) :
    laurentToSeriesD (LaurentPolynomial.C r : ℝ[T;T⁻¹]) = PowerSeries.C r := by
  rw [LaurentPolynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
    PowerSeries.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one]

private lemma derivative_exp_subst_smul_X (c : ℝ) :
    (d⁄dX : PowerSeries ℝ → PowerSeries ℝ) ((PowerSeries.exp ℝ).subst (c • PowerSeries.X)) =
      c • (PowerSeries.exp ℝ).subst (c • PowerSeries.X) := by
  rw [PowerSeries.derivative_subst (.of_constantCoeff_zero' (by simp)), PowerSeries.derivative_exp,
    Derivation.map_smul, PowerSeries.derivative_X, ← Algebra.algebraMap_eq_smul_one,
    ← Algebra.commutes c _, ← Algebra.smul_def]

private lemma shearSimilaritySeries_charlierShear (a β : ℝ) :
    shearSimilaritySeries (charlierShear a β) =
      (PowerSeries.exp ℝ).subst ((-a) • PowerSeries.X) * oneAddPow (a + β) := by
  let S_exp : PowerSeries ℝ :=
    (PowerSeries.exp ℝ).subst ((-a) • PowerSeries.X) * oneAddPow (a + β)
  have hS0 : PowerSeries.constantCoeff S_exp = 1 := by
    dsimp only [S_exp]
    rw [map_mul, PowerSeries.constantCoeff_subst_exp (by simp), constantCoeff_oneAddPow, mul_one]
  have hg_mul : laurentToSeriesD (charlierShear a β) * (1 + PowerSeries.X) =
      (-a) • (1 + PowerSeries.X) + (a + β) • (1 : PowerSeries ℝ) := by
    rw [charlierShear_def, map_add, map_mul, laurentToSeriesD_C, laurentToSeriesD_C,
      PowerSeries.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one,
      PowerSeries.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, add_mul, smul_mul_assoc,
      one_mul, smul_mul_assoc, Algebra.smul_mul_assoc, one_mul, laurentToSeriesD_T_mul_one_add_X]
    have h0 : (-1 : ℤ) + 1 = 0 := by ring
    rw [h0, LaurentPolynomial.T_zero, map_one]
  have hdS_mul : d⁄dX S_exp * (1 + PowerSeries.X) =
      (laurentToSeriesD (charlierShear a β) * S_exp) * (1 + PowerSeries.X) := by
    calc d⁄dX S_exp * (1 + PowerSeries.X)
        = (d⁄dX ((PowerSeries.exp ℝ).subst ((-a) • PowerSeries.X)) * oneAddPow (a + β)) *
              (1 + PowerSeries.X) +
            (PowerSeries.exp ℝ).subst ((-a) • PowerSeries.X) *
              (d⁄dX (oneAddPow (a + β)) * (1 + PowerSeries.X)) := by
          dsimp only [S_exp]; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
      _ = ((-a) • (PowerSeries.exp ℝ).subst ((-a) • PowerSeries.X) * oneAddPow (a + β)) *
              (1 + PowerSeries.X) +
            (PowerSeries.exp ℝ).subst ((-a) • PowerSeries.X) * ((a + β) • oneAddPow (a + β)) := by
          rw [derivative_exp_subst_smul_X, derivative_oneAddPow_mul_one_add_X]
      _ = ((-a) • (1 + PowerSeries.X) + (a + β) • (1 : PowerSeries ℝ)) * S_exp := by
          dsimp only [S_exp]; simp only [Algebra.smul_def]; ring
      _ = (laurentToSeriesD (charlierShear a β) * S_exp) * (1 + PowerSeries.X) := by
          rw [← hg_mul]; ring
  have hdS : d⁄dX S_exp = laurentToSeriesD (charlierShear a β) * S_exp := by
    have hinv := congrArg (· * laurentToSeriesD (LaurentPolynomial.T (-1) : ℝ[T;T⁻¹])) hdS_mul
    simp only [mul_assoc, ← laurentToSeriesD_T_one, ← map_mul, ← LaurentPolynomial.T_add,
      add_neg_cancel, LaurentPolynomial.T_zero, map_one, mul_one] at hinv
    exact hinv
  let Q : PowerSeries ℝ := S_exp * shearSimilaritySeries (-charlierShear a β)
  have hQ0 : PowerSeries.constantCoeff Q = 1 := by
    dsimp only [Q]; rw [map_mul, hS0, constantCoeff_shearSimilaritySeries, mul_one]
  have hdQ : d⁄dX Q = 0 := by
    dsimp only [Q]; rw [Derivation.leibniz, hdS, derivative_shearSimilaritySeries, map_neg,
      smul_eq_mul, smul_eq_mul, neg_mul]; ring
  have hQ1 : Q = 1 := PowerSeries.derivative.ext (by rw [hdQ, PowerSeries.derivative_one])
    (by rw [hQ0, map_one])
  calc shearSimilaritySeries (charlierShear a β)
      = Q * shearSimilaritySeries (charlierShear a β) := by rw [hQ1, one_mul]
    _ = S_exp * (shearSimilaritySeries (-charlierShear a β) *
          shearSimilaritySeries (charlierShear a β)) := by dsimp only [Q]; ring
    _ = S_exp := by rw [shearSimilaritySeries_neg_mul, mul_one]

private lemma derivative_rescale_exp (c : ℝ) :
    d⁄dX (PowerSeries.rescale c (PowerSeries.exp ℝ)) =
      c • PowerSeries.rescale c (PowerSeries.exp ℝ) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    PowerSeries.coeff_smul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [smul_eq_mul, map_div₀, map_one, map_natCast, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, pow_succ]
  simp
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hne]

private lemma exp_subst_smul_X_eq_rescale (c : ℝ) :
    (PowerSeries.exp ℝ).subst (c • PowerSeries.X) = PowerSeries.rescale c (PowerSeries.exp ℝ) := by
  let P : PowerSeries ℝ := (PowerSeries.exp ℝ).subst (c • PowerSeries.X) *
    PowerSeries.rescale (-c) (PowerSeries.exp ℝ)
  have hP0 : PowerSeries.constantCoeff P = 1 := by
    dsimp only [P]
    rw [map_mul, PowerSeries.constantCoeff_subst_exp (by simp),
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp, mul_one]
  have hdP : d⁄dX P = 0 := by
    dsimp only [P]
    rw [Derivation.leibniz, derivative_exp_subst_smul_X, derivative_rescale_exp]
    simp only [Algebra.smul_def, Algebra.algebraMap_self_apply, map_neg]
    ring
  have hP1 : P = 1 := PowerSeries.derivative.ext (by rw [hdP, PowerSeries.derivative_one])
    (by rw [hP0, map_one])
  have hinv : PowerSeries.rescale (-c) (PowerSeries.exp ℝ) *
      PowerSeries.rescale c (PowerSeries.exp ℝ) = 1 := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, neg_add_cancel, PowerSeries.rescale_zero,
      RingHom.comp_apply, PowerSeries.constantCoeff_exp, map_one]
  calc (PowerSeries.exp ℝ).subst (c • PowerSeries.X)
      = (PowerSeries.exp ℝ).subst (c • PowerSeries.X) *
          (PowerSeries.rescale (-c) (PowerSeries.exp ℝ) *
            PowerSeries.rescale c (PowerSeries.exp ℝ)) := by rw [hinv, mul_one]
    _ = P * PowerSeries.rescale c (PowerSeries.exp ℝ) := by dsimp only [P]; ring
    _ = PowerSeries.rescale c (PowerSeries.exp ℝ) := by rw [hP1, one_mul]

private lemma ring_choose_mul_succ (c : ℝ) (n : ℕ) :
    Ring.choose c (n + 1) * ((n + 1 : ℕ) : ℝ) = Ring.choose (c - 1) n * c := by
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  refine mul_right_cancel₀ hfac ?_
  have h1 : Ring.choose c (n + 1) * (((n + 1).factorial : ℕ) : ℝ) =
      (descPochhammer ℤ (n + 1)).smeval c := by
    rw [mul_comm, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  have h2 : Ring.choose (c - 1) n * ((n.factorial : ℕ) : ℝ) =
      (descPochhammer ℤ n).smeval (c - 1) := by
    rw [mul_comm, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  calc Ring.choose c (n + 1) * ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)
      = Ring.choose c (n + 1) * (((n + 1).factorial : ℕ) : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]; ring
    _ = (descPochhammer ℤ (n + 1)).smeval c := h1
    _ = c * (descPochhammer ℤ n).smeval (c - 1) := by
          rw [descPochhammer_succ_left, Polynomial.smeval_mul, Polynomial.smeval_X,
            Polynomial.smeval_comp, Polynomial.smeval_sub, Polynomial.smeval_X,
            Polynomial.smeval_one, one_smul, pow_zero, pow_one]
    _ = Ring.choose (c - 1) n * c * (n.factorial : ℝ) := by rw [← h2]; ring

private lemma derivative_binomialSeries_mul_one_add_X (c : ℝ) :
    d⁄dX (PowerSeries.binomialSeries ℝ c) * (1 + PowerSeries.X) =
      c • PowerSeries.binomialSeries ℝ c := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero =>
    rw [mul_add, mul_one, map_add, PowerSeries.coeff_derivative, PowerSeries.coeff_zero_mul_X,
      PowerSeries.coeff_smul, PowerSeries.binomialSeries_coeff, PowerSeries.binomialSeries_coeff]
    simp
  | succ n =>
    rw [mul_add, mul_one, map_add, PowerSeries.coeff_derivative, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_derivative, PowerSeries.coeff_smul, PowerSeries.binomialSeries_coeff,
      PowerSeries.binomialSeries_coeff]
    simp only [smul_eq_mul, mul_one]
    have h1 : Ring.choose c (n + 1) = Ring.choose (c - 1) n + Ring.choose (c - 1) (n + 1) := by
      have h := Ring.choose_succ_succ (c - 1) n
      rwa [sub_add_cancel] at h
    have h2 := ring_choose_mul_succ c n
    have h3 := ring_choose_mul_succ c (n + 1)
    rw [h1] at h2 ⊢
    push_cast at h2 h3 ⊢
    linarith

private lemma oneAddPow_eq_binomialSeries (c : ℝ) :
    oneAddPow c = PowerSeries.binomialSeries ℝ c := by
  let P : PowerSeries ℝ := oneAddPow c * PowerSeries.binomialSeries ℝ (-c)
  have hP0 : PowerSeries.constantCoeff P = 1 := by
    dsimp only [P]
    rw [map_mul, constantCoeff_oneAddPow, PowerSeries.binomialSeries_constantCoeff, mul_one]
  have hdP : d⁄dX P = 0 := by
    have hd_mul : d⁄dX P * (1 + PowerSeries.X) = 0 := by
      calc d⁄dX P * (1 + PowerSeries.X)
          = (d⁄dX (oneAddPow c) * (1 + PowerSeries.X)) * PowerSeries.binomialSeries ℝ (-c) +
              oneAddPow c * (d⁄dX (PowerSeries.binomialSeries ℝ (-c)) * (1 + PowerSeries.X)) := by
            dsimp only [P]; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
        _ = (c • oneAddPow c) * PowerSeries.binomialSeries ℝ (-c) +
              oneAddPow c * ((-c) • PowerSeries.binomialSeries ℝ (-c)) := by
            rw [derivative_oneAddPow_mul_one_add_X, derivative_binomialSeries_mul_one_add_X]
        _ = 0 := by rw [smul_mul_assoc, Algebra.mul_smul_comm, neg_smul, add_neg_cancel]
    have hinv := congrArg (· * laurentToSeriesD (LaurentPolynomial.T (-1) : ℝ[T;T⁻¹])) hd_mul
    rw [zero_mul, mul_assoc, ← laurentToSeriesD_T_one, ← map_mul, ← LaurentPolynomial.T_add,
      add_neg_cancel, LaurentPolynomial.T_zero, map_one, mul_one] at hinv
    exact hinv
  have hP1 : P = 1 := PowerSeries.derivative.ext (by rw [hdP, PowerSeries.derivative_one])
    (by rw [hP0, map_one])
  have hinv : PowerSeries.binomialSeries ℝ (-c) * PowerSeries.binomialSeries ℝ c = 1 := by
    rw [← PowerSeries.binomialSeries_add, neg_add_cancel, PowerSeries.binomialSeries_zero]
  calc oneAddPow c
      = oneAddPow c * (PowerSeries.binomialSeries ℝ (-c) * PowerSeries.binomialSeries ℝ c) := by
          rw [hinv, mul_one]
    _ = P * PowerSeries.binomialSeries ℝ c := by dsimp only [P]; ring
    _ = PowerSeries.binomialSeries ℝ c := by rw [hP1, one_mul]

private lemma descPochhammer_comp_X_add_C_egf (c : ℝ) :
    egfOfSeq (fun n ↦ (descPochhammer ℝ n).comp (Polynomial.X + Polynomial.C c)) =
      PowerSeries.map Polynomial.C (oneAddPow c) * descFactorialEGF ℝ := by
  have hbin : PowerSeries.map Polynomial.C (oneAddPow c) * descFactorialEGF ℝ =
      PowerSeries.binomialSeries ℝ[X] (Polynomial.X + Polynomial.C c) := by
    rw [oneAddPow_eq_binomialSeries, descFactorialEGF_eq_binomialSeries, add_comm Polynomial.X,
      PowerSeries.binomialSeries_add]
    congr 1
    refine PowerSeries.ext fun k ↦ ?_
    rw [PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff, PowerSeries.binomialSeries_coeff,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, Ring.map_choose Polynomial.C c k]
  rw [hbin]
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_egfOfSeq, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
  have hring : (descPochhammer ℝ n).comp (Polynomial.X + Polynomial.C c) =
      (n.factorial : ℝ) • Ring.choose (Polynomial.X + Polynomial.C c) n := by
    rw [Nat.cast_smul_eq_nsmul ℝ n.factorial (Ring.choose (Polynomial.X + Polynomial.C c) n),
      ← Ring.descPochhammer_eq_factorial_smul_choose]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
        Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
        Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.natCast_comp, ih]
      ring
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hring, smul_smul, inv_mul_cancel₀ hfac_ne, one_smul]

@[simp]
lemma monicCharlierPoly_zero (a : ℝ) : monicCharlierPoly a 0 = 1 :=
  eigenPoly_zero _

theorem monicCharlierPoly_monic (a : ℝ) (n : ℕ) : (monicCharlierPoly a n).Monic :=
  eigenPoly_monic _ n

theorem monicCharlierPoly_natDegree (a : ℝ) (n : ℕ) : (monicCharlierPoly a n).natDegree = n :=
  eigenPoly_natDegree _ n

/-- Exponential generating function $\sum_{n=0}^{\infty} C_n(x; a) \frac{z^n}{n!} =
e^{-az}(1 + z)^x$ for the monic Charlier polynomials. -/
theorem monicCharlierPoly_egf (a : ℝ) :
    egfOfSeq (monicCharlierPoly a) =
      PowerSeries.map Polynomial.C ((PowerSeries.exp ℝ).subst ((-a) • PowerSeries.X)) *
        descFactorialEGF ℝ := by
  change egfOfSeq (eigenPoly (charlierShear a (-a))) = _
  rw [eigenPoly_egf, shearSimilaritySeries_charlierShear, add_neg_cancel,
    oneAddPow_eq_binomialSeries, PowerSeries.binomialSeries_zero, mul_one]

/-- Explicit falling-factorial expansion
$C_n(x; a) = \sum_{j=0}^{n} \binom{n}{j} (-a)^{n - j} x^{\underline{j}}$. -/
theorem monicCharlierPoly_eq_sum_descPochhammer (a : ℝ) (n : ℕ) :
    monicCharlierPoly a n =
      ∑ j ∈ Finset.range (n + 1),
        ((n.choose j : ℝ) * (-a) ^ (n - j)) • descPochhammer ℝ j := by
  have hcoeff := congrArg (PowerSeries.coeff n) (monicCharlierPoly_egf a)
  rw [coeff_egfOfSeq, exp_subst_smul_X_eq_rescale, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i
        (PowerSeries.map Polynomial.C (PowerSeries.rescale (-a) (PowerSeries.exp ℝ))) *
        PowerSeries.coeff j (descFactorialEGF ℝ)) n] at hcoeff
  have hmul := congrArg ((n.factorial : ℝ) • ·) hcoeff
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [smul_smul, mul_inv_cancel₀ hn0, one_smul, Finset.smul_sum] at hmul
  rw [hmul, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hjn : j ≤ n := Nat.lt_succ_iff.mp hj
  have hsub : n.succ - 1 - j = n - j := rfl
  rw [hsub, PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    coeff_descFactorialEGF, map_div₀, map_one, map_natCast, Nat.sub_sub_self hjn,
    Polynomial.C_mul', smul_smul, smul_smul, mul_assoc]
  congr 1
  have hfac : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnj0 : ((n - j).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  calc (n.factorial : ℝ) * ((-a) ^ (n - j) * (1 / ((n - j).factorial : ℝ)) * (j.factorial : ℝ)⁻¹)
      = (-a) ^ (n - j) * ((n.factorial : ℝ) * ((n - j).factorial : ℝ)⁻¹ * (j.factorial : ℝ)⁻¹) := by
          ring
    _ = (n.choose j : ℝ) * (-a) ^ (n - j) := by
          rw [← hfac]; field_simp [hj0, hnj0]

private def compShiftAlgHom (c : ℝ) : ℝ[X] →ₐ[ℝ] ℝ[X] :=
  Polynomial.aeval (Polynomial.X + Polynomial.C c)

private lemma compShiftAlgHom_apply (c : ℝ) (q : ℝ[X]) :
    compShiftAlgHom c q = q.comp (Polynomial.X + Polynomial.C c) := rfl

/-- Identification $p_n(x) = C_n(x + a + \beta; a)$ of the eigenbasis for
$g(S) = -a + (a + \beta) S^{-1}$ with translated monic Charlier polynomials
(`eq:charlier-identification`). -/
theorem eigenPoly_charlierShear_eq_comp (a β : ℝ) (n : ℕ) :
    eigenPoly (charlierShear a β) n =
      (monicCharlierPoly a n).comp (Polynomial.X + Polynomial.C (a + β)) := by
  have hmap_egf :
      PowerSeries.map (compShiftAlgHom (a + β)).toRingHom (egfOfSeq (monicCharlierPoly a)) =
      egfOfSeq (fun k ↦ (monicCharlierPoly a k).comp (Polynomial.X + Polynomial.C (a + β))) := by
    refine PowerSeries.ext fun k ↦ ?_
    rw [PowerSeries.coeff_map, coeff_egfOfSeq, coeff_egfOfSeq]
    change compShiftAlgHom (a + β) (((k.factorial : ℝ)⁻¹) • monicCharlierPoly a k) = _
    rw [map_smul, compShiftAlgHom_apply]
  have hmap_C : ∀ A : PowerSeries ℝ,
      PowerSeries.map (compShiftAlgHom (a + β)).toRingHom (PowerSeries.map Polynomial.C A) =
        PowerSeries.map Polynomial.C A := by
    intro A
    refine PowerSeries.ext fun k ↦ ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
    change compShiftAlgHom (a + β) (Polynomial.C (PowerSeries.coeff k A)) = _
    rw [compShiftAlgHom_apply, Polynomial.C_comp]
  have hmap_desc :
      PowerSeries.map (compShiftAlgHom (a + β)).toRingHom (descFactorialEGF ℝ) =
      PowerSeries.map Polynomial.C (oneAddPow (a + β)) * descFactorialEGF ℝ := by
    rw [← descPochhammer_comp_X_add_C_egf]
    refine PowerSeries.ext fun k ↦ ?_
    rw [PowerSeries.coeff_map, coeff_descFactorialEGF, coeff_egfOfSeq]
    change compShiftAlgHom (a + β) (((k.factorial : ℝ)⁻¹) • descPochhammer ℝ k) = _
    rw [map_smul, compShiftAlgHom_apply]
  have hegf : egfOfSeq (eigenPoly (charlierShear a β)) =
      egfOfSeq (fun k ↦ (monicCharlierPoly a k).comp (Polynomial.X + Polynomial.C (a + β))) := by
    rw [← hmap_egf, monicCharlierPoly_egf, map_mul, hmap_C, hmap_desc, ← mul_assoc,
      ← map_mul, eigenPoly_egf, shearSimilaritySeries_charlierShear]
  have hcoeff := congrArg (PowerSeries.coeff n) hegf
  rw [coeff_egfOfSeq, coeff_egfOfSeq] at hcoeff
  exact smul_right_injective ℝ[X]
    (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hcoeff

/-- Exponential generating function
$\sum_{n=0}^{\infty} p_n(x) \frac{z^n}{n!} = e^{-az}(1 + z)^{x + a + \beta}$ on the Charlier locus
(`eq:charlier-egf`). -/
theorem eigenPoly_charlierShear_egf (a β : ℝ) :
    egfOfSeq (eigenPoly (charlierShear a β)) =
      PowerSeries.map Polynomial.C
        ((PowerSeries.exp ℝ).subst ((-a) • PowerSeries.X) * oneAddPow (a + β)) *
        descFactorialEGF ℝ := by
  rw [eigenPoly_egf, shearSimilaritySeries_charlierShear]

end CharlierPolynomials

section CharlierDifferenceAndRecurrence

/-- Normal-form Cartan identity $\frac{H + \lambda}{2} = -a S + (x + 2a + \beta) -
(x + a + \beta) S^{-1}$ on the Charlier locus (`cor:charlier-equation`). -/
theorem charlier_normalH_half (a β lam : ℝ) :
    (1 / 2 : ℝ) • (normalH (charlierShear a β) lam + algebraMap ℝ (LaurentShiftAlg ℝ) lam) =
      (-a) • shiftS 1 + polyC (Polynomial.X + Polynomial.C (2 * a + β)) -
        polyC (Polynomial.X + Polynomial.C (a + β)) * shiftS (-1) := by
  have hnH : normalH (charlierShear a β) lam + algebraMap ℝ (LaurentShiftAlg ℝ) lam =
      2 * (opX + laurentEmbed (charlierShear a β)) * opD := by
    change 2 * (opX + laurentEmbed (charlierShear a β)) * opD -
      algebraMap ℝ (LaurentShiftAlg ℝ) lam + algebraMap ℝ (LaurentShiftAlg ℝ) lam = _
    exact sub_add_cancel _ _
  have hY : (opX : LaurentShiftAlg ℝ) + laurentEmbed (charlierShear a β) =
      polyC (Polynomial.X + Polynomial.C (a + β)) * shiftS (-1) - a • 1 := by
    have hX : (opX : LaurentShiftAlg ℝ) = polyC Polynomial.X * shiftS (-1) := rfl
    rw [hX, charlierShear_def, map_add, map_mul, laurentEmbed_C, laurentEmbed_C, laurentEmbed_T,
      ← algebraMap_laurentShiftAlg, ← algebraMap_laurentShiftAlg,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, neg_smul, map_add]
    calc polyC Polynomial.X * shiftS (-1) +
          (-(a • (1 : LaurentShiftAlg ℝ)) + (a + β) • (1 : LaurentShiftAlg ℝ) * shiftS (-1))
        = (polyC Polynomial.X + (a + β) • (1 : LaurentShiftAlg ℝ)) * shiftS (-1) -
            a • (1 : LaurentShiftAlg ℝ) := by noncomm_ring
      _ = (polyC Polynomial.X + polyC (Polynomial.C (a + β))) * shiftS (-1) -
            a • (1 : LaurentShiftAlg ℝ) := by
          rw [← Algebra.algebraMap_eq_smul_one, algebraMap_laurentShiftAlg]
  have hYD : ((opX : LaurentShiftAlg ℝ) + laurentEmbed (charlierShear a β)) * opD =
      (-a) • shiftS 1 + polyC (Polynomial.X + Polynomial.C (2 * a + β)) -
        polyC (Polynomial.X + Polynomial.C (a + β)) * shiftS (-1) := by
    have hd : (opD : LaurentShiftAlg ℝ) = shiftS 1 - 1 := rfl
    have hpoly : Polynomial.X + Polynomial.C (a + β) + Polynomial.C a =
        Polynomial.X + Polynomial.C (2 * a + β) := by
      rw [add_assoc, ← map_add]
      congr 2
      ring
    rw [hY, hd]
    calc (polyC (Polynomial.X + Polynomial.C (a + β)) * shiftS (-1) - a • (1 : LaurentShiftAlg ℝ)) *
          (shiftS 1 - 1)
        = polyC (Polynomial.X + Polynomial.C (a + β)) * (shiftS (-1) * shiftS 1) -
            polyC (Polynomial.X + Polynomial.C (a + β)) * shiftS (-1) -
            a • shiftS 1 + a • (1 : LaurentShiftAlg ℝ) := by noncomm_ring
      _ = (-a) • shiftS 1 + (polyC (Polynomial.X + Polynomial.C (a + β)) + polyC (Polynomial.C a)) -
            polyC (Polynomial.X + Polynomial.C (a + β)) * shiftS (-1) := by
          have hs : (shiftS (-1) : LaurentShiftAlg ℝ) * shiftS 1 = 1 := by simp
          rw [hs, mul_one, ← Algebra.algebraMap_eq_smul_one, algebraMap_laurentShiftAlg, neg_smul]
          abel
      _ = (-a) • shiftS 1 + polyC (Polynomial.X + Polynomial.C (2 * a + β)) -
            polyC (Polynomial.X + Polynomial.C (a + β)) * shiftS (-1) := by
          rw [← map_add, hpoly]
  have h2 : (2 : LaurentShiftAlg ℝ) = (2 : ℝ) • (1 : LaurentShiftAlg ℝ) := by
    rw [← Algebra.algebraMap_eq_smul_one, map_ofNat]
  rw [hnH, h2, smul_mul_assoc, one_mul, smul_mul_assoc, hYD, smul_smul]
  norm_num

/-- Translated Charlier difference equation
$-a p_n(x + 1) + (x + 2a + \beta) p_n(x) - (x + a + \beta) p_n(x - 1) = n p_n(x)$
(`eq:translated-charlier-equation`). -/
theorem charlier_translated_difference_eq (a β : ℝ) (n : ℕ) :
    (-a) • polyShift 1 (eigenPoly (charlierShear a β) n) +
      (Polynomial.X + Polynomial.C (2 * a + β)) * eigenPoly (charlierShear a β) n -
      (Polynomial.X + Polynomial.C (a + β)) * polyShift (-1) (eigenPoly (charlierShear a β) n) =
    (n : ℝ) • eigenPoly (charlierShear a β) n := by
  have hhalf := congrArg evalPolyHom (charlier_normalH_half a β 0)
  have hev := congrFun (congrArg DFunLike.coe hhalf) (eigenPoly (charlierShear a β) n)
  rw [map_zero, add_zero, map_smul, LinearMap.smul_apply, evalPolyHom_normalH_eigenPoly,
    sub_zero, smul_smul, map_sub, map_add, map_smul, map_mul] at hev
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    evalPolyHom_polyC, evalPolyHom_shiftS] at hev
  have hhalf_n : (1 / 2 : ℝ) * (2 * (n : ℝ)) = (n : ℝ) := by ring
  rw [hhalf_n] at hev
  exact hev.symm

/-- Classical Charlier difference equation
$-a C_n(x + 1; a) + (x + a) C_n(x; a) - x C_n(x - 1; a) = n C_n(x; a)$
(`cor:charlier-equation`). -/
theorem monicCharlierPoly_difference_eq (a : ℝ) (n : ℕ) :
    (-a) • polyShift 1 (monicCharlierPoly a n) +
      (Polynomial.X + Polynomial.C a) * monicCharlierPoly a n -
      Polynomial.X * polyShift (-1) (monicCharlierPoly a n) =
    (n : ℝ) • monicCharlierPoly a n := by
  have h := charlier_translated_difference_eq a (-a) n
  have h1 : 2 * a + -a = a := by ring
  have h2 : a + -a = 0 := add_neg_cancel a
  rw [h1, h2, map_zero, add_zero] at h
  exact h

/-- Three-term recurrence $x p_n = p_{n+1} + (n - \beta) p_n + a n p_{n-1}$ on the Charlier locus
(`eq:charlier-recurrence`). -/
theorem eigenPoly_charlierShear_recurrence (a β : ℝ) (n : ℕ) :
    Polynomial.X * eigenPoly (charlierShear a β) n =
      eigenPoly (charlierShear a β) (n + 1) +
        ((n : ℝ) - β) • eigenPoly (charlierShear a β) n +
        (a * (n : ℝ)) • eigenPoly (charlierShear a β) (n - 1) := by
  set p := eigenPoly (charlierShear a β)
  have hlem : evalPolyHom (laurentEmbed (charlierShear a β)) (p n) =
      (-a) • p n + (a + β) • polyShift (-1) (p n) := by
    rw [charlierShear_def, map_add, map_mul, laurentEmbed_C, laurentEmbed_C, laurentEmbed_T,
      map_add, LinearMap.add_apply, map_mul, mul_apply_eq_comp, evalPolyHom_polyC,
      evalPolyHom_polyC, evalPolyHom_shiftS, Polynomial.C_mul', Polynomial.C_mul']
  have hY : p (n + 1) =
      (Polynomial.X + Polynomial.C (a + β)) * polyShift (-1) (p n) - a • p n := by
    have hy := evalPolyHom_opY_eigenPoly (charlierShear a β) n
    change evalPolyHom (opX + laurentEmbed (charlierShear a β)) (p n) = p (n + 1) at hy
    rw [map_add, LinearMap.add_apply, evalPolyHom_opX, hlem] at hy
    rw [← hy, ← Polynomial.C_mul', ← Polynomial.C_mul', ← Polynomial.C_mul',
      map_add, map_neg, add_mul]
    ring
  have hD : polyShift 1 (p n) - p n = (n : ℝ) • p (n - 1) := by
    have hd := evalPolyHom_opD_eigenPoly (charlierShear a β) n
    rwa [evalPolyHom_opD] at hd
  have hdiff : (-a) • polyShift 1 (p n) +
      (Polynomial.X + Polynomial.C (2 * a + β)) * p n -
      (Polynomial.X + Polynomial.C (a + β)) * polyShift (-1) (p n) = (n : ℝ) • p n :=
    charlier_translated_difference_eq a β n
  have hpoly : Polynomial.X + Polynomial.C (2 * a + β) =
      Polynomial.X + Polynomial.C β + Polynomial.C a + Polynomial.C a := by
    rw [add_assoc, add_assoc, ← map_add, ← map_add]
    congr 2
    ring
  rw [hpoly, ← Polynomial.C_mul'] at hdiff
  have hcalc : (-a) • (polyShift 1 (p n) - p n) + (Polynomial.X + Polynomial.C β) * p n -
      p (n + 1) = (n : ℝ) • p n := by
    rw [hY, smul_sub, ← Polynomial.C_mul', ← Polynomial.C_mul', ← Polynomial.C_mul']
    calc Polynomial.C (-a) * polyShift 1 (p n) - Polynomial.C (-a) * p n +
          (Polynomial.X + Polynomial.C β) * p n -
          ((Polynomial.X + Polynomial.C (a + β)) * polyShift (-1) (p n) -
            Polynomial.C a * p n)
        = Polynomial.C (-a) * polyShift 1 (p n) +
            (Polynomial.X + Polynomial.C β + Polynomial.C a + Polynomial.C a) * p n -
            (Polynomial.X + Polynomial.C (a + β)) * polyShift (-1) (p n) := by
          rw [map_neg]; ring
      _ = (n : ℝ) • p n := hdiff
  rw [hD, smul_smul, neg_mul, neg_smul, add_mul, Polynomial.C_mul'] at hcalc
  have hrearr : Polynomial.X * p n =
      p (n + 1) + ((n : ℝ) • p n - β • p n) + (a * (n : ℝ)) • p (n - 1) := by
    linear_combination hcalc
  rw [sub_smul]
  exact hrearr

/-- Three-term recurrence $x C_n(x; a) = C_{n+1}(x; a) + (n + a) C_n(x; a) + a n C_{n-1}(x; a)$
for the classical monic Charlier polynomials. -/
theorem monicCharlierPoly_recurrence (a : ℝ) (n : ℕ) :
    Polynomial.X * monicCharlierPoly a n =
      monicCharlierPoly a (n + 1) +
        ((n : ℝ) + a) • monicCharlierPoly a n +
        (a * (n : ℝ)) • monicCharlierPoly a (n - 1) := by
  have h := eigenPoly_charlierShear_recurrence a (-a) n
  rwa [sub_neg_eq_add] at h

/-- Equivalence between the Cartan eigenvalue equation $H p = (2n - \lambda) p$ and the
translated Charlier difference equation (`cor:charlier-equation`,
`eq:translated-charlier-equation`). -/
theorem charlier_eigenvalue_iff_difference_eq (a β lam : ℝ) (n : ℕ) (p : ℝ[X]) :
    evalPolyHom (normalH (charlierShear a β) lam) p = (2 * (n : ℝ) - lam) • p ↔
      (-a) • polyShift 1 p + (Polynomial.X + Polynomial.C (2 * a + β)) * p -
        (Polynomial.X + Polynomial.C (a + β)) * polyShift (-1) p = (n : ℝ) • p := by
  have heq : evalPolyHom (normalH (charlierShear a β) lam) p = (2 * (n : ℝ) - lam) • p ↔
      (1 / 2 : ℝ) • (evalPolyHom (normalH (charlierShear a β) lam) p + lam • p) =
        (1 / 2 : ℝ) • ((2 * (n : ℝ) - lam) • p + lam • p) := by
    refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
    exact add_right_cancel (smul_right_injective ℝ[X] (by norm_num : (1 / 2 : ℝ) ≠ 0) h)
  have hlhs : (1 / 2 : ℝ) • (evalPolyHom (normalH (charlierShear a β) lam) p + lam • p) =
      (-a) • polyShift 1 p + (Polynomial.X + Polynomial.C (2 * a + β)) * p -
        (Polynomial.X + Polynomial.C (a + β)) * polyShift (-1) p := by
    have hhalf := congrArg evalPolyHom (charlier_normalH_half a β lam)
    have hev := congrFun (congrArg DFunLike.coe hhalf) p
    have hlam : evalPolyHom (algebraMap ℝ (LaurentShiftAlg ℝ) lam) p = lam • p := by
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
        one_apply_eq_self]
    rw [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, hlam] at hev
    rw [hev]
    simp only [map_sub, map_add, map_smul, map_mul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, mul_apply_eq_comp, evalPolyHom_polyC, evalPolyHom_shiftS]
    ring
  have hrhs : (1 / 2 : ℝ) • ((2 * (n : ℝ) - lam) • p + lam • p) = (n : ℝ) • p := by
    rw [← add_smul, smul_smul]
    congr 1
    ring
  rw [heq, hlhs, hrhs]

private lemma compShiftAlgHom_polyShift (c : ℝ) (j : ℤ) (u : ℝ[X]) :
    compShiftAlgHom c (polyShift j u) = polyShift j (compShiftAlgHom c u) := by
  rw [compShiftAlgHom_apply, polyShift_def, polyShift_def, compShiftAlgHom_apply,
    Polynomial.comp_assoc, Polynomial.comp_assoc]
  congr 1
  simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
  ring

/-- Under $x' = x + a + \beta$, the translated Charlier difference equation for
$p(x) = u(x + a + \beta)$ reduces to the classical Charlier difference equation for $u(x')$
(`cor:charlier-equation`). -/
theorem charlier_translated_difference_eq_iff_classical (a β : ℝ) (n : ℕ) (u : ℝ[X]) :
    ((-a) • polyShift 1 (u.comp (Polynomial.X + Polynomial.C (a + β))) +
      (Polynomial.X + Polynomial.C (2 * a + β)) *
        (u.comp (Polynomial.X + Polynomial.C (a + β))) -
      (Polynomial.X + Polynomial.C (a + β)) *
        polyShift (-1) (u.comp (Polynomial.X + Polynomial.C (a + β))) =
      (n : ℝ) • (u.comp (Polynomial.X + Polynomial.C (a + β)))) ↔
    ((-a) • polyShift 1 u + (Polynomial.X + Polynomial.C a) * u -
      Polynomial.X * polyShift (-1) u = (n : ℝ) • u) := by
  have hinj : Function.Injective (compShiftAlgHom (a + β)) := by
    intro u₁ u₂ h
    have hback := congrArg (compShiftAlgHom (-(a + β))) h
    simpa only [compShiftAlgHom_apply, Polynomial.comp_assoc, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.C_comp, add_assoc, ← map_add, neg_add_cancel, map_zero,
      add_zero, Polynomial.comp_X] using hback
  have htrans :
      ((-a) • polyShift 1 u + (Polynomial.X + Polynomial.C a) * u -
        Polynomial.X * polyShift (-1) u).comp (Polynomial.X + Polynomial.C (a + β)) =
      (-a) • polyShift 1 (u.comp (Polynomial.X + Polynomial.C (a + β))) +
        (Polynomial.X + Polynomial.C (2 * a + β)) * u.comp (Polynomial.X + Polynomial.C (a + β)) -
        (Polynomial.X + Polynomial.C (a + β)) *
          polyShift (-1) (u.comp (Polynomial.X + Polynomial.C (a + β))) := by
    have h2a : Polynomial.X + Polynomial.C (a + β) + Polynomial.C a =
        Polynomial.X + Polynomial.C (2 * a + β) := by
      rw [add_assoc, ← map_add]; congr 2; ring
    rw [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.smul_comp, Polynomial.mul_comp,
      Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, h2a,
      ← compShiftAlgHom_apply, ← compShiftAlgHom_apply, ← compShiftAlgHom_apply,
      compShiftAlgHom_polyShift, compShiftAlgHom_polyShift, compShiftAlgHom_apply]
  refine ⟨fun h ↦ hinj ?_, fun h ↦ ?_⟩
  · rw [compShiftAlgHom_apply, compShiftAlgHom_apply, htrans, h, Polynomial.smul_comp]
  · have h1 := congrArg (fun q : ℝ[X] ↦ q.comp (Polynomial.X + Polynomial.C (a + β))) h
    rwa [htrans, Polynomial.smul_comp] at h1

end CharlierDifferenceAndRecurrence

section CharlierOrthogonality

/-- Relation $C_n^{\mathrm{monic}}(x; a) = (-a)^n C_n(x; a)$ between the monic Charlier
polynomials and `Polynomial.charlierPoly ℝ a n` for $a \ne 0$. -/
theorem monicCharlierPoly_eq_smul_charlierPoly {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    monicCharlierPoly a n = (-a) ^ n • Polynomial.charlierPoly ℝ a n := by
  rw [monicCharlierPoly_eq_sum_descPochhammer, Polynomial.charlierPoly_eq_sum_descPochhammer,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hjn : j ≤ n := Nat.lt_succ_iff.mp hj
  rw [Polynomial.C_mul', smul_smul]
  congr 1
  have hpow : (-a) ^ n = (-a) ^ (n - j) * (-a) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjn]
  have hinv : (-a) ^ j * (-a⁻¹) ^ j = 1 := by
    rw [← mul_pow, neg_mul_neg, mul_inv_cancel₀ ha, one_pow]
  calc (n.choose j : ℝ) * (-a) ^ (n - j)
      = (-a) ^ (n - j) * 1 * (n.choose j : ℝ) := by ring
    _ = (-a) ^ (n - j) * ((-a) ^ j * (-a⁻¹) ^ j) * (n.choose j : ℝ) := by rw [hinv]
    _ = (-a) ^ n * ((-a⁻¹) ^ j * (n.choose j : ℝ)) := by rw [hpow]; ring

/-- Realization of `translatedPoissonMeasure a β` as the pushforward of Mathlib's
`ProbabilityTheory.poissonMeasure` under $k \mapsto k - a - \beta$ for $a \ge 0$. -/
theorem translatedPoissonMeasure_eq_map_poissonMeasure {a : ℝ} (ha : 0 ≤ a) (β : ℝ) :
    translatedPoissonMeasure a β =
      (ProbabilityTheory.poissonMeasure a.toNNReal).map (fun k : ℕ ↦ (k : ℝ) - a - β) := by
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) - a - β
  have hf_meas : Measurable f := measurable_of_countable f
  refine Measure.ext fun s hs ↦ ?_
  rw [translatedPoissonMeasure_def, Measure.sum_apply _ hs, Measure.map_apply hf_meas hs,
    ← Measure.tsum_indicator_apply_singleton (ProbabilityTheory.poissonMeasure a.toNNReal)
      (f ⁻¹' s) (hf_meas hs)]
  refine tsum_congr fun k ↦ ?_
  by_cases hfk : f k ∈ s
  · have hfk' : (k : ℝ) - a - β ∈ s := hfk
    simp [smul_eq_mul, Measure.dirac_apply' _ hs, hfk, hfk',
      ProbabilityTheory.poissonMeasure_singleton, poissonWeight_def, Real.coe_toNNReal a ha]
  · have hfk' : (k : ℝ) - a - β ∉ s := hfk
    simp [smul_eq_mul, Measure.dirac_apply' _ hs, hfk, hfk']

/-- `translatedPoissonMeasure a β` is a Borel probability measure for $a \ge 0$. -/
theorem isProbabilityMeasure_translatedPoissonMeasure {a : ℝ} (ha : 0 ≤ a) (β : ℝ) :
    IsProbabilityMeasure (translatedPoissonMeasure a β) := by
  rw [translatedPoissonMeasure_eq_map_poissonMeasure ha β]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_of_countable (fun k : ℕ ↦ (k : ℝ) - a - β)).aemeasurable).mpr inferInstance

/-- Point mass of `translatedPoissonMeasure a β` at $x = k - a - \beta$ ($a \ge 0$). -/
theorem translatedPoissonMeasure_singleton {a : ℝ} (ha : 0 ≤ a) (β : ℝ) (k : ℕ) :
    translatedPoissonMeasure a β {(k : ℝ) - a - β} = ENNReal.ofReal (poissonWeight a k) := by
  let f : ℕ → ℝ := fun m ↦ (m : ℝ) - a - β
  have hf_inj : Function.Injective f := fun m₁ m₂ h ↦ by
    have hreal : (m₁ : ℝ) = (m₂ : ℝ) := by dsimp [f] at h; linarith
    exact Nat.cast_injective hreal
  have hpre : f ⁻¹' {f k} = {k} := by rw [← Set.image_singleton, hf_inj.preimage_image]
  rw [translatedPoissonMeasure_eq_map_poissonMeasure ha β,
    Measure.map_apply (measurable_of_countable f) (measurableSet_singleton _)]
  change (ProbabilityTheory.poissonMeasure a.toNNReal) (f ⁻¹' {f k}) = _
  rw [hpre, ProbabilityTheory.poissonMeasure_singleton, poissonWeight_def, Real.coe_toNNReal a ha]

/-- `translatedPoissonMeasure a β` vanishes outside $\{k - a - \beta : k \in \mathbb{N}\}$
($a \ge 0$). -/
theorem translatedPoissonMeasure_compl_range {a : ℝ} (ha : 0 ≤ a) (β : ℝ) :
    translatedPoissonMeasure a β (Set.range (fun k : ℕ ↦ (k : ℝ) - a - β))ᶜ = 0 := by
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) - a - β
  have hr : MeasurableSet (Set.range f) := Set.Countable.measurableSet (Set.countable_range f)
  rw [translatedPoissonMeasure_eq_map_poissonMeasure ha β,
    Measure.map_apply (measurable_of_countable f) hr.compl, Set.preimage_compl,
    Set.preimage_range, Set.compl_univ, measure_empty]

/-- Every exponential moment $\mathbb{E}[e^{tx}]$ of `translatedPoissonMeasure a β` is finite
for $a \ge 0$. -/
theorem integrable_exp_mul_translatedPoissonMeasure {a : ℝ} (ha : 0 ≤ a) (β t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (translatedPoissonMeasure a β) := by
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) - a - β
  rw [translatedPoissonMeasure_eq_map_poissonMeasure ha β,
    integrable_map_measure (g := fun x : ℝ ↦ Real.exp (t * x)) (by fun_prop) (by fun_prop)]
  have hcast : Integrable (fun k : ℕ ↦ Real.exp (t * (k : ℝ)))
      (ProbabilityTheory.poissonMeasure a.toNNReal) := by
    have h := TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure a.toNNReal t
    exact (integrable_map_measure (g := fun x : ℝ ↦ Real.exp (t * x))
      (f := (Nat.cast : ℕ → ℝ)) (by fun_prop) (by fun_prop)).mp h
  refine (hcast.const_mul (Real.exp (-(t * (a + β))))).congr
    (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only [Function.comp_def, f]; rw [← Real.exp_add]; congr 1; ring

/-- The sub-exponential weight $e^{|x|}$ is integrable against `translatedPoissonMeasure a β`
for $a \ge 0$. -/
theorem integrable_exp_abs_translatedPoissonMeasure {a : ℝ} (ha : 0 ≤ a) (β : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp |x|) (translatedPoissonMeasure a β) := by
  have hpos := integrable_exp_mul_translatedPoissonMeasure ha β 1
  have hneg := integrable_exp_mul_translatedPoissonMeasure ha β (-1)
  simp only [one_mul, neg_one_mul] at hpos hneg
  refine (hpos.add hneg).mono' (Real.continuous_exp.comp continuous_abs).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hx]; exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- Every polynomial moment $x \mapsto x^m$ is integrable against `translatedPoissonMeasure a β`
for $a \ge 0$. -/
theorem integrable_pow_translatedPoissonMeasure {a : ℝ} (ha : 0 ≤ a) (β : ℝ) (m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ m) (translatedPoissonMeasure a β) := by
  refine ((integrable_exp_abs_translatedPoissonMeasure ha β).const_mul (m.factorial : ℝ)).mono'
    (continuous_id.pow m).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have hle := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) m
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  exact (div_le_iff₀' hfac).mp hle

/-- Orthogonality and squared norms of the Charlier-locus eigenpolynomials with respect to
`translatedPoissonMeasure a β`:
$\int_{\mathbb{R}} p_m(x) p_n(x)\,d\mu(x) = \delta_{m,n} a^n n!$. -/
theorem integral_eigenPoly_charlierShear_mul {a : ℝ} (ha : 0 < a) (β : ℝ) (m n : ℕ) :
    ∫ x, (eigenPoly (charlierShear a β) m).eval x * (eigenPoly (charlierShear a β) n).eval x
      ∂translatedPoissonMeasure a β =
      if m = n then a ^ n * (n.factorial : ℝ) else 0 := by
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) - a - β
  have hcont : Continuous fun x : ℝ ↦
      (eigenPoly (charlierShear a β) m).eval x * (eigenPoly (charlierShear a β) n).eval x :=
    (Polynomial.continuous _).mul (Polynomial.continuous _)
  rw [translatedPoissonMeasure_eq_map_poissonMeasure ha.le β,
    integral_map (measurable_of_countable f).aemeasurable hcont.aestronglyMeasurable]
  have heval : ∀ (j k : ℕ),
      (eigenPoly (charlierShear a β) j).eval (f k) =
        (-a) ^ j * (Polynomial.charlierPoly ℝ a j).eval (k : ℝ) := fun j k ↦ by
    rw [eigenPoly_charlierShear_eq_comp, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    have hfk : f k + (a + β) = (k : ℝ) := by dsimp [f]; ring
    rw [hfk, monicCharlierPoly_eq_smul_charlierPoly ha.ne', Polynomial.eval_smul, smul_eq_mul]
  simp_rw [heval, show ∀ k : ℕ,
      (-a) ^ m * (Polynomial.charlierPoly ℝ a m).eval (k : ℝ) *
        ((-a) ^ n * (Polynomial.charlierPoly ℝ a n).eval (k : ℝ)) =
      ((-a) ^ m * (-a) ^ n) *
        ((Polynomial.charlierPoly ℝ a m).eval (k : ℝ) *
          (Polynomial.charlierPoly ℝ a n).eval (k : ℝ)) by intro k; ring]
  rw [integral_const_mul]
  have hr : 0 < a.toNNReal := Real.toNNReal_pos.mpr ha
  have hort := Polynomial.integral_charlierPoly_mul_poissonMeasure (r := a.toNNReal) hr m n
  rw [Real.coe_toNNReal a ha.le] at hort
  rw [hort]
  split_ifs with hmn
  · subst hmn
    have ha0 : a ≠ 0 := ha.ne'
    calc (-a) ^ m * (-a) ^ m * ((m.factorial : ℝ) / a ^ m)
        = ((-a) ^ m * (-a) ^ m) / a ^ m * (m.factorial : ℝ) := by ring
      _ = ((-a) * (-a)) ^ m / a ^ m * (m.factorial : ℝ) := by rw [← mul_pow]
      _ = (a * a) ^ m / a ^ m * (m.factorial : ℝ) := by rw [neg_mul_neg]
      _ = (a ^ m * a ^ m) / a ^ m * (m.factorial : ℝ) := by rw [mul_pow]
      _ = a ^ m * (m.factorial : ℝ) := by field_simp [pow_ne_zero m ha0]
  · rw [mul_zero]

/-- Positive orthogonality of the Charlier-locus eigenpolynomials with respect to
`translatedPoissonMeasure a β` for $a > 0$ (`thm:positive`). -/
theorem isOrthogonalMeasure_eigenPoly_charlierShear {a : ℝ} (ha : 0 < a) (β : ℝ) :
    IsOrthogonalMeasure (eigenPoly (charlierShear a β)) (translatedPoissonMeasure a β) := by
  have : IsProbabilityMeasure (translatedPoissonMeasure a β) :=
    isProbabilityMeasure_translatedPoissonMeasure ha.le β
  refine ⟨inferInstance, fun s ↦ ?_, integrable_pow_translatedPoissonMeasure ha.le β,
    fun m n hmn ↦ ?_, fun n ↦ ?_⟩
  · have hbdd : ∃ K : ℕ, ∀ x ∈ s, x + a + β < (K : ℝ) := by
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨0, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩
      · obtain ⟨M, _, hM⟩ := Finset.exists_max_image s id hs
        obtain ⟨K, hK⟩ := exists_nat_gt (M + a + β)
        refine ⟨K, fun x hx ↦ lt_of_le_of_lt ?_ hK⟩
        have hxM : x ≤ M := hM x hx
        linarith
    obtain ⟨K, hK⟩ := hbdd
    have hnot : (K : ℝ) - a - β ∉ (s : Set ℝ) := fun hmem ↦ by
      have hlt := hK _ (Finset.mem_coe.mp hmem); linarith
    have hle : translatedPoissonMeasure a β {(K : ℝ) - a - β} ≤
        translatedPoissonMeasure a β (↑s)ᶜ :=
      measure_mono (Set.singleton_subset_iff.mpr hnot)
    have hpos : 0 < translatedPoissonMeasure a β {(K : ℝ) - a - β} := by
      rw [translatedPoissonMeasure_singleton ha.le β K, ENNReal.ofReal_pos, poissonWeight_def]
      positivity
    exact ne_of_gt (lt_of_lt_of_le hpos hle)
  · rw [integral_eigenPoly_charlierShear_mul ha β m n, ite_eq_right_iff.mpr fun h ↦ absurd h hmn]
  · simp_rw [sq]
    rw [integral_eigenPoly_charlierShear_mul ha β n n, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    positivity

end CharlierOrthogonality

section CharlierMeasureUniqueness

private lemma integrable_eval_of_integrable_pow {μ : Measure ℝ}
    (hpow : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) μ) (P : ℝ[X]) :
    Integrable (fun x : ℝ ↦ P.eval x) μ := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => exact (hp.add hq).congr (Filter.Eventually.of_forall fun x ↦ by simp)
  | monomial n c =>
    refine ((hpow n).const_mul c).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Polynomial.eval_monomial]

private lemma integral_eval_sum {μ : Measure ℝ}
    (hpow : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x ^ m) μ)
    (s : Finset ℕ) (α : ℕ → ℝ) (p : ℕ → ℝ[X]) :
    ∫ x, (∑ k ∈ s, α k • p k).eval x ∂μ = ∑ k ∈ s, α k * ∫ x, (p k).eval x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    simp_rw [Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul]
    rw [integral_add ((integrable_eval_of_integrable_pow hpow (p k)).const_mul (α k))
      (integrable_eval_of_integrable_pow hpow _), integral_const_mul, ih]

private lemma exists_coeffs_monic_seq (p : ℕ → ℝ[X])
    (hmon : ∀ k : ℕ, (p k).Monic) (hdeg : ∀ k : ℕ, (p k).natDegree = k) :
    ∀ (d : ℕ) (P : ℝ[X]), P.natDegree ≤ d →
      ∃ α : ℕ → ℝ, P = ∑ k ∈ Finset.range (d + 1), α k • p k
  | 0, P, hP => by
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hP)
    refine ⟨fun _ ↦ c, ?_⟩
    rw [Finset.range_one, Finset.sum_singleton,
      Polynomial.eq_one_of_monic_natDegree_zero (hmon 0) (hdeg 0),
      Polynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one]
  | d + 1, P, hP => by
    by_cases hPd : P.natDegree ≤ d
    · obtain ⟨α, hα⟩ := exists_coeffs_monic_seq p hmon hdeg d P hPd
      refine ⟨fun k ↦ if k ≤ d then α k else 0, ?_⟩
      rw [Finset.sum_range_succ]; dsimp only
      rw [ite_eq_right_iff.mpr (by omega), zero_smul, add_zero, hα]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk; rw [ite_eq_left_iff.mpr (by omega)]
    · have hPdeg : P.natDegree = d + 1 := by omega
      let top : ℝ := P.coeff (d + 1)
      let Q : ℝ[X] := P - top • p (d + 1)
      have hQdeg : Q.natDegree ≤ d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
        dsimp only [Q]
        rw [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with rfl | hgt
        · have hlead : (p (d + 1)).coeff (d + 1) = 1 := by
            have h := (hmon (d + 1)).coeff_natDegree; rwa [hdeg (d + 1)] at h
          simp [top, hlead]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hPdeg.trans_lt hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg (d + 1)).trans_lt hgt),
            mul_zero, sub_zero]
      obtain ⟨α, hα⟩ := exists_coeffs_monic_seq p hmon hdeg d Q hQdeg
      refine ⟨fun k ↦ if k = d + 1 then top else α k, ?_⟩
      rw [Finset.sum_range_succ]; dsimp only; rw [ite_eq_left_iff.mpr (by omega)]
      have hsub : ∑ k ∈ Finset.range (d + 1),
          (if k = d + 1 then top else α k) • p k = Q := by
        rw [hα]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [Finset.mem_range] at hk; rw [ite_eq_right_iff.mpr (by omega)]
      rw [hsub, sub_add_cancel]

/-- Uniqueness up to a positive scalar factor of the orthogonality measure on the Charlier locus
via Hamburger moment determinacy (`thm:positive`). -/
theorem charlier_measure_unique {a : ℝ} (ha : 0 < a) (β : ℝ) {μ : Measure ℝ}
    (hμ : IsOrthogonalMeasure (eigenPoly (charlierShear a β)) μ) :
    ∃ c : ℝ, 0 < c ∧ μ = ENNReal.ofReal c • translatedPoissonMeasure a β := by
  have : IsFiniteMeasure μ := hμ.1
  have : IsProbabilityMeasure (translatedPoissonMeasure a β) :=
    isProbabilityMeasure_translatedPoissonMeasure ha.le β
  let p := eigenPoly (charlierShear a β)
  let μ₀ := translatedPoissonMeasure a β
  have hμ₀ : IsOrthogonalMeasure p μ₀ := isOrthogonalMeasure_eigenPoly_charlierShear ha β
  let c : ℝ := μ.real Set.univ
  have hc_pos : 0 < c := by
    have hpos := hμ.2.2.2.2 0
    have hp0 : (fun x : ℝ ↦ ((p 0).eval x) ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext x; simp [p, eigenPoly_zero]
    rw [hp0, integral_const, smul_eq_mul, mul_one] at hpos; exact hpos
  have hint_p_μ : ∀ n : ℕ, ∫ x, (p n).eval x ∂μ = if n = 0 then c else 0 := fun n ↦ by
    split_ifs with hn
    · subst hn; simp [p, eigenPoly_zero, c]
    · have hp0 : (fun x : ℝ ↦ (p n).eval x) = fun x : ℝ ↦ (p n).eval x * (p 0).eval x := by
        ext x; simp [p, eigenPoly_zero]
      rw [hp0]; exact hμ.2.2.2.1 n 0 hn
  have hint_p_μ₀ : ∀ n : ℕ, ∫ x, (p n).eval x ∂μ₀ = if n = 0 then 1 else 0 := fun n ↦ by
    split_ifs with hn
    · subst hn; simp [p, eigenPoly_zero, Measure.real]
    · have hp0 : (fun x : ℝ ↦ (p n).eval x) = fun x : ℝ ↦ (p n).eval x * (p 0).eval x := by
        ext x; simp [p, eigenPoly_zero]
      rw [hp0]; exact hμ₀.2.2.2.1 n 0 hn
  have hint_poly : ∀ P : ℝ[X], ∫ x, P.eval x ∂μ = c * ∫ x, P.eval x ∂μ₀ := fun P ↦ by
    obtain ⟨α, hα⟩ := exists_coeffs_monic_seq p (eigenPoly_monic _) (eigenPoly_natDegree _)
      P.natDegree P le_rfl
    conv_lhs => rw [hα]
    conv_rhs => rw [hα]
    rw [integral_eval_sum hμ.2.2.1, integral_eval_sum hμ₀.2.2.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hint_p_μ k, hint_p_μ₀ k]; split_ifs <;> ring
  let ν : Measure ℝ := ENNReal.ofReal c • μ₀
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let s : ℕ → ℝ := fun m ↦ ∫ x, x ^ m ∂μ
  have hs_μ : RepresentsHamburgerMoment μ s := ⟨hμ.1, fun m ↦ ⟨hμ.2.2.1 m, rfl⟩⟩
  have hs_ν : RepresentsHamburgerMoment ν s := by
    refine ⟨hν_fin, fun m ↦ ⟨(hμ₀.2.2.1 m).smul_measure ENNReal.ofReal_ne_top, ?_⟩⟩
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hc_pos.le]
    have hPm := hint_poly (Polynomial.X ^ m)
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at hPm
    exact hPm.symm
  let C : ℝ := c * ∫ x, Real.exp |x| ∂μ₀
  have hC : 0 ≤ C := mul_nonneg hc_pos.le (integral_nonneg fun x ↦ (Real.exp_pos |x|).le)
  have hbound : ∀ m : ℕ, s (2 * m) ≤ C * (1 : ℝ) ^ (2 * m) * ((2 * m).factorial : ℝ) := by
    intro m
    have hPm := hint_poly (Polynomial.X ^ (2 * m))
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at hPm
    have hmono : ∫ x, x ^ (2 * m) ∂μ₀ ≤ ((2 * m).factorial : ℝ) * ∫ x, Real.exp |x| ∂μ₀ := by
      rw [← integral_const_mul]
      refine integral_mono (hμ₀.2.2.1 (2 * m))
        ((integrable_exp_abs_translatedPoissonMeasure ha.le β).const_mul _) fun x ↦ ?_
      have hle := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) (2 * m)
      have hfac : (0 : ℝ) < ((2 * m).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (2 * m))
      have hsq : x ^ (2 * m) = |x| ^ (2 * m) := by rw [pow_mul, pow_mul, sq_abs]
      rw [hsq]; exact (div_le_iff₀' hfac).mp hle
    calc s (2 * m)
        = c * ∫ x, x ^ (2 * m) ∂μ₀ := hPm
      _ ≤ c * (((2 * m).factorial : ℝ) * ∫ x, Real.exp |x| ∂μ₀) :=
          mul_le_mul_of_nonneg_left hmono hc_pos.le
      _ = C * (1 : ℝ) ^ (2 * m) * ((2 * m).factorial : ℝ) := by
          dsimp [C]; rw [one_pow, mul_one]; ring
  exact ⟨c, hc_pos, eq_of_representsHamburgerMoment_of_even_moment_le hs_μ hs_ν hC one_pos hbound⟩

end CharlierMeasureUniqueness

section PositiveOrthogonalityTheorem

private lemma degreeRecurrenceSeries_charlierShear (a β : ℝ) :
    degreeRecurrenceSeries (charlierShear a β) =
      PowerSeries.C β + PowerSeries.C (-a) * PowerSeries.X := by
  rw [degreeRecurrenceSeries_def, charlierShear_def, mul_add, mul_left_comm,
    ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one, map_add,
    map_mul, laurentToSeriesD_C, laurentToSeriesD_C, laurentToSeriesD_T_one, add_mul, one_mul]
  have hsum : PowerSeries.C (-a) + PowerSeries.C (a + β) = PowerSeries.C β := by
    rw [← map_add]; congr 1; ring
  calc PowerSeries.C (-a) + PowerSeries.X * PowerSeries.C (-a) + PowerSeries.C (a + β)
      = (PowerSeries.C (-a) + PowerSeries.C (a + β)) + PowerSeries.C (-a) * PowerSeries.X := by
        ring
    _ = PowerSeries.C β + PowerSeries.C (-a) * PowerSeries.X := by rw [hsum]

private lemma degreeRecurrenceSeries_injective :
    Function.Injective (degreeRecurrenceSeries : ℝ[T;T⁻¹] → PowerSeries ℝ) := by
  intro g₁ g₂ h
  have hT := laurentToSeriesD_injective h
  have hmul := congrArg (LaurentPolynomial.T (-1) * ·) hT
  simpa only [← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
    one_mul] using hmul

private lemma charlierShear_coeff_zero (a β : ℝ) :
    (charlierShear a β).coeff 0 = -a := by
  rw [charlierShear_def, AddMonoidAlgebra.coeff_add,
    ← mul_one (LaurentPolynomial.C (-a)), ← LaurentPolynomial.T_zero,
    ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
  change (Finsupp.single (0 : ℤ) (-a)) 0 + (Finsupp.single (-1 : ℤ) (a + β)) 0 = -a
  simp

/-- Complete characterization of positive Borel orthogonality for the eigenbasis of a
fixed-lowering triple (`thm:positive`): orthogonal wrt a finite-moment infinite-support positive
measure, Charlier locus $g(S) = -a + (a + \beta)S^{-1}$ with $a > 0$, and the open half-plane
$g \in \mathcal{L}_1$ with $c_0 < 0$. -/
theorem positive_orthogonality_iff (g : ℝ[T;T⁻¹]) (lam : ℝ) :
    List.TFAE [
      ∃ μ : Measure ℝ, IsOrthogonalMeasure (eigenPoly g) μ,
      ∃ a β : ℝ, 0 < a ∧ g = charlierShear a β,
      inStencilLayer 1 (normalH g lam) (normalE g lam) ∧ g.coeff 0 < 0
    ] := by
  tfae_have 2 → 1 := by
    rintro ⟨a, β, ha, rfl⟩
    exact ⟨translatedPoissonMeasure a β, isOrthogonalMeasure_eigenPoly_charlierShear ha β⟩
  tfae_have 1 → 2 := by
    rintro ⟨μ, hμ⟩
    have : IsFiniteMeasure μ := hμ.1
    let I : ℝ[X] →ₗ[ℝ] ℝ :=
      { toFun := fun P ↦ ∫ x, P.eval x ∂μ
        map_add' := fun P Q ↦ by
          simp only [Polynomial.eval_add]
          exact integral_add (integrable_eval_of_integrable_pow hμ.2.2.1 P)
            (integrable_eval_of_integrable_pow hμ.2.2.1 Q)
        map_smul' := fun c P ↦ by
          simp only [Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply]
          exact integral_const_mul c _ }
    obtain ⟨a₀, b₀, c₀, _, h0, hrec⟩ :=
      Polynomial.exists_threeTermRecurrence_of_orthogonal (I := I)
      (fun n ↦ by
        rw [Polynomial.degree_eq_natDegree (eigenPoly_monic g n).ne_zero, eigenPoly_natDegree])
      (fun m n hmn ↦ by
        simp only [I, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_mul]
        exact hμ.2.2.2.1 m n hmn)
      (fun n ↦ by
        have hpos := hμ.2.2.2.2 n
        have heq : I (eigenPoly g n * eigenPoly g n) =
            ∫ x, ((eigenPoly g n).eval x) ^ 2 ∂μ := by
          simp only [I, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_mul, sq]
        rw [heq]; exact hpos.ne')
    have hbw : HasLowerBandwidthBound (eigenPoly g) 1 := by
      intro n; rcases n with _ | m
      · rw [h0, Polynomial.C_mul', Polynomial.C_mul']
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨1, ⟨by omega, by omega⟩, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨0, ⟨by omega, by omega⟩, rfl⟩))
      · rw [hrec m, Polynomial.C_mul', Polynomial.C_mul', Polynomial.C_mul']
        refine Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m + 2, ⟨by omega, by omega⟩, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m + 1, ⟨by omega, by omega⟩, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, ⟨by omega, by omega⟩, rfl⟩))
    have hhk : ∀ k : ℕ, 1 < k → degreeRecurrenceCoeff g k = 0 :=
      (hasLowerBandwidthBound_eigenPoly_iff g 1).mp hbw
    let h₀ : ℝ := degreeRecurrenceCoeff g 0
    let h₁ : ℝ := degreeRecurrenceCoeff g 1
    have hXp0 : Polynomial.X * eigenPoly g 0 =
        eigenPoly g 1 + ((0 : ℝ) - h₀) • eigenPoly g 0 := by
      have h := eigenPoly_mul_X g 0
      simp only [Nat.cast_zero, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty,
        sub_zero] at h
      exact h
    have hXp1 : Polynomial.X * eigenPoly g 1 =
        eigenPoly g 2 + ((1 : ℝ) - h₀) • eigenPoly g 1 - h₁ • eigenPoly g 0 := by
      have h := eigenPoly_mul_X g 1
      simp only [Nat.cast_one, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
        Nat.descFactorial_self, Nat.factorial_one, mul_one] at h
      exact h
    have hI_eq : I (Polynomial.X * eigenPoly g 1 * eigenPoly g 0) =
        I (eigenPoly g 1 * (Polynomial.X * eigenPoly g 0)) := congrArg I (by ring)
    have hL : I (Polynomial.X * eigenPoly g 1 * eigenPoly g 0) =
        -h₁ * I (eigenPoly g 0 * eigenPoly g 0) := by
      rw [hXp1, sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc, map_sub, map_add,
        map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h20 : I (eigenPoly g 2 * eigenPoly g 0) = 0 := by
        simpa [I, Polynomial.eval_mul] using hμ.2.2.2.1 2 0 (by omega)
      have h10 : I (eigenPoly g 1 * eigenPoly g 0) = 0 := by
        simpa [I, Polynomial.eval_mul] using hμ.2.2.2.1 1 0 (by omega)
      rw [h20, h10]; ring
    have hR : I (eigenPoly g 1 * (Polynomial.X * eigenPoly g 0)) =
        I (eigenPoly g 1 * eigenPoly g 1) := by
      rw [hXp0, mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul]
      have h10 : I (eigenPoly g 1 * eigenPoly g 0) = 0 := by
        simpa [I, Polynomial.eval_mul] using hμ.2.2.2.1 1 0 (by omega)
      rw [h10]; ring
    have h0pos : 0 < I (eigenPoly g 0 * eigenPoly g 0) := by
      simpa only [I, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_mul, sq] using hμ.2.2.2.2 0
    have h1pos : 0 < I (eigenPoly g 1 * eigenPoly g 1) := by
      simpa only [I, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_mul, sq] using hμ.2.2.2.2 1
    have ha_pos : 0 < -h₁ := by
      have hprod : (-h₁) * I (eigenPoly g 0 * eigenPoly g 0) =
          I (eigenPoly g 1 * eigenPoly g 1) := by
        rw [← hL, hI_eq, hR]
      nlinarith
    refine ⟨-h₁, h₀, ha_pos, degreeRecurrenceSeries_injective ?_⟩
    rw [degreeRecurrenceSeries_charlierShear, neg_neg]
    refine PowerSeries.ext fun k ↦ ?_
    rcases k with _ | _ | k
    · simp [h₀]
    · simp [h₁]
    · rw [← degreeRecurrenceCoeff_apply, hhk (k + 2) (by omega), map_add, PowerSeries.coeff_C,
        ite_eq_right_iff.mpr (by omega), zero_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        ite_eq_right_iff.mpr (by omega), mul_zero]
  tfae_have 2 ↔ 3 := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a, β, ha, rfl⟩
      refine ⟨(inStencilLayer_one_iff _ _).mpr ⟨a + β, -a, lam, ?_, ?_⟩, ?_⟩
      · congr 1; rw [charlierShear_def, add_comm]
      · congr 1; rw [charlierShear_def, add_comm]
      · rw [charlierShear_coeff_zero]; linarith
    · rintro ⟨hlayer, hc0⟩
      obtain ⟨c_neg1, c_0, lam', hH, _⟩ := (inStencilLayer_one_iff _ _).mp hlayer
      obtain ⟨rfl, _⟩ := normalH_injective hH
      have hc0_eq : (LaurentPolynomial.C c_neg1 * LaurentPolynomial.T (-1) +
          LaurentPolynomial.C c_0).coeff 0 = c_0 := by
        rw [AddMonoidAlgebra.coeff_add, ← mul_one (LaurentPolynomial.C c_0),
          ← LaurentPolynomial.T_zero, ← LaurentPolynomial.single_eq_C_mul_T,
          ← LaurentPolynomial.single_eq_C_mul_T]
        change (Finsupp.single (-1 : ℤ) c_neg1) 0 + (Finsupp.single (0 : ℤ) c_0) 0 = c_0
        simp
      rw [hc0_eq] at hc0
      refine ⟨-c_0, c_neg1 + c_0, neg_pos.mpr hc0, ?_⟩
      rw [charlierShear_def]
      have h1 : -(-c_0) = c_0 := neg_neg c_0
      have h2 : -c_0 + (c_neg1 + c_0) = c_neg1 := by ring
      rw [h1, h2, add_comm]
  tfae_finish

/-- Combined Charlier-locus consequences of `thm:positive`: exponential generating function
(`eq:charlier-egf`), three-term recurrence (`eq:charlier-recurrence`), identification with
translated monic Charlier polynomials (`eq:charlier-identification`), positive orthogonality of
`translatedPoissonMeasure a β`, support and weights, and measure uniqueness up to a positive scalar
factor. -/
theorem charlier_positive_orthogonality_summary {a : ℝ} (ha : 0 < a) (β : ℝ) :
    (egfOfSeq (eigenPoly (charlierShear a β)) =
      PowerSeries.map Polynomial.C
        ((PowerSeries.exp ℝ).subst ((-a) • PowerSeries.X) * oneAddPow (a + β)) *
        descFactorialEGF ℝ) ∧
    (∀ n : ℕ, Polynomial.X * eigenPoly (charlierShear a β) n =
      eigenPoly (charlierShear a β) (n + 1) +
        ((n : ℝ) - β) • eigenPoly (charlierShear a β) n +
        (a * (n : ℝ)) • eigenPoly (charlierShear a β) (n - 1)) ∧
    (∀ n : ℕ, eigenPoly (charlierShear a β) n =
      (monicCharlierPoly a n).comp (Polynomial.X + Polynomial.C (a + β))) ∧
    IsOrthogonalMeasure (eigenPoly (charlierShear a β)) (translatedPoissonMeasure a β) ∧
    (∀ k : ℕ, translatedPoissonMeasure a β {(k : ℝ) - a - β} =
      ENNReal.ofReal (poissonWeight a k)) ∧
    translatedPoissonMeasure a β (Set.range (fun k : ℕ ↦ (k : ℝ) - a - β))ᶜ = 0 ∧
    (∀ μ : Measure ℝ, IsOrthogonalMeasure (eigenPoly (charlierShear a β)) μ →
      ∃ c : ℝ, 0 < c ∧ μ = ENNReal.ofReal c • translatedPoissonMeasure a β) :=
  ⟨eigenPoly_charlierShear_egf a β, eigenPoly_charlierShear_recurrence a β,
    eigenPoly_charlierShear_eq_comp a β, isOrthogonalMeasure_eigenPoly_charlierShear ha β,
    translatedPoissonMeasure_singleton ha.le β, translatedPoissonMeasure_compl_range ha.le β,
    fun _ hμ ↦ charlier_measure_unique ha β hμ⟩

end PositiveOrthogonalityTheorem

end Papers.arxiv_2608_09962
