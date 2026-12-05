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

public import Papers.arxiv_2608_09962.StencilEndpoints
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.PowerSeries.Log
public import PaperLib.RingTheory.PowerSeries.OperatorLift

/-!
# Polynomial Eigenbases, Explicit Difference Equations, and Sequence Recognition

This module formalizes Section 4 of Kyle Singh, *Fixed-lowering $\mathfrak{sl}_2$-triples for
Laurent-shift operators: exact stencil endpoints and recurrence locality* (`arXiv:2608.09962`).

## Main definitions

* `Papers.«arxiv-2608.09962».laurentToSeriesD`: Taylor expansion
  $R = \mathbb{K}[S, S^{-1}] \hookrightarrow \mathbb{K}[[D]]$ sending $S \mapsto 1 + D$.
* `Papers.«arxiv-2608.09962».formalIntegralZero`: formal integration $\int_0^z$ on
  $\mathbb{K}[[z]]$.
* `Papers.«arxiv-2608.09962».shearSeries`, `Papers.«arxiv-2608.09962».shearSimilaritySeries`,
  `Papers.«arxiv-2608.09962».shearSimilarityOp`: primitive $G(D) \in D\mathbb{K}[[D]]$ with
  $G'(D) = g(D)$ and similarity operator $U_g = \exp(G(D)) \in \mathrm{GL}(\mathbb{K}[x])$.
* `Papers.«arxiv-2608.09962».eigenPoly`: monic polynomial eigenbasis
  $p_n(x) = U_g x^{\underline{n}}$ (`thm:eigenbasis`).
* `Papers.«arxiv-2608.09962».descFactorialEGF`, `Papers.«arxiv-2608.09962».egfOfSeq`, and
  `Papers.«arxiv-2608.09962».oneAddPow`: exponential generating functions in $\mathbb{K}[x][[z]]$
  and $(1 + z)^\alpha = \exp(\alpha \log(1 + z))$ in $\mathbb{K}[[z]]$.

## Main statements

* `Papers.«arxiv-2608.09962».shearSimilarity_conj_opX`, `shearSimilarity_conj_opF`,
  `shearSimilarity_conj_normalH`, `shearSimilarity_conj_normalE`, `eigenPoly_monic`,
  `eigenPoly_natDegree`, `evalPolyHom_opD_eigenPoly`, `evalPolyHom_opY_eigenPoly`,
  `evalPolyHom_opF_eigenPoly`, `evalPolyHom_normalH_eigenPoly`, `evalPolyHom_normalE_eigenPoly`,
  `eigenPoly_unique_monic_eigenvec`, `eigenPoly_egf`, and `eigenbasis_theorem` (`thm:eigenbasis`,
  `eq:basis-actions`, `eq:sl2-actions`, `eq:egf`).
* `Papers.«arxiv-2608.09962».eigenPoly_difference_eq`, `eigenPoly_difference_eq_of_Icc`, and
  `fixedLowering_eigenbasis_difference_eq` (`cor:explicit-equation`,
  `eq:general-difference-equation`).
* `Papers.«arxiv-2608.09962».exists_unique_deltaAppell_series`, `recognize_deltaAppell_iff`,
  `recover_shear_from_deltaAppell`, and `deltaAppell_explicit_formula` (`thm:recognize-sequence`,
  `eq:general-delta-appell`, `eq:g-from-A`, `eq:A-explicit`).

## Source correspondence

* `thm:eigenbasis`, `eq:basis-actions`, `eq:sl2-actions`, `eq:egf`, `rem:shear-similarity`,
  `cor:explicit-equation`, `eq:general-difference-equation`, `thm:recognize-sequence`,
  `eq:general-delta-appell`, `eq:g-from-A`, `eq:A-explicit` in
  `main-3.tex` (`arXiv:2608.09962`).
-/

public noncomputable section

namespace Papers.arxiv_2608_09962

open Polynomial LaurentPolynomial
open scoped LieRing PowerSeries

attribute [local instance 100] LieRing.ofAssociativeRing

section LaurentToSeriesAndIntegral

variable {K : Type*} [CommRing K]

private lemma invOneSubPow_one_val_eq_mk_one :
    (PowerSeries.invOneSubPow K 1).val = PowerSeries.mk (1 : ℕ → K) := by
  ext n
  rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose (S := K) (d := 0),
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, zero_add, Nat.choose_zero_right, Nat.cast_one]
  rfl

private lemma rescale_neg_one_invOneSubPow_one_eq_mk :
    PowerSeries.rescale (-1 : K) (PowerSeries.invOneSubPow K 1).val =
      PowerSeries.mk fun n ↦ (-1 : K) ^ n := by
  ext n
  rw [PowerSeries.coeff_rescale, invOneSubPow_one_val_eq_mk_one, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, Pi.one_apply, mul_one]

private def oneAddXUnit : (PowerSeries K)ˣ where
  val := 1 + PowerSeries.X
  inv := PowerSeries.rescale (-1 : K) (PowerSeries.invOneSubPow K 1).val
  val_inv := by
    rw [rescale_neg_one_invOneSubPow_one_eq_mk, mul_comm,
      PowerSeries.mk_neg_one_pow_mul_one_add_eq_one]
  inv_val := by
    rw [rescale_neg_one_invOneSubPow_one_eq_mk, PowerSeries.mk_neg_one_pow_mul_one_add_eq_one]

/-- Taylor expansion $\mathbb{K}[S, S^{-1}] \hookrightarrow \mathbb{K}[[D]]$ at $D = 0$ sending
$S \mapsto 1 + D$. -/
def laurentToSeriesD : K[T;T⁻¹] →ₐ[K] PowerSeries K :=
  AddMonoidAlgebra.lift K (PowerSeries K) ℤ
    { toFun := fun m ↦ ((oneAddXUnit (K := K)) ^ (Multiplicative.toAdd m)).val
      map_one' := by simp
      map_mul' := fun m₁ m₂ ↦ by simp [zpow_add] }

private lemma laurentToSeriesD_T_eq_unit (j : ℤ) :
    laurentToSeriesD (LaurentPolynomial.T j : K[T;T⁻¹]) = ((oneAddXUnit (K := K)) ^ j).val := by
  change AddMonoidAlgebra.lift K (PowerSeries K) ℤ _
    (AddMonoidAlgebra.of K ℤ (Multiplicative.ofAdd j)) = _
  rw [AddMonoidAlgebra.lift_of]; rfl

@[simp]
lemma laurentToSeriesD_T_one :
    laurentToSeriesD (LaurentPolynomial.T 1 : K[T;T⁻¹]) = 1 + PowerSeries.X := by
  rw [laurentToSeriesD_T_eq_unit, zpow_one]; rfl

@[simp]
lemma laurentToSeriesD_T_neg_one :
    laurentToSeriesD (LaurentPolynomial.T (-1) : K[T;T⁻¹]) =
      PowerSeries.rescale (-1 : K) (PowerSeries.invOneSubPow K 1).val := by
  rw [laurentToSeriesD_T_eq_unit, zpow_neg_one]; rfl

@[simp]
lemma laurentToSeriesD_laurentD :
    laurentToSeriesD (laurentD : K[T;T⁻¹]) = PowerSeries.X := by
  rw [laurentD_def, map_sub, laurentToSeriesD_T_one, map_one, add_sub_cancel_left]

@[simp]
lemma constantCoeff_laurentToSeriesD_T (j : ℤ) :
    PowerSeries.constantCoeff (laurentToSeriesD (LaurentPolynomial.T j : K[T;T⁻¹])) = 1 := by
  induction j using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [LaurentPolynomial.T_add, map_mul, map_mul, ih, laurentToSeriesD_T_one, map_add,
      map_one, PowerSeries.constantCoeff_X, add_zero, mul_one]
  | pred n ih =>
    rw [sub_eq_add_neg, LaurentPolynomial.T_add, map_mul, map_mul, ih,
      laurentToSeriesD_T_neg_one, rescale_neg_one_invOneSubPow_one_eq_mk,
      PowerSeries.constantCoeff_mk, pow_zero, mul_one]

lemma laurentToSeriesD_T_mul_one_add_X (j : ℤ) :
    laurentToSeriesD (LaurentPolynomial.T j : K[T;T⁻¹]) * (1 + PowerSeries.X) =
      laurentToSeriesD (LaurentPolynomial.T (j + 1) : K[T;T⁻¹]) := by
  rw [← laurentToSeriesD_T_one, ← map_mul, ← LaurentPolynomial.T_add]

lemma derivative_laurentToSeriesD (g : K[T;T⁻¹]) :
    d⁄dX (laurentToSeriesD g) = laurentToSeriesD (laurentDeriv g) := by
  have hT_nat : ∀ n : ℕ, d⁄dX (laurentToSeriesD (LaurentPolynomial.T (n : ℤ) : K[T;T⁻¹])) =
      laurentToSeriesD (laurentDeriv (LaurentPolynomial.T (n : ℤ) : K[T;T⁻¹])) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, LaurentPolynomial.T_add, map_mul, Derivation.leibniz, ih,
        laurentToSeriesD_T_one, map_add, PowerSeries.derivative_one, PowerSeries.derivative_X,
        zero_add, smul_eq_mul, smul_eq_mul, mul_one, laurentDeriv_T, ← LaurentPolynomial.T_add,
        laurentDeriv_T, map_smul, map_smul, ← laurentToSeriesD_T_one, Algebra.mul_smul_comm,
        ← map_mul, ← LaurentPolynomial.T_add]
      have h1 : (1 : ℤ) + ((n : ℤ) - 1) = (n : ℤ) := by ring
      have h2 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
      rw [h1, h2, Int.cast_add, Int.cast_natCast, Int.cast_one, add_smul, one_smul, add_comm]
  have hT : ∀ j : ℤ, d⁄dX (laurentToSeriesD (LaurentPolynomial.T j : K[T;T⁻¹])) =
      laurentToSeriesD (laurentDeriv (LaurentPolynomial.T j : K[T;T⁻¹])) := by
    intro j; rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩
    · exact hT_nat n
    · have hprod : laurentToSeriesD (LaurentPolynomial.T (-(n : ℤ)) : K[T;T⁻¹]) *
          laurentToSeriesD (LaurentPolynomial.T (n : ℤ) : K[T;T⁻¹]) = 1 := by
        rw [← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one]
      have hd := congrArg (d⁄dX : PowerSeries K → PowerSeries K) hprod
      rw [Derivation.leibniz, PowerSeries.derivative_one, hT_nat n, laurentDeriv_T,
        map_smul] at hd
      simp only [smul_eq_mul, Int.cast_natCast] at hd
      have hmul := congrArg (· * laurentToSeriesD (LaurentPolynomial.T (-(n : ℤ)) : K[T;T⁻¹])) hd
      simp only [zero_mul, add_mul] at hmul
      have h1 : -(n : ℤ) + ((n : ℤ) - 1) = -1 := by ring
      have h2 : (-1 : ℤ) + -(n : ℤ) = -(n : ℤ) - 1 := by ring
      have ht1 : laurentToSeriesD (LaurentPolynomial.T (-(n : ℤ)) : K[T;T⁻¹]) *
          ((n : K) • laurentToSeriesD (LaurentPolynomial.T ((n : ℤ) - 1) : K[T;T⁻¹])) *
          laurentToSeriesD (LaurentPolynomial.T (-(n : ℤ)) : K[T;T⁻¹]) =
          (n : K) • laurentToSeriesD (LaurentPolynomial.T (-(n : ℤ) - 1) : K[T;T⁻¹]) := by
        rw [Algebra.mul_smul_comm, smul_mul_assoc, ← map_mul, ← LaurentPolynomial.T_add, h1,
          ← map_mul, ← LaurentPolynomial.T_add, h2]
      have ht2 : laurentToSeriesD (LaurentPolynomial.T (n : ℤ) : K[T;T⁻¹]) *
          d⁄dX (laurentToSeriesD (LaurentPolynomial.T (-(n : ℤ)) : K[T;T⁻¹])) *
          laurentToSeriesD (LaurentPolynomial.T (-(n : ℤ)) : K[T;T⁻¹]) =
          d⁄dX (laurentToSeriesD (LaurentPolynomial.T (-(n : ℤ)) : K[T;T⁻¹])) := by
        calc _ = (laurentToSeriesD (LaurentPolynomial.T (-(n : ℤ)) : K[T;T⁻¹]) *
                laurentToSeriesD (LaurentPolynomial.T (n : ℤ) : K[T;T⁻¹])) *
                d⁄dX (laurentToSeriesD (LaurentPolynomial.T (-(n : ℤ)) : K[T;T⁻¹])) := by ring
          _ = _ := by rw [hprod, one_mul]
      rw [ht1, ht2, add_comm] at hmul
      rw [laurentDeriv_T, map_smul, Int.cast_neg, Int.cast_natCast, neg_smul]
      exact eq_neg_of_add_eq_zero_left hmul
  induction g using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | C_mul_T j c =>
    have hca : LaurentPolynomial.C c * (LaurentPolynomial.T j : K[T;T⁻¹]) =
        c • LaurentPolynomial.T j := by rw [Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap]
    rw [hca, map_smul, Derivation.map_smul, Derivation.map_smul, map_smul, hT]

private lemma evalSeriesDHom_X [NoZeroDivisors K] :
    evalSeriesDHom (PowerSeries.X : PowerSeries K) = evalPolyHom (opD : LaurentShiftAlg K) := by
  refine LinearMap.ext fun f ↦ ?_; rw [evalSeriesDHom_apply]
  by_cases hf : f.natDegree = 0
  · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hf
    rw [Polynomial.natDegree_C, zero_add, Finset.range_one, Finset.sum_singleton,
      PowerSeries.coeff_zero_X, zero_smul, evalPolyHom_opD_C]
  · have h1 : 1 ∈ Finset.range (f.natDegree + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 1]
    · simp
    · intro k _ hk; simp [PowerSeries.coeff_X, hk]
    · intro hnot; exact False.elim (hnot h1)

/-- Compatibility of the $\mathbb{K}[[D]]$-action and the $\mathcal{A}$-action on $\mathbb{K}[x]$
along $R \hookrightarrow \mathbb{K}[[D]]$ (`lem:faithful`). -/
theorem evalSeriesDHom_laurentToSeriesD [NoZeroDivisors K] (g : K[T;T⁻¹]) :
    evalSeriesDHom (laurentToSeriesD g) = evalPolyHom (laurentEmbed g) := by
  have hT1 : evalSeriesDHom (laurentToSeriesD (LaurentPolynomial.T 1 : K[T;T⁻¹])) =
      evalPolyHom (laurentEmbed (LaurentPolynomial.T 1 : K[T;T⁻¹])) := by
    rw [laurentToSeriesD_T_one, map_add, map_one, evalSeriesDHom_X, laurentEmbed_T]
    refine LinearMap.ext fun f ↦ ?_
    simp only [LinearMap.add_apply, one_apply_eq_self, evalPolyHom_opD, evalPolyHom_shiftS]; abel
  have hTm1 : evalSeriesDHom (laurentToSeriesD (LaurentPolynomial.T (-1) : K[T;T⁻¹])) =
      evalPolyHom (laurentEmbed (LaurentPolynomial.T (-1) : K[T;T⁻¹])) := by
    have hl : evalSeriesDHom (laurentToSeriesD (LaurentPolynomial.T 1 : K[T;T⁻¹])) *
        evalSeriesDHom (laurentToSeriesD (LaurentPolynomial.T (-1) : K[T;T⁻¹])) = 1 := by
      rw [← map_mul, ← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel,
        LaurentPolynomial.T_zero, map_one, map_one]
    have hr : evalPolyHom (laurentEmbed (LaurentPolynomial.T (-1) : K[T;T⁻¹])) *
        evalPolyHom (laurentEmbed (LaurentPolynomial.T 1 : K[T;T⁻¹])) = 1 := by
      rw [← map_mul, ← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel,
        LaurentPolynomial.T_zero, map_one, map_one]
    calc _ = (evalPolyHom (laurentEmbed (LaurentPolynomial.T (-1) : K[T;T⁻¹])) *
            evalPolyHom (laurentEmbed (LaurentPolynomial.T 1 : K[T;T⁻¹]))) *
            evalSeriesDHom (laurentToSeriesD (LaurentPolynomial.T (-1) : K[T;T⁻¹])) := by
            rw [hr, one_mul]
      _ = evalPolyHom (laurentEmbed (LaurentPolynomial.T (-1) : K[T;T⁻¹])) *
            (evalSeriesDHom (laurentToSeriesD (LaurentPolynomial.T 1 : K[T;T⁻¹])) *
              evalSeriesDHom (laurentToSeriesD (LaurentPolynomial.T (-1) : K[T;T⁻¹]))) := by
            rw [hT1, mul_assoc]
      _ = _ := by rw [hl, mul_one]
  have hT : ∀ j : ℤ, evalSeriesDHom (laurentToSeriesD (LaurentPolynomial.T j : K[T;T⁻¹])) =
      evalPolyHom (laurentEmbed (LaurentPolynomial.T j : K[T;T⁻¹])) := by
    intro j; rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩
    · have hTn : (LaurentPolynomial.T (n : ℤ) : K[T;T⁻¹]) = (LaurentPolynomial.T 1) ^ n := by
        induction n with
        | zero => simp
        | succ n ih => rw [Nat.cast_succ, LaurentPolynomial.T_add, pow_succ, ih]
      rw [hTn, map_pow, map_pow, map_pow, map_pow, hT1]
    · have hTmn : (LaurentPolynomial.T (-(n : ℤ)) : K[T;T⁻¹]) = (LaurentPolynomial.T (-1)) ^ n := by
        induction n with
        | zero => simp
        | succ n ih =>
          have h1 : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) + (-1 : ℤ) := by omega
          rw [h1, LaurentPolynomial.T_add, pow_succ, ih]
      rw [hTmn, map_pow, map_pow, map_pow, map_pow, hTm1]
  induction g using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | C_mul_T j c =>
    have hca : LaurentPolynomial.C c * (LaurentPolynomial.T j : K[T;T⁻¹]) =
        c • LaurentPolynomial.T j := by rw [Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap]
    rw [hca, map_smul, map_smul, map_smul, map_smul, hT]

/-- Injectivity of the Taylor expansion $R \hookrightarrow \mathbb{K}[[D]]$ in characteristic
zero. -/
theorem laurentToSeriesD_injective [IsDomain K] [CharZero K] :
    Function.Injective (laurentToSeriesD : K[T;T⁻¹] →ₐ[K] PowerSeries K) := by
  intro g₁ g₂ h; have hev := congrArg evalSeriesDHom h
  rw [evalSeriesDHom_laurentToSeriesD, evalSeriesDHom_laurentToSeriesD] at hev
  exact laurentEmbed_injective (evalPolyHom_injective hev)

end LaurentToSeriesAndIntegral

section FormalIntegral

variable {K : Type*} [Field K] [CharZero K]

/-- Formal integration $\int_0^z : \mathbb{K}[[z]] \to_{\mathbb{K}} \mathbb{K}[[z]]$ sending
$\sum_{n \ge 0} a_n z^n \mapsto \sum_{n \ge 1} \frac{a_{n-1}}{n} z^n$. -/
def formalIntegralZero : PowerSeries K →ₗ[K] PowerSeries K where
  toFun f := PowerSeries.mk fun n ↦ if n = 0 then 0 else ((n : K)⁻¹) * PowerSeries.coeff (n - 1) f
  map_add' f g := by ext n; simp only [PowerSeries.coeff_mk, map_add]; split_ifs <;> ring
  map_smul' c f := by
    ext n; simp only [PowerSeries.coeff_mk, map_smul, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

@[simp]
lemma constantCoeff_formalIntegralZero (f : PowerSeries K) :
    PowerSeries.constantCoeff (formalIntegralZero f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [formalIntegralZero]

@[simp]
lemma derivative_formalIntegralZero (f : PowerSeries K) : d⁄dX (formalIntegralZero f) = f := by
  ext n; rw [PowerSeries.coeff_derivative]
  simp only [formalIntegralZero, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  have hne : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Nat.cast_succ, mul_right_comm, inv_mul_cancel₀ hne, one_mul]

lemma formalIntegralZero_derivative {F : PowerSeries K} (hF : PowerSeries.constantCoeff F = 0) :
    formalIntegralZero (d⁄dX F) = F := by
  ext n; cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_formalIntegralZero, hF]
  | succ n =>
    simp only [formalIntegralZero, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      PowerSeries.coeff_derivative]
    have hne : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [Nat.cast_succ, mul_left_comm, inv_mul_cancel₀ hne, mul_one]

lemma formalIntegralZero_injective :
    Function.Injective (formalIntegralZero : PowerSeries K →ₗ[K] PowerSeries K) := by
  intro f₁ f₂ h; simpa using congrArg (d⁄dX : PowerSeries K → PowerSeries K) h

end FormalIntegral

section ShearSimilarity

variable {K : Type*} [Field K] [CharZero K]

/-- The unique formal power series $G(D) \in D\mathbb{K}[[D]]$ with $G(0) = 0$ and
$G'(D) = g(D)$. -/
def shearSeries (g : K[T;T⁻¹]) : PowerSeries K := formalIntegralZero (laurentToSeriesD g)

@[simp]
lemma constantCoeff_shearSeries (g : K[T;T⁻¹]) : PowerSeries.constantCoeff (shearSeries g) = 0 :=
  constantCoeff_formalIntegralZero _

@[simp]
lemma derivative_shearSeries (g : K[T;T⁻¹]) : d⁄dX (shearSeries g) = laurentToSeriesD g :=
  derivative_formalIntegralZero _

lemma shearSeries_add (g₁ g₂ : K[T;T⁻¹]) :
    shearSeries (g₁ + g₂) = shearSeries g₁ + shearSeries g₂ := by simp [shearSeries, map_add]

lemma shearSeries_neg (g : K[T;T⁻¹]) : shearSeries (-g) = -shearSeries g := by
  simp [shearSeries, map_neg]

@[simp]
lemma shearSeries_zero : shearSeries (0 : K[T;T⁻¹]) = 0 := by simp [shearSeries]

/-- The formal exponential series $e^{G(D)} \in \mathbb{K}[[D]]^\times$ defining the similarity
operator $U_g = \exp(G(D))$. -/
def shearSimilaritySeries (g : K[T;T⁻¹]) : PowerSeries K :=
  (PowerSeries.exp K).subst (shearSeries g)

@[simp]
lemma constantCoeff_shearSimilaritySeries (g : K[T;T⁻¹]) :
    PowerSeries.constantCoeff (shearSimilaritySeries g) = 1 :=
  PowerSeries.constantCoeff_subst_exp (constantCoeff_shearSeries g)

lemma derivative_shearSimilaritySeries (g : K[T;T⁻¹]) :
    d⁄dX (shearSimilaritySeries g) = laurentToSeriesD g * shearSimilaritySeries g := by
  rw [shearSimilaritySeries,
    PowerSeries.derivative_subst (.of_constantCoeff_zero' (constantCoeff_shearSeries g)),
    PowerSeries.derivative_exp, derivative_shearSeries, mul_comm]

lemma shearSimilaritySeries_add (g₁ g₂ : K[T;T⁻¹]) :
    shearSimilaritySeries (g₁ + g₂) = shearSimilaritySeries g₁ * shearSimilaritySeries g₂ := by
  have hc1 : PowerSeries.constantCoeff (shearSimilaritySeries (g₁ + g₂)) = 1 :=
    constantCoeff_shearSimilaritySeries _
  have hc2 : PowerSeries.constantCoeff
      (shearSimilaritySeries g₁ * shearSimilaritySeries g₂) = 1 := by
    rw [map_mul, constantCoeff_shearSimilaritySeries, constantCoeff_shearSimilaritySeries, mul_one]
  rw [← PowerSeries.logOf_inj hc1 hc2,
    PowerSeries.logOf_mul (constantCoeff_shearSimilaritySeries g₁)
      (constantCoeff_shearSimilaritySeries g₂)]
  have h0 : PowerSeries.constantCoeff (shearSeries g₁ + shearSeries g₂) = 0 := by
    rw [map_add, constantCoeff_shearSeries, constantCoeff_shearSeries, add_zero]
  simp only [shearSimilaritySeries, shearSeries_add,
    PowerSeries.logOf_subst_exp (constantCoeff_shearSeries _), PowerSeries.logOf_subst_exp h0]

@[simp]
lemma shearSimilaritySeries_zero : shearSimilaritySeries (0 : K[T;T⁻¹]) = 1 := by
  rw [shearSimilaritySeries, shearSeries_zero, PowerSeries.subst_zero_eq_C_constantCoeff,
    PowerSeries.constantCoeff_exp, map_one, map_one]

lemma shearSimilaritySeries_mul_neg (g : K[T;T⁻¹]) :
    shearSimilaritySeries g * shearSimilaritySeries (-g) = 1 := by
  rw [← shearSimilaritySeries_add, add_neg_cancel, shearSimilaritySeries_zero]

lemma shearSimilaritySeries_neg_mul (g : K[T;T⁻¹]) :
    shearSimilaritySeries (-g) * shearSimilaritySeries g = 1 := by
  rw [mul_comm, shearSimilaritySeries_mul_neg]

/-- The similarity automorphism $U_g = \exp(G(D)) \in \mathrm{GL}_{\mathbb{K}}(\mathbb{K}[x])$
with inverse $U_{-g} = \exp(-G(D))$ (`thm:eigenbasis`). -/
@[expose] def shearSimilarityOp (g : K[T;T⁻¹]) : K[X] ≃ₗ[K] K[X] where
  toFun := evalSeriesDHom (shearSimilaritySeries g)
  invFun := evalSeriesDHom (shearSimilaritySeries (-g))
  map_add' := (evalSeriesDHom (shearSimilaritySeries g)).map_add
  map_smul' := (evalSeriesDHom (shearSimilaritySeries g)).map_smul
  left_inv f := by
    rw [← mul_apply_eq_comp, ← map_mul, shearSimilaritySeries_neg_mul, map_one, one_apply_eq_self]
  right_inv f := by
    rw [← mul_apply_eq_comp, ← map_mul, shearSimilaritySeries_mul_neg, map_one, one_apply_eq_self]

lemma shearSimilarityOp_apply (g : K[T;T⁻¹]) (f : K[X]) :
    shearSimilarityOp g f = evalSeriesDHom (shearSimilaritySeries g) f := rfl

@[simp]
lemma shearSimilarityOp_symm (g : K[T;T⁻¹]) :
    (shearSimilarityOp g).symm = shearSimilarityOp (-g) := LinearEquiv.ext fun _ ↦ rfl

omit [Field K] [CharZero K] in
private lemma opD_pow_mul_opX {R : Type*} [CommRing R] (k : ℕ) :
    (opD : LaurentShiftAlg R) ^ k * opX - opX * opD ^ k = (k : R) • opD ^ (k - 1) := by
  have h1 : (opD : LaurentShiftAlg R) * opX - opX * opD = 1 := by
    rw [← LieRing.of_associative_ring_bracket]; exact comm_opD_opX
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simpa using h1
    · have hsplit : (opD : LaurentShiftAlg R) ^ (k + 1 + 1) * opX -
          opX * (opD : LaurentShiftAlg R) ^ (k + 1 + 1) =
          opD * ((opD : LaurentShiftAlg R) ^ (k + 1) * opX -
            opX * (opD : LaurentShiftAlg R) ^ (k + 1)) +
          ((opD : LaurentShiftAlg R) * opX - opX * opD) *
            (opD : LaurentShiftAlg R) ^ (k + 1) := by rw [pow_succ']; noncomm_ring
      have hsub : k + 1 - 1 = k := rfl
      have hcast : (((k + 1 + 1 : ℕ) : R)) = (k : R) + 1 + 1 := by push_cast; ring
      rw [hsplit, ih, hsub, h1, one_mul, mul_smul_comm, ← pow_succ',
        Nat.add_sub_cancel, hcast, add_smul, add_smul, one_smul, Nat.cast_succ, add_smul,
        one_smul]

omit [CharZero K] in
private lemma evalPolyHom_opX_natDegree_le (f : K[X]) :
    (evalPolyHom (opX : LaurentShiftAlg K) f).natDegree ≤ f.natDegree + 1 := by
  rw [evalPolyHom_opX]; refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_X, polyShift_natDegree, add_comm]

omit [CharZero K] in
/-- Canonical commutator $[A(D), X] = A'(D)$ on $\mathbb{K}[x]$ for every formal series
$A(D) \in \mathbb{K}[[D]]$. -/
theorem evalSeriesDHom_comm_opX (A : PowerSeries K) (f : K[X]) :
    evalSeriesDHom A (evalPolyHom (opX : LaurentShiftAlg K) f) =
      evalPolyHom (opX : LaurentShiftAlg K) (evalSeriesDHom A f) +
        evalSeriesDHom (d⁄dX A) f := by
  set N := f.natDegree + 1
  have hsum_N : ∀ (B : PowerSeries K) (q : K[X]), q.natDegree ≤ N →
      (∑ k ∈ Finset.range (q.natDegree + 1),
        (PowerSeries.coeff k B) • (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) q)) =
      ∑ k ∈ Finset.range (N + 1),
        (PowerSeries.coeff k B) • (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) q) := by
    intro B q hq
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hq)) fun k _ hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    rw [evalPolyHom_opD_pow_eq_zero_of_lt (Nat.lt_of_succ_le hk), smul_zero]
  have hcomm_k : ∀ k : ℕ, ((evalPolyHom (opD : LaurentShiftAlg K)) ^ (k + 1))
      (evalPolyHom (opX : LaurentShiftAlg K) f) =
      evalPolyHom (opX : LaurentShiftAlg K)
        (((evalPolyHom (opD : LaurentShiftAlg K)) ^ (k + 1)) f) +
        ((k + 1 : ℕ) : K) • (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) f) := by
    intro k; have halg := congrArg evalPolyHom (opD_pow_mul_opX (R := K) (k + 1))
    simp only [map_sub, map_mul, map_pow, map_smul, Nat.add_sub_cancel] at halg
    have hf := congrFun (congrArg DFunLike.coe halg) f
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at hf
    exact sub_eq_iff_eq_add'.mp hf
  have htop_term :
      (PowerSeries.coeff N A) • (((evalPolyHom (opD : LaurentShiftAlg K)) ^ N) f) = 0 := by
    rw [evalPolyHom_opD_pow_eq_zero_of_lt (by omega), smul_zero]
  rw [evalSeriesDHom_apply, evalSeriesDHom_apply, evalSeriesDHom_apply,
    hsum_N A _ (evalPolyHom_opX_natDegree_le f), hsum_N A f (by omega),
    map_sum, Finset.sum_range_succ' _ N, Finset.sum_range_succ _ N, htop_term, map_zero, add_zero]
  simp_rw [hcomm_k, smul_add, Finset.sum_add_distrib, map_smul]
  simp only [pow_zero, one_apply_eq_self]
  have h0_eq : (PowerSeries.coeff 0 A) • evalPolyHom (opX : LaurentShiftAlg K) f =
      (PowerSeries.coeff 0 A) • evalPolyHom (opX : LaurentShiftAlg K)
        (((evalPolyHom (opD : LaurentShiftAlg K)) ^ 0) f) := by
    simp
  rw [add_right_comm, h0_eq,
    ← Finset.sum_range_succ' (fun k ↦ PowerSeries.coeff k A •
      evalPolyHom (opX : LaurentShiftAlg K)
        (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) f)) N,
    Finset.sum_range_succ (fun k ↦ PowerSeries.coeff k A •
      evalPolyHom (opX : LaurentShiftAlg K)
        (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) f)) N,
    evalPolyHom_opD_pow_eq_zero_of_lt (by omega), map_zero, smul_zero, add_zero]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_derivative, Nat.cast_succ, smul_comm, smul_smul, mul_comm]

omit [CharZero K] in
lemma evalSeriesDHom_comm_evalSeriesDHom (A B : PowerSeries K) (f : K[X]) :
    evalSeriesDHom A (evalSeriesDHom B f) = evalSeriesDHom B (evalSeriesDHom A f) := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp]

omit [CharZero K] in
lemma evalSeriesDHom_comm_opD (A : PowerSeries K) (f : K[X]) :
    evalSeriesDHom A (evalPolyHom (opD : LaurentShiftAlg K) f) =
      evalPolyHom (opD : LaurentShiftAlg K) (evalSeriesDHom A f) := by
  rw [← evalSeriesDHom_X, evalSeriesDHom_comm_evalSeriesDHom]

omit [CharZero K] in
lemma evalSeriesDHom_comm_opF (A : PowerSeries K) (f : K[X]) :
    evalSeriesDHom A (evalPolyHom (opF : LaurentShiftAlg K) f) =
      evalPolyHom (opF : LaurentShiftAlg K) (evalSeriesDHom A f) := by
  rw [opF_eq_neg_opD, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, map_neg,
    evalSeriesDHom_comm_opD]

lemma shearSimilarityOp_opX (g : K[T;T⁻¹]) (f : K[X]) :
    shearSimilarityOp g (evalPolyHom (opX : LaurentShiftAlg K) f) =
      evalPolyHom (opX + laurentEmbed g) (shearSimilarityOp g f) := by
  rw [shearSimilarityOp_apply, shearSimilarityOp_apply, evalSeriesDHom_comm_opX,
    derivative_shearSimilaritySeries, map_mul, mul_apply_eq_comp,
    evalSeriesDHom_laurentToSeriesD, map_add, LinearMap.add_apply]

/-- Similarity conjugation $U_g X U_g^{-1} = Y = X + g(D)$ on $\mathbb{K}[x]$ (`thm:eigenbasis`). -/
theorem shearSimilarity_conj_opX (g : K[T;T⁻¹]) :
    (shearSimilarityOp g).toLinearMap ∘ₗ evalPolyHom (opX : LaurentShiftAlg K) ∘ₗ
      (shearSimilarityOp g).symm.toLinearMap = evalPolyHom (opX + laurentEmbed g) := by
  refine LinearMap.ext fun f ↦ ?_; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [shearSimilarityOp_opX, LinearEquiv.apply_symm_apply]

/-- Similarity conjugation $U_g F U_g^{-1} = F = -D$ on $\mathbb{K}[x]$ (`thm:eigenbasis`). -/
theorem shearSimilarity_conj_opF (g : K[T;T⁻¹]) :
    (shearSimilarityOp g).toLinearMap ∘ₗ evalPolyHom (opF : LaurentShiftAlg K) ∘ₗ
      (shearSimilarityOp g).symm.toLinearMap = evalPolyHom (opF : LaurentShiftAlg K) := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, shearSimilarityOp_apply]
  rw [evalSeriesDHom_comm_opF, ← shearSimilarityOp_apply, LinearEquiv.apply_symm_apply]

/-- Similarity conjugation $U_g (2XD - \lambda) U_g^{-1} = H$ on $\mathbb{K}[x]$
(`thm:eigenbasis`). -/
theorem shearSimilarity_conj_normalH (g : K[T;T⁻¹]) (lam : K) :
    (shearSimilarityOp g).toLinearMap ∘ₗ evalPolyHom (normalH 0 lam) ∘ₗ
      (shearSimilarityOp g).symm.toLinearMap = evalPolyHom (normalH g lam) := by
  have h0 : normalH (0 : K[T;T⁻¹]) lam =
      algebraMap K (LaurentShiftAlg K) 2 * (opX * opD) - algebraMap K (LaurentShiftAlg K) lam := by
    change 2 * (opX + laurentEmbed 0) * opD - algebraMap K (LaurentShiftAlg K) lam = _
    simp only [map_zero, add_zero, map_ofNat, mul_assoc]
  have hg : normalH g lam = algebraMap K (LaurentShiftAlg K) 2 * ((opX + laurentEmbed g) * opD) -
      algebraMap K (LaurentShiftAlg K) lam := by
    change 2 * (opX + laurentEmbed g) * opD - algebraMap K (LaurentShiftAlg K) lam = _
    simp only [map_ofNat, mul_assoc]
  refine LinearMap.ext fun f ↦ ?_; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [h0, hg, map_sub, map_mul, map_mul, AlgHom.commutes, map_sub, map_mul, map_mul,
    AlgHom.commutes]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, map_one, one_apply_eq_self, map_sub, map_smul]
  have hx : shearSimilarityOp g (evalPolyHom opX (evalPolyHom opD ((shearSimilarityOp g).symm f))) =
      evalPolyHom (opX + laurentEmbed g) (evalPolyHom opD f) := by
    rw [shearSimilarityOp_opX, shearSimilarityOp_apply, evalSeriesDHom_comm_opD,
      ← shearSimilarityOp_apply, LinearEquiv.apply_symm_apply]
  rw [hx, LinearEquiv.apply_symm_apply]

/-- Similarity conjugation $U_g (X^2 D - \lambda X) U_g^{-1} = E$ on $\mathbb{K}[x]$
(`thm:eigenbasis`). -/
theorem shearSimilarity_conj_normalE (g : K[T;T⁻¹]) (lam : K) :
    (shearSimilarityOp g).toLinearMap ∘ₗ evalPolyHom (normalE 0 lam) ∘ₗ
      (shearSimilarityOp g).symm.toLinearMap = evalPolyHom (normalE g lam) := by
  have h0 : normalE (0 : K[T;T⁻¹]) lam =
      opX ^ 2 * opD - algebraMap K (LaurentShiftAlg K) lam * opX := by
    change (opX + laurentEmbed 0) ^ 2 * opD -
      algebraMap K (LaurentShiftAlg K) lam * (opX + laurentEmbed 0) = _; simp
  have hg : normalE g lam = (opX + laurentEmbed g) ^ 2 * opD -
      algebraMap K (LaurentShiftAlg K) lam * (opX + laurentEmbed g) := rfl
  have hx : ∀ q : K[X], shearSimilarityOp g (evalPolyHom opX ((shearSimilarityOp g).symm q)) =
      evalPolyHom (opX + laurentEmbed g) q := fun q ↦ by
    rw [shearSimilarityOp_opX, LinearEquiv.apply_symm_apply]
  have hx2 : ∀ q : K[X],
      shearSimilarityOp g (evalPolyHom (opX ^ 2) ((shearSimilarityOp g).symm q)) =
        evalPolyHom ((opX + laurentEmbed g) ^ 2) q := fun q ↦ by
    rw [sq, sq, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      ← LinearEquiv.symm_apply_apply (shearSimilarityOp g)
        (evalPolyHom opX ((shearSimilarityOp g).symm q)), hx, hx]
  refine LinearMap.ext fun f ↦ ?_; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [h0, hg, map_sub, map_mul, map_mul, AlgHom.commutes, map_sub, map_mul, map_mul,
    AlgHom.commutes]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul]
  have hd : shearSimilarityOp g (evalPolyHom opD ((shearSimilarityOp g).symm f)) =
      evalPolyHom opD f := by
    rw [shearSimilarityOp_apply, evalSeriesDHom_comm_opD, ← shearSimilarityOp_apply,
      LinearEquiv.apply_symm_apply]
  rw [← LinearEquiv.symm_apply_apply (shearSimilarityOp g)
    (evalPolyHom opD ((shearSimilarityOp g).symm f)), hd, hx2, hx]

end ShearSimilarity

section EigenbasisTheorem

variable {K : Type*} [Field K] [CharZero K]

/-- The polynomial eigenbasis $p_n(x) = U_g x^{\underline{n}}$ associated with the shear $g$
(`thm:eigenbasis`). -/
@[expose] def eigenPoly (g : K[T;T⁻¹]) (n : ℕ) : K[X] :=
  shearSimilarityOp g (descPochhammer K n)

lemma eigenPoly_def (g : K[T;T⁻¹]) (n : ℕ) :
    eigenPoly g n = shearSimilarityOp g (descPochhammer K n) := rfl

@[simp]
lemma eigenPoly_zero (g : K[T;T⁻¹]) : eigenPoly g 0 = 1 := by
  rw [eigenPoly_def, shearSimilarityOp_apply, descPochhammer_zero, evalSeriesDHom_apply,
    Polynomial.natDegree_one, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
    one_apply_eq_self, PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_shearSimilaritySeries, one_smul]

omit [CharZero K] in
private lemma descPochhammer_isMonic (n : ℕ) : (descPochhammer K n).Monic := by
  induction n with
  | zero => rw [descPochhammer_zero]; exact Polynomial.monic_one
  | succ n ih =>
    rw [descPochhammer_succ_right, mul_comm, ← Polynomial.C_eq_natCast]
    exact (Polynomial.monic_X_sub_C (n : K)).mul ih

private lemma eigenPoly_decomp (g : K[T;T⁻¹]) (n : ℕ) :
    eigenPoly g n = descPochhammer K n + ∑ k ∈ Finset.Ico 1 (n + 1),
      (PowerSeries.coeff k (shearSimilaritySeries g)) •
        (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) (descPochhammer K n)) := by
  rw [eigenPoly_def, shearSimilarityOp_apply, evalSeriesDHom_apply, descPochhammer_natDegree,
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ n))]
  have hsdiff : (Finset.range (n + 1)).erase 0 = Finset.Ico 1 (n + 1) := by
    ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hsdiff, pow_zero, one_apply_eq_self, PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_shearSimilaritySeries, one_smul]

private lemma eigenPoly_tail_natDegree_lt (g : K[T;T⁻¹]) {n : ℕ} (hn : 0 < n) :
    (∑ k ∈ Finset.Ico 1 (n + 1), (PowerSeries.coeff k (shearSimilaritySeries g)) •
      (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) (descPochhammer K n))).natDegree < n := by
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_lt]; refine ⟨hn, fun k hk ↦ ?_⟩
  rw [Finset.mem_Ico] at hk; refine lt_of_le_of_lt (Polynomial.natDegree_smul_le _ _) ?_
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk.1).symm⟩
  rw [pow_succ', mul_apply_eq_comp]; have hle : k' ≤ n := by omega
  have hpos : 0 <
      (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k') (descPochhammer K n)).natDegree := by
    rw [evalPolyHom_opD_pow_descPochhammer_of_le hle,
      Polynomial.natDegree_smul _ (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hle).ne'),
      descPochhammer_natDegree]; omega
  exact lt_of_lt_of_le (natDegree_evalPolyHom_opD_lt hpos)
    (le_trans (evalPolyHom_opD_pow_natDegree_le k' _) (by rw [descPochhammer_natDegree]))

/-- Each eigenpolynomial $p_n(x) = U_g x^{\underline{n}}$ is monic (`thm:eigenbasis`). -/
theorem eigenPoly_monic (g : K[T;T⁻¹]) (n : ℕ) : (eigenPoly g n).Monic := by
  rcases n with _ | n
  · rw [eigenPoly_zero]; exact Polynomial.monic_one
  · rw [eigenPoly_decomp]
    refine (descPochhammer_isMonic (n + 1)).add_of_left (Polynomial.degree_lt_degree ?_)
    rw [descPochhammer_natDegree]; exact eigenPoly_tail_natDegree_lt g (Nat.zero_lt_succ n)

/-- Each eigenpolynomial $p_n(x) = U_g x^{\underline{n}}$ has degree $n$ (`thm:eigenbasis`). -/
theorem eigenPoly_natDegree (g : K[T;T⁻¹]) (n : ℕ) : (eigenPoly g n).natDegree = n := by
  rcases n with _ | n
  · rw [eigenPoly_zero, Polynomial.natDegree_one]
  · rw [eigenPoly_decomp, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact descPochhammer_natDegree K (n + 1)
    · rw [descPochhammer_natDegree]; exact eigenPoly_tail_natDegree_lt g (Nat.zero_lt_succ n)

/-- Lowering action $D p_{n+1} = (n + 1) p_n$ (`eq:basis-actions`). -/
theorem evalPolyHom_opD_eigenPoly_succ (g : K[T;T⁻¹]) (n : ℕ) :
    evalPolyHom (opD : LaurentShiftAlg K) (eigenPoly g (n + 1)) =
      ((n + 1 : K)) • eigenPoly g n := by
  rw [eigenPoly_def, eigenPoly_def, shearSimilarityOp_apply, shearSimilarityOp_apply,
    ← evalSeriesDHom_comm_opD, evalPolyHom_opD_descPochhammer_succ, map_smul]

/-- Lowering action $D p_n = n p_{n-1}$ (`eq:basis-actions`). -/
theorem evalPolyHom_opD_eigenPoly (g : K[T;T⁻¹]) (n : ℕ) :
    evalPolyHom (opD : LaurentShiftAlg K) (eigenPoly g n) = (n : K) • eigenPoly g (n - 1) := by
  rcases n with _ | n
  · rw [eigenPoly_zero, ← Polynomial.C_1, evalPolyHom_opD_C, Nat.cast_zero, zero_smul]
  · rw [Nat.add_sub_cancel, Nat.cast_succ]; exact evalPolyHom_opD_eigenPoly_succ g n

/-- Raising action $Y p_n = (X + g(D)) p_n = p_{n+1}$ (`eq:basis-actions`). -/
theorem evalPolyHom_opY_eigenPoly (g : K[T;T⁻¹]) (n : ℕ) :
    evalPolyHom (opX + laurentEmbed g) (eigenPoly g n) = eigenPoly g (n + 1) := by
  rw [eigenPoly_def, ← shearSimilarityOp_opX, evalPolyHom_opX_descPochhammer, ← eigenPoly_def]

/-- $\mathfrak{sl}_2$ lowering action $F p_n = -n p_{n-1}$ (`eq:sl2-actions`). -/
theorem evalPolyHom_opF_eigenPoly (g : K[T;T⁻¹]) (n : ℕ) :
    evalPolyHom (opF : LaurentShiftAlg K) (eigenPoly g n) = -((n : K) • eigenPoly g (n - 1)) := by
  rw [opF_eq_neg_opD, map_neg, LinearMap.neg_apply, evalPolyHom_opD_eigenPoly]

/-- $\mathfrak{sl}_2$ Cartan eigenvalue equation $H p_n = (2n - \lambda) p_n$
(`eq:sl2-actions`). -/
theorem evalPolyHom_normalH_eigenPoly (g : K[T;T⁻¹]) (lam : K) (n : ℕ) :
    evalPolyHom (normalH g lam) (eigenPoly g n) = (2 * (n : K) - lam) • eigenPoly g n := by
  have hnH : normalH g lam = algebraMap K (LaurentShiftAlg K) 2 * (opX + laurentEmbed g) * opD -
      algebraMap K (LaurentShiftAlg K) lam := by
    change 2 * (opX + laurentEmbed g) * opD - algebraMap K (LaurentShiftAlg K) lam = _
    rw [map_ofNat]
  rw [hnH, map_sub, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, one_apply_eq_self]
  rcases n with _ | n
  · rw [eigenPoly_zero, ← Polynomial.C_1, evalPolyHom_opD_C, map_zero, smul_zero, zero_sub,
      Nat.cast_zero, mul_zero, zero_sub, neg_smul]
  · rw [evalPolyHom_opD_eigenPoly_succ, map_smul, evalPolyHom_opY_eigenPoly, smul_smul,
      ← sub_smul, Nat.cast_succ]

/-- $\mathfrak{sl}_2$ raising action $E p_n = (n - \lambda) p_{n+1}$ (`eq:sl2-actions`). -/
theorem evalPolyHom_normalE_eigenPoly (g : K[T;T⁻¹]) (lam : K) (n : ℕ) :
    evalPolyHom (normalE g lam) (eigenPoly g n) = ((n : K) - lam) • eigenPoly g (n + 1) := by
  have hnE : normalE g lam =
      (opX + laurentEmbed g) ^ 2 * opD -
        algebraMap K (LaurentShiftAlg K) lam * (opX + laurentEmbed g) := rfl
  rw [hnE, map_sub, map_mul, map_mul, sq]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one]
  rcases n with _ | n
  · rw [eigenPoly_zero, ← Polynomial.C_1, evalPolyHom_opD_C, map_zero, zero_sub, map_smul,
      LinearMap.smul_apply, map_one, one_apply_eq_self, Polynomial.C_1, ← eigenPoly_zero g,
      evalPolyHom_opY_eigenPoly, Nat.cast_zero, zero_sub, neg_smul]
  · rw [evalPolyHom_opD_eigenPoly_succ, map_smul, map_smul, map_mul, mul_apply_eq_comp,
      evalPolyHom_opY_eigenPoly, evalPolyHom_opY_eigenPoly, LinearMap.smul_apply,
      map_one, one_apply_eq_self, Nat.cast_succ, sub_smul]

omit [CharZero K] in
private lemma poly_coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Polynomial.coeff_add, ih]

omit [CharZero K] in
private lemma sub_top_descPochhammer_natDegree_le {d : ℕ} {f : K[X]} (hf : f.natDegree = d + 1) :
    (f - f.coeff (d + 1) • descPochhammer K (d + 1)).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
  rw [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with hEq | hgt
  · cases hEq
    have hlead : (descPochhammer K (d + 1)).coeff (d + 1) = 1 := by
      have h := (descPochhammer_isMonic (K := K) (d + 1)).coeff_natDegree
      rwa [descPochhammer_natDegree] at h
    simp [hlead]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hf.trans_lt hgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt ((descPochhammer_natDegree K (d + 1)).trans_lt hgt),
      smul_zero, sub_zero]

omit [CharZero K] in
private lemma exists_coeffs_descPochhammer :
    ∀ (d : ℕ) (q : K[X]), q.natDegree ≤ d →
      ∃ c : ℕ → K, q = ∑ m ∈ Finset.range (d + 1), c m • descPochhammer K m
  | 0, q, hq => by
    obtain ⟨a, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hq)
    refine ⟨fun _ ↦ a, ?_⟩
    rw [Finset.range_one, Finset.sum_singleton, descPochhammer_zero,
      Polynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one]
  | d + 1, q, hq => by
    by_cases hqd : q.natDegree ≤ d
    · obtain ⟨c, hc⟩ := exists_coeffs_descPochhammer d q hqd
      refine ⟨fun m ↦ if m ≤ d then c m else 0, ?_⟩
      rw [Finset.sum_range_succ]; dsimp only
      rw [ite_eq_right (by omega), zero_smul, add_zero, hc]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm; rw [ite_eq_left (by omega)]
    · have hdeg : q.natDegree = d + 1 := by omega
      let top : K := q.coeff (d + 1)
      obtain ⟨c, hc⟩ := exists_coeffs_descPochhammer d
        (q - top • descPochhammer K (d + 1)) (sub_top_descPochhammer_natDegree_le hdeg)
      refine ⟨fun m ↦ if m = d + 1 then top else c m, ?_⟩
      rw [Finset.sum_range_succ]; dsimp only; rw [ite_eq_left rfl]
      have hsub : ∑ m ∈ Finset.range (d + 1),
          (if m = d + 1 then top else c m) • descPochhammer K m =
          q - top • descPochhammer K (d + 1) := by
        rw [hc]; refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_range] at hm; rw [ite_eq_right (by omega)]
      rw [hsub, sub_add_cancel]

omit [CharZero K] in
private lemma descPochhammer_linear_indep :
    ∀ (d : ℕ) (c : ℕ → K),
      (∑ m ∈ Finset.range (d + 1), c m • descPochhammer K m = 0) →
      ∀ m ≤ d, c m = 0
  | 0, c, hsum, m, hm => by
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm; subst hm0
    rw [Finset.range_one, Finset.sum_singleton, descPochhammer_zero] at hsum
    simpa using congrArg (fun u : K[X] ↦ u.coeff 0) hsum
  | d + 1, c, hsum, m, hm => by
    have htop : c (d + 1) = 0 := by
      have hcoeff := congrArg (fun u : K[X] ↦ u.coeff (d + 1)) hsum
      rw [Finset.sum_range_succ, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
        Polynomial.coeff_zero] at hcoeff
      have hlt_zero : (∑ x ∈ Finset.range (d + 1), c x • descPochhammer K x).coeff (d + 1) = 0 := by
        rw [poly_coeff_finset_sum]; refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_range] at hx
        rw [AddMonoidAlgebra.coeff_smul_apply,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [descPochhammer_natDegree]; omega),
          smul_zero]
      have hlead : (descPochhammer K (d + 1)).coeff (d + 1) = 1 := by
        have h := (descPochhammer_isMonic (K := K) (d + 1)).coeff_natDegree
        rwa [descPochhammer_natDegree] at h
      rwa [hlt_zero, zero_add, hlead, smul_eq_mul, mul_one] at hcoeff
    rcases Nat.of_le_succ hm with hle | rfl
    · rw [Finset.sum_range_succ, htop, zero_smul, add_zero] at hsum
      exact descPochhammer_linear_indep d c hsum m hle
    · exact htop

private lemma normalH_zero_eigenvec_eq_smul_descPochhammer (lam : K) (n : ℕ) (q : K[X])
    (hq : evalPolyHom (normalH (0 : K[T;T⁻¹]) lam) q = (2 * (n : K) - lam) • q) :
    ∃ c : K, q = c • descPochhammer K n := by
  have hdesc : ∀ m : ℕ,
      evalPolyHom (normalH (0 : K[T;T⁻¹]) lam) (descPochhammer K m) =
        (2 * (m : K) - lam) • descPochhammer K m := fun m ↦ by
    have he := evalPolyHom_normalH_eigenPoly (0 : K[T;T⁻¹]) lam m
    rwa [eigenPoly_def, shearSimilarityOp_apply, shearSimilaritySeries_zero, map_one,
      one_apply_eq_self] at he
  let d : ℕ := max n q.natDegree
  obtain ⟨c, hc⟩ := exists_coeffs_descPochhammer d q (le_max_right _ _)
  have hdiff : ∑ m ∈ Finset.range (d + 1),
      (c m * (2 * (m : K) - 2 * (n : K))) • descPochhammer K m = 0 := by
    have hev := hq
    conv_lhs at hev => rw [hc]
    conv_rhs at hev => rw [hc]
    rw [map_sum, Finset.smul_sum] at hev; simp_rw [map_smul, hdesc, smul_smul] at hev
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hev
    refine Eq.trans ?_ hev; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← sub_smul]; congr 1; ring
  have hc_zero : ∀ m ≤ d, m ≠ n → c m = 0 := by
    intro m hm hne
    have hprod := descPochhammer_linear_indep d _ hdiff m hm
    have hne_eig : 2 * (m : K) - 2 * (n : K) ≠ 0 := by
      intro h0; have h2 : (2 : K) * ((m : K) - (n : K)) = 0 := by linear_combination h0
      exact hne (Nat.cast_injective
        (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)))
    exact (mul_eq_zero.mp hprod).resolve_right hne_eig
  refine ⟨c n, ?_⟩
  rw [hc, Finset.sum_eq_single n]
  · intro m hm hne; rw [Finset.mem_range] at hm
    rw [hc_zero m (Nat.lt_succ_iff.mp hm) hne, zero_smul]
  · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _))))

/-- Uniqueness of the monic degree-$n$ eigenpolynomial of $H$ with eigenvalue $2n - \lambda$
(`thm:eigenbasis`). -/
theorem eigenPoly_unique_monic_eigenvec (g : K[T;T⁻¹]) (lam : K) (n : ℕ) {p : K[X]}
    (hmon : p.Monic) (hdeg : p.natDegree = n)
    (heig : evalPolyHom (normalH g lam) p = (2 * (n : K) - lam) • p) :
    p = eigenPoly g n := by
  let q : K[X] := (shearSimilarityOp g).symm p
  have hq_eig : evalPolyHom (normalH (0 : K[T;T⁻¹]) lam) q = (2 * (n : K) - lam) • q := by
    apply (shearSimilarityOp g).injective
    have hconj := congrFun (congrArg DFunLike.coe (shearSimilarity_conj_normalH g lam)) p
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hconj
    change shearSimilarityOp g (evalPolyHom (normalH 0 lam) q) =
      shearSimilarityOp g ((2 * (n : K) - lam) • q)
    rw [hconj, heig, map_smul, LinearEquiv.apply_symm_apply]
  obtain ⟨c, hc⟩ := normalH_zero_eigenvec_eq_smul_descPochhammer lam n q hq_eig
  have hp_eq : p = c • eigenPoly g n := by
    have h1 := congrArg (shearSimilarityOp g) hc
    rwa [LinearEquiv.apply_symm_apply, map_smul, ← eigenPoly_def] at h1
  have hc1 : c = 1 := by
    have hcoeff := congrArg (fun u : K[X] ↦ u.coeff n) hp_eq
    have hlead1 : p.coeff n = 1 := by rw [← hdeg]; exact hmon.coeff_natDegree
    have hlead2 : (eigenPoly g n).coeff n = 1 := by
      have h := (eigenPoly_monic g n).coeff_natDegree; rwa [eigenPoly_natDegree] at h
    rw [hlead1, AddMonoidAlgebra.coeff_smul_apply, hlead2, smul_eq_mul, mul_one] at hcoeff
    exact hcoeff.symm
  rw [hp_eq, hc1, one_smul]

end EigenbasisTheorem

/-- The falling-factorial exponential generating function
$(1 + z)^x = \sum_{n=0}^{\infty} x^{\underline{n}} \frac{z^n}{n!} \in \mathbb{K}[x][[z]]$. -/
def descFactorialEGF (K : Type*) [Field K] : PowerSeries K[X] :=
  PowerSeries.mk fun n ↦ ((n.factorial : K)⁻¹) • descPochhammer K n

section EGF

variable {K : Type*} [Field K] [CharZero K]

/-- The exponential generating function $\sum_{n=0}^{\infty} p_n(x) \frac{z^n}{n!}$ of a
polynomial sequence $\{p_n\}_{n \ge 0}$. -/
def egfOfSeq (p : ℕ → K[X]) : PowerSeries K[X] :=
  PowerSeries.mk fun n ↦ ((n.factorial : K)⁻¹) • p n

omit [CharZero K] in
@[simp]
lemma coeff_descFactorialEGF (n : ℕ) :
    PowerSeries.coeff n (descFactorialEGF K) = ((n.factorial : K)⁻¹) • descPochhammer K n :=
  PowerSeries.coeff_mk n _

omit [CharZero K] in
@[simp]
lemma coeff_egfOfSeq (p : ℕ → K[X]) (n : ℕ) :
    PowerSeries.coeff n (egfOfSeq p) = ((n.factorial : K)⁻¹) • p n :=
  PowerSeries.coeff_mk n _

omit [Field K] [CharZero K] in
private lemma nat_descFactorial_mul_factorial {n k : ℕ} (h : k ≤ n) :
    n.descFactorial k * (n - k).factorial = n.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm k.factorial]
  exact Nat.choose_mul_factorial_mul_factorial h

/-- Action of a formal power series operator $B(D)$ on $(1 + z)^x$:
$B(D)\bigl((1 + z)^x\bigr) = B(z)(1 + z)^x$ inside $\mathbb{K}[x][[z]]$. -/
theorem liftLinear_evalSeriesDHom_descFactorialEGF (B : PowerSeries K) :
    PowerSeries.liftLinear (evalSeriesDHom B) (descFactorialEGF K) =
      PowerSeries.map Polynomial.C B * descFactorialEGF K := by
  ext n m
  rw [PowerSeries.coeff_liftLinear, coeff_descFactorialEGF, map_smul, evalSeriesDHom_apply,
    descPochhammer_natDegree, Finset.smul_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (PowerSeries.map Polynomial.C B) *
        PowerSeries.coeff j (descFactorialEGF K)) n,
    poly_coeff_finset_sum, poly_coeff_finset_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
  rw [evalPolyHom_opD_pow_descPochhammer_of_le hkn, PowerSeries.coeff_map,
    coeff_descFactorialEGF, Polynomial.C_mul', smul_smul, smul_smul, smul_smul,
    AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply]
  congr 1
  have hfac : (n.descFactorial k : K) * ((n - k).factorial : K) = (n.factorial : K) := by
    exact_mod_cast nat_descFactorial_mul_factorial hkn
  have hn0 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hnk0 : ((n - k).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  calc ((n.factorial : K)⁻¹) * PowerSeries.coeff k B * (n.descFactorial k : K)
      = PowerSeries.coeff k B * (((n.factorial : K)⁻¹) * (n.descFactorial k : K)) := by ring
    _ = PowerSeries.coeff k B * (((n - k).factorial : K)⁻¹) := by
        congr 1; rw [inv_mul_eq_iff_eq_mul₀ hn0, eq_mul_inv_iff_mul_eq₀ hnk0, hfac]

/-- Identification $(1 + z)^x = \sum_{n=0}^{\infty} x^{\underline{n}} \frac{z^n}{n!}$ with
Mathlib's `PowerSeries.binomialSeries K[X] Polynomial.X`. -/
theorem descFactorialEGF_eq_binomialSeries :
    descFactorialEGF K = PowerSeries.binomialSeries K[X] (Polynomial.X : K[X]) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_descFactorialEGF, PowerSeries.binomialSeries_coeff]
  have hfac_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  refine smul_right_injective K[X] hfac_ne ?_
  dsimp only
  rw [smul_smul, mul_inv_cancel₀ hfac_ne, one_smul, smul_eq_mul, mul_one,
    Nat.cast_smul_eq_nsmul K n.factorial (Ring.choose (Polynomial.X : K[X]) n),
    ← Ring.descPochhammer_eq_factorial_smul_choose]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
      ih (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    simp [mul_comm]

/-- Exponential generating function $\sum_{n=0}^{\infty} p_n(x) \frac{z^n}{n!} =
e^{G(z)} (1 + z)^x$ (`eq:egf`). -/
theorem eigenPoly_egf (g : K[T;T⁻¹]) :
    egfOfSeq (eigenPoly g) =
      PowerSeries.map Polynomial.C (shearSimilaritySeries g) * descFactorialEGF K := by
  rw [← liftLinear_evalSeriesDHom_descFactorialEGF]; ext n
  rw [coeff_egfOfSeq, PowerSeries.coeff_liftLinear, coeff_descFactorialEGF, map_smul,
    eigenPoly_def, shearSimilarityOp_apply]

/-- Combined summary of Theorem `thm:eigenbasis` (`eq:basis-actions`, `eq:sl2-actions`,
`eq:egf`). -/
theorem eigenbasis_theorem (g : K[T;T⁻¹]) (lam : K) :
    ((shearSimilarityOp g).toLinearMap ∘ₗ evalPolyHom (opX : LaurentShiftAlg K) ∘ₗ
        (shearSimilarityOp g).symm.toLinearMap = evalPolyHom (opX + laurentEmbed g)) ∧
    ((shearSimilarityOp g).toLinearMap ∘ₗ evalPolyHom (opF : LaurentShiftAlg K) ∘ₗ
        (shearSimilarityOp g).symm.toLinearMap = evalPolyHom (opF : LaurentShiftAlg K)) ∧
    ((shearSimilarityOp g).toLinearMap ∘ₗ evalPolyHom (normalH 0 lam) ∘ₗ
        (shearSimilarityOp g).symm.toLinearMap = evalPolyHom (normalH g lam)) ∧
    ((shearSimilarityOp g).toLinearMap ∘ₗ evalPolyHom (normalE 0 lam) ∘ₗ
        (shearSimilarityOp g).symm.toLinearMap = evalPolyHom (normalE g lam)) ∧
    (∀ n : ℕ,
      (eigenPoly g n).Monic ∧ (eigenPoly g n).natDegree = n ∧
      evalPolyHom (opD : LaurentShiftAlg K) (eigenPoly g n) = (n : K) • eigenPoly g (n - 1) ∧
      evalPolyHom (opX + laurentEmbed g) (eigenPoly g n) = eigenPoly g (n + 1) ∧
      evalPolyHom (opF : LaurentShiftAlg K) (eigenPoly g n) = -((n : K) • eigenPoly g (n - 1)) ∧
      evalPolyHom (normalH g lam) (eigenPoly g n) = (2 * (n : K) - lam) • eigenPoly g n ∧
      evalPolyHom (normalE g lam) (eigenPoly g n) = ((n : K) - lam) • eigenPoly g (n + 1) ∧
      ∀ p : K[X], p.Monic → p.natDegree = n →
        evalPolyHom (normalH g lam) p = (2 * (n : K) - lam) • p → p = eigenPoly g n) ∧
    (egfOfSeq (eigenPoly g) =
      PowerSeries.map Polynomial.C (shearSimilaritySeries g) * descFactorialEGF K) :=
  ⟨shearSimilarity_conj_opX g, shearSimilarity_conj_opF g,
    shearSimilarity_conj_normalH g lam, shearSimilarity_conj_normalE g lam,
    fun n ↦ ⟨eigenPoly_monic g n, eigenPoly_natDegree g n, evalPolyHom_opD_eigenPoly g n,
      evalPolyHom_opY_eigenPoly g n, evalPolyHom_opF_eigenPoly g n,
      evalPolyHom_normalH_eigenPoly g lam n, evalPolyHom_normalE_eigenPoly g lam n,
      fun _ hmon hdeg heig ↦ eigenPoly_unique_monic_eigenvec g lam n hmon hdeg heig⟩,
    eigenPoly_egf g⟩

end EGF

section ExplicitDifferenceEquation

variable {K : Type*} [Field K] [CharZero K]

omit [Field K] [CharZero K] in
private lemma laurent_coeff_finset_sum {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → R[T;T⁻¹]) (j : ℤ) : (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, AddMonoidAlgebra.coeff_add,
      Finsupp.coe_add, Pi.add_apply, ih]

omit [Field K] [CharZero K] in
private lemma laurent_eq_sum_support {R : Type*} [CommRing R] (g : R[T;T⁻¹]) :
    g = ∑ j ∈ g.coeff.support, LaurentPolynomial.C (g.coeff j) * LaurentPolynomial.T j := by
  classical
  ext j; rw [laurent_coeff_finset_sum]
  simp only [← LaurentPolynomial.single_eq_C_mul_T]
  change g.coeff j = ∑ i ∈ g.coeff.support, (Finsupp.single i (g.coeff i)) j
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq' g.coeff.support j (fun i ↦ g.coeff i)]
  split_ifs with hj
  · rfl
  · exact Finsupp.notMem_support_iff.mp hj

omit [Field K] [CharZero K] in
private lemma laurent_eq_sum_Icc {R : Type*} [CommRing R] {g : R[T;T⁻¹]} {p q : ℤ}
    (hsupp : g.coeff.support ⊆ Finset.Icc p q) :
    g = ∑ j ∈ Finset.Icc p q, LaurentPolynomial.C (g.coeff j) * LaurentPolynomial.T j := by
  classical
  conv_lhs => rw [laurent_eq_sum_support g]
  refine Finset.sum_subset (M := R[T;T⁻¹]) hsupp fun j _ hj ↦ ?_
  have hc0 : g.coeff j = 0 := by simpa using Finsupp.notMem_support_iff.mp hj
  rw [hc0, map_zero, zero_mul]

omit [CharZero K] in
private lemma evalPolyHom_opX_mul_opD (f : K[X]) :
    evalPolyHom ((opX : LaurentShiftAlg K) * opD) f = Polynomial.X * (f - polyShift (-1) f) := by
  rw [map_mul, mul_apply_eq_comp (evalPolyHom (opX : LaurentShiftAlg K)) (evalPolyHom opD) f,
    evalPolyHom_opD, evalPolyHom_opX, map_sub, polyShift_comp, neg_add_cancel, polyShift_zero,
    AlgHom.id_apply]

omit [CharZero K] in
private lemma evalPolyHom_laurentEmbed_mul_opD (g : K[T;T⁻¹]) (f : K[X]) :
    evalPolyHom (laurentEmbed g * (opD : LaurentShiftAlg K)) f =
      ∑ j ∈ g.coeff.support, g.coeff j • (polyShift (j + 1) f - polyShift j f) := by
  have hd : (opD : LaurentShiftAlg K) = laurentEmbed (LaurentPolynomial.T 1 - 1) := by
    rw [map_sub, laurentEmbed_T, map_one]; rfl
  conv_lhs => rw [laurent_eq_sum_support g]
  rw [hd, ← map_mul, Finset.sum_mul, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr (M := K[X]) rfl fun j _ ↦ ?_
  rw [mul_sub, mul_one, mul_assoc, ← LaurentPolynomial.T_add, map_sub,
    LaurentPolynomial.C_eq_algebraMap, ← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, laurentEmbed_T,
    evalPolyHom_shiftS, smul_sub]

/-- Explicit $\lambda$-independent difference equation satisfied by every eigenpolynomial
$p_n(x)$, summed over $\mathrm{supp}(g)$ (`cor:explicit-equation`). -/
theorem eigenPoly_difference_eq (g : K[T;T⁻¹]) (n : ℕ) :
    Polynomial.X * (eigenPoly g n - polyShift (-1) (eigenPoly g n)) +
      ∑ j ∈ g.coeff.support, g.coeff j •
        (polyShift (j + 1) (eigenPoly g n) - polyShift j (eigenPoly g n)) =
    (n : K) • eigenPoly g n := by
  have heig := evalPolyHom_normalH_eigenPoly g 0 n
  have hnH : normalH g (0 : K) =
      algebraMap K (LaurentShiftAlg K) 2 *
        ((opX : LaurentShiftAlg K) * opD + laurentEmbed g * opD) := by
    change 2 * (opX + laurentEmbed g) * opD - algebraMap K (LaurentShiftAlg K) 0 = _
    simp only [map_zero, sub_zero, map_ofNat]; noncomm_ring
  rw [hnH, map_mul, AlgHom.commutes, map_add, sub_zero, mul_smul] at heig
  have hmul2 : (((algebraMap K (Module.End K K[X]) 2) *
      (evalPolyHom ((opX : LaurentShiftAlg K) * opD) +
        evalPolyHom (laurentEmbed g * opD)) : Module.End K K[X])) (eigenPoly g n) =
      (2 : K) • (evalPolyHom ((opX : LaurentShiftAlg K) * opD) (eigenPoly g n) +
        evalPolyHom (laurentEmbed g * opD) (eigenPoly g n)) := by
    rw [mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      one_apply_eq_self, LinearMap.add_apply]
  rw [hmul2, evalPolyHom_opX_mul_opD, evalPolyHom_laurentEmbed_mul_opD] at heig
  exact smul_right_injective K[X] (two_ne_zero (α := K)) heig

/-- Explicit $\lambda$-independent difference equation for $g(S) = \sum_{j=p}^q c_j S^j$
supported on $[p, q]$ (`cor:explicit-equation`, `eq:general-difference-equation`). -/
theorem eigenPoly_difference_eq_of_Icc {g : K[T;T⁻¹]} {p q : ℤ}
    (hsupp : g.coeff.support ⊆ Finset.Icc p q) (n : ℕ) :
    Polynomial.X * (eigenPoly g n - polyShift (-1) (eigenPoly g n)) +
      ∑ j ∈ Finset.Icc p q, g.coeff j •
        (polyShift (j + 1) (eigenPoly g n) - polyShift j (eigenPoly g n)) =
    (n : K) • eigenPoly g n := by
  have hsum : ∑ j ∈ g.coeff.support, g.coeff j •
      (polyShift (j + 1) (eigenPoly g n) - polyShift j (eigenPoly g n)) =
    ∑ j ∈ Finset.Icc p q, g.coeff j •
      (polyShift (j + 1) (eigenPoly g n) - polyShift j (eigenPoly g n)) := by
    refine Finset.sum_subset (M := K[X]) hsupp fun j _ hj ↦ ?_
    have hc0 : g.coeff j = 0 := by simpa using Finsupp.notMem_support_iff.mp hj
    rw [hc0, zero_smul]
  rw [← hsum]; exact eigenPoly_difference_eq g n

private lemma eq_of_normalH_eigenvec_zero {g : K[T;T⁻¹]} {lam₀ lam : K} {p₀ : K[X]}
    (hp0 : p₀ = 1)
    (he0 : evalPolyHom (normalH g lam₀) p₀ = (2 * ((0 : ℕ) : K) - lam) • p₀) :
    lam₀ = lam := by
  have hnH0 : evalPolyHom (normalH g lam₀) (1 : K[X]) = (-lam₀) • (1 : K[X]) := by
    have h1 := evalPolyHom_normalH_eigenPoly g lam₀ 0
    rw [eigenPoly_zero] at h1; simpa using h1
  rw [hp0, hnH0] at he0; simp only [Nat.cast_zero, mul_zero, zero_sub] at he0
  simpa using congrArg (fun u : K[X] ↦ u.coeff 0) he0

/-- Converse of Corollary `cor:explicit-equation`: every monic polynomial eigenbasis arising
from a fixed-lowering triple $(H, E, 1 - S)$ satisfies the explicit difference equation for the
unique shear $g \in R$ recovered from $H$ by `recognition_reconstruction`. -/
theorem fixedLowering_eigenbasis_difference_eq {H E : LaurentShiftAlg K} {lam : K}
    (htriple : IsSl2Triple H E (opF : LaurentShiftAlg K))
    {p : ℕ → K[X]} (hmon : ∀ n : ℕ, (p n).Monic) (hdeg : ∀ n : ℕ, (p n).natDegree = n)
    (heig : ∀ n : ℕ, evalPolyHom H (p n) = (2 * (n : K) - lam) • p n) :
    ∃ (R_H : K[T;T⁻¹]) (g : K[T;T⁻¹]),
      recognitionRemainder H = laurentEmbed R_H ∧
      2 * laurentD * g = R_H - LaurentPolynomial.C (evZero R_H) ∧
      ∀ n : ℕ,
        p n = eigenPoly g n ∧
        Polynomial.X * (p n - polyShift (-1) (p n)) +
          ∑ j ∈ g.coeff.support, g.coeff j • (polyShift (j + 1) (p n) - polyShift j (p n)) =
        (n : K) • p n := by
  obtain ⟨R_H, hRH⟩ := (recognition_iff H).mp ⟨E, htriple⟩
  obtain ⟨g, ⟨h2g, hH_eq, _⟩, _⟩ := recognition_reconstruction hRH
  let lam₀ : K := -evZero R_H
  have hlam : lam₀ = lam := eq_of_normalH_eigenvec_zero
    (Polynomial.eq_one_of_monic_natDegree_zero (hmon 0) (hdeg 0)) (hH_eq ▸ heig 0)
  refine ⟨R_H, g, hRH, h2g, fun n ↦ ?_⟩
  have hpn : p n = eigenPoly g n :=
    eigenPoly_unique_monic_eigenvec g lam₀ n (hmon n) (hdeg n)
      (by rw [← hH_eq, hlam]; exact heig n)
  exact ⟨hpn, hpn ▸ eigenPoly_difference_eq g n⟩

end ExplicitDifferenceEquation

section SequenceRecognition

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private lemma descPochhammer_eval_zero_of_pos {n : ℕ} (hn : 0 < n) :
    (descPochhammer K n).eval 0 = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]

/-- Unique $\Delta$-Appell generating-function representation
$\sum_{n=0}^{\infty} p_n(x) \frac{z^n}{n!} = A(z)(1 + z)^x$ with $A(0) = 1$ for any monic
polynomial sequence satisfying $D p_n = n p_{n-1}$ (`eq:general-delta-appell`). -/
theorem exists_unique_deltaAppell_series {p : ℕ → K[X]}
    (hmon : ∀ n : ℕ, (p n).Monic) (hdeg : ∀ n : ℕ, (p n).natDegree = n)
    (hlower : ∀ n : ℕ, evalPolyHom (opD : LaurentShiftAlg K) (p (n + 1)) =
      ((n + 1 : K)) • p n) :
    ∃! A : PowerSeries K,
      PowerSeries.constantCoeff A = 1 ∧
      egfOfSeq p = PowerSeries.map Polynomial.C A * descFactorialEGF K := by
  let A₀ : PowerSeries K := PowerSeries.mk fun m ↦ ((m.factorial : K)⁻¹) * (p m).eval 0
  have hp0 : p 0 = 1 := Polynomial.eq_one_of_monic_natDegree_zero (hmon 0) (hdeg 0)
  have hA₀_const : PowerSeries.constantCoeff A₀ = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [A₀, hp0]
  have hA₀_action : ∀ n : ℕ, evalSeriesDHom A₀ (descPochhammer K n) = p n := by
    intro n
    induction n with
    | zero =>
      rw [descPochhammer_zero, evalSeriesDHom_apply, Polynomial.natDegree_one, zero_add,
        Finset.range_one, Finset.sum_singleton, pow_zero, one_apply_eq_self,
        PowerSeries.coeff_zero_eq_constantCoeff, hA₀_const, one_smul, hp0]
    | succ n ih =>
      set q : K[X] := evalSeriesDHom A₀ (descPochhammer K (n + 1))
      have hd_diff : evalPolyHom (opD : LaurentShiftAlg K) (q - p (n + 1)) = 0 := by
        rw [map_sub, ← evalSeriesDHom_comm_opD, evalPolyHom_opD_descPochhammer_succ, map_smul,
          ih, hlower n, sub_self]
      have hdiff_deg : (q - p (n + 1)).natDegree = 0 := by
        by_contra hpos
        obtain ⟨d, hd⟩ : ∃ d, (q - p (n + 1)).natDegree = d + 1 :=
          ⟨(q - p (n + 1)).natDegree - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos)).symm⟩
        obtain ⟨c, hc⟩ := exists_coeffs_descPochhammer (d + 1) (q - p (n + 1)) (by omega)
        have hd_sum : ∑ m ∈ Finset.range (d + 1),
            (c (m + 1) * ((m + 1 : ℕ) : K)) • descPochhammer K m = 0 := by
          have h0 : evalPolyHom (opD : LaurentShiftAlg K)
              (∑ m ∈ Finset.range (d + 1 + 1), c m • descPochhammer K m) = 0 := by
            rw [← hc]; exact hd_diff
          rw [Finset.sum_range_succ', descPochhammer_zero, map_add, map_smul,
            ← Polynomial.C_1, evalPolyHom_opD_C, smul_zero, add_zero, map_sum] at h0
          refine Eq.trans ?_ h0
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [map_smul, evalPolyHom_opD_descPochhammer_succ, smul_smul, Nat.cast_succ]
        have hctop : c (d + 1) = 0 := by
          have hmul := descPochhammer_linear_indep d
            (fun m ↦ c (m + 1) * ((m + 1 : ℕ) : K)) hd_sum d le_rfl
          have hne : (((d + 1 : ℕ) : K)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
          exact (mul_eq_zero.mp hmul).resolve_right hne
        have hle_d : (q - p (n + 1)).natDegree ≤ d := by
          rw [hc, Finset.sum_range_succ, hctop, zero_smul, add_zero]
          refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
          rw [Finset.fold_max_le]; refine ⟨Nat.zero_le d, fun m hm ↦ ?_⟩
          rw [Finset.mem_range] at hm
          exact le_trans (Polynomial.natDegree_smul_le _ _)
            (by rw [descPochhammer_natDegree]; omega)
        omega
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdiff_deg
      have hq_eval : q.eval 0 = (p (n + 1)).eval 0 := by
        dsimp only [q]
        rw [evalSeriesDHom_apply, descPochhammer_natDegree, Finset.sum_range_succ,
          evalPolyHom_opD_pow_descPochhammer_self, Polynomial.C_eq_natCast,
          Algebra.smul_def, ← Polynomial.C_eq_algebraMap, ← Polynomial.C_eq_natCast,
          ← map_mul, Polynomial.eval_add, Polynomial.eval_C]
        have hsum_zero : (∑ k ∈ Finset.range (n + 1),
            (PowerSeries.coeff k A₀) •
              (((evalPolyHom (opD : LaurentShiftAlg K)) ^ k)
                (descPochhammer K (n + 1)))).eval 0 = 0 := by
          change Polynomial.evalRingHom (0 : K) _ = 0; rw [map_sum]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          rw [evalPolyHom_opD_pow_descPochhammer_of_le (by omega), smul_smul]
          change (Polynomial.evalRingHom (0 : K)) (_ • descPochhammer K (n + 1 - k)) = 0
          rw [Polynomial.coe_evalRingHom, Polynomial.eval_smul,
            descPochhammer_eval_zero_of_pos (by omega), smul_zero]
        rw [hsum_zero, zero_add]; simp only [A₀, PowerSeries.coeff_mk]
        have hfac_ne : (((n + 1).factorial : K)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
        rw [mul_right_comm, inv_mul_cancel₀ hfac_ne, one_mul]
      have hc0 : c = 0 := by
        have hev := congrArg (fun u : K[X] ↦ u.eval 0) hc
        rwa [Polynomial.eval_C, Polynomial.eval_sub, hq_eval, sub_self] at hev
      rw [hc0, map_zero] at hc; exact sub_eq_zero.mp hc.symm
  have hA₀_egf : egfOfSeq p = PowerSeries.map Polynomial.C A₀ * descFactorialEGF K := by
    rw [← liftLinear_evalSeriesDHom_descFactorialEGF]; ext n
    rw [coeff_egfOfSeq, PowerSeries.coeff_liftLinear, coeff_descFactorialEGF, map_smul, hA₀_action]
  refine ⟨A₀, ⟨hA₀_const, hA₀_egf⟩, ?_⟩
  rintro A ⟨_, hA_egf⟩
  have hact_eq : ∀ n : ℕ, evalSeriesDHom A (descPochhammer K n) = p n := by
    intro n
    have hcoeff := congrArg (PowerSeries.coeff n) (hA_egf.symm.trans hA₀_egf)
    rw [← liftLinear_evalSeriesDHom_descFactorialEGF A,
      ← liftLinear_evalSeriesDHom_descFactorialEGF A₀, PowerSeries.coeff_liftLinear,
      PowerSeries.coeff_liftLinear, coeff_descFactorialEGF, map_smul, map_smul,
      hA₀_action] at hcoeff
    exact smul_right_injective K[X]
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hcoeff
  apply evalSeriesDHom_injective; refine LinearMap.ext fun f ↦ ?_
  obtain ⟨c, hc⟩ := exists_coeffs_descPochhammer f.natDegree f le_rfl
  rw [hc, map_sum, map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, map_smul, hact_eq m, hA₀_action m]

private lemma logOf_eq_shearSeries_of_logDeriv {A : PowerSeries K}
    (hA0 : PowerSeries.constantCoeff A = 1) {g : K[T;T⁻¹]}
    (hg : PowerSeries.logDeriv A = laurentToSeriesD g) :
    PowerSeries.logOf A = shearSeries g := by
  refine formalIntegralZero_injective ?_
  have h1 := formalIntegralZero_derivative (PowerSeries.constantCoeff_logOf hA0)
  rw [← PowerSeries.logDeriv_def A] at h1; rw [← h1, hg, shearSeries]

private lemma eq_eigenPoly_of_logDeriv_eq {p : ℕ → K[X]} {A : PowerSeries K}
    (hA0 : PowerSeries.constantCoeff A = 1)
    (hA_egf : egfOfSeq p = PowerSeries.map Polynomial.C A * descFactorialEGF K)
    {g : K[T;T⁻¹]} (hg : PowerSeries.logDeriv A = laurentToSeriesD g) :
    ∀ n : ℕ, p n = eigenPoly g n := by
  have hA_sim : A = shearSimilaritySeries g := by
    rw [← PowerSeries.subst_exp_logOf hA0, logOf_eq_shearSeries_of_logDeriv hA0 hg,
      shearSimilaritySeries]
  intro n
  have hsegf : egfOfSeq (eigenPoly g) = PowerSeries.map Polynomial.C A * descFactorialEGF K := by
    rw [eigenPoly_egf g, hA_sim]
  have hcoeff := congrArg (PowerSeries.coeff n) (hA_egf.trans hsegf.symm)
  rw [coeff_egfOfSeq, coeff_egfOfSeq] at hcoeff
  exact smul_right_injective K[X]
    (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hcoeff

/-- Sequence recognition theorem (`thm:recognize-sequence`): a monic polynomial sequence
$\{p_n\}_{n \ge 0}$ with $D p_n = n p_{n-1}$ and exponential generating function
$A(z)(1 + z)^x$ ($A(0) = 1$) is an eigenbasis of a fixed-lowering $\mathfrak{sl}_2$-triple
$(H, E, 1 - S)$ if and only if $A'(z)/A(z) \in \mathbb{K}[z, (1 + z)^{-1}] \subseteq
\mathbb{K}[[z]]$. -/
theorem recognize_deltaAppell_iff {p : ℕ → K[X]}
    (hmon : ∀ n : ℕ, (p n).Monic) (hdeg : ∀ n : ℕ, (p n).natDegree = n)
    (hlower : ∀ n : ℕ, evalPolyHom (opD : LaurentShiftAlg K) (p (n + 1)) =
      ((n + 1 : K)) • p n)
    {A : PowerSeries K} (hA0 : PowerSeries.constantCoeff A = 1)
    (hA_egf : egfOfSeq p = PowerSeries.map Polynomial.C A * descFactorialEGF K) :
    (∃ (E H : LaurentShiftAlg K) (lam : K),
      IsSl2Triple H E (opF : LaurentShiftAlg K) ∧
      ∀ n : ℕ, evalPolyHom H (p n) = (2 * (n : K) - lam) • p n) ↔
    ∃ g : K[T;T⁻¹], PowerSeries.logDeriv A = laurentToSeriesD g := by
  obtain ⟨A₀, ⟨_, _⟩, hA_uniq⟩ := exists_unique_deltaAppell_series hmon hdeg hlower
  have hA_eq : A = A₀ := hA_uniq A ⟨hA0, hA_egf⟩; subst hA_eq
  refine ⟨?_, ?_⟩
  · rintro ⟨E, H, lam, htriple, heig⟩
    obtain ⟨⟨g, lam₀⟩, ⟨rfl, _⟩, _⟩ := (isSl2Triple_fixedLowering_iff H E).mp htriple
    have hlam : lam₀ = lam := eq_of_normalH_eigenvec_zero
      (Polynomial.eq_one_of_monic_natDegree_zero (hmon 0) (hdeg 0)) (heig 0)
    subst hlam
    have hp_fun : p = eigenPoly g := funext fun n ↦
      eigenPoly_unique_monic_eigenvec g lam₀ n (hmon n) (hdeg n) (heig n)
    have hA_sim : A = shearSimilaritySeries g :=
      (hA_uniq (shearSimilaritySeries g)
        ⟨constantCoeff_shearSimilaritySeries g, by rw [hp_fun, eigenPoly_egf]⟩).symm
    refine ⟨g, ?_⟩
    rw [hA_sim, PowerSeries.logDeriv_def, shearSimilaritySeries,
      PowerSeries.logOf_subst_exp (constantCoeff_shearSeries g), derivative_shearSeries]
  · rintro ⟨g, hg⟩; clear hmon hdeg hlower
    have hp_eq := eq_eigenPoly_of_logDeriv_eq hA0 hA_egf hg
    refine ⟨normalE g 0, normalH g 0, 0, ?_, fun n ↦ ?_⟩
    · rw [isSl2Triple_fixedLowering_iff]
      refine ⟨(g, 0), ⟨rfl, rfl⟩, fun p' ⟨h1, _⟩ ↦ ?_⟩
      obtain ⟨hg', hlam'⟩ := normalH_injective h1; exact Prod.ext hg'.symm hlam'.symm
    · rw [hp_eq n]; exact evalPolyHom_normalH_eigenPoly g 0 n

/-- Unique recovery of the shear $g(S) = \left.\frac{A'(z)}{A(z)}\right|_{z = S - 1}$ and
arbitrariness of $\lambda \in \mathbb{K}$ in Theorem `thm:recognize-sequence` (`eq:g-from-A`). -/
theorem recover_shear_from_deltaAppell {p : ℕ → K[X]} {A : PowerSeries K}
    (hA0 : PowerSeries.constantCoeff A = 1)
    (hA_egf : egfOfSeq p = PowerSeries.map Polynomial.C A * descFactorialEGF K)
    (hlog : ∃ g : K[T;T⁻¹], PowerSeries.logDeriv A = laurentToSeriesD g) :
    ∃! g : K[T;T⁻¹],
      laurentToSeriesD g = PowerSeries.logDeriv A ∧
      laurentToSeriesD g = d⁄dX A * A⁻¹ ∧
      ∀ lam : K,
        IsSl2Triple (normalH g lam) (normalE g lam) (opF : LaurentShiftAlg K) ∧
        ∀ n : ℕ, evalPolyHom (normalH g lam) (p n) = (2 * (n : K) - lam) • p n := by
  obtain ⟨g, hg⟩ := hlog
  have hp_eq := eq_eigenPoly_of_logDeriv_eq hA0 hA_egf hg
  have hlam_all : ∀ lam : K,
      IsSl2Triple (normalH g lam) (normalE g lam) (opF : LaurentShiftAlg K) ∧
      ∀ n : ℕ, evalPolyHom (normalH g lam) (p n) = (2 * (n : K) - lam) • p n := by
    intro lam; refine ⟨?_, fun n ↦ ?_⟩
    · rw [isSl2Triple_fixedLowering_iff]
      refine ⟨(g, lam), ⟨rfl, rfl⟩, fun p' ⟨h1, _⟩ ↦ ?_⟩
      obtain ⟨hg1, hlam1⟩ := normalH_injective h1; exact Prod.ext hg1.symm hlam1.symm
    · rw [hp_eq n]; exact evalPolyHom_normalH_eigenPoly g lam n
  refine ⟨g, ⟨hg.symm, hg.symm.trans (PowerSeries.logDeriv_eq_derivative_mul_inv A hA0),
    hlam_all⟩, fun g' ⟨hg', _, _⟩ ↦ laurentToSeriesD_injective (hg'.trans hg)⟩

/-- Formal binomial power $(1 + z)^\alpha := \exp(\alpha \log(1 + z)) \in \mathbb{K}[[z]]$
(`thm:recognize-sequence`). -/
def oneAddPow (α : K) : PowerSeries K :=
  (PowerSeries.exp K).subst (α • PowerSeries.log K)

@[simp]
lemma constantCoeff_oneAddPow (α : K) :
    PowerSeries.constantCoeff (oneAddPow α) = 1 := by
  refine PowerSeries.constantCoeff_subst_exp ?_
  rw [PowerSeries.constantCoeff_smul, PowerSeries.constantCoeff_log, smul_zero]

lemma derivative_oneAddPow_mul_one_add_X (α : K) :
    d⁄dX (oneAddPow α) * (1 + PowerSeries.X) = α • oneAddPow α := by
  have h0 : PowerSeries.constantCoeff (α • PowerSeries.log K) = 0 := by
    rw [PowerSeries.constantCoeff_smul, PowerSeries.constantCoeff_log, smul_zero]
  rw [oneAddPow, PowerSeries.derivative_subst (.of_constantCoeff_zero' h0),
    PowerSeries.derivative_exp, Derivation.map_smul, mul_assoc,
    Algebra.smul_mul_assoc, PowerSeries.derivative_log_mul_one_add_X,
    ← Algebra.algebraMap_eq_smul_one, ← Algebra.commutes α _, ← Algebra.smul_def]

lemma oneAddPow_intCast (j : ℤ) :
    oneAddPow (j : K) = laurentToSeriesD (LaurentPolynomial.T j : K[T;T⁻¹]) := by
  let P : PowerSeries K := oneAddPow (j : K) *
    laurentToSeriesD (LaurentPolynomial.T (-j) : K[T;T⁻¹])
  have hP0 : PowerSeries.constantCoeff P = 1 := by
    rw [map_mul, constantCoeff_oneAddPow, constantCoeff_laurentToSeriesD_T, mul_one]
  have hdP : d⁄dX P = 0 := by
    have hd_mul : d⁄dX P * (1 + PowerSeries.X) = 0 := by
      calc d⁄dX P * (1 + PowerSeries.X)
          = (d⁄dX (oneAddPow (j : K)) * (1 + PowerSeries.X)) *
              laurentToSeriesD (LaurentPolynomial.T (-j) : K[T;T⁻¹]) +
            oneAddPow (j : K) *
              (d⁄dX (laurentToSeriesD (LaurentPolynomial.T (-j) : K[T;T⁻¹])) *
                (1 + PowerSeries.X)) := by
            dsimp only [P]; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
        _ = ((j : K) • oneAddPow (j : K)) *
              laurentToSeriesD (LaurentPolynomial.T (-j) : K[T;T⁻¹]) +
            oneAddPow (j : K) *
              ((-(j : K)) • laurentToSeriesD (LaurentPolynomial.T (-j) : K[T;T⁻¹])) := by
            rw [derivative_oneAddPow_mul_one_add_X, derivative_laurentToSeriesD, laurentDeriv_T,
              map_smul, Int.cast_neg, Algebra.smul_mul_assoc (-(j : K)),
              laurentToSeriesD_T_mul_one_add_X]
            have h1 : -j - 1 + 1 = -j := by ring
            rw [h1]
        _ = 0 := by rw [smul_mul_assoc, Algebra.mul_smul_comm, neg_smul, add_neg_cancel]
    have hinv := congrArg (· * laurentToSeriesD (LaurentPolynomial.T (-1) : K[T;T⁻¹])) hd_mul
    rw [zero_mul, mul_assoc, ← laurentToSeriesD_T_one, ← map_mul, ← LaurentPolynomial.T_add,
      add_neg_cancel, LaurentPolynomial.T_zero, map_one, mul_one] at hinv
    exact hinv
  have hP1 : P = 1 := PowerSeries.derivative.ext (by rw [hdP, PowerSeries.derivative_one])
    (by rw [hP0, map_one])
  calc oneAddPow (j : K)
      = oneAddPow (j : K) *
          (laurentToSeriesD (LaurentPolynomial.T (-j) : K[T;T⁻¹]) *
            laurentToSeriesD (LaurentPolynomial.T j : K[T;T⁻¹])) := by
          rw [← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
            map_one, mul_one]
    _ = P * laurentToSeriesD (LaurentPolynomial.T j : K[T;T⁻¹]) := by dsimp only [P]; ring
    _ = laurentToSeriesD (LaurentPolynomial.T j : K[T;T⁻¹]) := by rw [hP1, one_mul]

/-- Explicit closed-form formula for $A(z)$ when $g(S) = \sum_{j=p}^q c_j S^j$
(`thm:recognize-sequence`, `eq:A-explicit`). -/
theorem deltaAppell_explicit_formula {A : PowerSeries K}
    (hA0 : PowerSeries.constantCoeff A = 1) {g : K[T;T⁻¹]} {p q : ℤ}
    (hsupp : g.coeff.support ⊆ Finset.Icc p q)
    (hlog : PowerSeries.logDeriv A = laurentToSeriesD g) :
    A = oneAddPow (g.coeff (-1)) *
      (PowerSeries.exp K).subst
        (∑ j ∈ (Finset.Icc p q).erase (-1),
          ((g.coeff j) / ((j + 1 : ℤ) : K)) • (oneAddPow ((j + 1 : ℤ) : K) - 1)) := by
  have hA_sim : A = shearSimilaritySeries g := by
    rw [← PowerSeries.subst_exp_logOf hA0, logOf_eq_shearSeries_of_logDeriv hA0 hlog,
      shearSimilaritySeries]
  let B : PowerSeries K := ∑ j ∈ (Finset.Icc p q).erase (-1),
    ((g.coeff j) / ((j + 1 : ℤ) : K)) • (oneAddPow ((j + 1 : ℤ) : K) - 1)
  have hB0 : PowerSeries.constantCoeff B = 0 := by
    dsimp only [B]; rw [map_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [PowerSeries.constantCoeff_smul, map_sub, constantCoeff_oneAddPow, map_one, sub_self,
      smul_zero]
  let S_exp : PowerSeries K := oneAddPow (g.coeff (-1)) * (PowerSeries.exp K).subst B
  have hS0 : PowerSeries.constantCoeff S_exp = 1 := by
    dsimp only [S_exp]
    rw [map_mul, constantCoeff_oneAddPow, PowerSeries.constantCoeff_subst_exp hB0, mul_one]
  have hdB_mul : d⁄dX B * (1 + PowerSeries.X) =
      ∑ j ∈ (Finset.Icc p q).erase (-1),
        g.coeff j • laurentToSeriesD (LaurentPolynomial.T (j + 1) : K[T;T⁻¹]) := by
    dsimp only [B]; rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_ne : j ≠ -1 := (Finset.mem_erase.mp hj).1
    have hj1_ne : ((j + 1 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    rw [Derivation.map_smul, map_sub, PowerSeries.derivative_one, sub_zero, oneAddPow_intCast,
      derivative_laurentToSeriesD, laurentDeriv_T, map_smul, add_sub_cancel_right, smul_smul,
      div_mul_cancel₀ _ hj1_ne, Algebra.smul_mul_assoc, laurentToSeriesD_T_mul_one_add_X]
  have hg_sum : laurentToSeriesD g * (1 + PowerSeries.X) =
      g.coeff (-1) • 1 +
        ∑ j ∈ (Finset.Icc p q).erase (-1),
          g.coeff j • laurentToSeriesD (LaurentPolynomial.T (j + 1) : K[T;T⁻¹]) := by
    conv_lhs => rw [laurent_eq_sum_Icc hsupp]
    rw [map_sum, Finset.sum_mul]
    have hsplit : ∑ j ∈ Finset.Icc p q,
        laurentToSeriesD (LaurentPolynomial.C (g.coeff j) * LaurentPolynomial.T j) *
          (1 + PowerSeries.X) =
        ∑ j ∈ Finset.Icc p q,
          g.coeff j • laurentToSeriesD (LaurentPolynomial.T (j + 1) : K[T;T⁻¹]) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hca : LaurentPolynomial.C (g.coeff j) * (LaurentPolynomial.T j : K[T;T⁻¹]) =
          g.coeff j • LaurentPolynomial.T j := by
        rw [Algebra.smul_def, ← LaurentPolynomial.C_eq_algebraMap]
      rw [hca, map_smul, Algebra.smul_mul_assoc, laurentToSeriesD_T_mul_one_add_X]
    rw [hsplit]
    by_cases hm1 : (-1 : ℤ) ∈ Finset.Icc p q
    · rw [← Finset.add_sum_erase _ _ hm1]
      have h0 : (-1 : ℤ) + 1 = 0 := by ring
      rw [h0, LaurentPolynomial.T_zero, map_one]
    · have hc0 : g.coeff (-1) = 0 := by
        simpa using Finsupp.notMem_support_iff.mp (fun hmem ↦ hm1 (hsupp hmem))
      rw [Finset.erase_eq_of_notMem hm1, hc0, zero_smul, zero_add]
  have hdS_mul : d⁄dX S_exp * (1 + PowerSeries.X) =
      (laurentToSeriesD g * S_exp) * (1 + PowerSeries.X) := by
    calc d⁄dX S_exp * (1 + PowerSeries.X)
        = (d⁄dX (oneAddPow (g.coeff (-1))) * (1 + PowerSeries.X)) * (PowerSeries.exp K).subst B +
            oneAddPow (g.coeff (-1)) * (PowerSeries.exp K).subst B *
              (d⁄dX B * (1 + PowerSeries.X)) := by
          dsimp only [S_exp]
          rw [Derivation.leibniz, PowerSeries.derivative_subst (.of_constantCoeff_zero' hB0),
            PowerSeries.derivative_exp, smul_eq_mul, smul_eq_mul]; ring
      _ = (g.coeff (-1) • oneAddPow (g.coeff (-1))) * (PowerSeries.exp K).subst B +
            S_exp * (d⁄dX B * (1 + PowerSeries.X)) := by rw [derivative_oneAddPow_mul_one_add_X]
      _ = S_exp * (g.coeff (-1) • 1 + d⁄dX B * (1 + PowerSeries.X)) := by
          dsimp only [S_exp]; rw [Algebra.smul_def, Algebra.smul_def]; ring
      _ = (laurentToSeriesD g * S_exp) * (1 + PowerSeries.X) := by rw [hdB_mul, ← hg_sum]; ring
  have hdS : d⁄dX S_exp = laurentToSeriesD g * S_exp := by
    have hinv := congrArg (· * laurentToSeriesD (LaurentPolynomial.T (-1) : K[T;T⁻¹])) hdS_mul
    simp only [mul_assoc, ← laurentToSeriesD_T_one, ← map_mul, ← LaurentPolynomial.T_add,
      add_neg_cancel, LaurentPolynomial.T_zero, map_one, mul_one] at hinv
    exact hinv
  let Q : PowerSeries K := S_exp * shearSimilaritySeries (-g)
  have hQ0 : PowerSeries.constantCoeff Q = 1 := by
    dsimp only [Q]; rw [map_mul, hS0, constantCoeff_shearSimilaritySeries, mul_one]
  have hdQ : d⁄dX Q = 0 := by
    dsimp only [Q]; rw [Derivation.leibniz, hdS, derivative_shearSimilaritySeries, map_neg,
      smul_eq_mul, smul_eq_mul, neg_mul]; ring
  have hQ1 : Q = 1 := PowerSeries.derivative.ext (by rw [hdQ, PowerSeries.derivative_one])
    (by rw [hQ0, map_one])
  calc A = shearSimilaritySeries g := hA_sim
    _ = Q * shearSimilaritySeries g := by rw [hQ1, one_mul]
    _ = S_exp * (shearSimilaritySeries (-g) * shearSimilaritySeries g) := by dsimp only [Q]; ring
    _ = S_exp := by rw [shearSimilaritySeries_neg_mul, mul_one]

end SequenceRecognition

end Papers.arxiv_2608_09962
