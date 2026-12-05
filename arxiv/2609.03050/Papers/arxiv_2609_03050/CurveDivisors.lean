module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Zhuang, "An upper bound for an
   exceptional automorphism group", arXiv:2609.03050, https://arxiv.org/abs/2609.03050. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.AntiEquivalence
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.FieldTheory.FunctionField.Place.Degree
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Radical
public import TauCeti.FieldTheory.FunctionField.Radical.Genus
public import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
public import Papers.arxiv_2609_03050.Parameters

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.Kummer.Extension

/-!
# Curve Equations, Ramification, Divisors, and Genus of $K = k(x, y)$

This module establishes the function-field and divisor-theoretic setup of Section 2 of Zhuang's
paper for the curve $X$ with function field $K = k(x, y)$ defined by
$y^{2n} = x^{n-1}(x^2 + 1)$ over an algebraically closed field $k$ of characteristic not dividing
$2n$, where $n \ge 6$ is even.

## Main declarations

- `Papers.arxiv_2609_03050.curveRHS` and `Papers.arxiv_2609_03050.curvePoly`: the rational
  function $x^{n-1}(x^2 + 1)$ and minimal polynomial $Y^{2n} - x^{n-1}(x^2 + 1)$ over $k(x)$.
- `Papers.arxiv_2609_03050.ExceptionalFunctionField` and
  `Papers.arxiv_2609_03050.exceptionalCurve`: canonical concrete function field and regular
  projective curve realizing $y^{2n} = x^{n-1}(x^2 + 1)$.
- `Papers.arxiv_2609_03050.genus_curve_eq`: the genus formula $g(K) = 2n - 1$.
- `Papers.arxiv_2609_03050.placeZero`, `Papers.arxiv_2609_03050.placeInfty`,
  `Papers.arxiv_2609_03050.placeAlpha`: the totally ramified places
  $P_0, P_\infty, P_\alpha, P_{-\alpha}$ of $K$ over $k(x)$.
- `Papers.arxiv_2609_03050.principal_xElem`, `Papers.arxiv_2609_03050.principal_yElem`,
  `Papers.arxiv_2609_03050.principal_uElem`, and `Papers.arxiv_2609_03050.poles_uElem`: the
  divisor formulas $(x) = 2n(P_0 - P_\infty)$,
  $(y) = (n - 1)P_0 + P_\alpha + P_{-\alpha} - (n + 1)P_\infty$, and
  $(u) = 2P_\alpha + 2P_{-\alpha} - 2P_0 - 2P_\infty$ for $u = y^2 / x$.
- `Papers.arxiv_2609_03050.finrank_adjoin_uElem`: $[K : k(u)] = 4$.
- `Papers.arxiv_2609_03050.uElem_pow_eq`: the algebraic identity $u^n = x + x^{-1}$.
- `Papers.arxiv_2609_03050.exists_unique_algEquiv_of_ratFuncAut`: lifting an automorphism of
  $k(x)$ along $y$ when $y'^{2n} = \psi(x^{n-1}(x^2 + 1))$.

## Source correspondence

- Section 2, paragraph 2 (`an_upper_bound_for_an_exceptional_automorphism_group.tex:91-95`):
  `genus_curve_eq`, `placeZero`, `placeInfty`, `placeAlpha`, `principal_xElem`,
  `principal_yElem`, `principal_uElem`, `poles_uElem`, `finrank_adjoin_uElem`, `uElem_pow_eq`.
-/

public section

open CategoryTheory Opposite Polynomial
open scoped IntermediateField

namespace Papers.arxiv_2609_03050

open TauCeti TauCeti.AlgebraicGeometry

/-! ### Defining Equation and Irreducibility over $k(x)$ -/

section Equation

/-- The right-hand side `x ^ (n - 1) * (x ^ 2 + 1)` in `RatFunc k`. -/
noncomputable def curveRHS (k : Type*) [Field k] (n : ℕ) : RatFunc k :=
  RatFunc.X ^ (n - 1) * (RatFunc.X ^ 2 + 1)

/-- The defining binomial `Y ^ (2 * n) - x ^ (n - 1) * (x ^ 2 + 1)` over `RatFunc k`. -/
noncomputable def curvePoly (k : Type*) [Field k] (n : ℕ) : (RatFunc k)[X] :=
  X ^ (2 * n) - C (curveRHS k n)

/-- Polynomial form of `curveRHS k n`. -/
theorem curveRHS_eq_algebraMap (k : Type*) [Field k] (n : ℕ) :
    curveRHS k n = algebraMap k[X] (RatFunc k) (X ^ (n - 1) * (X ^ 2 + 1)) := by
  simp [curveRHS, RatFunc.algebraMap_X]

/-- `curveRHS k n` is nonzero for any field `k` and `n : ℕ`. -/
theorem curveRHS_ne_zero (k : Type*) [Field k] (n : ℕ) : curveRHS k n ≠ 0 := by
  rw [curveRHS_eq_algebraMap]
  refine RatFunc.algebraMap_ne_zero (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) ?_)
  intro h
  have h0 := congrArg (eval 0) h
  simp at h0

/-- At `X = 0`, `curveRHS k n` has order `n - 1`. -/
theorem ord_curveRHS_adicZero (k : Type*) [Field k] (n : ℕ) :
    (Place.adicOfIrreducible (irreducible_X (R := k))).ord (curveRHS k n) = (n - 1 : ℕ) := by
  let P₀ := Place.adicOfIrreducible (irreducible_X (R := k))
  have hX1 : (RatFunc.X ^ 2 + 1 : RatFunc k) ≠ 0 := by
    have : (RatFunc.X ^ 2 + 1 : RatFunc k) = algebraMap k[X] (RatFunc k) (X ^ 2 + 1) := by
      simp [RatFunc.algebraMap_X]
    rw [this]
    refine RatFunc.algebraMap_ne_zero fun h ↦ ?_
    have h0 := congrArg (eval 0) h
    simp at h0
  have hord1 : P₀.ord (RatFunc.X ^ 2 + 1) = 0 := by
    have hmap : (RatFunc.X ^ 2 + 1 : RatFunc k) = algebraMap k[X] (RatFunc k) (X ^ 2 + 1) := by
      simp [RatFunc.algebraMap_X]
    rw [hmap, Place.ord_adicOfIrreducible_algebraMap]
    norm_cast
    rw [multiplicity_eq_zero_of_not_dvd]
    rintro ⟨q, hq⟩
    have h0 := congrArg (eval 0) hq
    simp at h0
  rw [curveRHS, P₀.ord_mul (pow_ne_zero _ RatFunc.X_ne_zero) hX1, Place.ord_pow,
    Place.ord_adicOfIrreducible_X_self, hord1]
  ring

/-- At `Place.infty k`, `curveRHS k n` has order `-(n + 1)` when `1 ≤ n`. -/
theorem ord_curveRHS_infty (k : Type*) [Field k] {n : ℕ} (hn : 1 ≤ n) :
    (Place.infty k).ord (curveRHS k n) = -((n + 1 : ℕ) : ℤ) := by
  rw [curveRHS_eq_algebraMap, Place.ord_infty, RatFunc.intDegree_polynomial]
  have hdeg : (X ^ (n - 1) * (X ^ 2 + 1) : k[X]).natDegree = n + 1 := by
    have h1 : (X ^ 2 + 1 : k[X]) ≠ 0 := by
      intro h
      have h0 := congrArg (eval 0) h
      simp at h0
    have h2 : (X ^ 2 + 1 : k[X]).natDegree = 2 := by
      rw [← C_1, natDegree_add_C, natDegree_X_pow]
    rw [natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) h1, natDegree_X_pow, h2]
    omega
  rw [hdeg]

/-- Over a field `k` with `(2 : k) ≠ 0` and `α ^ 2 = -1`, `curveRHS k n` has order `1` at
`X = α`. -/
theorem ord_curveRHS_adicAlpha {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) {α : k}
    (hα : α ^ 2 = -1) (n : ℕ) :
    (Place.adicOfIrreducible (irreducible_X_sub_C α)).ord (curveRHS k n) = 1 := by
  let Pα := Place.adicOfIrreducible (irreducible_X_sub_C α)
  have hα0 : α ≠ 0 := by
    rintro rfl
    norm_num at hα
  have h2α : α - (-α) ≠ 0 := by
    have : α - (-α) = 2 * α := by ring
    rw [this]
    exact mul_ne_zero h2 hα0
  have hfact : (RatFunc.X ^ 2 + 1 : RatFunc k) =
      (RatFunc.X - RatFunc.C α) * (RatFunc.X - RatFunc.C (-α)) := by
    rw [map_neg, sub_neg_eq_add]
    have hC : RatFunc.C α * RatFunc.C α = -1 := by
      rw [← map_mul, ← sq, hα, map_neg, map_one]
    linear_combination hC
  have hXord : Pα.ord RatFunc.X = 0 := by
    have hnot : ¬Associated (X - C α : k[X]) X := fun h ↦ by
      have := congrArg (eval 0) (Polynomial.eq_of_monic_of_associated
        (Polynomial.monic_X_sub_C α) Polynomial.monic_X h)
      simp [hα0] at this
    exact Place.ord_adicOfIrreducible_X_of_not_associated _ hnot
  have hnegord : Pα.ord (RatFunc.X - RatFunc.C (-α)) = 0 := by
    have hnot : ¬Associated (X - C α : k[X]) (X - C (-α)) := fun h ↦ by
      have := congrArg (eval 0) (Polynomial.eq_of_monic_of_associated (Polynomial.monic_X_sub_C α)
        (Polynomial.monic_X_sub_C (-α)) h)
      simp only [eval_sub, eval_X, eval_C, zero_sub, neg_inj] at this
      exact h2α (sub_eq_zero.mpr this)
    exact Place.ord_adicOfIrreducible_X_sub_C_of_not_associated _ hnot
  have hX1_ne : (RatFunc.X ^ 2 + 1 : RatFunc k) ≠ 0 := by
    rw [hfact]
    exact mul_ne_zero (RatFunc.X_sub_C_ne_zero α) (RatFunc.X_sub_C_ne_zero (-α))
  rw [curveRHS, Pα.ord_mul (pow_ne_zero _ RatFunc.X_ne_zero) hX1_ne, Place.ord_pow, hXord,
    mul_zero, zero_add, hfact,
    Pα.ord_mul (RatFunc.X_sub_C_ne_zero α) (RatFunc.X_sub_C_ne_zero (-α)),
    Place.ord_adicOfIrreducible_X_sub_C_self, hnegord, add_zero]

/-- At any place `Q` of `RatFunc k` outside `{0, ∞, α, -α}` (where `α ^ 2 = -1`), `curveRHS k n`
has order `0`. -/
theorem ord_curveRHS_eq_zero_of_ne {k : Type*} [Field k] {α : k} (hα : α ^ 2 = -1)
    {n : ℕ} {Q : Place k (RatFunc k)}
    (hQ0 : Q ≠ Place.adicOfIrreducible (irreducible_X (R := k)))
    (hQinf : Q ≠ Place.infty k)
    (hQα : Q ≠ Place.adicOfIrreducible (irreducible_X_sub_C α))
    (hQmα : Q ≠ Place.adicOfIrreducible (irreducible_X_sub_C (-α))) :
    Q.ord (curveRHS k n) = 0 := by
  have hfact : (RatFunc.X ^ 2 + 1 : RatFunc k) =
      (RatFunc.X - RatFunc.C α) * (RatFunc.X - RatFunc.C (-α)) := by
    rw [map_neg, sub_neg_eq_add]
    have hC : RatFunc.C α * RatFunc.C α = -1 := by
      rw [← map_mul, ← sq, hα, map_neg, map_one]
    linear_combination hC
  have hX1_ne : (RatFunc.X ^ 2 + 1 : RatFunc k) ≠ 0 := by
    rw [hfact]
    exact mul_ne_zero (RatFunc.X_sub_C_ne_zero α) (RatFunc.X_sub_C_ne_zero (-α))
  rw [curveRHS, Q.ord_mul (pow_ne_zero _ RatFunc.X_ne_zero) hX1_ne, Place.ord_pow,
    Place.ord_X_eq_zero_of_ne hQ0 hQinf, mul_zero, zero_add, hfact,
    Q.ord_mul (RatFunc.X_sub_C_ne_zero α) (RatFunc.X_sub_C_ne_zero (-α)),
    Place.ord_X_sub_C_eq_zero_of_ne α hQα hQinf,
    Place.ord_X_sub_C_eq_zero_of_ne (-α) hQmα hQinf, add_zero]

/-- `curvePoly k n = X ^ (2 * n) - C (curveRHS k n)` is irreducible over `RatFunc k` whenever
`Even n` and `2 ≤ n`. -/
theorem curvePoly_irreducible (k : Type*) [Field k] {n : ℕ} (hn_even : Even n) (hn2 : 2 ≤ n) :
    Irreducible (curvePoly k n) := by
  let P₀ := Place.adicOfIrreducible (irreducible_X (R := k))
  have hcop : Nat.Coprime (n - 1) (2 * n) :=
    ((coprime_sub_one_two_mul_iff_even hn2).mpr hn_even).1
  have hgcd : Int.gcd (2 * n) (P₀.ord (curveRHS k n)) = 1 := by
    rw [ord_curveRHS_adicZero]
    exact_mod_cast hcop.symm
  exact P₀.valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one (by omega)
    (by rwa [Valuation.ord_def, ← Place.ord_def])

/-- Canonical concrete function field `AdjoinRoot (curvePoly k n)` realizing
`y ^ (2 * n) = x ^ (n - 1) * (x ^ 2 + 1)`. -/
noncomputable abbrev ExceptionalFunctionField (k : Type*) [Field k] (n : ℕ) : Type _ :=
  AdjoinRoot (curvePoly k n)

namespace ExceptionalFunctionField

/-- The canonical generator `y` of `ExceptionalFunctionField k n`. -/
noncomputable def gen (k : Type*) [Field k] (n : ℕ) : ExceptionalFunctionField k n :=
  AdjoinRoot.root (curvePoly k n)

/-- `gen k n` satisfies `gen ^ (2 * n) = x ^ (n - 1) * (x ^ 2 + 1)`. -/
theorem gen_pow_eq (k : Type*) [Field k] (n : ℕ) :
    (gen k n) ^ (2 * n) =
      algebraMap (RatFunc k) (ExceptionalFunctionField k n) (curveRHS k n) := by
  have h := AdjoinRoot.eval₂_root (curvePoly k n)
  rw [curvePoly, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
  exact h

/-- `gen k n` generates `ExceptionalFunctionField k n` over `RatFunc k`. -/
theorem adjoin_gen_eq_top (k : Type*) [Field k] (n : ℕ) (hn_even : Even n) (hn2 : 2 ≤ n) :
    have : Fact (Irreducible (curvePoly k n)) := ⟨curvePoly_irreducible k hn_even hn2⟩
    (RatFunc k)⟮gen k n⟯ = ⊤ := by
  have : Fact (Irreducible (curvePoly k n)) := ⟨curvePoly_irreducible k hn_even hn2⟩
  apply eq_top_iff.mpr
  intro z _
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine sum_mem fun i _ ↦ mul_mem ?_ (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _)
    exact IntermediateField.algebraMap_mem _ _

end ExceptionalFunctionField

end Equation

/-! ### Elements $x$, $u = y^2 / x$, and Basic Algebraic Properties -/

section Elements

/-- The image `x` of `RatFunc.X` in `K`. -/
noncomputable def xElem (k K : Type*) [Field k] [Field K] [Algebra (RatFunc k) K] : K :=
  algebraMap (RatFunc k) K RatFunc.X

/-- Unfolding lemma for `xElem`. -/
@[simp]
theorem xElem_def {k K : Type*} [Field k] [Field K] [Algebra (RatFunc k) K] :
    xElem k K = algebraMap (RatFunc k) K RatFunc.X := by
  unfold xElem; rfl

/-- The quotient `u = y ^ 2 / x` in `K`. -/
noncomputable def uElem (k : Type*) {K : Type*} [Field k] [Field K] [Algebra (RatFunc k) K]
    (y : K) : K :=
  y ^ 2 / xElem k K

/-- Unfolding lemma for `uElem`. -/
@[simp]
theorem uElem_def (k : Type*) {K : Type*} [Field k] [Field K] [Algebra (RatFunc k) K] (y : K) :
    uElem k y = y ^ 2 / xElem k K := by
  unfold uElem; rfl

theorem xElem_ne_zero {k K : Type*} [Field k] [Field K] [Algebra (RatFunc k) K] :
    xElem k K ≠ 0 := by
  rw [xElem_def]
  exact (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero

theorem y_ne_zero {k K : Type*} [Field k] [Field K] [Algebra (RatFunc k) K] {n : ℕ}
    (hn : 1 ≤ n) {y : K} (hy : y ^ (2 * n) = algebraMap (RatFunc k) K (curveRHS k n)) :
    y ≠ 0 := by
  intro hy0
  rw [hy0, zero_pow (by omega), eq_comm, map_eq_zero] at hy
  exact curveRHS_ne_zero k n hy

theorem uElem_ne_zero {k K : Type*} [Field k] [Field K] [Algebra (RatFunc k) K] {n : ℕ}
    (hn : 1 ≤ n) {y : K} (hy : y ^ (2 * n) = algebraMap (RatFunc k) K (curveRHS k n)) :
    uElem k y ≠ 0 := by
  rw [uElem_def]
  exact div_ne_zero (pow_ne_zero 2 (y_ne_zero hn hy)) (xElem_ne_zero (k := k) (K := K))

/-- **Identity `u ^ n = x + x⁻¹` (Section 2)**:
follows from `y ^ (2 * n) = x ^ (n - 1) * (x ^ 2 + 1)`. -/
theorem uElem_pow_eq {k K : Type*} [Field k] [Field K] [Algebra (RatFunc k) K] {n : ℕ}
    (hn : 1 ≤ n) {y : K} (hy : y ^ (2 * n) = algebraMap (RatFunc k) K (curveRHS k n)) :
    (uElem k y) ^ n = xElem k K + (xElem k K)⁻¹ := by
  have hx0 : xElem k K ≠ 0 := xElem_ne_zero (k := k) (K := K)
  have hy2n : y ^ (2 * n) = xElem k K ^ (n - 1) * (xElem k K ^ 2 + 1) := by
    simpa [xElem_def, curveRHS] using hy
  have hpow : (uElem k y) ^ n = y ^ (2 * n) / xElem k K ^ n := by
    rw [uElem_def, div_pow, ← pow_mul, mul_comm 2 n]
  have hxn : xElem k K ^ n = xElem k K ^ (n - 1) * xElem k K := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_add, pow_one]
  rw [hpow, hy2n, hxn]
  field_simp [hx0]

/-- `[K : k(x)] = 2 * n`. -/
theorem finrank_ratFunc_eq {k K : Type*} [Field k] [Field K] [Algebra (RatFunc k) K] {n : ℕ}
    (hn_even : Even n) (hn2 : 2 ≤ n) {y : K} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ (2 * n) = algebraMap (RatFunc k) K (curveRHS k n)) :
    Module.finrank (RatFunc k) K = 2 * n := by
  let P₀ := Place.adicOfIrreducible (irreducible_X (R := k))
  have hcop : Nat.Coprime (n - 1) (2 * n) :=
    ((coprime_sub_one_two_mul_iff_even hn2).mpr hn_even).1
  exact P₀.valuation.finrank_eq_of_pow_eq_of_gcd_ord_eq_one hgen hy (by
    rw [Valuation.ord_def, ← Place.ord_def, ord_curveRHS_adicZero]
    exact_mod_cast hcop.symm)

/-- `K` is finite-dimensional over `RatFunc k`. -/
theorem finiteDimensional_ratFunc {k K : Type*} [Field k] [Field K] [Algebra (RatFunc k) K]
    {n : ℕ} (hn_even : Even n) (hn2 : 2 ≤ n) {y : K} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ (2 * n) = algebraMap (RatFunc k) K (curveRHS k n)) :
    FiniteDimensional (RatFunc k) K :=
  FiniteDimensional.of_finrank_pos (by rw [finrank_ratFunc_eq hn_even hn2 hgen hy]; omega)

/-- `K` is separable over `RatFunc k`. -/
theorem isSeparable_ratFunc {k K : Type*} [Field k] [Field K] [Algebra (RatFunc k) K] {n : ℕ}
    (hchar : ((2 * n : ℕ) : k) ≠ 0) {y : K} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ (2 * n) = algebraMap (RatFunc k) K (curveRHS k n)) :
    Algebra.IsSeparable (RatFunc k) K := by
  have hcharR : ((2 * n : ℕ) : RatFunc k) ≠ 0 := by
    rw [← map_natCast (algebraMap k (RatFunc k))]
    exact (_root_.map_ne_zero _).mpr hchar
  exact isSeparable_of_pow_eq_of_adjoin_eq_top hcharR hy hgen

/-- The minimal polynomial of `y` over `RatFunc k` is `curvePoly k n`. -/
theorem minpoly_y_eq_curvePoly {k K : Type*} [Field k] [Field K] [Algebra (RatFunc k) K] {n : ℕ}
    (hn_even : Even n) (hn2 : 2 ≤ n) {y : K}
    (hy : y ^ (2 * n) = algebraMap (RatFunc k) K (curveRHS k n)) :
    minpoly (RatFunc k) y = curvePoly k n := by
  have hirr : Irreducible (curvePoly k n) := curvePoly_irreducible k hn_even hn2
  have hmonic : (curvePoly k n).Monic := Polynomial.monic_X_pow_sub_C _ (by omega)
  have hroot : aeval y (curvePoly k n) = 0 := by
    rw [curvePoly, map_sub, aeval_X_pow, aeval_C, hy, sub_self]
  exact (minpoly.eq_of_irreducible_of_monic hirr hroot hmonic).symm

/-- `k` is the exact constant field of `K`. -/
theorem isIntegrallyClosedIn_curve (k K : Type*) [Field k] [IsAlgClosed k] [Field K] [Algebra k K] :
    IsIntegrallyClosedIn k K :=
  isIntegrallyClosedIn_of_isAlgClosed

end Elements

namespace ExceptionalFunctionField

/-- Finite-dimensionality of `ExceptionalFunctionField k n` over `RatFunc k`. -/
theorem finiteDimensionalRatFunc {k : Type*} [Field k] {n : ℕ}
    (hn_even : Even n) (hn2 : 2 ≤ n) :
    have : Fact (Irreducible (curvePoly k n)) := ⟨curvePoly_irreducible k hn_even hn2⟩
    FiniteDimensional (RatFunc k) (ExceptionalFunctionField k n) := by
  have : Fact (Irreducible (curvePoly k n)) := ⟨curvePoly_irreducible k hn_even hn2⟩
  exact finiteDimensional_ratFunc hn_even hn2 (adjoin_gen_eq_top k n hn_even hn2)
    (gen_pow_eq k n)

end ExceptionalFunctionField

/-! ### Function Field Properties, Ramified Places, Divisors, and Genus -/

section CurveStructure

variable {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
variable [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FiniteDimensional (RatFunc k) K]
variable {n : ℕ} (hn_even : Even n) (hn6 : 6 ≤ n)
variable {y : K} (hgen : (RatFunc k)⟮y⟯ = ⊤)
variable (hy : y ^ (2 * n) = algebraMap (RatFunc k) K (curveRHS k n))

omit [IsAlgClosed k] in
/-- `K` is an algebraic function field over `k`. -/
theorem isFunctionField_curve : IsFunctionField k K :=
  (IsFunctionField.ratFunc k).finite_extension

omit [FiniteDimensional (RatFunc k) K] in
include hn_even hn6 hgen hy in
/-- **Genus of `K` (Section 2)**: `g(K) = 2 * n - 1`. -/
theorem genus_curve_eq (hchar : ((2 * n : ℕ) : k) ≠ 0) : TauCeti.genus k K = 2 * n - 1 := by
  classical
  have h2 : (2 : k) ≠ 0 := fun h0 ↦ hchar (by push_cast; rw [h0]; simp)
  obtain ⟨α, hα⟩ := exists_pow_eq (by norm_num [h2] : ((2 : ℕ) : k) ≠ 0) (-1 : k)
  have hα0 : α ≠ 0 := by
    rintro rfl
    norm_num at hα
  have h2α : α ≠ -α := by
    intro h
    have : 2 * α = 0 := by linear_combination h
    exact mul_ne_zero h2 hα0 this
  let P₀ := Place.adicOfIrreducible (irreducible_X (R := k))
  let Pinf := Place.infty k
  let Pα := Place.adicOfIrreducible (irreducible_X_sub_C α)
  let Pmα := Place.adicOfIrreducible (irreducible_X_sub_C (-α))
  have hα_neg : (-α) ^ 2 = -1 := by linear_combination hα
  have hcop1 : Int.gcd ((2 * n : ℕ) : ℤ) (P₀.ord (curveRHS k n)) = 1 := by
    rw [ord_curveRHS_adicZero]
    exact_mod_cast ((coprime_sub_one_two_mul_iff_even (by omega)).mpr hn_even).1.symm
  have hcop2 : Int.gcd ((2 * n : ℕ) : ℤ) (Pinf.ord (curveRHS k n)) = 1 := by
    rw [ord_curveRHS_infty k (by omega), Int.gcd_neg]
    exact_mod_cast ((coprime_sub_one_two_mul_iff_even (by omega)).mpr hn_even).2.symm
  have hcop3 : Int.gcd ((2 * n : ℕ) : ℤ) (Pα.ord (curveRHS k n)) = 1 := by
    rw [ord_curveRHS_adicAlpha h2 hα]
    simp
  have hcop4 : Int.gcd ((2 * n : ℕ) : ℤ) (Pmα.ord (curveRHS k n)) = 1 := by
    rw [ord_curveRHS_adicAlpha h2 hα_neg]
    simp
  let S : Finset (Place k (RatFunc k)) := {P₀, Pinf, Pα, Pmα}
  have hS : ∀ Q ∉ S, ((2 * n : ℕ) : ℤ) ∣ Q.ord (curveRHS k n) := by
    intro Q hQ
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hQ
    rw [ord_curveRHS_eq_zero_of_ne hα hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2]
    exact dvd_zero _
  have hg := two_mul_genus_eq_of_pow_eq_of_gcd_ord_eq_one_ratFunc hgen hy hchar S hS P₀ hcop1
  have h0_not : P₀ ∉ ({Pinf, Pα, Pmα} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨Place.adicOfIrreducible_ne_infty _, ?_, ?_⟩
    · intro h
      have := congrArg (eval 0) (Polynomial.eq_of_monic_of_associated Polynomial.monic_X
        (Polynomial.monic_X_sub_C α) ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mp h))
      simp only [eval_X, eval_sub, eval_C, zero_sub] at this
      exact hα0 (neg_eq_zero.mp this.symm)
    · intro h
      have := congrArg (eval 0) (Polynomial.eq_of_monic_of_associated Polynomial.monic_X
        (Polynomial.monic_X_sub_C (-α))
        ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mp h))
      simp only [eval_X, eval_sub, eval_C, zero_sub, neg_neg] at this
      exact hα0 this.symm
  have hinf_not : Pinf ∉ ({Pα, Pmα} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(Place.adicOfIrreducible_ne_infty _).symm, (Place.adicOfIrreducible_ne_infty _).symm⟩
  have hα_not : Pα ∉ ({Pmα} : Finset _) := by
    simp only [Finset.mem_singleton]
    intro h
    exact h2α (Place.adicOfIrreducible_X_sub_C_injective h)
  have hsum : ∑ Q ∈ S, (((2 * n : ℕ) : ℤ) - Int.gcd ((2 * n : ℕ) : ℤ) (Q.ord (curveRHS k n))) *
      Q.degree = 4 * (2 * n - 1) := by
    simp only [S]
    rw [Finset.sum_insert h0_not, Finset.sum_insert hinf_not, Finset.sum_insert hα_not,
      Finset.sum_singleton, hcop1, hcop2, hcop3, hcop4,
      Place.degree_adicOfIrreducible, Place.degree_infty,
      Place.degree_adicOfIrreducible, Place.degree_adicOfIrreducible]
    simp only [natDegree_X, natDegree_X_sub_C, Nat.cast_one, mul_one]
    push_cast
    ring
  rw [hsum] at hg
  omega

omit [IsAlgClosed k] in
private theorem gcd_ord_curveRHS_adicZero (hn_even : Even n) (hn6 : 6 ≤ n) :
    Int.gcd ((2 * n : ℕ) : ℤ)
      ((Place.adicOfIrreducible (irreducible_X (R := k))).ord (curveRHS k n)) = 1 := by
  rw [ord_curveRHS_adicZero]
  exact_mod_cast ((coprime_sub_one_two_mul_iff_even (by omega)).mpr hn_even).1.symm

omit [IsAlgClosed k] in
private theorem gcd_ord_curveRHS_infty (hn_even : Even n) (hn6 : 6 ≤ n) :
    Int.gcd ((2 * n : ℕ) : ℤ) ((Place.infty k).ord (curveRHS k n)) = 1 := by
  rw [ord_curveRHS_infty k (by omega), Int.gcd_neg]
  exact_mod_cast ((coprime_sub_one_two_mul_iff_even (by omega)).mpr hn_even).2.symm

omit [IsAlgClosed k] in
private theorem gcd_ord_curveRHS_adicAlpha (h2 : (2 : k) ≠ 0) {α : k} (hα : α ^ 2 = -1) :
    Int.gcd ((2 * n : ℕ) : ℤ)
      ((Place.adicOfIrreducible (irreducible_X_sub_C α)).ord (curveRHS k n)) = 1 := by
  rw [ord_curveRHS_adicAlpha h2 hα]
  simp

omit [IsAlgClosed k] in
include hn_even hn6 hgen hy in
/-- Auxiliary existence and uniqueness of a totally ramified place over `Q` when
`Int.gcd ((2 * n : ℕ) : ℤ) (Q.ord (curveRHS k n)) = 1`. -/
private theorem exists_unique_place_above_of_gcd_eq_one (Q : Place k (RatFunc k))
    (hgcd : Int.gcd ((2 * n : ℕ) : ℤ) (Q.ord (curveRHS k n)) = 1) :
    ∃! P : Place k K, P.restrict k (RatFunc k) = Q := by
  obtain ⟨P, hP⟩ := Place.restrict_surjective_of_finiteDimensional (k' := k) (F' := K)
    (IsFunctionField.ratFunc k) (isFunctionField_curve (k := k) (K := K)) Q
  dsimp only at hP
  have htr : Place.IsTotallyRamified (RatFunc k) P :=
    Place.isTotallyRamified_of_pow_eq_of_gcd_ord_eq_one k (RatFunc k)
      (finrank_ratFunc_eq hn_even (by omega) hgen hy) hy (by omega) (by rwa [hP])
  refine ⟨P, hP, fun P' hP' ↦ ?_⟩
  exact Place.eq_of_isTotallyRamified k (RatFunc k) htr (hP'.trans hP.symm)

include hn_even hn6 hgen hy in
/-- The unique place `P₀` of `K` above `x = 0`. -/
noncomputable def placeZero : Place k K :=
  (exists_unique_place_above_of_gcd_eq_one hn_even hn6 hgen hy
    (Place.adicOfIrreducible (irreducible_X (R := k)))
    (gcd_ord_curveRHS_adicZero hn_even hn6)).choose

include hn_even hn6 hgen hy in
/-- The unique place `P_∞` of `K` above `x = ∞`. -/
noncomputable def placeInfty : Place k K :=
  (exists_unique_place_above_of_gcd_eq_one hn_even hn6 hgen hy
    (Place.infty k) (gcd_ord_curveRHS_infty hn_even hn6)).choose

include hn_even hn6 hgen hy in
/-- The unique place `P_α` of `K` above `x = α` (where `(2 : k) ≠ 0` and `α ^ 2 = -1`). -/
noncomputable def placeAlpha (h2 : (2 : k) ≠ 0) {α : k} (hα : α ^ 2 = -1) : Place k K :=
  (exists_unique_place_above_of_gcd_eq_one hn_even hn6 hgen hy
    (Place.adicOfIrreducible (irreducible_X_sub_C α))
    (gcd_ord_curveRHS_adicAlpha h2 hα)).choose

omit [IsAlgClosed k] in
/-- `placeZero` restricts to `x = 0` on `RatFunc k`. -/
theorem restrict_placeZero :
    (placeZero hn_even hn6 hgen hy).restrict k (RatFunc k) =
      Place.adicOfIrreducible (irreducible_X (R := k)) :=
  (exists_unique_place_above_of_gcd_eq_one hn_even hn6 hgen hy
    (Place.adicOfIrreducible (irreducible_X (R := k)))
    (gcd_ord_curveRHS_adicZero hn_even hn6)).choose_spec.1

omit [IsAlgClosed k] in
/-- `placeInfty` restricts to `x = ∞` on `RatFunc k`. -/
theorem restrict_placeInfty :
    (placeInfty hn_even hn6 hgen hy).restrict k (RatFunc k) = Place.infty k :=
  (exists_unique_place_above_of_gcd_eq_one hn_even hn6 hgen hy
    (Place.infty k) (gcd_ord_curveRHS_infty hn_even hn6)).choose_spec.1

omit [IsAlgClosed k] in
/-- `placeAlpha` restricts to `x = α` on `RatFunc k`. -/
theorem restrict_placeAlpha (h2 : (2 : k) ≠ 0) {α : k} (hα : α ^ 2 = -1) :
    (placeAlpha hn_even hn6 hgen hy h2 hα).restrict k (RatFunc k) =
      Place.adicOfIrreducible (irreducible_X_sub_C α) :=
  (exists_unique_place_above_of_gcd_eq_one hn_even hn6 hgen hy
    (Place.adicOfIrreducible (irreducible_X_sub_C α))
    (gcd_ord_curveRHS_adicAlpha h2 hα)).choose_spec.1

omit [IsAlgClosed k] in
/-- Any place `P` of `K` restricting to `x = 0` equals `placeZero`. -/
theorem eq_placeZero_of_restrict {P : Place k K}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X (R := k))) :
    P = placeZero hn_even hn6 hgen hy :=
  (exists_unique_place_above_of_gcd_eq_one hn_even hn6 hgen hy
    (Place.adicOfIrreducible (irreducible_X (R := k)))
    (gcd_ord_curveRHS_adicZero hn_even hn6)).choose_spec.2 P hP

omit [IsAlgClosed k] in
/-- Any place `P` of `K` restricting to `x = ∞` equals `placeInfty`. -/
theorem eq_placeInfty_of_restrict {P : Place k K}
    (hP : P.restrict k (RatFunc k) = Place.infty k) :
    P = placeInfty hn_even hn6 hgen hy :=
  (exists_unique_place_above_of_gcd_eq_one hn_even hn6 hgen hy
    (Place.infty k) (gcd_ord_curveRHS_infty hn_even hn6)).choose_spec.2 P hP

omit [IsAlgClosed k] in
/-- Any place `P` of `K` restricting to `x = α` equals `placeAlpha`. -/
theorem eq_placeAlpha_of_restrict (h2 : (2 : k) ≠ 0) {α : k} (hα : α ^ 2 = -1)
    {P : Place k K}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C α)) :
    P = placeAlpha hn_even hn6 hgen hy h2 hα :=
  (exists_unique_place_above_of_gcd_eq_one hn_even hn6 hgen hy
    (Place.adicOfIrreducible (irreducible_X_sub_C α))
    (gcd_ord_curveRHS_adicAlpha h2 hα)).choose_spec.2 P hP

omit [IsAlgClosed k] in
include hn_even hn6 hgen hy in
/-- Ramification index `2 * n` of `placeZero` over `RatFunc k`. -/
theorem ramificationIdx_placeZero :
    Place.ramificationIdx (RatFunc k) (placeZero hn_even hn6 hgen hy) = 2 * n := by
  refine Place.ramificationIdx_eq_of_pow_eq_of_gcd_ord_eq_one k (RatFunc k)
    (finrank_ratFunc_eq hn_even (by omega) hgen hy) hy (by omega) ?_
  rw [restrict_placeZero, ord_curveRHS_adicZero]
  exact_mod_cast ((coprime_sub_one_two_mul_iff_even (by omega)).mpr hn_even).1.symm

omit [IsAlgClosed k] in
include hn_even hn6 hgen hy in
/-- Ramification index `2 * n` of `placeInfty` over `RatFunc k`. -/
theorem ramificationIdx_placeInfty :
    Place.ramificationIdx (RatFunc k) (placeInfty hn_even hn6 hgen hy) = 2 * n := by
  refine Place.ramificationIdx_eq_of_pow_eq_of_gcd_ord_eq_one k (RatFunc k)
    (finrank_ratFunc_eq hn_even (by omega) hgen hy) hy (by omega) ?_
  rw [restrict_placeInfty, ord_curveRHS_infty k (by omega), Int.gcd_neg]
  exact_mod_cast ((coprime_sub_one_two_mul_iff_even (by omega)).mpr hn_even).2.symm

omit [IsAlgClosed k] in
include hn_even hn6 hgen hy in
/-- Ramification index `2 * n` of `placeAlpha` over `RatFunc k`. -/
theorem ramificationIdx_placeAlpha (h2 : (2 : k) ≠ 0) {α : k} (hα : α ^ 2 = -1) :
    Place.ramificationIdx (RatFunc k) (placeAlpha hn_even hn6 hgen hy h2 hα) = 2 * n := by
  refine Place.ramificationIdx_eq_of_pow_eq_of_gcd_ord_eq_one k (RatFunc k)
    (finrank_ratFunc_eq hn_even (by omega) hgen hy) hy (by omega) ?_
  rw [restrict_placeAlpha, ord_curveRHS_adicAlpha h2 hα]
  simp

omit [IsAlgClosed k] in
include hn_even hn6 hgen hy in
/-- Order of `x` at `placeZero` is `2 * n`. -/
theorem ord_xElem_placeZero :
    (placeZero hn_even hn6 hgen hy).ord (xElem k K) = (2 * n : ℤ) := by
  rw [xElem_def, Place.ord_algebraMap_restrict k (RatFunc k),
    ramificationIdx_placeZero, restrict_placeZero, Place.ord_adicOfIrreducible_X_self]
  push_cast
  ring

omit [IsAlgClosed k] in
include hn_even hn6 hgen hy in
/-- Order of `x` at `placeInfty` is `-(2 * n)`. -/
theorem ord_xElem_placeInfty :
    (placeInfty hn_even hn6 hgen hy).ord (xElem k K) = -(2 * n : ℤ) := by
  rw [xElem_def, Place.ord_algebraMap_restrict k (RatFunc k),
    ramificationIdx_placeInfty, restrict_placeInfty, Place.ord_infty, RatFunc.intDegree_X]
  push_cast
  ring

omit [IsAlgClosed k] in
include hn_even hn6 hgen hy in
/-- Order of `x` at any place outside `{placeZero, placeInfty}` is `0`. -/
theorem ord_xElem_of_ne {P : Place k K}
    (h0 : P ≠ placeZero hn_even hn6 hgen hy) (hinf : P ≠ placeInfty hn_even hn6 hgen hy) :
    P.ord (xElem k K) = 0 := by
  have hQ0 : P.restrict k (RatFunc k) ≠ Place.adicOfIrreducible (irreducible_X (R := k)) :=
    fun h ↦ h0 (eq_placeZero_of_restrict hn_even hn6 hgen hy h)
  have hQinf : P.restrict k (RatFunc k) ≠ Place.infty k :=
    fun h ↦ hinf (eq_placeInfty_of_restrict hn_even hn6 hgen hy h)
  rw [xElem_def, Place.ord_algebraMap_restrict k (RatFunc k),
    Place.ord_X_eq_zero_of_ne hQ0 hQinf, mul_zero]

omit [IsAlgClosed k] in
include hn_even hn6 hgen hy in
/-- Order of `y` at `placeZero` is `n - 1`. -/
theorem ord_yElem_placeZero :
    (placeZero hn_even hn6 hgen hy).ord y = ((n - 1 : ℕ) : ℤ) := by
  have hkey := Place.natCast_mul_ord_eq_ramificationIdx_mul_ord_of_pow_eq k (RatFunc k)
    (P' := placeZero hn_even hn6 hgen hy) hy
  have h2n0 : ((2 * n : ℕ) : ℤ) ≠ 0 := by omega
  rw [ramificationIdx_placeZero, restrict_placeZero, ord_curveRHS_adicZero] at hkey
  exact mul_left_cancel₀ h2n0 hkey

omit [IsAlgClosed k] in
include hn_even hn6 hgen hy in
/-- Order of `y` at `placeInfty` is `-(n + 1)`. -/
theorem ord_yElem_placeInfty :
    (placeInfty hn_even hn6 hgen hy).ord y = -((n + 1 : ℕ) : ℤ) := by
  have hkey := Place.natCast_mul_ord_eq_ramificationIdx_mul_ord_of_pow_eq k (RatFunc k)
    (P' := placeInfty hn_even hn6 hgen hy) hy
  have h2n0 : ((2 * n : ℕ) : ℤ) ≠ 0 := by omega
  rw [ramificationIdx_placeInfty, restrict_placeInfty, ord_curveRHS_infty k (by omega)] at hkey
  exact mul_left_cancel₀ h2n0 (hkey.trans (by ring))

omit [IsAlgClosed k] in
include hn_even hn6 hgen hy in
/-- Order of `y` at `placeAlpha` is `1`. -/
theorem ord_yElem_placeAlpha (h2 : (2 : k) ≠ 0) {α : k} (hα : α ^ 2 = -1) :
    (placeAlpha hn_even hn6 hgen hy h2 hα).ord y = 1 := by
  have hkey := Place.natCast_mul_ord_eq_ramificationIdx_mul_ord_of_pow_eq k (RatFunc k)
    (P' := placeAlpha hn_even hn6 hgen hy h2 hα) hy
  have h2n0 : ((2 * n : ℕ) : ℤ) ≠ 0 := by omega
  rw [ramificationIdx_placeAlpha, restrict_placeAlpha, ord_curveRHS_adicAlpha h2 hα] at hkey
  exact mul_left_cancel₀ h2n0 (hkey.trans (by ring))

omit [IsAlgClosed k] in
include hn_even hn6 hgen hy in
/-- Order of `y` at any place outside `{P₀, P_∞, P_α, P_{-α}}` is `0`. -/
theorem ord_yElem_of_ne (h2 : (2 : k) ≠ 0) {α : k} (hα : α ^ 2 = -1) {P : Place k K}
    (h0 : P ≠ placeZero hn_even hn6 hgen hy)
    (hinf : P ≠ placeInfty hn_even hn6 hgen hy)
    (hα1 : P ≠ placeAlpha hn_even hn6 hgen hy h2 hα)
    (hα2 : P ≠ placeAlpha hn_even hn6 hgen hy h2 (by linear_combination hα : (-α) ^ 2 = -1)) :
    P.ord y = 0 := by
  have hkey := Place.natCast_mul_ord_eq_ramificationIdx_mul_ord_of_pow_eq k (RatFunc k)
    (P' := P) hy
  have h2n0 : ((2 * n : ℕ) : ℤ) ≠ 0 := by omega
  have hα_neg : (-α) ^ 2 = -1 := by linear_combination hα
  have hQ0 : P.restrict k (RatFunc k) ≠ Place.adicOfIrreducible (irreducible_X (R := k)) :=
    fun h ↦ h0 (eq_placeZero_of_restrict hn_even hn6 hgen hy h)
  have hQinf : P.restrict k (RatFunc k) ≠ Place.infty k :=
    fun h ↦ hinf (eq_placeInfty_of_restrict hn_even hn6 hgen hy h)
  have hQα : P.restrict k (RatFunc k) ≠ Place.adicOfIrreducible (irreducible_X_sub_C α) :=
    fun h ↦ hα1 (eq_placeAlpha_of_restrict hn_even hn6 hgen hy h2 hα h)
  have hQmα : P.restrict k (RatFunc k) ≠ Place.adicOfIrreducible (irreducible_X_sub_C (-α)) :=
    fun h ↦ hα2 (eq_placeAlpha_of_restrict hn_even hn6 hgen hy h2 hα_neg h)
  rw [ord_curveRHS_eq_zero_of_ne hα hQ0 hQinf hQα hQmα, mul_zero] at hkey
  exact (mul_eq_zero.mp hkey).resolve_left h2n0

omit [IsAlgClosed k] in
include hn_even hn6 hgen hy in
/-- Pairwise distinctness of the four ramified places `P₀`, `P_∞`, `P_α`, `P_{-α}`. -/
theorem ramifiedPlaces_pairwise_ne (h2 : (2 : k) ≠ 0) {α : k} (hα : α ^ 2 = -1) :
    let P₀ := placeZero hn_even hn6 hgen hy
    let Pinf := placeInfty hn_even hn6 hgen hy
    let Pα := placeAlpha hn_even hn6 hgen hy h2 hα
    let Pmα := placeAlpha hn_even hn6 hgen hy h2 (by linear_combination hα : (-α) ^ 2 = -1)
    P₀ ≠ Pinf ∧ P₀ ≠ Pα ∧ P₀ ≠ Pmα ∧ Pinf ≠ Pα ∧ Pinf ≠ Pmα ∧ Pα ≠ Pmα := by
  have hα0 : α ≠ 0 := by rintro rfl; norm_num at hα
  have h2α : α ≠ -α := fun h ↦ mul_ne_zero h2 hα0 (by linear_combination h)
  have hneq (a : k) (ha : a ≠ 0) :
      Place.adicOfIrreducible (irreducible_X (R := k)) ≠
        Place.adicOfIrreducible (irreducible_X_sub_C a) := fun h ↦ by
    have := congrArg (eval 0) (Polynomial.eq_of_monic_of_associated Polynomial.monic_X
      (Polynomial.monic_X_sub_C a) ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mp h))
    simp [ha] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun P : Place k K ↦ P.restrict k (RatFunc k)) h
    rw [restrict_placeZero, restrict_placeInfty] at this
    exact Place.adicOfIrreducible_ne_infty _ this
  · intro h
    have := congrArg (fun P : Place k K ↦ P.restrict k (RatFunc k)) h
    rw [restrict_placeZero, restrict_placeAlpha] at this
    exact hneq α hα0 this
  · intro h
    have := congrArg (fun P : Place k K ↦ P.restrict k (RatFunc k)) h
    rw [restrict_placeZero, restrict_placeAlpha] at this
    exact hneq (-α) (neg_ne_zero.mpr hα0) this
  · intro h
    have := congrArg (fun P : Place k K ↦ P.restrict k (RatFunc k)) h
    rw [restrict_placeInfty, restrict_placeAlpha] at this
    exact (Place.adicOfIrreducible_ne_infty _).symm this
  · intro h
    have := congrArg (fun P : Place k K ↦ P.restrict k (RatFunc k)) h
    rw [restrict_placeInfty, restrict_placeAlpha] at this
    exact (Place.adicOfIrreducible_ne_infty _).symm this
  · intro h
    have := congrArg (fun P : Place k K ↦ P.restrict k (RatFunc k)) h
    rw [restrict_placeAlpha, restrict_placeAlpha] at this
    exact h2α (Place.adicOfIrreducible_X_sub_C_injective this)

omit [IsAlgClosed k] in
include hn_even hn6 hgen hy in
/-- **Principal divisor `(x) = 2n(P_0 - P_\infty)`** (Section 2). -/
theorem principal_xElem :
    Divisor.principal (isFunctionField_curve (k := k) (K := K))
        (Units.mk0 (xElem k K) (xElem_ne_zero (k := k) (K := K))) =
      (2 * n : ℤ) • (WeilDivisor.ofPoint (placeZero hn_even hn6 hgen hy) -
        WeilDivisor.ofPoint (placeInfty hn_even hn6 hgen hy)) := by
  have hne : placeZero hn_even hn6 hgen hy ≠ placeInfty hn_even hn6 hgen hy := fun h ↦ by
    have := congrArg (fun P : Place k K ↦ P.restrict k (RatFunc k)) h
    rw [restrict_placeZero, restrict_placeInfty] at this
    exact Place.adicOfIrreducible_ne_infty _ this
  refine WeilDivisor.ext fun P ↦ ?_
  rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sub]
  by_cases h0 : P = placeZero hn_even hn6 hgen hy
  · subst h0
    rw [ord_xElem_placeZero, WeilDivisor.coeff_ofPoint_self,
      WeilDivisor.coeff_ofPoint_of_ne hne]
    ring
  · by_cases hinf : P = placeInfty hn_even hn6 hgen hy
    · subst hinf
      rw [ord_xElem_placeInfty, WeilDivisor.coeff_ofPoint_of_ne hne.symm,
        WeilDivisor.coeff_ofPoint_self]
      ring
    · rw [ord_xElem_of_ne hn_even hn6 hgen hy h0 hinf,
        WeilDivisor.coeff_ofPoint_of_ne h0,
        WeilDivisor.coeff_ofPoint_of_ne hinf]
      ring

omit [IsAlgClosed k] in
include hn_even hn6 hgen hy in
/-- **Principal divisor `(y) = (n - 1)P_0 + P_\alpha + P_{-\alpha} - (n + 1)P_\infty`**
(Section 2). -/
theorem principal_yElem (h2 : (2 : k) ≠ 0) {α : k} (hα : α ^ 2 = -1) :
    Divisor.principal (isFunctionField_curve (k := k) (K := K))
        (Units.mk0 y (y_ne_zero (by omega) hy)) =
      ((n - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint (placeZero hn_even hn6 hgen hy) +
        WeilDivisor.ofPoint (placeAlpha hn_even hn6 hgen hy h2 hα) +
        WeilDivisor.ofPoint (placeAlpha hn_even hn6 hgen hy h2
          (by linear_combination hα : (-α) ^ 2 = -1)) -
        ((n + 1 : ℕ) : ℤ) • WeilDivisor.ofPoint (placeInfty hn_even hn6 hgen hy) := by
  obtain ⟨h0inf, h0α, h0mα, hinfα, hinfmα, hαmα⟩ :=
    ramifiedPlaces_pairwise_ne hn_even hn6 hgen hy h2 hα
  refine WeilDivisor.ext fun P ↦ ?_
  rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_sub, WeilDivisor.coeff_add,
    WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul]
  by_cases h0 : P = placeZero hn_even hn6 hgen hy
  · subst h0
    rw [ord_yElem_placeZero]
    simp [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne,
      h0α, h0mα, h0inf]
  · by_cases hα1 : P = placeAlpha hn_even hn6 hgen hy h2 hα
    · subst hα1
      rw [ord_yElem_placeAlpha]
      simp [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne,
        h0α.symm, hαmα, hinfα.symm]
    · by_cases hα2 :
        P = placeAlpha hn_even hn6 hgen hy h2 (by linear_combination hα : (-α) ^ 2 = -1)
      · subst hα2
        rw [ord_yElem_placeAlpha]
        simp [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne,
          h0mα.symm, hαmα.symm, hinfmα.symm]
      · by_cases hinf : P = placeInfty hn_even hn6 hgen hy
        · subst hinf
          rw [ord_yElem_placeInfty]
          simp [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne,
            h0inf.symm, hinfα, hinfmα]
        · rw [ord_yElem_of_ne hn_even hn6 hgen hy h2 hα h0 hinf hα1 hα2]
          simp [WeilDivisor.coeff_ofPoint_of_ne, h0, hα1, hα2, hinf]

omit [IsAlgClosed k] in
include hn_even hn6 hgen hy in
/-- Order of `u = y ^ 2 / x` at `placeZero` is `-2`. -/
theorem ord_uElem_placeZero :
    (placeZero hn_even hn6 hgen hy).ord (uElem k y) = -2 := by
  rw [uElem_def,
    (placeZero hn_even hn6 hgen hy).ord_div (pow_ne_zero 2 (y_ne_zero (by omega) hy))
      (xElem_ne_zero (k := k) (K := K)),
    (placeZero hn_even hn6 hgen hy).ord_pow, ord_yElem_placeZero, ord_xElem_placeZero]
  omega

omit [IsAlgClosed k] in
include hn_even hn6 hgen hy in
/-- Order of `u = y ^ 2 / x` at `placeInfty` is `-2`. -/
theorem ord_uElem_placeInfty :
    (placeInfty hn_even hn6 hgen hy).ord (uElem k y) = -2 := by
  rw [uElem_def,
    (placeInfty hn_even hn6 hgen hy).ord_div (pow_ne_zero 2 (y_ne_zero (by omega) hy))
      (xElem_ne_zero (k := k) (K := K)),
    (placeInfty hn_even hn6 hgen hy).ord_pow, ord_yElem_placeInfty, ord_xElem_placeInfty]
  push_cast
  ring

omit [IsAlgClosed k] in
include hn_even hn6 hgen hy in
/-- Order of `u = y ^ 2 / x` at `placeAlpha` is `2`. -/
theorem ord_uElem_placeAlpha (h2 : (2 : k) ≠ 0) {α : k} (hα : α ^ 2 = -1) :
    (placeAlpha hn_even hn6 hgen hy h2 hα).ord (uElem k y) = 2 := by
  obtain ⟨_, h0α, _, hinfα, _, _⟩ := ramifiedPlaces_pairwise_ne hn_even hn6 hgen hy h2 hα
  let Pα := placeAlpha hn_even hn6 hgen hy h2 hα
  rw [uElem_def,
    Pα.ord_div (pow_ne_zero 2 (y_ne_zero (by omega) hy)) (xElem_ne_zero (k := k) (K := K)),
    Pα.ord_pow, ord_yElem_placeAlpha, ord_xElem_of_ne hn_even hn6 hgen hy h0α.symm hinfα.symm]
  ring

omit [IsAlgClosed k] in
include hn_even hn6 hgen hy in
/-- Order of `u = y ^ 2 / x` at any place outside `{P₀, P_∞, P_α, P_{-α}}` is `0`. -/
theorem ord_uElem_of_ne (h2 : (2 : k) ≠ 0) {α : k} (hα : α ^ 2 = -1) {P : Place k K}
    (h0 : P ≠ placeZero hn_even hn6 hgen hy)
    (hinf : P ≠ placeInfty hn_even hn6 hgen hy)
    (hα1 : P ≠ placeAlpha hn_even hn6 hgen hy h2 hα)
    (hα2 : P ≠ placeAlpha hn_even hn6 hgen hy h2 (by linear_combination hα : (-α) ^ 2 = -1)) :
    P.ord (uElem k y) = 0 := by
  rw [uElem_def,
    P.ord_div (pow_ne_zero 2 (y_ne_zero (by omega) hy)) (xElem_ne_zero (k := k) (K := K)),
    P.ord_pow, ord_yElem_of_ne hn_even hn6 hgen hy h2 hα h0 hinf hα1 hα2,
    ord_xElem_of_ne hn_even hn6 hgen hy h0 hinf]
  ring

omit [IsAlgClosed k] in
include hn_even hn6 hgen hy in
/-- **Principal divisor `(u) = 2P_\alpha + 2P_{-\alpha} - 2P_0 - 2P_\infty`** (Section 2). -/
theorem principal_uElem (h2 : (2 : k) ≠ 0) {α : k} (hα : α ^ 2 = -1) :
    Divisor.principal (isFunctionField_curve (k := k) (K := K))
        (Units.mk0 (uElem k y) (uElem_ne_zero (by omega) hy)) =
      (2 : ℤ) • WeilDivisor.ofPoint (placeAlpha hn_even hn6 hgen hy h2 hα) +
        (2 : ℤ) • WeilDivisor.ofPoint (placeAlpha hn_even hn6 hgen hy h2
          (by linear_combination hα : (-α) ^ 2 = -1)) -
        (2 : ℤ) • WeilDivisor.ofPoint (placeZero hn_even hn6 hgen hy) -
        (2 : ℤ) • WeilDivisor.ofPoint (placeInfty hn_even hn6 hgen hy) := by
  obtain ⟨h0inf, h0α, h0mα, hinfα, hinfmα, hαmα⟩ :=
    ramifiedPlaces_pairwise_ne hn_even hn6 hgen hy h2 hα
  refine WeilDivisor.ext fun P ↦ ?_
  rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_sub, WeilDivisor.coeff_sub,
    WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul]
  by_cases h0 : P = placeZero hn_even hn6 hgen hy
  · subst h0
    rw [ord_uElem_placeZero]
    simp [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne,
      h0α, h0mα, h0inf]
  · by_cases hα1 : P = placeAlpha hn_even hn6 hgen hy h2 hα
    · subst hα1
      rw [ord_uElem_placeAlpha]
      simp [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne,
        hαmα, h0α.symm, hinfα.symm]
    · by_cases hα2 :
        P = placeAlpha hn_even hn6 hgen hy h2 (by linear_combination hα : (-α) ^ 2 = -1)
      · subst hα2
        rw [ord_uElem_placeAlpha]
        simp [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne,
          hαmα.symm, h0mα.symm, hinfmα.symm]
      · by_cases hinf : P = placeInfty hn_even hn6 hgen hy
        · subst hinf
          rw [ord_uElem_placeInfty]
          simp [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne,
            hinfα, hinfmα, h0inf.symm]
        · rw [ord_uElem_of_ne hn_even hn6 hgen hy h2 hα h0 hinf hα1 hα2]
          simp [WeilDivisor.coeff_ofPoint_of_ne, hα1, hα2, h0, hinf]

include hn_even hn6 hgen hy in
/-- **Pole divisor of `u`**: `(u)_\infty = 2P_0 + 2P_\infty` (Section 2). -/
theorem poles_uElem (hchar : ((2 * n : ℕ) : k) ≠ 0) :
    Divisor.poles (isFunctionField_curve (k := k) (K := K))
        (Units.mk0 (uElem k y) (uElem_ne_zero (by omega) hy)) =
      2 • WeilDivisor.ofPoint (placeZero hn_even hn6 hgen hy) +
        2 • WeilDivisor.ofPoint (placeInfty hn_even hn6 hgen hy) := by
  have h2 : (2 : k) ≠ 0 := fun h0 ↦ hchar (by push_cast; rw [h0]; simp)
  obtain ⟨α, hα⟩ := exists_pow_eq (by norm_num [h2] : ((2 : ℕ) : k) ≠ 0) (-1 : k)
  obtain ⟨h0inf, h0α, h0mα, hinfα, hinfmα, _⟩ :=
    ramifiedPlaces_pairwise_ne hn_even hn6 hgen hy h2 hα
  refine WeilDivisor.ext fun P ↦ ?_
  rw [Divisor.coeff_poles, Units.val_mk0, WeilDivisor.coeff_add, WeilDivisor.coeff_nsmul,
    WeilDivisor.coeff_nsmul]
  by_cases h0 : P = placeZero hn_even hn6 hgen hy
  · subst h0
    rw [ord_uElem_placeZero]
    simp [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne, h0inf]
  · by_cases hinf : P = placeInfty hn_even hn6 hgen hy
    · subst hinf
      rw [ord_uElem_placeInfty]
      simp [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne, h0inf.symm]
    · by_cases hα1 : P = placeAlpha hn_even hn6 hgen hy h2 hα
      · subst hα1
        rw [ord_uElem_placeAlpha]
        simp [WeilDivisor.coeff_ofPoint_of_ne, h0α.symm, hinfα.symm]
      · by_cases hα2 :
          P = placeAlpha hn_even hn6 hgen hy h2 (by linear_combination hα : (-α) ^ 2 = -1)
        · subst hα2
          rw [ord_uElem_placeAlpha]
          simp [WeilDivisor.coeff_ofPoint_of_ne, h0mα.symm, hinfmα.symm]
        · rw [ord_uElem_of_ne hn_even hn6 hgen hy h2 hα h0 hinf hα1 hα2]
          simp [WeilDivisor.coeff_ofPoint_of_ne, h0, hinf]

omit [IsAlgClosed k] in
include hn_even hn6 hgen hy in
/-- `u = y ^ 2 / x` is transcendental over `k`. -/
theorem transcendental_uElem : Transcendental k (uElem k y) := by
  intro halg
  have hord := ord_uElem_placeZero hn_even hn6 hgen hy
  rw [Place.ord_eq_zero_of_isAlgebraic _ halg] at hord
  omega

include hn_even hn6 hgen hy in
/-- **`[K : k(u)] = 4` (Section 2, Stichtenoth Theorem 1.4.11)**: the pole divisor of `u` has
degree `4`, so `[K : k(u)] = 4`. -/
theorem finrank_adjoin_uElem (hchar : ((2 * n : ℕ) : k) ≠ 0) :
    Module.finrank k⟮uElem k y⟯ K = 4 := by
  have hK := isFunctionField_curve (k := k) (K := K)
  have hdeg := Divisor.degree_poles hK
    (Units.mk0 (uElem k y) (uElem_ne_zero (by omega) hy))
    (transcendental_uElem hn_even hn6 hgen hy)
  rw [poles_uElem hn_even hn6 hgen hy hchar, Units.val_mk0, map_add, map_nsmul, map_nsmul,
    Divisor.degree_ofPoint, Divisor.degree_ofPoint,
    Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hK,
    Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ hK] at hdeg
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hdeg
  omega

omit [IsAlgClosed k] [FiniteDimensional (RatFunc k) K] in
include hn_even hn6 hgen hy in
/-- **Lifting automorphisms of `RatFunc k` along `y`**: given `ψ : RatFunc k ≃ₐ[k] RatFunc k` and
`y' : K` with `y' ^ (2 * n) = algebraMap (RatFunc k) K (ψ (curveRHS k n))`, there exists a unique
`σ : K ≃ₐ[k] K` extending `ψ` on `RatFunc k` and sending `y ↦ y'`. -/
theorem exists_unique_algEquiv_of_ratFuncAut (ψ : RatFunc k ≃ₐ[k] RatFunc k) {y' : K}
    (hy' : y' ^ (2 * n) = algebraMap (RatFunc k) K (ψ (curveRHS k n))) :
    ∃! σ : K ≃ₐ[k] K,
      (∀ r : RatFunc k, σ (algebraMap (RatFunc k) K r) = algebraMap (RatFunc k) K (ψ r)) ∧
        σ y = y' := by
  let f : RatFunc k →ₐ[k] K := IsScalarTower.toAlgHom k (RatFunc k) K
  let Kx : IntermediateField k K := f.fieldRange
  let eX : RatFunc k ≃ₐ[k] Kx := f.equivFieldRange
  have heX_val (r : RatFunc k) : (eX r : K) = algebraMap (RatFunc k) K r :=
    f.equivFieldRange_apply_coe r
  have hy_int_Kx : IsIntegral Kx y := by
    refine ⟨X ^ (2 * n) - C (eX (curveRHS k n)), Polynomial.monic_X_pow_sub_C _ (by omega), ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C]
    change y ^ (2 * n) - (eX (curveRHS k n) : K) = 0
    rw [heX_val, hy, sub_self]
  have hgen_Kx : Kx⟮y⟯ = ⊤ := by
    apply eq_top_iff.mpr
    intro w _
    have hw : w ∈ (RatFunc k)⟮y⟯ := by rw [hgen]; exact IntermediateField.mem_top
    let M : IntermediateField (RatFunc k) K :=
      { carrier := (Kx⟮y⟯ : Set K)
        mul_mem' := Kx⟮y⟯.mul_mem
        one_mem' := Kx⟮y⟯.one_mem
        add_mem' := Kx⟮y⟯.add_mem
        zero_mem' := Kx⟮y⟯.zero_mem
        algebraMap_mem' := fun r ↦ by
          rw [← heX_val r]
          exact IntermediateField.algebraMap_mem Kx⟮y⟯ (eX r)
        inv_mem' := fun _ hu ↦ Kx⟮y⟯.inv_mem hu }
    have hle : (RatFunc k)⟮y⟯ ≤ M :=
      IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_simple_self Kx y)
    exact hle hw
  have : FiniteDimensional Kx K := by
    have hfd : FiniteDimensional Kx Kx⟮y⟯ := IntermediateField.adjoin.finiteDimensional hy_int_Kx
    exact ((IntermediateField.equivOfEq hgen_Kx).trans IntermediateField.topEquiv).toLinearEquiv
      |>.finiteDimensional
  have hmin_Kx : minpoly Kx y = X ^ (2 * n) - C (eX (curveRHS k n)) := by
    have hirr : Irreducible (curvePoly k n) := curvePoly_irreducible k hn_even (by omega)
    let φp : (RatFunc k)[X] ≃+* Kx[X] := Polynomial.mapEquiv eX.toRingEquiv
    have hirr_Kx : Irreducible (φp (curvePoly k n)) := hirr.map φp.toMulEquiv
    have hmap_eq : φp (curvePoly k n) = X ^ (2 * n) - C (eX (curveRHS k n)) := by
      simp [φp, curvePoly, Polynomial.mapEquiv_apply, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C]
    rw [← hmap_eq]
    have hmonic : (φp (curvePoly k n)).Monic := by
      rw [hmap_eq]
      exact Polynomial.monic_X_pow_sub_C _ (by omega)
    have hroot : aeval y (φp (curvePoly k n)) = 0 := by
      rw [hmap_eq, map_sub, aeval_X_pow, aeval_C]
      change y ^ (2 * n) - (eX (curveRHS k n) : K) = 0
      rw [heX_val, hy, sub_self]
    exact (minpoly.eq_of_irreducible_of_monic hirr_Kx hroot hmonic).symm
  let ψ_Kx : Kx ≃ₐ[k] Kx := eX.autCongr ψ
  have hy'_Kx : y' ^ (2 * n) = algebraMap Kx K (ψ_Kx (eX (curveRHS k n))) := by
    have hψ : ψ_Kx (eX (curveRHS k n)) = eX (ψ (curveRHS k n)) := by
      simp [ψ_Kx, AlgEquiv.autCongr_apply]
    rw [hψ]
    change y' ^ (2 * n) = (eX (ψ (curveRHS k n)) : K)
    rw [heX_val, hy']
  obtain ⟨σ, ⟨hσ_Kx, hσ_y⟩, huniq⟩ :=
    exists_unique_algEquiv_extend_radical Kx hgen_Kx hmin_Kx ψ_Kx hy'_Kx
  refine ⟨σ, ⟨fun r ↦ ?_, hσ_y⟩, fun τ ⟨hτ_r, hτ_y⟩ ↦ huniq τ ⟨fun z ↦ ?_, hτ_y⟩⟩
  · have h1 := hσ_Kx (eX r)
    have hψ : ψ_Kx (eX r) = eX (ψ r) := by simp [ψ_Kx, AlgEquiv.autCongr_apply]
    rw [hψ, heX_val, heX_val] at h1
    exact h1
  · obtain ⟨r, rfl⟩ := eX.surjective z
    have hψ : ψ_Kx (eX r) = eX (ψ r) := by simp [ψ_Kx, AlgEquiv.autCongr_apply]
    rw [hψ, heX_val, heX_val]
    exact hτ_r r

end CurveStructure

/-! ### Canonical Regular Projective Curve Model -/

section ConcreteModel

private noncomputable def exceptionalCurveAux (k : Type*) [Field k] (n : ℕ)
    [Fact (Irreducible (curvePoly k n))]
    [FiniteDimensional (RatFunc k) (ExceptionalFunctionField k n)] :
    RegularProjectiveCurveCat k :=
  let hK : IsFunctionField k (ExceptionalFunctionField k n) :=
    (IsFunctionField.ratFunc k).finite_extension
  (RegularProjectiveCurveCat.equivFunctionFieldCat k).inverse.obj
    (op (.of (ExceptionalFunctionField k n) hK))

private noncomputable def exceptionalCurveFunctionFieldEquivAux (k : Type*) [Field k]
    (n : ℕ)
    [Fact (Irreducible (curvePoly k n))]
    [FiniteDimensional (RatFunc k) (ExceptionalFunctionField k n)] :
    (exceptionalCurveAux k n).toScheme.functionField
      ≃ₐ[k] ExceptionalFunctionField k n :=
  let hK : IsFunctionField k (ExceptionalFunctionField k n) :=
    (IsFunctionField.ratFunc k).finite_extension
  let iso := ((RegularProjectiveCurveCat.equivFunctionFieldCat k).counitIso.app
    (op (.of (ExceptionalFunctionField k n) hK))).unop
  AlgEquiv.ofAlgHom iso.inv.hom iso.hom.hom
    (AlgHom.ext fun x ↦ AlgHom.congr_fun (congrArg FunctionFieldCat.Hom.hom iso.hom_inv_id) x)
    (AlgHom.ext fun x ↦ AlgHom.congr_fun (congrArg FunctionFieldCat.Hom.hom iso.inv_hom_id) x)

/-- Canonical regular projective curve `X` over `k` with function field
`ExceptionalFunctionField k n`. -/
noncomputable def exceptionalCurve (k : Type*) [Field k] (n : ℕ)
    (hn_even : Even n) (hn6 : 6 ≤ n) : RegularProjectiveCurveCat k :=
  @exceptionalCurveAux k inferInstance n
    ⟨curvePoly_irreducible k hn_even (by omega)⟩
    (ExceptionalFunctionField.finiteDimensionalRatFunc hn_even (by omega))

/-- The function field of `exceptionalCurve k n hn_even hn6` is `k`-isomorphic to
`ExceptionalFunctionField k n`. -/
theorem nonempty_exceptionalCurveFunctionFieldEquiv (k : Type*) [Field k]
    (n : ℕ) (hn_even : Even n) (hn6 : 6 ≤ n) :
    have : Fact (Irreducible (curvePoly k n)) := ⟨curvePoly_irreducible k hn_even (by omega)⟩
    Nonempty ((exceptionalCurve k n hn_even hn6).toScheme.functionField ≃ₐ[k]
      ExceptionalFunctionField k n) :=
  ⟨@exceptionalCurveFunctionFieldEquivAux k inferInstance n
    ⟨curvePoly_irreducible k hn_even (by omega)⟩
    (ExceptionalFunctionField.finiteDimensionalRatFunc hn_even (by omega))⟩

end ConcreteModel

end Papers.arxiv_2609_03050
