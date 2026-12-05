module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artyom Kuninets, Ekaterina Malygina,
   Evgeniy Melnichuk, "A Polynomial-Time Attack on the McEliece Cryptosystem on Elliptic Codes
   with Arbitrary Divisors", arXiv:2609.17732 (v1), https://arxiv.org/abs/2609.17732. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17732.Defs

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.TwoTorsion
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree

/-!
# Single-Point Riemann–Roch Bases and Taylor Expansions (`arXiv:2609.17732v1`)

Order computations, Taylor-series specializations (`alg:R-R_single_char_2_3`), and explicit
Riemann–Roch bases for `L(k • P)` (`lem:R-R_single`) and `L(k • P_∞)` (`alg:McEliece_keygen`
Step 3) on an elliptic Weierstrass curve `W / F`.

## Main declarations

* `Papers.«arxiv-2609.17732».tangentSlope_of_char_two`,
  `Papers.«arxiv-2609.17732».taylorExpandSeq_of_char_two`,
  `Papers.«arxiv-2609.17732».tangentSlope_of_shortWeierstrass`,
  `Papers.«arxiv-2609.17732».taylorExpandSeq_of_shortWeierstrass`: specializations of
  `taylorExpandSeq` matching `alg:R-R_single_char_2_3` in characteristic `2` and short Weierstrass
  form.
* `Papers.«arxiv-2609.17732».X_sub_C_pow_dvd_singlePointNumeratorPoly_sq_sub`: exact Taylor
  vanishing `(X - α)^s ∣ A_s(X)^2 - (a₁X + a₃)A_s(X) - (X^3 + a₂X^2 + a₄X + a₆)`.
* `Papers.«arxiv-2609.17732».ellipticPlace_ord_genericX_sub`,
  `Papers.«arxiv-2609.17732».ellipticPlace_ord_genericY_sub_of_twoTorsion`,
  `Papers.«arxiv-2609.17732».ellipticPlace_evalAtRational_div`: exact orders and rational-place
  evaluation formulas for coordinate-ring quotients.
* `Papers.«arxiv-2609.17732».ellipticPlace_ord_singlePointBasisFn_self`,
  `Papers.«arxiv-2609.17732».ord_singlePointBasisFn_nonneg_of_ne`,
  `Papers.«arxiv-2609.17732».singlePointBasisFn_mem_riemannRochSpace`,
  `Papers.«arxiv-2609.17732».linearIndependent_singlePointBasisFamily`,
  `Papers.«arxiv-2609.17732».span_singlePointBasisFamily`,
  `Papers.«arxiv-2609.17732».singlePointBasis`: complete `lem:R-R_single` pole orders and bases
  for `L(k • P)` (`k ≥ 2`), including explicit Case 1 and Case 2 descriptions.
* `Papers.«arxiv-2609.17732».linearIndependent_infinityMonomial`,
  `Papers.«arxiv-2609.17732».span_infinityMonomial`,
  `Papers.«arxiv-2609.17732».infinityBasis`: monomial basis `{x^i y^j | 2i + 3j ≤ k, j < 2}` of
  `L(k • P_∞)` (`alg:McEliece_keygen` Step 3).

## Source correspondence

* `Attack.tex`:
  - `lem:R-R_single` (lines 1219–1237)
  - `alg:R-R_single_char_2_3` (lines 1280–1325)
  - `alg:McEliece_keygen` Step 3 (`L(k P_∞)` monomial basis)

All results in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_17732

open Polynomial TauCeti AlgebraicGeometry
open WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

section PlaceOrderHelpers

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

/-- `algebraMap` sends `CoordinateRing.XClass W α` to `genericX - α`. -/
theorem algebraMap_genericX_sub (α : F) :
    algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (CoordinateRing.XClass W.toAffine α) =
      W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α :=
  W.toAffine.algebraMap_XClass α

/-- `algebraMap` sends `CoordinateRing.YClass W (C β)` to `genericY - β`. -/
theorem algebraMap_genericY_sub (β : F) :
    algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (CoordinateRing.YClass W.toAffine (C β)) =
      W.toAffine.genericY - algebraMap F W.toAffine.FunctionField β :=
  W.toAffine.algebraMap_YClass β

/-- `genericX - α` is nonzero in `W.toAffine.FunctionField`. -/
theorem genericX_sub_ne_zero (α : F) :
    W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α ≠ 0 :=
  sub_ne_zero.mpr (W.toAffine.genericX_ne_algebraMap α)

/-- `genericY - β` is nonzero in `W.toAffine.FunctionField`. -/
theorem genericY_sub_ne_zero (β : F) :
    W.toAffine.genericY - algebraMap F W.toAffine.FunctionField β ≠ 0 := by
  rw [← algebraMap_genericY_sub]
  refine (map_ne_zero_iff _
    (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField)).mpr ?_
  exact CoordinateRing.YClass_ne_zero (C β)

/-- `genericY + p(genericX)` is nonzero in `W.toAffine.FunctionField` for every `p : F[X]`. -/
theorem genericY_add_algebraMap_ne_zero (p : F[X]) :
    W.toAffine.genericY + algebraMap F[X] W.toAffine.FunctionField p ≠ 0 := by
  have hcoe : W.toAffine.genericY + algebraMap F[X] W.toAffine.FunctionField p =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (p • (1 : W.toAffine.CoordinateRing) + (1 : F[X]) • CoordinateRing.mk W.toAffine Y) := by
    rw [map_add, W.toAffine.algebraMap_smul_eq_mul, W.toAffine.algebraMap_smul_eq_mul,
      map_one, map_one, mul_one, one_mul, ← genericY_def, add_comm]
  rw [hcoe]
  intro h0
  have h1 := (map_eq_zero_iff _
    (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField)).mp h0
  have ⟨_, hq⟩ := CoordinateRing.smul_basis_eq_zero h1
  exact one_ne_zero hq

/-- Coercion of `p : F[X]` into `W.toAffine.FunctionField` via `CoordinateRing.mk W (C p)`. -/
theorem algebraMap_polynomial_eq_mk_C (p : F[X]) :
    algebraMap F[X] W.toAffine.FunctionField p =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (CoordinateRing.mk W.toAffine (C p)) := by
  rw [CoordinateRing.mk_C_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply F[X] W.toAffine.CoordinateRing W.toAffine.FunctionField]

variable [W.IsElliptic]

/-- The order of a coordinate-ring element is nonnegative at every affine place. -/
theorem ord_algebraMap_coordinateRing_nonneg {Q : TauCeti.Place F W.toAffine.FunctionField}
    (hQ : Q ≠ ellipticPlace W 0) (r : W.toAffine.CoordinateRing) :
    0 ≤ Q.ord (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField r) := by
  rw [ellipticPlace_zero] at hQ
  exact Q.mem_integers_iff_ord_nonneg.mp (Q.mem_integers_iff.mpr
    (TauCeti.Place.valuation_algebraMap_le_one_of_ne_infinity hQ r))

/-- Evaluating `mk W p / mk W q` at an affine point `(x, y)` where `q(x, y) ≠ 0` returns
`p(x, y) / q(x, y)`. -/
theorem ellipticPlace_evalAtRational_div {x y : F} (hns : W.toAffine.Nonsingular x y)
    {p q : F[X][Y]} (hq : q.evalEval x y ≠ 0) :
    let Q := ellipticPlace W (.some x y hns)
    let f := algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (CoordinateRing.mk W.toAffine p) /
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (CoordinateRing.mk W.toAffine q)
    ∃ hf : f ∈ Q.integers,
      Q.evalAtRational (ellipticPlace_degree W (.some x y hns)) ⟨f, hf⟩ =
        p.evalEval x y / q.evalEval x y := by
  classical
  set Q := ellipticPlace W (.some x y hns)
  set f := algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (CoordinateRing.mk W.toAffine p) /
    algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (CoordinateRing.mk W.toAffine q)
  have hf : f ∈ Q.integers := by
    rw [TauCeti.Place.mem_integers_iff]
    dsimp only [Q]
    rw [ellipticPlace_some]
    simpa only [TauCeti.Place.valuation_ofPrime] using
      CoordinateRing.valuation_pointPlace_div_le_one W.toAffine.FunctionField hns.1 hq
  refine ⟨hf, ?_⟩
  rw [TauCeti.Place.evalAtRational_eq_iff_valuation_sub_lt_one]
  dsimp only [Q]
  rw [ellipticPlace_some, TauCeti.Place.valuation_ofPrime]
  have hq0 : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (CoordinateRing.mk W.toAffine q) ≠ 0 := by
    intro h0
    have hqmk := (map_eq_zero_iff _
      (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField)).mp h0
    have hmem : CoordinateRing.mk W.toAffine q ∈ CoordinateRing.XYIdeal W.toAffine x (C y) := by
      rw [hqmk]
      exact Ideal.zero_mem _
    exact hq ((CoordinateRing.mk_mem_XYIdeal_iff hns.1 q).mp hmem)
  have hsub : f - algebraMap F W.toAffine.FunctionField (p.evalEval x y / q.evalEval x y) =
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine
            (C (C (q.evalEval x y)) * p - C (C (p.evalEval x y)) * q)) /
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine (C (C (q.evalEval x y)) * q)) := by
    simp only [f, map_sub, map_mul, map_div₀, W.toAffine.algebraMap_mk_C_C]
    have hqc : algebraMap F W.toAffine.FunctionField (q.evalEval x y) ≠ 0 :=
      (_root_.map_ne_zero _).mpr hq
    field_simp [hq0, hqc]
  rw [hsub]
  refine CoordinateRing.valuation_pointPlace_div_lt_one W.toAffine.FunctionField hns.1 ?_ ?_
  · simp [hq]
  · simp [mul_comm]

/-- A coordinate-ring element nonzero at `(x, y)` has order `0` at `(x, y)`. -/
theorem ord_pointPlace_of_evalEval_ne_zero {x y : F} (hns : W.toAffine.Nonsingular x y)
    {p : F[X][Y]} (hp : p.evalEval x y ≠ 0) :
    (ellipticPlace W (.some x y hns)).ord
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (CoordinateRing.mk W.toAffine p)) = 0 := by
  have hp0 : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (CoordinateRing.mk W.toAffine p) ≠ 0 := by
    intro h0
    have hmk := (map_eq_zero_iff _
      (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField)).mp h0
    have hmem : CoordinateRing.mk W.toAffine p ∈ CoordinateRing.XYIdeal W.toAffine x (C y) := by
      rw [hmk]
      exact Ideal.zero_mem _
    exact hp ((CoordinateRing.mk_mem_XYIdeal_iff hns.1 p).mp hmem)
  have hnonneg := ord_algebraMap_coordinateRing_nonneg W
    ((ellipticPlace_injective W).ne (Point.some_ne_zero hns)) (CoordinateRing.mk W.toAffine p)
  have hnotlt : ¬ 0 < (ellipticPlace W (.some x y hns)).ord
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (CoordinateRing.mk W.toAffine p)) := by
    rw [← (ellipticPlace W (.some x y hns)).valuation_lt_one_iff_ord_pos hp0, ellipticPlace_some,
      TauCeti.Place.valuation_ofPrime_algebraMap_lt_one_iff,
      CoordinateRing.pointPlace_asIdeal, CoordinateRing.mk_mem_XYIdeal_iff hns.1]
    exact hp
  omega

/-- A nonzero coordinate-ring element vanishing at `(x, y)` has order at least `1` at `(x, y)`. -/
theorem one_le_ord_pointPlace_of_evalEval_eq_zero {x y : F}
    (hns : W.toAffine.Nonsingular x y) {p : F[X][Y]}
    (hp0 : CoordinateRing.mk W.toAffine p ≠ 0) (hp : p.evalEval x y = 0) :
    1 ≤ (ellipticPlace W (.some x y hns)).ord
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (CoordinateRing.mk W.toAffine p)) := by
  rw [ellipticPlace_some]
  exact (TauCeti.Place.ord_ofPrime_algebraMap_pos_iff_mem F W.toAffine.FunctionField
    (CoordinateRing.pointPlace hns.1) hp0).mpr (by
      rwa [CoordinateRing.pointPlace_asIdeal, CoordinateRing.mk_mem_XYIdeal_iff hns.1])

/-- Order of a nonzero univariate polynomial `p(genericX)` at `P_∞` is `-2 * deg p`. -/
theorem infinity_ord_algebraMap_polynomial {p : F[X]} (hp : p ≠ 0) :
    (ellipticPlace W 0).ord (algebraMap F[X] W.toAffine.FunctionField p) =
      -(2 * (p.natDegree : ℤ)) := by
  have hp' : algebraMap F[X] W.toAffine.FunctionField p ≠ 0 := by
    rw [algebraMap_polynomial_eq_mk_C]
    intro h0
    have hmk := (map_eq_zero_iff _
      (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField)).mp h0
    have := AdjoinRoot.mk_eq_zero.mp hmk
    obtain ⟨q, hq⟩ := this
    have hq0 : q = 0 := by
      by_contra hqn
      have hdeg := congrArg Polynomial.natDegree hq
      rw [natDegree_C, natDegree_mul W.toAffine.monic_polynomial.ne_zero hqn,
        W.toAffine.natDegree_polynomial] at hdeg
      omega
    rw [hq0, mul_zero, C_eq_zero] at hq
    exact hp hq
  rw [ellipticPlace_zero, (TauCeti.Place.infinity W.toAffine).ord_eq_iff_valuation_eq_exp_neg hp',
    TauCeti.Place.valuation_infinity, infinityPlace_algebraMap_polynomial W.toAffine hp, neg_neg]

/-- Order of `genericY` at `P_∞` is `-3`. -/
theorem infinity_ord_genericY :
    (ellipticPlace W 0).ord W.toAffine.genericY = -3 := by
  rw [ellipticPlace_zero,
    (TauCeti.Place.infinity W.toAffine).ord_eq_iff_valuation_eq_exp_neg W.toAffine.genericY_ne_zero,
    TauCeti.Place.valuation_infinity, infinityPlace_genericY]
  norm_num

/-- Order of `genericX - α` at `P_∞` is `-2`. -/
theorem infinity_ord_genericX_sub (α : F) :
    (ellipticPlace W 0).ord (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α) =
      -2 := by
  have hcoe : W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α =
      algebraMap F[X] W.toAffine.FunctionField (X - C α) := by
    rw [map_sub, ← W.toAffine.genericX_eq_algebraMap, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply F F[X] W.toAffine.FunctionField]
  rw [hcoe, infinity_ord_algebraMap_polynomial W (X_sub_C_ne_zero α), natDegree_X_sub_C]
  norm_num

/-- Order of `genericY - β` at `P_∞` is `-3`. -/
theorem infinity_ord_genericY_sub (β : F) :
    (ellipticPlace W 0).ord (W.toAffine.genericY - algebraMap F W.toAffine.FunctionField β) =
      -3 := by
  rcases eq_or_ne β 0 with rfl | hβ
  · rw [map_zero, sub_zero, infinity_ord_genericY]
  · rw [sub_eq_add_neg, ← map_neg]
    have hne : (ellipticPlace W 0).ord W.toAffine.genericY ≠
        (ellipticPlace W 0).ord (algebraMap F W.toAffine.FunctionField (-β)) := by
      rw [infinity_ord_genericY, TauCeti.Place.ord_algebraMap]
      norm_num
    rw [(ellipticPlace W 0).ord_add_eq_min_of_ord_ne W.toAffine.genericY_ne_zero
      ((_root_.map_ne_zero _).mpr (neg_ne_zero.mpr hβ)) hne,
      infinity_ord_genericY, TauCeti.Place.ord_algebraMap]
    norm_num

/-- Order of `genericY + p(genericX)` at `P_∞` is `-3` when `deg p ≤ 1`. -/
theorem infinity_ord_genericY_add_polynomial_of_natDegree_le_one {p : F[X]}
    (hp : p = 0 ∨ p.natDegree ≤ 1) :
    (ellipticPlace W 0).ord
      (W.toAffine.genericY + algebraMap F[X] W.toAffine.FunctionField p) = -3 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [map_zero, add_zero, infinity_ord_genericY]
  · have hdeg : p.natDegree ≤ 1 := hp.resolve_left hp0
    have hpfn : algebraMap F[X] W.toAffine.FunctionField p ≠ 0 := by
      intro h0
      have hv : (ellipticPlace W 0).valuation (algebraMap F[X] W.toAffine.FunctionField p) =
          WithZero.exp (2 * (p.natDegree : ℤ)) := by
        rw [ellipticPlace_zero, TauCeti.Place.valuation_infinity,
          infinityPlace_algebraMap_polynomial W.toAffine hp0]
      rw [h0, map_zero] at hv
      exact WithZero.exp_ne_zero hv.symm
    have hne : (ellipticPlace W 0).ord W.toAffine.genericY ≠
        (ellipticPlace W 0).ord (algebraMap F[X] W.toAffine.FunctionField p) := by
      rw [infinity_ord_genericY, infinity_ord_algebraMap_polynomial W hp0]
      omega
    rw [(ellipticPlace W 0).ord_add_eq_min_of_ord_ne W.toAffine.genericY_ne_zero hpfn hne,
      infinity_ord_genericY, infinity_ord_algebraMap_polynomial W hp0]
    omega

/-- Lower bound `-2 * s ≤ ord_∞(genericY + p(genericX))` when `s ≥ 2` and `deg p < s`. -/
theorem infinity_ord_genericY_add_polynomial_ge {p : F[X]} {s : ℕ} (hs : 2 ≤ s)
    (hp : p = 0 ∨ p.natDegree < s) :
    -(2 * (s : ℤ)) ≤ (ellipticPlace W 0).ord
      (W.toAffine.genericY + algebraMap F[X] W.toAffine.FunctionField p) := by
  have hne : W.toAffine.genericY + algebraMap F[X] W.toAffine.FunctionField p ≠ 0 :=
    genericY_add_algebraMap_ne_zero W p
  have hle := (ellipticPlace W 0).min_ord_le_ord_add hne
  refine le_trans ?_ hle
  rw [le_min_iff, infinity_ord_genericY]
  refine ⟨by omega, ?_⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · rw [infinity_ord_algebraMap_polynomial W hp0]
    have hlt := hp.resolve_left hp0
    omega

/-- Principal divisor of `genericX W - α` at `P = .some α β hns`:
`div(x - α) = (P) + (-P) - 2(O)` (which equals `2(P) - 2(O)` when `P ∈ E[2]`). -/
theorem principal_genericX_sub {α β : F} (hns : W.toAffine.Nonsingular α β) :
    TauCeti.Divisor.principal W.toAffine.isFunctionField
        (Units.mk0 (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α)
          (genericX_sub_ne_zero W α)) =
      WeilDivisor.ofPoint (ellipticPlace W (.some α β hns)) +
        WeilDivisor.ofPoint (ellipticPlace W (-Point.some α β hns)) -
        (2 : ℤ) • WeilDivisor.ofPoint (ellipticPlace W 0) := by
  classical
  have hne0 := genericX_sub_ne_zero W α
  set P : W.toAffine.Point := .some α β hns
  set nP : W.toAffine.Point := -P
  have hnP_eq : nP = .some α (W.toAffine.negY α β) ((nonsingular_neg ..).mpr hns) := rfl
  have hother : ∀ Q : TauCeti.Place F W.toAffine.FunctionField,
      Q ≠ ellipticPlace W 0 → Q ≠ ellipticPlace W P → Q ≠ ellipticPlace W nP →
        Q.ord (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α) = 0 := by
    intro Q hQ0 hQP hQnP
    rcases TauCeti.Place.eq_infinity_or_existsUnique_eq_ofPrime Q with rfl | ⟨𝔭, rfl, -⟩
    · exact absurd (ellipticPlace_zero W).symm hQ0
    have hnonneg : 0 ≤ (TauCeti.Place.ofPrime F W.toAffine.FunctionField 𝔭).ord
        (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α) := by
      rw [← algebraMap_genericX_sub]
      exact TauCeti.Place.ord_ofPrime_algebraMap_nonneg F W.toAffine.FunctionField 𝔭 _
    by_contra hord0
    have hpos : 0 < (TauCeti.Place.ofPrime F W.toAffine.FunctionField 𝔭).ord
        (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.XClass W.toAffine α)) := by
      rw [algebraMap_genericX_sub]
      omega
    have hmem : CoordinateRing.XClass W.toAffine α ∈ 𝔭.asIdeal :=
      (TauCeti.Place.ord_ofPrime_algebraMap_pos_iff_mem F W.toAffine.FunctionField 𝔭
        (CoordinateRing.XClass_ne_zero α)).mp hpos
    have hmul : CoordinateRing.XYIdeal W.toAffine α (C (W.toAffine.negY α β)) *
        CoordinateRing.XYIdeal W.toAffine α (C β) ≤ 𝔭.asIdeal := by
      rw [CoordinateRing.XYIdeal_neg_mul hns, CoordinateRing.XIdeal, Ideal.span_le,
        Set.singleton_subset_iff]
      exact hmem
    rcases 𝔭.isPrime.mul_le.mp hmul with h1 | h2
    · apply hQnP
      rw [hnP_eq, ellipticPlace_some]
      congr 1
      refine IsDedekindDomain.HeightOneSpectrum.ext ?_
      rw [CoordinateRing.pointPlace_asIdeal]
      exact ((CoordinateRing.XYIdeal_isMaximal_of_equation
        ((nonsingular_neg ..).mpr hns).1).eq_of_le 𝔭.isPrime.ne_top h1).symm
    · apply hQP
      change _ = ellipticPlace W (.some α β hns)
      rw [ellipticPlace_some]
      congr 1
      refine IsDedekindDomain.HeightOneSpectrum.ext ?_
      rw [CoordinateRing.pointPlace_asIdeal]
      exact ((CoordinateRing.XYIdeal_isMaximal_of_equation hns.1).eq_of_le 𝔭.isPrime.ne_top h2).symm
  have hPpos : 1 ≤ (ellipticPlace W P).ord
      (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α) := by
    rw [← algebraMap_genericX_sub]
    change 1 ≤ (ellipticPlace W (.some α β hns)).ord _
    rw [ellipticPlace_some]
    exact (TauCeti.Place.ord_ofPrime_algebraMap_pos_iff_mem F W.toAffine.FunctionField
      (CoordinateRing.pointPlace hns.1) (CoordinateRing.XClass_ne_zero α)).mpr (by
        rw [CoordinateRing.pointPlace_asIdeal, CoordinateRing.XYIdeal]
        exact Ideal.subset_span (Set.mem_insert _ _))
  have hnPpos : 1 ≤ (ellipticPlace W nP).ord
      (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α) := by
    rw [← algebraMap_genericX_sub, hnP_eq, ellipticPlace_some]
    exact (TauCeti.Place.ord_ofPrime_algebraMap_pos_iff_mem F W.toAffine.FunctionField
      (CoordinateRing.pointPlace ((nonsingular_neg ..).mpr hns).1)
      (CoordinateRing.XClass_ne_zero α)).mpr (by
        rw [CoordinateRing.pointPlace_asIdeal, CoordinateRing.XYIdeal]
        exact Ideal.subset_span (Set.mem_insert _ _))
  let D := TauCeti.Divisor.principal W.toAffine.isFunctionField (Units.mk0 _ hne0)
  have hdeg0 : TauCeti.Divisor.degree D = 0 :=
    TauCeti.Divisor.degree_principal W.toAffine.isFunctionField _
  have hsupp : D.support ⊆ {ellipticPlace W 0, ellipticPlace W P, ellipticPlace W nP} := by
    intro Q hQ
    rw [TauCeti.Divisor.mem_support_principal_iff, Units.val_mk0] at hQ
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hQ (hother Q hnot.1 hnot.2.1 hnot.2.2)
  rw [TauCeti.Divisor.degree_eq_sum_support, Finset.sum_subset hsupp (fun Q _ hQ ↦ by
    rw [Finsupp.notMem_support_iff.mp hQ, zero_mul])] at hdeg0
  have h0P : ellipticPlace W 0 ≠ ellipticPlace W P :=
    (ellipticPlace_injective W).ne (Point.some_ne_zero hns).symm
  have h0nP : ellipticPlace W 0 ≠ ellipticPlace W nP := by
    rw [hnP_eq]
    exact (ellipticPlace_injective W).ne (Point.some_ne_zero _).symm
  by_cases h2 : W.toAffine.negY α β = β
  · have hnPP : nP = P := by
      rw [hnP_eq]
      simp only [P, h2]
    have hset : ({ellipticPlace W 0, ellipticPlace W P, ellipticPlace W nP} :
        Finset (TauCeti.Place F W.toAffine.FunctionField)) =
        {ellipticPlace W 0, ellipticPlace W P} := by
      rw [hnPP]
      ext Q
      simp
    rw [hset, Finset.sum_pair h0P] at hdeg0
    change (D.coeff (ellipticPlace W 0) * (ellipticPlace W 0).degree +
      D.coeff (ellipticPlace W P) * (ellipticPlace W P).degree) = 0 at hdeg0
    simp only [D, TauCeti.Divisor.coeff_principal, Units.val_mk0, ellipticPlace_degree,
      Nat.cast_one, mul_one, infinity_ord_genericX_sub] at hdeg0
    have hP2 : (ellipticPlace W P).ord
        (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α) = 2 := by omega
    ext Q
    rw [TauCeti.Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul]
    rcases eq_or_ne Q (ellipticPlace W 0) with rfl | hQ0
    · rw [infinity_ord_genericX_sub, WeilDivisor.coeff_ofPoint_of_ne h0P,
        WeilDivisor.coeff_ofPoint_of_ne h0nP, WeilDivisor.coeff_ofPoint_self]
      norm_num
    · rcases eq_or_ne Q (ellipticPlace W P) with rfl | hQP
      · rw [hP2, hnPP, WeilDivisor.coeff_ofPoint_self,
          WeilDivisor.coeff_ofPoint_of_ne h0P.symm]
        norm_num
      · have hQnP : Q ≠ ellipticPlace W nP := hnPP ▸ hQP
        rw [hother Q hQ0 hQP hQnP, WeilDivisor.coeff_ofPoint_of_ne hQP,
          WeilDivisor.coeff_ofPoint_of_ne hQnP, WeilDivisor.coeff_ofPoint_of_ne hQ0]
        norm_num
  · have hnPP : nP ≠ P := by
      intro heq
      rw [hnP_eq, Point.some.injEq] at heq
      exact h2 heq.2
    have hPnP : ellipticPlace W P ≠ ellipticPlace W nP := (ellipticPlace_injective W).ne hnPP.symm
    rw [Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h0P, h0nP⟩), Finset.sum_pair hPnP] at hdeg0
    change (D.coeff (ellipticPlace W 0) * (ellipticPlace W 0).degree +
      (D.coeff (ellipticPlace W P) * (ellipticPlace W P).degree +
      D.coeff (ellipticPlace W nP) * (ellipticPlace W nP).degree)) = 0 at hdeg0
    simp only [D, TauCeti.Divisor.coeff_principal, Units.val_mk0, ellipticPlace_degree,
      Nat.cast_one, mul_one, infinity_ord_genericX_sub] at hdeg0
    have hP1 : (ellipticPlace W P).ord
        (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α) = 1 := by omega
    have hnP1 : (ellipticPlace W nP).ord
        (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α) = 1 := by omega
    ext Q
    rw [TauCeti.Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul]
    rcases eq_or_ne Q (ellipticPlace W 0) with rfl | hQ0
    · rw [infinity_ord_genericX_sub, WeilDivisor.coeff_ofPoint_of_ne h0P,
        WeilDivisor.coeff_ofPoint_of_ne h0nP, WeilDivisor.coeff_ofPoint_self]
      norm_num
    · rcases eq_or_ne Q (ellipticPlace W P) with rfl | hQP
      · rw [hP1, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hPnP,
          WeilDivisor.coeff_ofPoint_of_ne h0P.symm]
        norm_num
      · rcases eq_or_ne Q (ellipticPlace W nP) with rfl | hQnP
        · rw [hnP1, WeilDivisor.coeff_ofPoint_of_ne hPnP.symm, WeilDivisor.coeff_ofPoint_self,
            WeilDivisor.coeff_ofPoint_of_ne h0nP.symm]
          norm_num
        · rw [hother Q hQ0 hQP hQnP, WeilDivisor.coeff_ofPoint_of_ne hQP,
            WeilDivisor.coeff_ofPoint_of_ne hQnP, WeilDivisor.coeff_ofPoint_of_ne hQ0]
          norm_num

/-- Order of `genericX - α` at `P = .some α β hns`: `2` if `P ∈ E[2]`, and `1` otherwise. -/
theorem ellipticPlace_ord_genericX_sub [DecidableEq F] {α β : F}
    (hns : W.toAffine.Nonsingular α β) :
    (ellipticPlace W (.some α β hns)).ord
        (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α) =
      if W.toAffine.negY α β = β then 2 else 1 := by
  have h := congrArg (fun D ↦ WeilDivisor.coeff D (ellipticPlace W (.some α β hns)))
    (principal_genericX_sub W hns)
  rw [TauCeti.Divisor.coeff_principal, Units.val_mk0] at h
  have h0P : ellipticPlace W (.some α β hns) ≠ ellipticPlace W 0 :=
    (ellipticPlace_injective W).ne (Point.some_ne_zero hns)
  have hneg : (-Point.some α β hns = Point.some α β hns) ↔ W.toAffine.negY α β = β := by
    simp [Point.neg_some]
  split_ifs with h2
  · have hnp : -Point.some α β hns = Point.some α β hns := hneg.mpr h2
    rw [h, hnp, WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne h0P]
    omega
  · have hnp : ellipticPlace W (.some α β hns) ≠ ellipticPlace W (-Point.some α β hns) :=
      (ellipticPlace_injective W).ne fun heq ↦ h2 (hneg.mp heq.symm)
    rw [h, WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hnp,
      WeilDivisor.coeff_ofPoint_of_ne h0P]
    omega

/-- Order of `genericX - α` at `-P` is `1` when `P ∉ E[2]`. -/
theorem ellipticPlace_neg_ord_genericX_sub {α β : F}
    (hns : W.toAffine.Nonsingular α β) (hnot2 : W.toAffine.negY α β ≠ β) :
    (ellipticPlace W (-Point.some α β hns)).ord
        (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α) = 1 := by
  have h := congrArg (fun D ↦ WeilDivisor.coeff D (ellipticPlace W (-Point.some α β hns)))
    (principal_genericX_sub W hns)
  rw [TauCeti.Divisor.coeff_principal, Units.val_mk0] at h
  have h0P : ellipticPlace W (-Point.some α β hns) ≠ ellipticPlace W 0 :=
    (ellipticPlace_injective W).ne (by simp [Point.neg_some, Point.some_ne_zero])
  have hnp : ellipticPlace W (-Point.some α β hns) ≠ ellipticPlace W (.some α β hns) :=
    (ellipticPlace_injective W).ne fun heq ↦ hnot2 (by
      have := congrArg Point.yCoord heq
      simpa [Point.neg_some] using this)
  rw [h, WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_ofPoint_of_ne hnp, WeilDivisor.coeff_ofPoint_self,
    WeilDivisor.coeff_ofPoint_of_ne h0P]
  omega

/-- Away from `P_∞`, `genericX - α` has nonnegative order. -/
theorem ord_genericX_sub_nonneg_of_ne {α : F}
    {Q : TauCeti.Place F W.toAffine.FunctionField} (hQ : Q ≠ ellipticPlace W 0) :
    0 ≤ Q.ord (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α) := by
  rw [← algebraMap_genericX_sub]
  exact ord_algebraMap_coordinateRing_nonneg W hQ _

/-- At a `2`-torsion point `P = (α, β)` (`negY α β = β`), `ord_P(y - β) = 1`. -/
theorem ellipticPlace_ord_genericY_sub_of_twoTorsion {α β : F}
    (hns : W.toAffine.Nonsingular α β) (h2 : W.toAffine.negY α β = β) :
    (ellipticPlace W (.some α β hns)).ord
        (W.toAffine.genericY - algebraMap F W.toAffine.FunctionField β) = 1 := by
  classical
  set P : W.toAffine.Point := .some α β hns
  set u := W.toAffine.genericY - algebraMap F W.toAffine.FunctionField β
  set t := W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α
  have hψ : 2 * β + W.a₁ * α + W.a₃ = 0 := by
    have := (WeierstrassCurve.Affine.evalEval_polynomialY_eq_zero_iff (W := W.toAffine)
      (x := α) (y := β)).mpr h2.symm
    simpa [evalEval_polynomialY] using this
  have hWX : W.toAffine.polynomialX.evalEval α β ≠ 0 := by
    refine hns.2.resolve_right (not_not.mpr ?_)
    simpa [evalEval_polynomialY] using hψ
  let q : F[X] := (X ^ 2 + C α * X + C (α ^ 2)) + C W.a₂ * (X + C α) +
    C (W.a₄ - W.a₁ * β)
  have hqα : q.eval α ≠ 0 := by
    intro h0
    apply hWX
    rw [evalEval_polynomialX]
    simp only [q, eval_add, eval_mul, eval_pow, eval_X, eval_C] at h0
    linear_combination -h0
  have heqG : W.toAffine.genericY ^ 2 +
      algebraMap F W.toAffine.FunctionField W.a₁ * W.toAffine.genericX * W.toAffine.genericY +
      algebraMap F W.toAffine.FunctionField W.a₃ * W.toAffine.genericY =
      W.toAffine.genericX ^ 3 +
      algebraMap F W.toAffine.FunctionField W.a₂ * W.toAffine.genericX ^ 2 +
      algebraMap F W.toAffine.FunctionField W.a₄ * W.toAffine.genericX +
      algebraMap F W.toAffine.FunctionField W.a₆ := by
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] using
      (equation_iff _ _).mp (equation_genericX_genericY W.toAffine)
  have heqP : β ^ 2 + W.a₁ * α * β + W.a₃ * β = α ^ 3 + W.a₂ * α ^ 2 + W.a₄ * α + W.a₆ :=
    (equation_iff _ _).mp hns.1
  have hid : u * (u + algebraMap F W.toAffine.FunctionField W.a₁ * t) =
      t * algebraMap F[X] W.toAffine.FunctionField q := by
    simp only [u, t, q, map_add, map_mul, map_pow, map_sub,
      ← W.toAffine.genericX_eq_algebraMap, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply F F[X] W.toAffine.FunctionField]
    have hψ' : algebraMap F W.toAffine.FunctionField (2 * β + W.a₁ * α + W.a₃) = 0 := by
      rw [hψ, map_zero]
    have heqP' := congrArg (algebraMap F W.toAffine.FunctionField) heqP
    simp only [map_add, map_mul, map_pow, map_ofNat] at heqP' hψ'
    linear_combination heqG - heqP' -
      (W.toAffine.genericY - algebraMap F W.toAffine.FunctionField β) * hψ'
  have h1 : 1 ≤ (ellipticPlace W P).ord u := by
    dsimp only [u]
    rw [← algebraMap_genericY_sub]
    refine one_le_ord_pointPlace_of_evalEval_eq_zero W hns
      (CoordinateRing.YClass_ne_zero (C β)) ?_
    simp
  have hq0 : (ellipticPlace W P).ord (algebraMap F[X] W.toAffine.FunctionField q) = 0 := by
    rw [algebraMap_polynomial_eq_mk_C]
    refine ord_pointPlace_of_evalEval_ne_zero W hns ?_
    simpa [evalEval_C] using hqα
  have ht2 : (ellipticPlace W P).ord t = 2 := by
    rw [ellipticPlace_ord_genericX_sub W hns]
    simp only [h2, ↓reduceIte]
  have hu0 : u ≠ 0 := genericY_sub_ne_zero W β
  have hqfn0 : algebraMap F[X] W.toAffine.FunctionField q ≠ 0 := by
    intro h0
    have hqmk := (map_eq_zero_iff _
      (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField)).mp
      ((algebraMap_polynomial_eq_mk_C W q).symm.trans h0)
    have hmem : CoordinateRing.mk W.toAffine (C q) ∈
        CoordinateRing.XYIdeal W.toAffine α (C β) := by
      rw [hqmk]
      exact Ideal.zero_mem _
    exact hqα (by simpa using (CoordinateRing.mk_mem_XYIdeal_iff hns.1 (C q)).mp hmem)
  have husum0 : u + algebraMap F W.toAffine.FunctionField W.a₁ * t ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hid
    exact mul_ne_zero (genericX_sub_ne_zero W α) hqfn0 hid.symm
  have hord_id : (ellipticPlace W P).ord u +
      (ellipticPlace W P).ord (u + algebraMap F W.toAffine.FunctionField W.a₁ * t) = 2 := by
    rw [← (ellipticPlace W P).ord_mul hu0 husum0, hid,
      (ellipticPlace W P).ord_mul (genericX_sub_ne_zero W α) hqfn0, ht2, hq0, add_zero]
  have hord_sum : min ((ellipticPlace W P).ord u)
      ((ellipticPlace W P).ord (algebraMap F W.toAffine.FunctionField W.a₁ * t)) ≤
      (ellipticPlace W P).ord (u + algebraMap F W.toAffine.FunctionField W.a₁ * t) :=
    (ellipticPlace W P).min_ord_le_ord_add husum0
  have hord_at : 2 ≤ (ellipticPlace W P).ord
      (algebraMap F W.toAffine.FunctionField W.a₁ * t) ∨ W.a₁ = 0 := by
    by_cases ha₁ : W.a₁ = 0
    · exact Or.inr ha₁
    · left
      rw [(ellipticPlace W P).ord_mul ((_root_.map_ne_zero _).mpr ha₁)
        (genericX_sub_ne_zero W α), TauCeti.Place.ord_algebraMap, zero_add, ht2]
  rcases hord_at with hat | ha₁
  · omega
  · rw [ha₁, map_zero, zero_mul, add_zero] at hord_id
    omega

end PlaceOrderHelpers

section TaylorSpecialization

variable {F : Type*} [Field F]

/-- In characteristic `2`, `-P = (α, β + a₁ α + a₃)`. -/
theorem negY_of_char_two [CharP F 2] (W : WeierstrassCurve F) (α β : F) :
    W.toAffine.negY α β = β + W.a₁ * α + W.a₃ := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  rw [WeierstrassCurve.Affine.negY]
  linear_combination (-β - W.a₁ * α - W.a₃) * h2

/-- Specialization of `tangentSlope` in characteristic `2` (`alg:R-R_single_char_2_3`). -/
theorem tangentSlope_of_char_two [CharP F 2] (W : WeierstrassCurve F) (α β' : F) :
    tangentSlope W α β' = (α ^ 2 + W.a₄ + W.a₁ * β') / (W.a₁ * α + W.a₃) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  rw [tangentSlope_def]
  congr 1
  · linear_combination (α ^ 2 + W.a₂ * α - β' * W.a₁) * h2
  · linear_combination β' * h2

/-- Specialization of `taylorExpandSeq` in characteristic `2` (`alg:R-R_single_char_2_3`). -/
theorem taylorExpandSeq_of_char_two [CharP F 2] (W : WeierstrassCurve F) (α β' : F) {j : ℕ}
    (hj : 2 ≤ j) :
    taylorExpandSeq W α β' j =
      ((if j = 2 then α + W.a₂ else if j = 3 then 1 else 0) +
          W.a₁ * taylorExpandSeq W α β' (j - 1) +
          ∑ i ∈ Finset.Ico 1 j,
            taylorExpandSeq W α β' i * taylorExpandSeq W α β' (j - i)) /
        (W.a₁ * α + W.a₃) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  rw [taylorExpandSeq_of_two_le W α β' hj]
  congr 1
  · split_ifs
    · linear_combination (α - W.a₁ * taylorExpandSeq W α β' (j - 1) -
        ∑ i ∈ Finset.Ico 1 j, taylorExpandSeq W α β' i * taylorExpandSeq W α β' (j - i)) * h2
    · linear_combination (-W.a₁ * taylorExpandSeq W α β' (j - 1) -
        ∑ i ∈ Finset.Ico 1 j, taylorExpandSeq W α β' i * taylorExpandSeq W α β' (j - i)) * h2
    · linear_combination (-W.a₁ * taylorExpandSeq W α β' (j - 1) -
        ∑ i ∈ Finset.Ico 1 j, taylorExpandSeq W α β' i * taylorExpandSeq W α β' (j - i)) * h2
  · linear_combination β' * h2

/-- For a short Weierstrass curve (`a₁ = a₃ = 0`), `-P = (α, -β)`. -/
theorem negY_of_shortWeierstrass (W : WeierstrassCurve F) (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)
    (α β : F) : W.toAffine.negY α β = -β := by
  rw [WeierstrassCurve.Affine.negY, ha₁, ha₃]
  ring

/-- Specialization of `tangentSlope` for short Weierstrass curves (`a₁ = a₂ = a₃ = 0`)
(`alg:R-R_single_char_2_3`). -/
theorem tangentSlope_of_shortWeierstrass (W : WeierstrassCurve F)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (α β' : F) :
    tangentSlope W α β' = (3 * α ^ 2 + W.a₄) / (2 * β') := by
  rw [tangentSlope_def, ha₁, ha₂, ha₃]
  ring_nf

/-- Specialization of `taylorExpandSeq` for short Weierstrass curves (`a₁ = a₂ = a₃ = 0`)
(`alg:R-R_single_char_2_3`). -/
theorem taylorExpandSeq_of_shortWeierstrass (W : WeierstrassCurve F)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (α β' : F) {j : ℕ} (hj : 2 ≤ j) :
    taylorExpandSeq W α β' j =
      ((if j = 2 then 3 * α else if j = 3 then 1 else 0) -
          ∑ i ∈ Finset.Ico 1 j,
            taylorExpandSeq W α β' i * taylorExpandSeq W α β' (j - i)) /
        (2 * β') := by
  rw [taylorExpandSeq_of_two_le W α β' hj, ha₁, ha₂, ha₃]
  simp [add_zero, zero_mul, sub_zero]

private lemma two_mul_negY_add_eq_sub (W : WeierstrassCurve F) (α β : F) :
    2 * W.toAffine.negY α β + W.a₁ * α + W.a₃ = W.toAffine.negY α β - β := by
  rw [WeierstrassCurve.Affine.negY]
  ring

private def taylorShiftPoly (W : WeierstrassCurve F) (α β' : F) (s : ℕ) : F[X] :=
  C β' + ∑ j ∈ Finset.Ico 1 s, C (taylorExpandSeq W α β' j) * X ^ j

private lemma singlePointNumeratorPoly_comp_X_add_C (W : WeierstrassCurve F) (α β' : F) (s : ℕ) :
    (singlePointNumeratorPoly W α β' s).comp (X + C α) = -taylorShiftPoly W α β' s := by
  rw [singlePointNumeratorPoly_def, taylorShiftPoly, sub_comp, neg_comp, C_comp, sum_comp]
  simp only [mul_comp, C_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
  ring

private lemma coeff_taylorShiftPoly_zero (W : WeierstrassCurve F) (α β' : F) (s : ℕ) :
    (taylorShiftPoly W α β' s).coeff 0 = β' := by
  have hsum : (∑ j ∈ Finset.Ico 1 s, C (taylorExpandSeq W α β' j) * X ^ j).coeff 0 =
      ∑ j ∈ Finset.Ico 1 s, (C (taylorExpandSeq W α β' j) * X ^ j).coeff 0 :=
    map_sum (Polynomial.lcoeff F 0) _ _
  rw [taylorShiftPoly, coeff_add, coeff_C_zero, hsum, Finset.sum_eq_zero, add_zero]
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  rw [coeff_C_mul_X_pow, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

private lemma coeff_taylorShiftPoly_of_one_le_lt (W : WeierstrassCurve F) (α β' : F) {s j : ℕ}
    (hj1 : 1 ≤ j) (hjs : j < s) :
    (taylorShiftPoly W α β' s).coeff j = taylorExpandSeq W α β' j := by
  have hsum : (∑ i ∈ Finset.Ico 1 s, C (taylorExpandSeq W α β' i) * X ^ i).coeff j =
      ∑ i ∈ Finset.Ico 1 s, (C (taylorExpandSeq W α β' i) * X ^ i).coeff j :=
    map_sum (Polynomial.lcoeff F j) _ _
  rw [taylorShiftPoly, coeff_add, coeff_C_of_ne_zero (by omega), zero_add, hsum,
    Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [coeff_C_mul_X_pow, ite_eq_right_of_eq_false _ _ (eq_false hij.symm)]
  · intro hnot
    exact absurd (Finset.mem_Ico.mpr ⟨hj1, hjs⟩) hnot

/-- Exact Taylor vanishing identity: for `P = (α, β)` with `P ∉ E[2]`, `(X - α)^s` divides the
curve norm `A_s(X)^2 - (a₁ X + a₃) A_s(X) - (X^3 + a₂ X^2 + a₄ X + a₆)` (`lem:R-R_single`,
`alg:R-R_single_char_2_3`). -/
theorem X_sub_C_pow_dvd_singlePointNumeratorPoly_sq_sub (W : WeierstrassCurve F)
    {α β : F} (heq : W.toAffine.Equation α β) (hnot2 : W.toAffine.negY α β ≠ β) (s : ℕ) :
    (X - C α) ^ s ∣
      (singlePointNumeratorPoly W α (W.toAffine.negY α β) s) ^ 2 -
        (C W.a₁ * X + C W.a₃) * singlePointNumeratorPoly W α (W.toAffine.negY α β) s -
        (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
  set β' := W.toAffine.negY α β
  have hden : 2 * β' + W.a₁ * α + W.a₃ ≠ 0 := by
    rw [two_mul_negY_add_eq_sub]
    exact sub_ne_zero.mpr hnot2
  have heq' : W.toAffine.Equation α β' := (equation_neg α β).mpr heq
  rw [equation_iff] at heq'
  change β' ^ 2 + W.a₁ * α * β' + W.a₃ * β' = α ^ 3 + W.a₂ * α ^ 2 + W.a₄ * α + W.a₆ at heq'
  set Q : F[X] :=
    (singlePointNumeratorPoly W α β' s) ^ 2 -
      (C W.a₁ * X + C W.a₃) * singlePointNumeratorPoly W α β' s -
      (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)
  set u : F[X] := taylorShiftPoly W α β' s
  have hQcomp : Q.comp (X + C α) =
      u ^ 2 + (C (W.a₁ * α + W.a₃) + C W.a₁ * X) * u -
        (C (α ^ 3 + W.a₂ * α ^ 2 + W.a₄ * α + W.a₆) +
          C (3 * α ^ 2 + 2 * W.a₂ * α + W.a₄) * X +
          C (3 * α + W.a₂) * X ^ 2 + X ^ 3) := by
    simp only [Q, sub_comp, pow_comp, mul_comp, add_comp, C_comp, X_comp,
      singlePointNumeratorPoly_comp_X_add_C, map_add, map_mul, map_pow, map_ofNat]
    ring
  have hdvdX : X ^ s ∣ Q.comp (X + C α) := by
    rw [X_pow_dvd_iff]
    intro j hjs
    rw [hQcomp, coeff_sub, coeff_add, coeff_add, coeff_add, coeff_add, sq, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hlin : ((C (W.a₁ * α + W.a₃) + C W.a₁ * X) * u).coeff j =
        (W.a₁ * α + W.a₃) * u.coeff j + (if j = 0 then 0 else W.a₁ * u.coeff (j - 1)) := by
      rw [add_mul, mul_assoc (C W.a₁) X u, coeff_add, coeff_C_mul, coeff_C_mul]
      rcases j with _ | j
      · simp
      · simp [coeff_X_mul]
    rw [hlin]
    rcases j with _ | j
    · have hu0 : u.coeff 0 = β' := coeff_taylorShiftPoly_zero W α β' s
      have hsum1 : ∑ i ∈ Finset.range 1, u.coeff i * u.coeff (0 - i) = β' ^ 2 := by
        simp [hu0, sq]
      have hX1 : (C (3 * α ^ 2 + 2 * W.a₂ * α + W.a₄) * X).coeff 0 = 0 := by simp
      have hX2 : (C (3 * α + W.a₂) * X ^ 2).coeff 0 = 0 := by
        rw [coeff_C_mul_X_pow]; simp
      have hX3 : (X ^ 3 : F[X]).coeff 0 = 0 := by rw [coeff_X_pow]; simp
      rw [hsum1, hu0, coeff_C_zero, hX1, hX2, hX3]
      simp only [↓reduceIte, add_zero]
      linear_combination heq'
    · rcases j with _ | j
      · have h0 : u.coeff 0 = β' := coeff_taylorShiftPoly_zero W α β' s
        have h1 : u.coeff 1 = tangentSlope W α β' := by
          rw [coeff_taylorShiftPoly_of_one_le_lt W α β' le_rfl hjs, taylorExpandSeq_one]
        have hmul1 : tangentSlope W α β' * (2 * β' + W.a₁ * α + W.a₃) =
            3 * α ^ 2 + 2 * W.a₂ * α + W.a₄ - W.a₁ * β' := by
          rw [tangentSlope_def]
          exact div_mul_cancel₀ _ hden
        have hsum2 : ∑ i ∈ Finset.range 2, u.coeff i * u.coeff (1 - i) =
            2 * β' * tangentSlope W α β' := by
          rw [Finset.sum_range_succ, Finset.sum_range_one, tsub_zero, tsub_self, h0, h1]
          ring
        have hC0 : (C (α ^ 3 + W.a₂ * α ^ 2 + W.a₄ * α + W.a₆)).coeff 1 = 0 :=
          coeff_C_of_ne_zero one_ne_zero
        have hCX : (C (3 * α ^ 2 + 2 * W.a₂ * α + W.a₄) * X).coeff 1 =
            3 * α ^ 2 + 2 * W.a₂ * α + W.a₄ := by rw [coeff_C_mul_X]; simp
        have hX2 : (C (3 * α + W.a₂) * X ^ 2).coeff 1 = 0 := by
          rw [coeff_C_mul_X_pow]; simp
        have hX3 : (X ^ 3 : F[X]).coeff 1 = 0 := by rw [coeff_X_pow]; simp
        rw [hsum2, h1, hC0, hCX, hX2, hX3]
        have h10 : (0 + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero 0
        simp only [h10, ↓reduceIte, Nat.add_sub_cancel, h0]
        linear_combination hmul1
      · set n := j + 2
        have hn2 : 2 ≤ n := by omega
        have hn0 : n ≠ 0 := by omega
        have hns : n < s := hjs
        have hsum_split :
            ∑ i ∈ Finset.range (n + 1), u.coeff i * u.coeff (n - i) =
              2 * β' * taylorExpandSeq W α β' n +
                ∑ i ∈ Finset.Ico 1 n,
                  taylorExpandSeq W α β' i * taylorExpandSeq W α β' (n - i) := by
          rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (by omega), tsub_self,
            tsub_zero, coeff_taylorShiftPoly_zero,
            coeff_taylorShiftPoly_of_one_le_lt W α β' (by omega) hns]
          have hIco : ∑ i ∈ Finset.Ico 1 n, u.coeff i * u.coeff (n - i) =
              ∑ i ∈ Finset.Ico 1 n,
                taylorExpandSeq W α β' i * taylorExpandSeq W α β' (n - i) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi1 := (Finset.mem_Ico.mp hi).1
            have hin := (Finset.mem_Ico.mp hi).2
            rw [coeff_taylorShiftPoly_of_one_le_lt W α β' hi1 (lt_trans hin hns),
              coeff_taylorShiftPoly_of_one_le_lt W α β' (by omega) (by omega)]
          rw [hIco]
          ring
        have hun : u.coeff n = taylorExpandSeq W α β' n :=
          coeff_taylorShiftPoly_of_one_le_lt W α β' (by omega) hns
        have hun1 : u.coeff (n - 1) = taylorExpandSeq W α β' (n - 1) :=
          coeff_taylorShiftPoly_of_one_le_lt W α β' (by omega) (by omega)
        have hrec := congrArg (· * (2 * β' + W.a₁ * α + W.a₃))
          (taylorExpandSeq_of_two_le W α β' hn2)
        rw [div_mul_cancel₀ _ hden] at hrec
        have hC0 : (C (α ^ 3 + W.a₂ * α ^ 2 + W.a₄ * α + W.a₆)).coeff n = 0 :=
          coeff_C_of_ne_zero hn0
        have hCX : (C (3 * α ^ 2 + 2 * W.a₂ * α + W.a₄) * X).coeff n = 0 := by
          rw [coeff_C_mul_X]
          simp [show n ≠ 1 by omega]
        have hX2 : (C (3 * α + W.a₂) * X ^ 2).coeff n = if n = 2 then 3 * α + W.a₂ else 0 := by
          rw [coeff_C_mul_X_pow]
        have hX3 : (X ^ 3 : F[X]).coeff n = if n = 3 then 1 else 0 := by
          rw [coeff_X_pow]
        rw [hsum_split, hun, hun1, hC0, hCX, hX2, hX3]
        simp only [hn0, ↓reduceIte]
        split_ifs at hrec ⊢ <;> first | omega | linear_combination hrec
  obtain ⟨R, hR⟩ := hdvdX
  refine ⟨R.comp (X - C α), ?_⟩
  have hback : Q = (Q.comp (X + C α)).comp (X - C α) := by
    rw [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  rw [hback, hR, mul_comp, pow_comp, X_comp]

end TaylorSpecialization

section SinglePointBasis

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

/-- Evaluation of `singlePointNumeratorPoly W α β' s` at `x = α` is `-β'`. -/
theorem singlePointNumeratorPoly_eval_self (α β' : F) (s : ℕ) :
    (singlePointNumeratorPoly W α β' s).eval α = -β' := by
  rw [singlePointNumeratorPoly_eval, sub_self]
  rw [Finset.sum_eq_zero, sub_zero]
  intro j hj
  have hj0 : j ≠ 0 := by
    have := (Finset.mem_Ico.mp hj).1
    omega
  simp [hj0]

/-- Degree bound: `singlePointNumeratorPoly W α β' s` is either `0` or has `natDegree < s`. -/
theorem singlePointNumeratorPoly_natDegree_lt (α β' : F) {s : ℕ} (hs : 2 ≤ s) :
    singlePointNumeratorPoly W α β' s = 0 ∨
      (singlePointNumeratorPoly W α β' s).natDegree < s := by
  by_cases h0 : singlePointNumeratorPoly W α β' s = 0
  · exact Or.inl h0
  · right
    rw [natDegree_lt_iff_degree_lt h0, singlePointNumeratorPoly_def]
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · rw [degree_neg]
      exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (by omega : 0 < s))
    · refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe s)).mpr fun j hj ↦ ?_
      have hjs : j < s := (Finset.mem_Ico.mp hj).2
      refine lt_of_le_of_lt (degree_mul_le _ _) ?_
      have h1 : (C (taylorExpandSeq W α β' j)).degree ≤ 0 := degree_C_le
      have h2 : ((X - C α) ^ j).degree ≤ (j : WithBot ℕ) := by
        rw [degree_pow]
        have : (X - C α).degree = 1 := degree_X_sub_C α
        rw [this]
        simp
      have : (C (taylorExpandSeq W α β' j)).degree + ((X - C α) ^ j).degree ≤ (j : WithBot ℕ) := by
        calc
          _ ≤ 0 + (j : WithBot ℕ) := add_le_add h1 h2
          _ = (j : WithBot ℕ) := zero_add _
      exact lt_of_le_of_lt this (WithBot.coe_lt_coe.mpr hjs)

/-- Every `singlePointBasisFn W α β s` (`s ≥ 2`) is nonzero. -/
theorem singlePointBasisFn_ne_zero [DecidableEq F] {α β : F} {s : ℕ} :
    singlePointBasisFn W α β s ≠ 0 := by
  by_cases h2 : W.toAffine.negY α β = β
  · by_cases hev : Even s
    · rw [singlePointBasisFn_of_twoTorsion_even W h2 hev]
      exact div_ne_zero one_ne_zero (pow_ne_zero _ (genericX_sub_ne_zero W α))
    · rw [singlePointBasisFn_of_twoTorsion_odd W h2 (Nat.not_even_iff_odd.mp hev)]
      exact div_ne_zero (genericY_sub_ne_zero W β) (pow_ne_zero _ (genericX_sub_ne_zero W α))
  · rw [singlePointBasisFn_of_not_twoTorsion W h2 s]
    exact div_ne_zero (genericY_add_algebraMap_ne_zero W _)
      (pow_ne_zero s (genericX_sub_ne_zero W α))

/-- Indexed basis family `{1, f_2, ..., f_k}` for `L(k • P)` (`lem:R-R_single`). -/
def singlePointBasisFamily [DecidableEq F] (α β : F) (k : ℕ) : Fin k → W.toAffine.FunctionField :=
  fun i ↦ if i.1 = 0 then 1 else singlePointBasisFn W α β (i.1 + 1)

/-- Definitional unfolding of `singlePointBasisFamily`. -/
theorem singlePointBasisFamily_def [DecidableEq F] (α β : F) (k : ℕ) :
    singlePointBasisFamily W α β k =
      fun i : Fin k ↦ if i.1 = 0 then 1 else singlePointBasisFn W α β (i.1 + 1) := by rfl

/-- Evaluation of `singlePointBasisFamily` at `0` (for `k ≥ 1`). -/
@[simp, grind =]
theorem singlePointBasisFamily_zero [DecidableEq F] (α β : F) {k : ℕ} [NeZero k] :
    singlePointBasisFamily W α β k 0 = 1 := by
  simp [singlePointBasisFamily_def]

/-- Evaluation of `singlePointBasisFamily` at `i ≥ 1`. -/
@[simp, grind =]
theorem singlePointBasisFamily_of_ne_zero [DecidableEq F] (α β : F) {k : ℕ} {i : Fin k}
    (hi : i.1 ≠ 0) :
    singlePointBasisFamily W α β k i = singlePointBasisFn W α β (i.1 + 1) := by
  simp [singlePointBasisFamily_def, hi]

/-- Set-union form of the range of `singlePointBasisFamily` matching `lem:R-R_single` Case 1. -/
theorem range_singlePointBasisFamily_eq [DecidableEq F] (α β : F) {k : ℕ} (hk : 1 ≤ k) :
    Set.range (singlePointBasisFamily W α β k) =
      insert (1 : W.toAffine.FunctionField) (singlePointBasisFn W α β '' Set.Icc 2 k) := by
  ext f
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.1 = 0
    · exact Or.inl (by simp [singlePointBasisFamily_def, hi])
    · refine Or.inr ⟨i.1 + 1, ⟨by omega, by omega⟩, ?_⟩
      rw [singlePointBasisFamily_of_ne_zero W α β hi]
  · rintro (rfl | ⟨r, ⟨hr2, hrk⟩, rfl⟩)
    · exact ⟨⟨0, hk⟩, by simp [singlePointBasisFamily_def]⟩
    · refine ⟨⟨r - 1, by omega⟩, ?_⟩
      have hr1 : (⟨r - 1, by omega⟩ : Fin k).1 ≠ 0 := by dsimp; omega
      rw [singlePointBasisFamily_of_ne_zero W α β hr1]
      congr 1
      dsimp
      omega

/-- Set-union form of `lem:R-R_single` Case 2 when `P ∈ E[2]`. -/
theorem singlePointBasis_twoTorsion_set_eq [DecidableEq F] {α β : F}
    (h2 : W.toAffine.negY α β = β) {k : ℕ} (hk : 1 ≤ k) :
    insert (1 : W.toAffine.FunctionField)
        ((fun s : ℕ ↦ 1 / (W.toAffine.genericX - algebraMap F _ α) ^ s) '' Set.Icc 1 (k / 2) ∪
         (fun s : ℕ ↦ (W.toAffine.genericY - algebraMap F _ β) /
           (W.toAffine.genericX - algebraMap F _ α) ^ s) '' Set.Icc 2 ((k + 1) / 2)) =
      Set.range (singlePointBasisFamily W α β k) := by
  rw [range_singlePointBasisFamily_eq W α β hk]
  ext f
  simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro (rfl | ⟨s, ⟨hs1, hsk⟩, rfl⟩ | ⟨s, ⟨hs2, hsk⟩, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨2 * s, ⟨by omega, by omega⟩, ?_⟩
      rw [singlePointBasisFn_of_twoTorsion_even W h2 (even_two_mul s), Nat.mul_div_right s two_pos]
    · refine Or.inr ⟨2 * s - 1, ⟨by omega, by omega⟩, ?_⟩
      have hodd : Odd (2 * s - 1) := ⟨s - 1, by omega⟩
      rw [singlePointBasisFn_of_twoTorsion_odd W h2 hodd]
      have hdiv : (2 * s - 1 + 1) / 2 = s := by omega
      rw [hdiv]
  · rintro (rfl | ⟨r, ⟨hr2, hrk⟩, rfl⟩)
    · exact Or.inl rfl
    · right
      by_cases hev : Even r
      · left
        refine ⟨r / 2, ⟨by omega, Nat.div_le_div_right hrk⟩, ?_⟩
        exact (singlePointBasisFn_of_twoTorsion_even W h2 hev).symm
      · right
        obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hev
        refine ⟨m + 1, ⟨by omega, ?_⟩, ?_⟩
        · have := Nat.div_le_div_right (c := 2) (by omega : 2 * m + 1 + 1 ≤ k + 1)
          omega
        · rw [singlePointBasisFn_of_twoTorsion_odd W h2 ⟨m, rfl⟩]
          have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
          rw [hdiv]

variable [W.IsElliptic]

private lemma singlePointNumerator_ord_neg_ge {α β : F} (hns : W.toAffine.Nonsingular α β)
    (hnot2 : W.toAffine.negY α β ≠ β) (s : ℕ) :
    (s : ℤ) ≤ (ellipticPlace W (-Point.some α β hns)).ord
      (W.toAffine.genericY + algebraMap F[X] W.toAffine.FunctionField
        (singlePointNumeratorPoly W α (W.toAffine.negY α β) s)) := by
  classical
  set β' := W.toAffine.negY α β
  set P : W.toAffine.Point := .some α β hns
  set nP : W.toAffine.Point := -P
  have hnP_ns : W.toAffine.Nonsingular α β' := (nonsingular_neg ..).mpr hns
  have hnP_eq : nP = .some α β' hnP_ns := rfl
  set A := singlePointNumeratorPoly W α β' s
  set num := W.toAffine.genericY + algebraMap F[X] W.toAffine.FunctionField A
  set conjNum := -W.toAffine.genericY -
    algebraMap F W.toAffine.FunctionField W.a₁ * W.toAffine.genericX -
    algebraMap F W.toAffine.FunctionField W.a₃ +
    algebraMap F[X] W.toAffine.FunctionField A
  have hnum0 : num ≠ 0 := genericY_add_algebraMap_ne_zero W A
  have hconj0 : conjNum ≠ 0 := by
    have hcoe : conjNum = algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        ((A - C W.a₁ * X - C W.a₃) • (1 : W.toAffine.CoordinateRing) +
          (-1 : F[X]) • CoordinateRing.mk W.toAffine Y) := by
      simp only [conjNum, map_add, map_sub, W.toAffine.algebraMap_smul_eq_mul, map_one, mul_one,
        map_neg, map_mul, ← genericY_def, ← W.toAffine.genericX_eq_algebraMap,
        ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply F F[X] W.toAffine.FunctionField]
      ring
    rw [hcoe]
    intro h0
    have h1 := (map_eq_zero_iff _
      (IsFractionRing.injective W.toAffine.CoordinateRing W.toAffine.FunctionField)).mp h0
    have ⟨_, hq⟩ := CoordinateRing.smul_basis_eq_zero h1
    norm_num at hq
  have hconj_ord : (ellipticPlace W nP).ord conjNum = 0 := by
    let yPoly : F[X][Y] := Y
    let conjPoly : F[X][Y] := -yPoly - C (C W.a₁ * X + C W.a₃) + C A
    have hcoe : conjNum = algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (CoordinateRing.mk W.toAffine conjPoly) := by
      dsimp only [conjNum, conjPoly, yPoly]
      rw [map_add, map_sub, map_neg, map_add, map_sub, map_neg, ← W.toAffine.genericY_def,
        ← algebraMap_polynomial_eq_mk_C, ← algebraMap_polynomial_eq_mk_C, map_add, map_mul,
        ← W.toAffine.genericX_eq_algebraMap, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply F F[X] W.toAffine.FunctionField,
        ← IsScalarTower.algebraMap_apply F F[X] W.toAffine.FunctionField]
      ring
    rw [hcoe, hnP_eq]
    refine ord_pointPlace_of_evalEval_ne_zero W hnP_ns ?_
    dsimp only [conjPoly, yPoly]
    simp only [evalEval_add, evalEval_sub, evalEval_neg, evalEval_X, evalEval_C,
      eval_add, eval_mul, eval_C, eval_X]
    rw [show A.eval α = -β' from singlePointNumeratorPoly_eval_self W α β' s]
    have hneq : -β' - (W.a₁ * α + W.a₃) + -β' = β - β' := by
      simp only [β', WeierstrassCurve.Affine.negY]
      ring
    rw [hneq]
    exact sub_ne_zero.mpr (Ne.symm hnot2)
  obtain ⟨q, hq⟩ := X_sub_C_pow_dvd_singlePointNumeratorPoly_sq_sub W hns.1 hnot2 s
  have hprod : num * conjNum =
      (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α) ^ s *
        algebraMap F[X] W.toAffine.FunctionField q := by
    have heqG := (equation_iff _ _).mp (equation_genericX_genericY W.toAffine)
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at heqG
    have hq' := congrArg (algebraMap F[X] W.toAffine.FunctionField) hq
    simp only [map_sub, map_mul, map_pow, map_add, ← W.toAffine.genericX_eq_algebraMap,
      ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply F F[X] W.toAffine.FunctionField] at hq'
    linear_combination hq' - heqG
  have hqnonneg : 0 ≤ (ellipticPlace W nP).ord (algebraMap F[X] W.toAffine.FunctionField q) := by
    rw [algebraMap_polynomial_eq_mk_C]
    exact ord_algebraMap_coordinateRing_nonneg W
      ((ellipticPlace_injective W).ne (hnP_eq ▸ Point.some_ne_zero hnP_ns)) _
  have hden_ne : (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α) ^ s ≠ 0 :=
    pow_ne_zero s (genericX_sub_ne_zero W α)
  have hqfn0 : algebraMap F[X] W.toAffine.FunctionField q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact mul_ne_zero hnum0 hconj0 hprod
  have hord_eq := congrArg (ellipticPlace W nP).ord hprod
  rw [(ellipticPlace W nP).ord_mul hnum0 hconj0, (ellipticPlace W nP).ord_mul hden_ne hqfn0,
    TauCeti.Place.ord_pow, hconj_ord, add_zero,
    ellipticPlace_neg_ord_genericX_sub W hns hnot2, mul_one] at hord_eq
  omega

/-- At `-P = (α, negY α β)` (when `P ∉ E[2]`), `y + A_s(x)` vanishes to order at least `s`
(`lem:R-R_single` Case 1). -/
theorem ellipticPlace_neg_ord_singlePointNumerator_ge {α β : F}
    (hns : W.toAffine.Nonsingular α β) (hnot2 : W.toAffine.negY α β ≠ β) (s : ℕ) :
    (s : ℤ) ≤ (ellipticPlace W (-Point.some α β hns)).ord
      (W.toAffine.genericY + algebraMap F[X] W.toAffine.FunctionField
        (singlePointNumeratorPoly W α (W.toAffine.negY α β) s)) :=
  singlePointNumerator_ord_neg_ge W hns hnot2 s

/-- At `P = (α, β)`, `singlePointBasisFn W α β s` (`s ≥ 2`) has exact order `-s`. -/
theorem ellipticPlace_ord_singlePointBasisFn_self [DecidableEq F] {α β : F}
    (hns : W.toAffine.Nonsingular α β) {s : ℕ} (hs : 2 ≤ s) :
    (ellipticPlace W (.some α β hns)).ord (singlePointBasisFn W α β s) = -(s : ℤ) := by
  set P : W.toAffine.Point := .some α β hns
  have ht0 := genericX_sub_ne_zero W α
  by_cases h2 : W.toAffine.negY α β = β
  · have htP : (ellipticPlace W P).ord
        (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α) = 2 := by
      rw [ellipticPlace_ord_genericX_sub W hns]
      simp only [h2, ↓reduceIte]
    by_cases hev : Even s
    · rw [singlePointBasisFn_of_twoTorsion_even W h2 hev,
        (ellipticPlace W P).ord_div one_ne_zero (pow_ne_zero _ ht0), TauCeti.Place.ord_one,
        TauCeti.Place.ord_pow, htP]
      obtain ⟨m, rfl⟩ := hev
      omega
    · have hodd : Odd s := Nat.not_even_iff_odd.mp hev
      rw [singlePointBasisFn_of_twoTorsion_odd W h2 hodd,
        (ellipticPlace W P).ord_div (genericY_sub_ne_zero W β) (pow_ne_zero _ ht0),
        ellipticPlace_ord_genericY_sub_of_twoTorsion W hns h2, TauCeti.Place.ord_pow, htP]
      obtain ⟨m, rfl⟩ := hodd
      omega
  · have htP : (ellipticPlace W P).ord
        (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α) = 1 := by
      rw [ellipticPlace_ord_genericX_sub W hns]
      simp only [h2, ↓reduceIte]
    set A := singlePointNumeratorPoly W α (W.toAffine.negY α β) s
    have hnum_ord : (ellipticPlace W P).ord
        (W.toAffine.genericY + algebraMap F[X] W.toAffine.FunctionField A) = 0 := by
      have hcoe : W.toAffine.genericY + algebraMap F[X] W.toAffine.FunctionField A =
          algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
            (CoordinateRing.mk W.toAffine (Y + C A)) := by
        rw [map_add, map_add, ← W.toAffine.genericY_def, algebraMap_polynomial_eq_mk_C]
      rw [hcoe]
      refine ord_pointPlace_of_evalEval_ne_zero W hns ?_
      rw [evalEval_add, evalEval_X, evalEval_C, singlePointNumeratorPoly_eval_self,
        ← sub_eq_add_neg]
      exact sub_ne_zero.mpr (Ne.symm h2)
    rw [singlePointBasisFn_of_not_twoTorsion W h2 s,
      (ellipticPlace W P).ord_div (genericY_add_algebraMap_ne_zero W A) (pow_ne_zero s ht0),
      hnum_ord, TauCeti.Place.ord_pow, htP]
    omega

/-- Away from `P`, `singlePointBasisFn W α β s` (`s ≥ 2`) has nonnegative order (no other poles).
-/
theorem ord_singlePointBasisFn_nonneg_of_ne [DecidableEq F] {α β : F}
    (hns : W.toAffine.Nonsingular α β) {s : ℕ} (hs : 2 ≤ s)
    {Q : TauCeti.Place F W.toAffine.FunctionField}
    (hQP : Q ≠ ellipticPlace W (.some α β hns)) :
    0 ≤ Q.ord (singlePointBasisFn W α β s) := by
  set P : W.toAffine.Point := .some α β hns
  have ht0 := genericX_sub_ne_zero W α
  have hQ_t : Q ≠ ellipticPlace W 0 → Q ≠ ellipticPlace W (-P) →
      Q.ord (W.toAffine.genericX - algebraMap F W.toAffine.FunctionField α) = 0 := by
    intro hQ0 hQnP
    have h := congrArg (fun D ↦ WeilDivisor.coeff D Q) (principal_genericX_sub W hns)
    rw [TauCeti.Divisor.coeff_principal, Units.val_mk0] at h
    rw [h, WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_of_ne hQP, WeilDivisor.coeff_ofPoint_of_ne hQnP,
      WeilDivisor.coeff_ofPoint_of_ne hQ0]
    ring
  by_cases h2 : W.toAffine.negY α β = β
  · have hnPP : -P = P := by
      simp only [P, Point.neg_some, h2]
    have hQnP : Q ≠ ellipticPlace W (-P) := by
      rw [hnPP]
      exact hQP
    by_cases hev : Even s
    · rw [singlePointBasisFn_of_twoTorsion_even W h2 hev,
        Q.ord_div one_ne_zero (pow_ne_zero _ ht0), TauCeti.Place.ord_one,
        TauCeti.Place.ord_pow, zero_sub]
      rcases eq_or_ne Q (ellipticPlace W 0) with rfl | hQ0
      · rw [infinity_ord_genericX_sub]
        have : (0 : ℤ) ≤ ↑(s / 2) := Int.natCast_nonneg _
        linarith
      · rw [hQ_t hQ0 hQnP]; simp
    · have hodd : Odd s := Nat.not_even_iff_odd.mp hev
      rw [singlePointBasisFn_of_twoTorsion_odd W h2 hodd,
        Q.ord_div (genericY_sub_ne_zero W β) (pow_ne_zero _ ht0),
        TauCeti.Place.ord_pow]
      rcases eq_or_ne Q (ellipticPlace W 0) with rfl | hQ0
      · rw [infinity_ord_genericY_sub, infinity_ord_genericX_sub]
        have hs3 : 3 ≤ s := by
          obtain ⟨m, rfl⟩ := hodd
          omega
        omega
      · rw [hQ_t hQ0 hQnP, mul_zero, sub_zero, ← algebraMap_genericY_sub]
        exact ord_algebraMap_coordinateRing_nonneg W hQ0 _
  · set A := singlePointNumeratorPoly W α (W.toAffine.negY α β) s
    rw [singlePointBasisFn_of_not_twoTorsion W h2 s,
      Q.ord_div (genericY_add_algebraMap_ne_zero W A) (pow_ne_zero s ht0),
      TauCeti.Place.ord_pow]
    rcases eq_or_ne Q (ellipticPlace W 0) with rfl | hQ0
    · rw [infinity_ord_genericX_sub]
      have hnum := infinity_ord_genericY_add_polynomial_ge W hs
        (singlePointNumeratorPoly_natDegree_lt W α (W.toAffine.negY α β) hs)
      dsimp only [A]
      omega
    · by_cases hQnP : Q = ellipticPlace W (-P)
      · rw [hQnP]
        dsimp only [P]
        rw [ellipticPlace_neg_ord_genericX_sub W hns h2, mul_one]
        have hnum := singlePointNumerator_ord_neg_ge W hns h2 s
        dsimp only [A]
        omega
      · have hQt0 := hQ_t hQ0 hQnP
        have hnum_nonneg : 0 ≤ Q.ord
            (W.toAffine.genericY + algebraMap F[X] W.toAffine.FunctionField A) := by
          have hcoe : W.toAffine.genericY + algebraMap F[X] W.toAffine.FunctionField A =
              algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
                (CoordinateRing.mk W.toAffine (Y + C A)) := by
            rw [map_add, map_add, ← W.toAffine.genericY_def, algebraMap_polynomial_eq_mk_C]
          rw [hcoe]
          exact ord_algebraMap_coordinateRing_nonneg W hQ0 _
        rw [hQt0, mul_zero, sub_zero]
        exact hnum_nonneg

/-- `singlePointBasisFn W α β r` lies in `L(k • P)` whenever `2 ≤ r ≤ k`. -/
theorem singlePointBasisFn_mem_riemannRochSpace [DecidableEq F] {α β : F}
    (hns : W.toAffine.Nonsingular α β) {r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) :
    singlePointBasisFn W α β r ∈
      TauCeti.riemannRochSpace
        ((k : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (.some α β hns))) := by
  rw [TauCeti.mem_riemannRochSpace_zsmul_ofPoint_iff (singlePointBasisFn_ne_zero W)]
  refine ⟨?_, fun Q hQ ↦ ord_singlePointBasisFn_nonneg_of_ne W hns hr hQ⟩
  rw [ellipticPlace_ord_singlePointBasisFn_self W hns hr]
  omega

/-- At `P_∞`, `rrDoublePoleFn W α β` (`s = 2`) has order `1` if `P ∉ E[2]` and `2` if `P ∈ E[2]`.
-/
theorem infinity_ord_rrDoublePoleFn [DecidableEq F] {α β : F} :
    (ellipticPlace W 0).ord (rrDoublePoleFn W α β) =
      if W.toAffine.negY α β = β then 2 else 1 := by
  rw [← singlePointBasisFn_two]
  have ht0 := genericX_sub_ne_zero W α
  split_ifs with h2
  · rw [singlePointBasisFn_of_twoTorsion_even W h2 even_two,
      (ellipticPlace W 0).ord_div one_ne_zero (pow_ne_zero _ ht0), TauCeti.Place.ord_one,
      TauCeti.Place.ord_pow, infinity_ord_genericX_sub]
    norm_num
  · rw [singlePointBasisFn_of_not_twoTorsion W h2 2,
      (ellipticPlace W 0).ord_div (genericY_add_algebraMap_ne_zero W _) (pow_ne_zero _ ht0),
      TauCeti.Place.ord_pow, infinity_ord_genericX_sub,
      infinity_ord_genericY_add_polynomial_of_natDegree_le_one W (by
        rcases singlePointNumeratorPoly_natDegree_lt W α (W.toAffine.negY α β) le_rfl with h | h
        · exact Or.inl h
        · exact Or.inr (by omega))]
    norm_num

theorem singlePointBasisFamily_mem_riemannRochSpace [DecidableEq F] {α β : F}
    (hns : W.toAffine.Nonsingular α β) {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    singlePointBasisFamily W α β k i ∈
      TauCeti.riemannRochSpace
        ((k : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (.some α β hns))) := by
  by_cases hi : i.1 = 0
  · simp only [singlePointBasisFamily_def, hi, ↓reduceIte]
    exact TauCeti.one_mem_riemannRochSpace_iff.mpr
      (zsmul_nonneg (WeilDivisor.ofPoint_nonneg _) (by positivity))
  · simp only [singlePointBasisFamily_def, hi, ↓reduceIte]
    exact singlePointBasisFn_mem_riemannRochSpace W hns (by omega) (by omega)

/-- The family `{1, f_2, ..., f_k}` is linearly independent over `F` (`lem:R-R_single`). -/
theorem linearIndependent_singlePointBasisFamily [DecidableEq F] {α β : F}
    (hns : W.toAffine.Nonsingular α β) (k : ℕ) :
    LinearIndependent F (singlePointBasisFamily W α β k) := by
  refine TauCeti.Place.linearIndependent_of_injective_ord (P := ellipticPlace W (.some α β hns))
    (fun i ↦ ?_) (fun i j h ↦ ?_)
  · by_cases hi : i.1 = 0
    · simp [singlePointBasisFamily_def, hi]
    · rw [singlePointBasisFamily_of_ne_zero W α β hi]
      exact singlePointBasisFn_ne_zero W
  · have hord (m : Fin k) : (ellipticPlace W (.some α β hns)).ord
        (singlePointBasisFamily W α β k m) = if m.1 = 0 then 0 else -((m.1 + 1 : ℕ) : ℤ) := by
      by_cases hm : m.1 = 0
      · simp [singlePointBasisFamily_def, hm]
      · simp only [hm, ↓reduceIte]
        rw [singlePointBasisFamily_of_ne_zero W α β hm,
          ellipticPlace_ord_singlePointBasisFn_self W hns (by omega)]
    dsimp only at h
    rw [hord i, hord j] at h
    ext
    split_ifs at h with hi hj <;> omega

/-- The family `{1, f_2, ..., f_k}` spans `L(k • P)` for `k ≥ 1` (`lem:R-R_single`). -/
theorem span_singlePointBasisFamily [DecidableEq F] {α β : F} (hns : W.toAffine.Nonsingular α β)
    {k : ℕ} (hk : 1 ≤ k) :
    Submodule.span F (Set.range (singlePointBasisFamily W α β k)) =
      TauCeti.riemannRochSpace
        ((k : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (.some α β hns))) := by
  set D := (k : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (.some α β hns))
  have hle : Submodule.span F (Set.range (singlePointBasisFamily W α β k)) ≤
      TauCeti.riemannRochSpace D :=
    Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact singlePointBasisFamily_mem_riemannRochSpace W hns hk i)
  have : FiniteDimensional F (TauCeti.riemannRochSpace D) :=
    TauCeti.finiteDimensional_riemannRochSpace W.toAffine.isFunctionField D
  have hdim : Module.finrank F (TauCeti.riemannRochSpace D) = k := by
    have hdeg : 0 < TauCeti.Divisor.degree D := by
      rw [TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint, ellipticPlace_degree]
      omega
    have h := TauCeti.Divisor.dim_eq_degree_of_genus_eq_one W.toAffine.isFunctionField
      W.toAffine.isIntegrallyClosedIn_functionField W.toAffine.genus_functionField hdeg
    rw [TauCeti.Divisor.dim_def, TauCeti.Divisor.degree_zsmul, TauCeti.Divisor.degree_ofPoint,
      ellipticPlace_degree] at h
    omega
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [finrank_span_eq_card (linearIndependent_singlePointBasisFamily W hns k),
    Fintype.card_fin, hdim]

/-- Bundled `Module.Basis` for `L(k • P)` (`k ≥ 1`) (`lem:R-R_single`). -/
def singlePointBasis [DecidableEq F] {α β : F} (hns : W.toAffine.Nonsingular α β) {k : ℕ}
    (hk : 1 ≤ k) :
    Module.Basis (Fin k) F
      (TauCeti.riemannRochSpace
        ((k : ℤ) • WeilDivisor.ofPoint (ellipticPlace W (.some α β hns)))) :=
  Module.Basis.mk
    (v := fun i ↦ ⟨singlePointBasisFamily W α β k i,
      singlePointBasisFamily_mem_riemannRochSpace W hns hk i⟩)
    (LinearIndependent.of_comp (TauCeti.riemannRochSpace _).subtype
      (linearIndependent_singlePointBasisFamily W hns k))
    (by
      intro x _
      have hx : (x : W.toAffine.FunctionField) ∈
          Submodule.span F (Set.range (singlePointBasisFamily W α β k)) := by
        rw [span_singlePointBasisFamily W hns hk]
        exact x.2
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
      obtain ⟨c, hc⟩ := hx
      rw [Finsupp.mem_span_range_iff_exists_finsupp]
      refine ⟨c, Subtype.ext ?_⟩
      simpa [Finsupp.sum, SetLike.val_smul] using hc)

end SinglePointBasis

section InfinityMonomialBasis

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

/-- Monomial `x^i y^j` in `W.toAffine.FunctionField` (`alg:McEliece_keygen` Step 3). -/
def infinityMonomial (p : ℕ × Fin 2) : W.toAffine.FunctionField :=
  W.toAffine.genericX ^ p.1 * W.toAffine.genericY ^ (p.2 : ℕ)

/-- Definitional unfolding of `infinityMonomial`. -/
theorem infinityMonomial_def (p : ℕ × Fin 2) :
    infinityMonomial W p = W.toAffine.genericX ^ p.1 * W.toAffine.genericY ^ (p.2 : ℕ) := by rfl

/-- Finite index set `{(i, j) | 2i + 3j ≤ k, j < 2}` for `L(k • P_∞)`. -/
def infinityBasisFinset (k : ℕ) : Finset (ℕ × Fin 2) :=
  (Finset.range (k / 2 + 1) ×ˢ Finset.univ).filter fun p ↦ 2 * p.1 + 3 * (p.2 : ℕ) ≤ k

theorem mem_infinityBasisFinset_iff (k : ℕ) (p : ℕ × Fin 2) :
    p ∈ infinityBasisFinset k ↔ 2 * p.1 + 3 * (p.2 : ℕ) ≤ k := by
  simp only [infinityBasisFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_univ, and_true, and_iff_right_iff_imp]
  intro hp
  omega

private lemma infinityMonomial_ne_zero (p : ℕ × Fin 2) :
    infinityMonomial W p ≠ 0 := by
  rw [infinityMonomial_def]
  have hx0 : W.toAffine.genericX ≠ 0 := fun h0 ↦
    W.toAffine.transcendental_genericX (h0 ▸ isAlgebraic_zero)
  exact mul_ne_zero (pow_ne_zero _ hx0) (pow_ne_zero _ W.toAffine.genericY_ne_zero)

variable [W.IsElliptic]

private lemma infinityMonomial_mem_riemannRochSpace {k : ℕ} {p : ℕ × Fin 2}
    (hp : 2 * p.1 + 3 * (p.2 : ℕ) ≤ k) :
    infinityMonomial W p ∈
      TauCeti.riemannRochSpace ((k : ℤ) • WeilDivisor.ofPoint (ellipticPlace W 0)) := by
  rw [ellipticPlace_zero, W.toAffine.mem_riemannRochSpace_natCast_zsmul_ofPoint_infinity_iff]
  rcases p with ⟨i, ⟨j, hj⟩⟩
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · have hp0 : 2 * i ≤ k := by simpa using hp
    refine ⟨X ^ i, 0, by simpa using hp0, Or.inl rfl, ?_⟩
    rw [infinityMonomial_def, map_zero, zero_mul, add_zero, map_pow,
      ← W.toAffine.genericX_eq_algebraMap]
    simp
  · have hp1 : 2 * i + 3 ≤ k := by simpa using hp
    refine ⟨0, X ^ i, by simp, Or.inr (by simpa using hp1), ?_⟩
    rw [infinityMonomial_def, map_zero, zero_add, map_pow,
      ← W.toAffine.genericX_eq_algebraMap, ← W.toAffine.genericY_def]
    simp

private lemma infinity_ord_infinityMonomial (p : ℕ × Fin 2) :
    (ellipticPlace W 0).ord (infinityMonomial W p) = -(2 * (p.1 : ℤ) + 3 * (p.2 : ℤ)) := by
  have hx0 : W.toAffine.genericX ≠ 0 := fun h0 ↦
    W.toAffine.transcendental_genericX (h0 ▸ isAlgebraic_zero)
  have hx : (ellipticPlace W 0).ord W.toAffine.genericX = -2 := by
    simpa using infinity_ord_genericX_sub W 0
  rw [infinityMonomial_def, (ellipticPlace W 0).ord_mul (pow_ne_zero _ hx0)
    (pow_ne_zero _ W.toAffine.genericY_ne_zero), TauCeti.Place.ord_pow, TauCeti.Place.ord_pow,
    hx, infinity_ord_genericY]
  ring

/-- The monomials `{x^i y^j | 2i + 3j ≤ k, j < 2}` are linearly independent over `F`
(`alg:McEliece_keygen` Step 3). -/
theorem linearIndependent_infinityMonomial (k : ℕ) :
    LinearIndependent F fun p : infinityBasisFinset k ↦ infinityMonomial W p.1 := by
  refine TauCeti.Place.linearIndependent_of_injective_ord (P := ellipticPlace W 0)
    (fun p ↦ infinityMonomial_ne_zero W p.1) (fun p q h ↦ ?_)
  dsimp only at h
  rw [infinity_ord_infinityMonomial, infinity_ord_infinityMonomial] at h
  have hwt : 2 * p.1.1 + 3 * (p.1.2 : ℕ) = 2 * q.1.1 + 3 * (q.1.2 : ℕ) := by omega
  have hj : (p.1.2 : ℕ) = q.1.2 := by omega
  have hi : p.1.1 = q.1.1 := by omega
  exact Subtype.ext (Prod.ext hi (Fin.ext hj))

/-- The monomials `{x^i y^j | 2i + 3j ≤ k, j < 2}` span `L(k • P_∞)` (`alg:McEliece_keygen`
Step 3). -/
theorem span_infinityMonomial (k : ℕ) :
    Submodule.span F (Set.range fun p : infinityBasisFinset k ↦ infinityMonomial W p.1) =
      TauCeti.riemannRochSpace ((k : ℤ) • WeilDivisor.ofPoint (ellipticPlace W 0)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun f hf ↦ ?_
  · rintro _ ⟨p, rfl⟩
    exact infinityMonomial_mem_riemannRochSpace W ((mem_infinityBasisFinset_iff k p.1).mp p.2)
  · rw [ellipticPlace_zero,
      W.toAffine.mem_riemannRochSpace_natCast_zsmul_ofPoint_infinity_iff] at hf
    obtain ⟨p, q, hp, hq, rfl⟩ := hf
    have hp_mem : algebraMap F[X] W.toAffine.FunctionField p ∈
        Submodule.span F (Set.range fun r : infinityBasisFinset k ↦ infinityMonomial W r.1) := by
      rw [W.toAffine.algebraMap_eq_aeval_genericX, aeval_eq_sum_range]
      refine Submodule.sum_mem _ fun i hi ↦ ?_
      have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hwt : (i, (0 : Fin 2)) ∈ infinityBasisFinset k :=
        (mem_infinityBasisFinset_iff k (i, 0)).mpr (by simp; omega)
      have hx : infinityMonomial W (i, (0 : Fin 2)) ∈
          Submodule.span F (Set.range fun r : infinityBasisFinset k ↦ infinityMonomial W r.1) :=
        Submodule.subset_span ⟨⟨(i, 0), hwt⟩, rfl⟩
      simpa [infinityMonomial_def, Algebra.smul_def] using Submodule.smul_mem _ (p.coeff i) hx
    have hq_mem : algebraMap F[X] W.toAffine.FunctionField q *
        algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
          (CoordinateRing.mk W.toAffine Y) ∈
        Submodule.span F (Set.range fun r : infinityBasisFinset k ↦ infinityMonomial W r.1) := by
      rcases hq with rfl | hqd
      · simp
      · rw [W.toAffine.algebraMap_eq_aeval_genericX, aeval_eq_sum_range, Finset.sum_mul,
          ← W.toAffine.genericY_def]
        refine Submodule.sum_mem _ fun i hi ↦ ?_
        have hi_le : i ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hwt : (i, (1 : Fin 2)) ∈ infinityBasisFinset k :=
          (mem_infinityBasisFinset_iff k (i, 1)).mpr (by simp; omega)
        have hmon : (q.coeff i • W.toAffine.genericX ^ i) * W.toAffine.genericY =
            q.coeff i • infinityMonomial W (i, (1 : Fin 2)) := by
          simp [infinityMonomial_def, Algebra.smul_def, mul_assoc]
        rw [hmon]
        exact Submodule.smul_mem _ (q.coeff i) (Submodule.subset_span ⟨⟨(i, 1), hwt⟩, rfl⟩)
    exact Submodule.add_mem _ hp_mem hq_mem

/-- Bundled `Module.Basis` of monomials `{x^i y^j | 2i + 3j ≤ k, j < 2}` for `L(k • P_∞)`. -/
def infinityBasis (k : ℕ) :
    Module.Basis (infinityBasisFinset k) F
      (TauCeti.riemannRochSpace ((k : ℤ) • WeilDivisor.ofPoint (ellipticPlace W 0))) :=
  Module.Basis.mk
    (v := fun p ↦ ⟨infinityMonomial W p.1,
      infinityMonomial_mem_riemannRochSpace W ((mem_infinityBasisFinset_iff k p.1).mp p.2)⟩)
    (LinearIndependent.of_comp (TauCeti.riemannRochSpace _).subtype
      (linearIndependent_infinityMonomial W k))
    (by
      intro x _
      have hx : (x : W.toAffine.FunctionField) ∈
          Submodule.span F (Set.range fun p : infinityBasisFinset k ↦ infinityMonomial W p.1) := by
        rw [span_infinityMonomial W k]
        exact x.2
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
      obtain ⟨c, hc⟩ := hx
      rw [Finsupp.mem_span_range_iff_exists_finsupp]
      refine ⟨c, Subtype.ext ?_⟩
      simpa [Finsupp.sum, SetLike.val_smul] using hc)

/-- Set-image form of the `L(k • P_∞)` monomial basis (`alg:McEliece_keygen` Step 3). -/
theorem span_infinityMonomial_set (k : ℕ) :
    Submodule.span F
        {W.toAffine.genericX ^ i * W.toAffine.genericY ^ j |
          (i : ℕ) (j : ℕ) (_ : j < 2) (_ : 2 * i + 3 * j ≤ k)} =
      TauCeti.riemannRochSpace ((k : ℤ) • WeilDivisor.ofPoint (ellipticPlace W 0)) := by
  rw [← span_infinityMonomial W k]
  congr 1
  ext f
  simp only [Set.mem_range, Subtype.exists, mem_infinityBasisFinset_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, j, hj, hwt, rfl⟩
    exact ⟨(i, ⟨j, hj⟩), hwt, rfl⟩
  · rintro ⟨⟨i, j⟩, hwt, rfl⟩
    exact ⟨i, j, j.2, hwt, rfl⟩

end InfinityMonomialBasis

end Papers.arxiv_2609_17732

end
