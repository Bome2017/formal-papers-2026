module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelica Babei, Ujjawal Shah, Malick Kebe,
   "How Twist Class Redundancy Drives the Prediction of Traces of Frobenius of Elliptic Curves",
   arXiv:2605.14288, https://arxiv.org/abs/2605.14288. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Conductor
public import TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import PaperLib.AlgebraicGeometry.EllipticCurve.QuadraticTwistTrace
import PaperLib.NumberTheory.ModularityLifting.EllipticModularityCorollaries
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Lift
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InfinityPlace.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.LocalPolynomial
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AlmostEverywhere

/-!
# Elliptic Curve Twists, Frobenius Traces, Isogeny Classes, and Twist Hashes

This module formalizes under standard Lean axioms the elliptic-curve arithmetic preliminaries
underlying quadratic twist class redundancy for Frobenius trace prediction over $\mathbb{Q}$. All
constructions and proofs are built directly on `WeierstrassCurve ℚ`, `WeierstrassCurve ℤ`, and
`TauCeti.Isogeny` without auxiliary axioms.

## Main declarations

- **Short Weierstrass models, conductor norms, good reduction, and Frobenius traces**:
  - `Papers.arxiv_2605_14288.ratShortCurve`: the rational short Weierstrass curve
    $y^2 = x^3 + A x + B$, with `ratShortCurve_equation_iff`, `ratShortCurve_Δ`,
    `isElliptic_ratShortCurve_iff`, and `isElliptic_ratShortCurve_iff_four_pow_add_ne_zero`.
  - `Papers.arxiv_2605_14288.curveConductorNorm`: the integer conductor norm
    $N(E) = \mathrm{absNorm}(\mathfrak{N}_E)$ of an elliptic curve $E/\mathbb{Q}$, evaluated on
    the benchmark curves `11.a2` and `37.a1` (`curveConductorNorm_curve11a2`,
    `curveConductorNorm_curve37a1`, `curveConductorNorm_curve11a2_and_curve37a1_lt`).
  - `Papers.arxiv_2605_14288.frobeniusTraceAt`: the $p$-th $L$-series coefficient $a_p(E)$ of
    $E/\mathbb{Q}$, identified with the minimal-model reduction trace
    (`frobeniusTraceAt_primesEquiv_eq`), proved invariant under rational variable changes
    (`frobeniusTraceAt_eq_of_exists_variableChange`), and evaluated on integral good-reduction
    models via point counts over $\mathbb{F}_p$ (`frobeniusTraceAt_baseChange_eq_frobeniusTrace`,
    `frobeniusTraceAt_baseChange_eq_card_point`, `frobeniusTraceAt_baseChange_sq_le_four_mul`).
  - `Papers.arxiv_2605_14288.finite_badReductionPlaces`: cofiniteness of good reduction across
    all height-one places of $\mathcal{O}_{\mathbb{Q}}$.
  - `Papers.arxiv_2605_14288.localEulerFactorComplex`: the complex local Euler factor
    $(1 - a_p(E) p^{-s} + p^{1 - 2s})^{-1}$ and its reciprocity identity with the evaluated local
    polynomial at primes of good reduction (`localEulerFactorComplex_eq_inv_eval_localPolynomial`,
    `localEulerFactorComplex_mul_eval_localPolynomial`).
- **Isogeny equivalence, $L$-function invariance, and distinct $j$-invariants in an isogeny class**:
  - `Papers.arxiv_2605_14288.IsIsogenous`: existence of a pointed algebraic-group isogeny
    between rational Weierstrass curves, proved reflexive, symmetric, and transitive, and shown
    to preserve `LFunction` and `frobeniusTraceAt` (`IsIsogenous.lFunction_eq`,
    `IsIsogenous.frobeniusTraceAt_eq`).
  - `Papers.arxiv_2605_14288.exists_isIsogenous_j_ne_and_not_baseChange_iso`: explicit witness
    pair of isogenous elliptic curves over $\mathbb{Q}$ ($y^2 = x^3 + 3x^2 + x$ and
    $y^2 = x^3 - 6x^2 + 5x$ connected by a degree-$2$ rational isogeny) with distinct
    $j$-invariants that remain non-isomorphic over $\mathbb{C}$.
- **Quadratic twists and Frobenius trace twist identities**:
  - `Papers.arxiv_2605_14288.quadraticTwistBy`: explicit quadratic twist $E^{(d)}$ of
    $E/\mathbb{Q}$ by $d \in \mathbb{Z}$, with short-Weierstrass scaling isomorphism
    (`exists_variableChange_quadraticTwistBy_ratShortCurve`), ellipticity, $j$-invariance,
    extension-splitting isomorphism (`exists_variableChange_quadraticTwistBy_baseChange_of_sq`),
    and compatibility with `WeierstrassCurve.quadraticTwist` over quadratic extensions
    (`exists_variableChange_quadraticTwist_eq_quadraticTwistBy`).
  - `Papers.arxiv_2605_14288.frobeniusTraceAt_quadraticTwistBy_eq_legendreSym_mul`,
    `Papers.arxiv_2605_14288.frobeniusTraceAt_quadraticTwistBy_eq_quadraticChar_mul`, and
    `Papers.arxiv_2605_14288.abs_frobeniusTraceAt_quadraticTwistBy_eq`: exact trace-twist
    multiplication by $(d / p)$ and equality of trace magnitudes at odd primes of good reduction
    not dividing $d$.
  - `Papers.arxiv_2605_14288.finite_primes_abs_frobeniusTraceAt_quadraticTwistBy_ne`: finiteness
    of the set of primes where $|a_p(E^{(d)})| \ne |a_p(E)|$ for any elliptic curve $E/\mathbb{Q}$
    and any $d \ne 0$.
- **Booker–Sijsling–Sutherland–Voight–Yasaki twist hash**:
  - `Papers.arxiv_2605_14288.twistHashModulus`, `twistHashPrimes`, `twistHashExp`,
    `twistHashCoeff`, and `twistHash`, together with the base-$P$ digit extraction formula for
    $\pi$ (`twistHash_pi_digit_mod`), invariance under isogenies (`IsIsogenous.twistHash_eq`) and
    isomorphisms (`twistHash_eq_of_exists_variableChange`), quadratic-twist invariance away from
    bad/ramified primes in $(2^{12}, 2^{13})$ (`twistHash_quadraticTwistBy_eq`), and intended-domain
    instantiations on `11.a2`, `37.a1`, and the twist of `11.a2` by $-3$
    (`intended_domain_curve11a2_twist_neg_three`).

## Source correspondence

- `twists.tex`:
  - Section 1 (`\label{sec:intro}`, lines 155–165): quadratic twist trace formula, trace-magnitude
    coincidence away from finitely many primes, and conductor bound $N(E) < 10^6$.
  - Section 2.1 (`\label{sec: prelim}`,
    lines 180–213): short Weierstrass equation, good/bad reduction and cofiniteness, conductor,
    local Euler factor, Frobenius trace and $\mathbb{F}_p$-point count, isogeny equivalence and
    $L$-function invariance, quadratic twists, and the twist hash modulo $P = 2^{61} - 1$.
  - Section 3 Remark (lines 373–374): $j$-invariance of quadratic twists contrasted with multiple
    $\mathbb{C}$-isomorphism classes inside a single rational isogeny class.
  - Section 4.2 (line 634): invariance of the twist hash across an isogeny class.

## Formalization Notes

None.
-/

public section

open Polynomial ValuativeRel

namespace Papers.arxiv_2605_14288

/-! ### 1. Short Weierstrass Models, Conductor Norms, Good Reduction, and Frobenius Traces -/

/-- The rational short Weierstrass curve $E : y^2 = x^3 + A x + B$ over $\mathbb{Q}$. -/
def ratShortCurve (A B : ℚ) : WeierstrassCurve ℚ :=
  WeierstrassCurve.shortCurve A B

/-- Definitional unfolding of `ratShortCurve` to `WeierstrassCurve.shortCurve`. -/
theorem ratShortCurve_def (A B : ℚ) :
    ratShortCurve A B = WeierstrassCurve.shortCurve A B := by
  rfl

/-- An affine point $(x, y) \in \mathbb{Q}^2$ lies on `ratShortCurve A B` if and only if
$y^2 = x^3 + A x + B$. -/
@[simp, grind =]
theorem ratShortCurve_equation_iff (A B x y : ℚ) :
    (ratShortCurve A B).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + A * x + B :=
  WeierstrassCurve.shortCurve_equation_iff A B x y

/-- The discriminant of `ratShortCurve A B` is $-16 (4 A^3 + 27 B^2)$. -/
@[simp, grind =]
theorem ratShortCurve_Δ (A B : ℚ) :
    (ratShortCurve A B).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
  rw [ratShortCurve_def, WeierstrassCurve.Δ_of_isShortNF, WeierstrassCurve.shortCurve_a₄,
    WeierstrassCurve.shortCurve_a₆]

/-- `ratShortCurve A B` is elliptic (nonsingular) if and only if
$-16 (4 A^3 + 27 B^2) \ne 0$. -/
theorem isElliptic_ratShortCurve_iff (A B : ℚ) :
    (ratShortCurve A B).IsElliptic ↔ -16 * (4 * A ^ 3 + 27 * B ^ 2) ≠ 0 := by
  rw [WeierstrassCurve.isElliptic_iff, ratShortCurve_Δ, isUnit_iff_ne_zero]

/-- `ratShortCurve A B` is elliptic if and only if $4 A^3 + 27 B^2 \ne 0$. -/
theorem isElliptic_ratShortCurve_iff_four_pow_add_ne_zero (A B : ℚ) :
    (ratShortCurve A B).IsElliptic ↔ 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
  rw [isElliptic_ratShortCurve_iff, mul_ne_zero_iff, and_iff_right (by norm_num : (-16 : ℚ) ≠ 0)]

/-- The integer conductor $N(E)$ of an elliptic curve $E/\mathbb{Q}$, defined as the absolute
norm of its algorithmic conductor ideal over $\mathbb{Z}$. -/
noncomputable def curveConductorNorm (E : WeierstrassCurve ℚ) [E.IsElliptic] : ℕ :=
  Ideal.absNorm (WeierstrassCurve.algorithmicConductor ℤ E)

/-- Definitional unfolding of `curveConductorNorm`. -/
theorem curveConductorNorm_def (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    curveConductorNorm E = Ideal.absNorm (WeierstrassCurve.algorithmicConductor ℤ E) := by
  rfl

/-- Isomorphic elliptic curves over $\mathbb{Q}$ have the same conductor norm. -/
theorem curveConductorNorm_smul (C : WeierstrassCurve.VariableChange ℚ)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    curveConductorNorm (C • E) = curveConductorNorm E := by
  rw [curveConductorNorm_def, curveConductorNorm_def, WeierstrassCurve.algorithmicConductor_smul]

/-- The benchmark elliptic curve `11.a2` ($y^2 + y = x^3 - x^2 - 10x - 20$) has conductor $11$. -/
@[simp, grind =]
theorem curveConductorNorm_curve11a2 :
    curveConductorNorm (TauCeti.WorkedExamples.curve11a2.baseChange ℚ) = 11 :=
  WeierstrassCurve.absNorm_algorithmicConductor_curve11a2

/-- The benchmark elliptic curve `37.a1` ($y^2 + y = x^3 - x$) has conductor $37$. -/
@[simp, grind =]
theorem curveConductorNorm_curve37a1 :
    curveConductorNorm (TauCeti.WorkedExamples.curve37a1.baseChange ℚ) = 37 :=
  WeierstrassCurve.absNorm_algorithmicConductor_curve37a1

/-- Both benchmark elliptic curves `11.a2` and `37.a1` lie inside the bounded-conductor regime
$N(E) < 10^6$. -/
theorem curveConductorNorm_curve11a2_and_curve37a1_lt :
    curveConductorNorm (TauCeti.WorkedExamples.curve11a2.baseChange ℚ) < 10 ^ 6 ∧
      curveConductorNorm (TauCeti.WorkedExamples.curve37a1.baseChange ℚ) < 10 ^ 6 := by
  rw [curveConductorNorm_curve11a2, curveConductorNorm_curve37a1]
  norm_num

/-- The $p$-th $L$-function coefficient $a_p(E) \in \mathbb{Z}$ of a rational Weierstrass curve
$E$, equal to the trace of arithmetic Frobenius at every prime $p$ of good reduction. -/
noncomputable def frobeniusTraceAt (E : WeierstrassCurve ℚ) (p : ℕ) : ℤ :=
  E.LFunction p

/-- Definitional unfolding of `frobeniusTraceAt`. -/
theorem frobeniusTraceAt_def (E : WeierstrassCurve ℚ) (p : ℕ) :
    frobeniusTraceAt E p = E.LFunction p := by
  rfl

/-- At `n = 1`, `frobeniusTraceAt E 1 = 1` by multiplicativity of the formal Dirichlet series. -/
@[simp, grind =]
theorem frobeniusTraceAt_one (E : WeierstrassCurve ℚ) :
    frobeniusTraceAt E 1 = 1 :=
  E.LFunction_apply_one

/-- At every height-one prime $v$ of $\mathcal{O}_{\mathbb{Q}}$, `frobeniusTraceAt` at the
corresponding rational prime $p$ equals the Frobenius trace of the reduction of a $v$-minimal
model of $E$. -/
theorem frobeniusTraceAt_primesEquiv_eq (E : WeierstrassCurve ℚ)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    frobeniusTraceAt E (Rat.HeightOneSpectrum.primesEquiv v) =
      (((E.baseChange (v.adicCompletion ℚ)).minimal 𝒪[v.adicCompletion ℚ]).reduction
        𝒪[v.adicCompletion ℚ]).frobeniusTrace :=
  E.LFunction_primesEquiv_eq_frobeniusTrace v

private noncomputable def residueFieldAdicCompletionRatEquiv
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    𝓀[v.adicCompletion ℚ] ≃+* ZMod (Rat.HeightOneSpectrum.primesEquiv v : ℕ) :=
  have : Fact (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).prop⟩
  (IsLocalRing.ResidueField.mapEquiv
    (v.integerEquivAdicCompletionIntegers (K := ℚ))).trans
    ((IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans
      PadicInt.residueField)

private lemma finite_residueField_adicCompletion_rat
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    Finite 𝓀[v.adicCompletion ℚ] :=
  have : Fact (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).prop⟩
  Finite.of_equiv (ZMod (Rat.HeightOneSpectrum.primesEquiv v : ℕ))
    (residueFieldAdicCompletionRatEquiv v).symm.toEquiv

private lemma natCard_residueField_adicCompletion_rat
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    Nat.card 𝓀[v.adicCompletion ℚ] = (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  rw [Nat.card_congr (residueFieldAdicCompletionRatEquiv v).toEquiv, Nat.card_zmod]

/-- **Isomorphism invariance of Frobenius traces**: if two elliptic Weierstrass curves over
$\mathbb{Q}$ are related by an admissible change of variables over $\mathbb{Q}$, their $L$-series
coefficients $a_p$ agree at every integer $p$. -/
theorem frobeniusTraceAt_eq_of_exists_variableChange {E₁ E₂ : WeierstrassCurve ℚ}
    [E₁.IsElliptic] (h : ∃ C : WeierstrassCurve.VariableChange ℚ, C • E₁ = E₂) (p : ℕ) :
    frobeniusTraceAt E₁ p = frobeniusTraceAt E₂ p := by
  obtain ⟨C, rfl⟩ := h
  have hφ : TauCeti.Isogeny E₁.toAffine (C • E₁).toAffine :=
    TauCeti.Isogeny.variableChangeIsogeny C rfl
  rw [frobeniusTraceAt_def, frobeniusTraceAt_def, hφ.LFunction_eq]

/-- Reducing an integral Weierstrass curve $W$ over $\mathbb{Z}$ modulo a prime $p \nmid \Delta(W)$
yields an elliptic curve over $\mathbb{F}_p = \mathrm{ZMod}\,p$. -/
theorem isElliptic_map_zmod_of_not_dvd_Δ (W : WeierstrassCurve ℤ) {p : ℕ} (hp : p.Prime)
    (hΔ : ¬ (p : ℤ) ∣ W.Δ) :
    (W.map (Int.castRingHom (ZMod p))).IsElliptic := by
  have : Fact p.Prime := ⟨hp⟩
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ, Int.coe_castRingHom,
    isUnit_iff_ne_zero, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hΔ

/-- **Integral good-reduction Frobenius trace formula**: for any integral Weierstrass curve $W$
over $\mathbb{Z}$ and any prime $p$ not dividing $\Delta(W)$, `frobeniusTraceAt (W.baseChange ℚ) p`
equals the Frobenius trace of the $\mathbb{F}_p$-reduction `W.map (Int.castRingHom (ZMod p))`. -/
theorem frobeniusTraceAt_baseChange_eq_frobeniusTrace (W : WeierstrassCurve ℤ) {p : ℕ}
    (hp : p.Prime) (hΔ : ¬ (p : ℤ) ∣ W.Δ) :
    have : Fact p.Prime := ⟨hp⟩
    frobeniusTraceAt (W.baseChange ℚ) p = (W.map (Int.castRingHom (ZMod p))).frobeniusTrace := by
  have : Fact p.Prime := ⟨hp⟩
  change frobeniusTraceAt (W.baseChange ℚ) p = (W.map (Int.castRingHom (ZMod p))).frobeniusTrace
  let q : Nat.Primes := ⟨p, hp⟩
  let v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) :=
    Rat.HeightOneSpectrum.primesEquiv.symm q
  have hv_eq : Rat.HeightOneSpectrum.primesEquiv v = q :=
    Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply q
  have hv_nat : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := congrArg Subtype.val hv_eq
  have : Fact (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).prop⟩
  have : Finite 𝓀[v.adicCompletion ℚ] := finite_residueField_adicCompletion_rat v
  have htr : frobeniusTraceAt (W.baseChange ℚ) p =
      ((((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).minimal
        𝒪[v.adicCompletion ℚ]).reduction 𝒪[v.adicCompletion ℚ]).frobeniusTrace := by
    rw [← hv_nat]
    exact frobeniusTraceAt_primesEquiv_eq (W.baseChange ℚ) v
  rw [htr]
  let K := v.adicCompletion ℚ
  let R := 𝒪[K]
  let W_R : WeierstrassCurve R := W.map (Int.castRingHom R)
  have hWR_bc : W_R.baseChange K = (W.baseChange ℚ).baseChange K := by
    simp only [W_R, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    congr 1
    exact RingHom.ext_int _ _
  let f_res : 𝓀[K] ≃+* ZMod (Rat.HeightOneSpectrum.primesEquiv v : ℕ) :=
    residueFieldAdicCompletionRatEquiv v
  let g_res : 𝓀[K] ≃+* ZMod p := f_res.trans (ZMod.ringEquivCongr hv_nat)
  have hres_int : (IsLocalRing.residue R).comp (Int.castRingHom R) =
      g_res.symm.toRingHom.comp (Int.castRingHom (ZMod p)) :=
    RingHom.ext_int _ _
  have hWR_unit : IsUnit W_R.Δ := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have hmap : IsLocalRing.residue R W_R.Δ =
        g_res.symm ((Int.castRingHom (ZMod p)) W.Δ) := by
      change IsLocalRing.residue R W_R.Δ =
        g_res.symm.toRingHom ((Int.castRingHom (ZMod p)) W.Δ)
      have hc := RingHom.congr_fun hres_int W.Δ
      simpa only [RingHom.comp_apply, W_R, WeierstrassCurve.map_Δ] using hc
    rw [hmap, map_ne_zero_iff _ g_res.symm.injective, Int.coe_castRingHom,
      Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hΔ
  have hmin_WR : WeierstrassCurve.IsMinimal R (W_R.baseChange K) :=
    WeierstrassCurve.isMinimal_baseChange_of_isUnit_Δ_or_isUnit_c₄ R W_R (Or.inl hWR_unit)
  have hEll_WR : (W_R.baseChange K).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact hWR_unit.map _
  obtain ⟨D, hD⟩ := (W_R.baseChange K).exists_smul_eq_minimal R
  obtain ⟨C_k, hCk⟩ := WeierstrassCurve.exists_smul_reduction_eq_of_isMinimal_smul R D hD
  have hred_eq : (((W.baseChange ℚ).baseChange K).minimal R).reduction R =
      C_k • (W_R.baseChange K).reduction R := by
    rw [← hWR_bc, ← hCk]
  rw [hred_eq, WeierstrassCurve.variableChange_frobeniusTrace]
  have hred_WR : (W_R.baseChange K).reduction R =
      (W.map (Int.castRingHom (ZMod p))).map g_res.symm.toRingHom := by
    rw [WeierstrassCurve.reduction, WeierstrassCurve.integralModel_baseChange_self,
      WeierstrassCurve.map_map, WeierstrassCurve.map_map, hres_int]
  rw [WeierstrassCurve.frobeniusTrace_def, WeierstrassCurve.frobeniusTrace_def,
    natCard_residueField_adicCompletion_rat v, hv_nat, Nat.card_zmod]
  congr 1
  rw [hred_WR, WeierstrassCurve.pointCount_def, WeierstrassCurve.pointCount_def]
  congr 2
  refine (Nat.card_congr ((g_res.symm.toEquiv.prodCongr g_res.symm.toEquiv).subtypeEquiv
    fun xy ↦ ?_)).symm
  change (W.map (Int.castRingHom (ZMod p))).toAffine.Equation xy.1 xy.2 ↔
    ((W.map (Int.castRingHom (ZMod p))).map g_res.symm.toRingHom).toAffine.Equation
      (g_res.symm xy.1) (g_res.symm xy.2)
  have heval_map : ∀ (q : (ZMod p)[X]),
      Polynomial.eval (g_res.symm xy.1) (q.map g_res.symm.toRingHom) =
        g_res.symm (Polynomial.eval xy.1 q) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add a b ha hb => simp only [Polynomial.map_add, Polynomial.eval_add, ha, hb, map_add]
    | monomial m a =>
      simp only [Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, map_pow]
      rfl
  have hev : Polynomial.evalEval (g_res.symm xy.1) (g_res.symm xy.2)
      ((W.map (Int.castRingHom (ZMod p))).toAffine.polynomial.map
        (Polynomial.mapRingHom g_res.symm.toRingHom)) =
      g_res.symm (Polynomial.evalEval xy.1 xy.2
        (W.map (Int.castRingHom (ZMod p))).toAffine.polynomial) := by
    induction (W.map (Int.castRingHom (ZMod p))).toAffine.polynomial using Polynomial.induction_on'
      with
    | add P Q hP hQ =>
      simp only [Polynomial.map_add, Polynomial.evalEval_add, hP, hQ, map_add]
    | monomial n c =>
      simp only [Polynomial.evalEval, Polynomial.map_monomial, Polynomial.coe_mapRingHom,
        Polynomial.eval_monomial, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        heval_map, map_mul, map_pow]
  rw [WeierstrassCurve.Affine.Equation, WeierstrassCurve.Affine.Equation]
  conv_rhs =>
    rw [show ((W.map (Int.castRingHom (ZMod p))).map g_res.symm.toRingHom).toAffine =
        (W.map (Int.castRingHom (ZMod p))).toAffine.map g_res.symm.toRingHom from rfl,
      WeierstrassCurve.Affine.map_polynomial]
  rw [hev, map_eq_zero_iff _ g_res.symm.injective]

/-- **Point-count formula for $a_p(E)$ at good reduction**: if $W$ is an integral Weierstrass
curve over $\mathbb{Z}$ and $p$ is a prime with $p \nmid \Delta(W)$, then
$a_p(W_{\mathbb{Q}}) = p + 1 - |W(\mathbb{F}_p)|$. -/
theorem frobeniusTraceAt_baseChange_eq_card_point (W : WeierstrassCurve ℤ) {p : ℕ}
    (hp : p.Prime) (hΔ : ¬ (p : ℤ) ∣ W.Δ) :
    frobeniusTraceAt (W.baseChange ℚ) p =
      (p : ℤ) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point := by
  have : Fact p.Prime := ⟨hp⟩
  have : (W.map (Int.castRingHom (ZMod p))).IsElliptic :=
    isElliptic_map_zmod_of_not_dvd_Δ W hp hΔ
  rw [frobeniusTraceAt_baseChange_eq_frobeniusTrace W hp hΔ,
    WeierstrassCurve.frobeniusTrace_eq_card_point, Nat.card_zmod]

/-- **Hasse bound for $a_p(E)$ at primes of good reduction**: for any integral Weierstrass model
$W$ over $\mathbb{Z}$ and prime $p \nmid \Delta(W)$, $a_p(W_{\mathbb{Q}})^2 \le 4 p$. -/
theorem frobeniusTraceAt_baseChange_sq_le_four_mul (W : WeierstrassCurve ℤ) {p : ℕ}
    (hp : p.Prime) (hΔ : ¬ (p : ℤ) ∣ W.Δ) :
    frobeniusTraceAt (W.baseChange ℚ) p ^ 2 ≤ 4 * (p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [frobeniusTraceAt_baseChange_eq_frobeniusTrace W hp hΔ]
  simpa [Nat.card_zmod] using (W.map (Int.castRingHom (ZMod p))).frobeniusTrace_sq_le_four_mul_card

/-- **Cofiniteness of good reduction**: every elliptic curve $E/\mathbb{Q}$ has good reduction at
all but finitely many height-one primes $v$ of $\mathcal{O}_{\mathbb{Q}}$. -/
theorem finite_badReductionPlaces (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) |
      ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
          𝒪[v.adicCompletion ℚ]).HasGoodReduction 𝒪[v.adicCompletion ℚ]}.Finite := by
  have hev := TauCeti.eventually_isElliptic_integralModel_adicCompletion
    (NumberField.RingOfIntegers ℚ) E
  refine (Filter.eventually_cofinite.mp hev).subset fun v hv ⟨hInt, hEll⟩ ↦ hv ?_
  have hbc_eq : E.baseChange (v.adicCompletion ℚ) =
      @WeierstrassCurve.baseChange ℚ _ E (v.adicCompletion ℚ) _
        (IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion
          (NumberField.RingOfIntegers ℚ) ℚ v) := by
    simp only [WeierstrassCurve.baseChange]
    congr 1
    exact RingHom.ext_rat _ _
  rw [hbc_eq]
  have hgood : (@WeierstrassCurve.baseChange ℚ _ E (v.adicCompletion ℚ) _
      (IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion
        (NumberField.RingOfIntegers ℚ) ℚ v)).HasGoodReduction 𝒪[v.adicCompletion ℚ] :=
    (WeierstrassCurve.hasGoodReduction_iff_isUnit_integralModel_Δ
      𝒪[v.adicCompletion ℚ] _).mpr
      ((WeierstrassCurve.isElliptic_iff _).mp hEll)
  exact hgood.hasGoodReduction_minimal 𝒪[v.adicCompletion ℚ]

/-- The complex local Euler factor $(1 - a_p(E) p^{-s} + p^{1 - 2s})^{-1}$ associated to $E$ at a
prime $p$ of good reduction and complex argument $s \in \mathbb{C}$. -/
noncomputable def localEulerFactorComplex (E : WeierstrassCurve ℚ) (p : ℕ) (s : ℂ) : ℂ :=
  (1 - (frobeniusTraceAt E p : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s))⁻¹

/-- Definitional unfolding of `localEulerFactorComplex`. -/
theorem localEulerFactorComplex_def (E : WeierstrassCurve ℚ) (p : ℕ) (s : ℂ) :
    localEulerFactorComplex E p s =
      (1 - (frobeniusTraceAt E p : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s))⁻¹ := by
  rfl

/-- At any place $v$ of good reduction with rational prime $p = \mathrm{primesEquiv}(v)$, the
complex local Euler factor `localEulerFactorComplex E p s` equals the reciprocal of the local
polynomial `(E.baseChange (v.adicCompletion ℚ)).localPolynomial 𝒪[v.adicCompletion ℚ]` evaluated
at $T = p^{-s}$. -/
theorem localEulerFactorComplex_eq_inv_eval_localPolynomial (E : WeierstrassCurve ℚ)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hgood : ((E.baseChange (v.adicCompletion ℚ)).minimal
      𝒪[v.adicCompletion ℚ]).HasGoodReduction 𝒪[v.adicCompletion ℚ])
    (s : ℂ) :
    let p : ℕ := Rat.HeightOneSpectrum.primesEquiv v
    localEulerFactorComplex E p s =
      (((E.baseChange (v.adicCompletion ℚ)).localPolynomial
        𝒪[v.adicCompletion ℚ]).map (Int.castRingHom ℂ) |>.eval ((p : ℂ) ^ (-s)))⁻¹ := by
  intro p
  have : Finite 𝓀[v.adicCompletion ℚ] := finite_residueField_adicCompletion_rat v
  have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv v).prop
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [localEulerFactorComplex_def,
    (E.baseChange (v.adicCompletion ℚ)).localPolynomial_eq_of_hasGoodReduction
      𝒪[v.adicCompletion ℚ] hgood,
    ← frobeniusTraceAt_primesEquiv_eq E v,
    natCard_residueField_adicCompletion_rat v]
  change (1 - (frobeniusTraceAt E p : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) ^ (1 - 2 * s))⁻¹ =
    (((1 - C (frobeniusTraceAt E p) * X + C (p : ℤ) * X ^ 2 : ℤ[X]).map
      (Int.castRingHom ℂ)).eval ((p : ℂ) ^ (-s)))⁻¹
  congr 1
  simp only [Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_one, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
    Polynomial.eval₂_pow, Int.coe_castRingHom, Int.cast_natCast]
  congr 1
  calc
    (p : ℂ) ^ (1 - 2 * s) = (p : ℂ) ^ ((1 : ℂ) + (-s + -s)) := by
      congr 1
      ring
    _ = (p : ℂ) ^ (1 : ℂ) * ((p : ℂ) ^ (-s) * (p : ℂ) ^ (-s)) := by
      rw [Complex.cpow_add _ _ hp_ne, Complex.cpow_add _ _ hp_ne]
    _ = (p : ℂ) * ((p : ℂ) ^ (-s)) ^ 2 := by
      rw [Complex.cpow_one, sq]

/-- Cleared-denominator reciprocity identity between `localEulerFactorComplex E p s` and the
evaluated local polynomial whenever the Euler denominator is nonzero. -/
theorem localEulerFactorComplex_mul_eval_localPolynomial (E : WeierstrassCurve ℚ)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hgood : ((E.baseChange (v.adicCompletion ℚ)).minimal
      𝒪[v.adicCompletion ℚ]).HasGoodReduction 𝒪[v.adicCompletion ℚ])
    (s : ℂ)
    (hne : (((E.baseChange (v.adicCompletion ℚ)).localPolynomial
      𝒪[v.adicCompletion ℚ]).map (Int.castRingHom ℂ)).eval
        (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℂ) ^ (-s)) ≠ 0) :
    localEulerFactorComplex E (Rat.HeightOneSpectrum.primesEquiv v) s *
      (((E.baseChange (v.adicCompletion ℚ)).localPolynomial
        𝒪[v.adicCompletion ℚ]).map (Int.castRingHom ℂ)).eval
          (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℂ) ^ (-s)) = 1 := by
  rw [localEulerFactorComplex_eq_inv_eval_localPolynomial E v hgood s]
  exact inv_mul_cancel₀ hne

/-! ### 2. Isogeny Equivalence, $L$-Function Invariance, and Non-Isomorphic Isogenous Curves -/

/-- Two Weierstrass curves $E_1, E_2$ over $\mathbb{Q}$ are isogenous if there exists a pointed
rational isogeny `TauCeti.Isogeny E₁.toAffine E₂.toAffine`. -/
def IsIsogenous (E₁ E₂ : WeierstrassCurve ℚ) : Prop :=
  Nonempty (TauCeti.Isogeny E₁.toAffine E₂.toAffine)

/-- Definitional unfolding of `IsIsogenous`. -/
theorem isIsogenous_def (E₁ E₂ : WeierstrassCurve ℚ) :
    IsIsogenous E₁ E₂ ↔ Nonempty (TauCeti.Isogeny E₁.toAffine E₂.toAffine) :=
  Iff.rfl

/-- `IsIsogenous` is reflexive via the identity isogeny. -/
@[refl]
theorem IsIsogenous.refl (E : WeierstrassCurve ℚ) : IsIsogenous E E :=
  ⟨TauCeti.Isogeny.id E.toAffine⟩

/-- `IsIsogenous` is symmetric on elliptic curves via the dual isogeny. -/
@[symm]
theorem IsIsogenous.symm {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (h : IsIsogenous E₁ E₂) : IsIsogenous E₂ E₁ := by
  obtain ⟨φ⟩ := h
  exact ⟨φ.dual⟩

/-- `IsIsogenous` is transitive via composition of isogenies. -/
@[trans]
theorem IsIsogenous.trans {E₁ E₂ E₃ : WeierstrassCurve ℚ}
    (h₁₂ : IsIsogenous E₁ E₂) (h₂₃ : IsIsogenous E₂ E₃) : IsIsogenous E₁ E₃ := by
  obtain ⟨φ⟩ := h₁₂
  obtain ⟨ψ⟩ := h₂₃
  exact ⟨ψ.comp φ⟩

/-- Any admissible change of variables over $\mathbb{Q}$ induces an isogeny of degree $1$. -/
theorem IsIsogenous.of_exists_variableChange {E₁ E₂ : WeierstrassCurve ℚ}
    (h : ∃ C : WeierstrassCurve.VariableChange ℚ, C • E₁ = E₂) : IsIsogenous E₁ E₂ := by
  obtain ⟨C, rfl⟩ := h
  exact ⟨TauCeti.Isogeny.variableChangeIsogeny C rfl⟩

/-- **Isogeny invariance of the formal $L$-function**: isogenous elliptic curves over $\mathbb{Q}$
have identical formal Dirichlet series `WeierstrassCurve.LFunction`. -/
theorem IsIsogenous.lFunction_eq {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (h : IsIsogenous E₁ E₂) : E₁.LFunction = E₂.LFunction := by
  obtain ⟨φ⟩ := h
  exact φ.LFunction_eq

/-- **Isogeny invariance of Frobenius traces**: isogenous elliptic curves over $\mathbb{Q}$ have
equal Frobenius traces $a_p(E_1) = a_p(E_2)$ for all $p \in \mathbb{N}$. -/
theorem IsIsogenous.frobeniusTraceAt_eq {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic]
    [E₂.IsElliptic] (h : IsIsogenous E₁ E₂) (p : ℕ) :
    frobeniusTraceAt E₁ p = frobeniusTraceAt E₂ p := by
  rw [frobeniusTraceAt_def, frobeniusTraceAt_def, h.lFunction_eq]

private def twoIsogenySource : WeierstrassCurve ℚ := ⟨0, 3, 0, 1, 0⟩

private def twoIsogenyTarget : WeierstrassCurve ℚ := ⟨0, -6, 0, 5, 0⟩

private lemma isElliptic_twoIsogenySource : twoIsogenySource.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  simp only [twoIsogenySource, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

private lemma isElliptic_twoIsogenyTarget : twoIsogenyTarget.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  simp only [twoIsogenyTarget, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

private noncomputable def twoIsogenyWitness :
    TauCeti.Isogeny twoIsogenySource.toAffine twoIsogenyTarget.toAffine := by
  let W₁ := twoIsogenySource.toAffine
  let W₂ := twoIsogenyTarget
  have : W₁.IsElliptic := isElliptic_twoIsogenySource
  let x := W₁.genericX
  let y := W₁.genericY
  have hx0 : x ≠ 0 := fun h0 ↦ by
    have hv : W₁.infinityPlace x = WithZero.exp 2 := W₁.infinityPlace_genericX
    rw [h0, map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  let X' : W₁.FunctionField := x + 3 + x⁻¹
  let Y' : W₁.FunctionField := y * (1 - x⁻¹ ^ 2)
  have hW1 : y ^ 2 = x ^ 3 + 3 * x ^ 2 + x := by
    have heq := (WeierstrassCurve.Affine.equation_iff _ _).mp W₁.equation_genericX_genericY
    change y ^ 2 + (twoIsogenySource.baseChange W₁.FunctionField).a₁ * x * y +
        (twoIsogenySource.baseChange W₁.FunctionField).a₃ * y =
      x ^ 3 + (twoIsogenySource.baseChange W₁.FunctionField).a₂ * x ^ 2 +
        (twoIsogenySource.baseChange W₁.FunctionField).a₄ * x +
        (twoIsogenySource.baseChange W₁.FunctionField).a₆ at heq
    simpa only [twoIsogenySource, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
      WeierstrassCurve.map_a₆, map_zero, map_one, map_ofNat, zero_mul, add_zero, one_mul] using heq
  have hEq : (W₂.baseChange W₁.FunctionField).toAffine.Equation X' Y' := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [W₂, twoIsogenyTarget, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
      WeierstrassCurve.map_a₆, map_zero, map_neg, map_ofNat]
    dsimp only [X', Y']
    have hmul : y ^ 2 * (1 - x⁻¹ ^ 2) ^ 2 =
        (x + 3 + x⁻¹) ^ 3 - 6 * (x + 3 + x⁻¹) ^ 2 + 5 * (x + 3 + x⁻¹) := by
      rw [hW1]
      field_simp [hx0]
      ring
    linear_combination hmul
  have hv_alg : ∀ c : ℚ, c ≠ 0 → W₁.infinityPlace (algebraMap ℚ W₁.FunctionField c) = 1 := by
    intro c hc
    refine le_antisymm (Valuation.IsTrivialOn.valuation_algebraMap_le_one W₁.infinityPlace c) ?_
    have hinv := Valuation.IsTrivialOn.valuation_algebraMap_le_one W₁.infinityPlace c⁻¹
    have hmul : W₁.infinityPlace (algebraMap ℚ W₁.FunctionField c) *
        W₁.infinityPlace (algebraMap ℚ W₁.FunctionField c⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    by_contra hlt
    push Not at hlt
    have hlt' : W₁.infinityPlace (algebraMap ℚ W₁.FunctionField c) *
        W₁.infinityPlace (algebraMap ℚ W₁.FunctionField c⁻¹) < 1 :=
      calc
        W₁.infinityPlace (algebraMap ℚ W₁.FunctionField c) *
            W₁.infinityPlace (algebraMap ℚ W₁.FunctionField c⁻¹)
          ≤ W₁.infinityPlace (algebraMap ℚ W₁.FunctionField c) * 1 :=
            mul_le_mul_of_nonneg_left hinv bot_le
        _ = W₁.infinityPlace (algebraMap ℚ W₁.FunctionField c) := mul_one _
        _ < 1 := hlt
    rw [hmul] at hlt'
    exact lt_irrefl 1 hlt'
  have hvX' : W₁.infinityPlace X' = WithZero.exp 2 := by
    have hvx : W₁.infinityPlace x = WithZero.exp 2 := W₁.infinityPlace_genericX
    have hv3 : W₁.infinityPlace (3 : W₁.FunctionField) ≤ 1 := by
      simpa using Valuation.IsTrivialOn.valuation_algebraMap_le_one W₁.infinityPlace (3 : ℚ)
    have hvinv : W₁.infinityPlace x⁻¹ = WithZero.exp (-2) := by
      rw [map_inv₀, hvx, ← WithZero.exp_neg]
    have hlt1 : W₁.infinityPlace (3 : W₁.FunctionField) < W₁.infinityPlace x :=
      hv3.trans_lt (by rw [hvx, ← WithZero.exp_zero, WithZero.exp_lt_exp]; decide)
    have hadd1 : W₁.infinityPlace (x + 3) = WithZero.exp 2 := by
      rw [Valuation.map_add_eq_of_lt_left _ hlt1, hvx]
    have hlt2 : W₁.infinityPlace x⁻¹ < W₁.infinityPlace (x + 3) := by
      rw [hvinv, hadd1, WithZero.exp_lt_exp]
      decide
    dsimp only [X']
    rw [Valuation.map_add_eq_of_lt_left _ hlt2, hadd1]
  have htrX' : Transcendental ℚ X' := by
    rintro ⟨p, hp0, hp⟩
    have hdeg_or : p.natDegree = 0 ∨ 1 ≤ p.natDegree := Nat.eq_zero_or_pos p.natDegree
    rcases hdeg_or with hdeg0 | hdeg_pos
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hp hp0
      simp only [Polynomial.aeval_C] at hp
      have hc0 : p.coeff 0 ≠ 0 := by simpa using hp0
      have hv_const : W₁.infinityPlace (algebraMap ℚ W₁.FunctionField (p.coeff 0)) = 1 :=
        hv_alg (p.coeff 0) hc0
      rw [hp, map_zero] at hv_const
      exact zero_ne_one hv_const
    · have hp_sum := Polynomial.aeval_eq_sum_range X' (p := p)
      have hlead_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
      have hv_lead : W₁.infinityPlace (algebraMap ℚ W₁.FunctionField p.leadingCoeff *
          X' ^ p.natDegree) = WithZero.exp (2 * (p.natDegree : ℤ)) := by
        rw [map_mul, hv_alg p.leadingCoeff hlead_ne,
          one_mul, map_pow, hvX', ← WithZero.exp_nsmul, nsmul_eq_mul, mul_comm]
      have hsplit : Polynomial.aeval X' p =
          (∑ i ∈ Finset.range p.natDegree, algebraMap ℚ W₁.FunctionField (p.coeff i) * X' ^ i) +
            algebraMap ℚ W₁.FunctionField p.leadingCoeff * X' ^ p.natDegree := by
        rw [hp_sum, Finset.sum_range_succ, Polynomial.coeff_natDegree]
        simp [Algebra.smul_def]
      have hv_low : W₁.infinityPlace
          (∑ i ∈ Finset.range p.natDegree, algebraMap ℚ W₁.FunctionField (p.coeff i) * X' ^ i) <
          W₁.infinityPlace (algebraMap ℚ W₁.FunctionField p.leadingCoeff * X' ^ p.natDegree) := by
        rw [hv_lead]
        refine (W₁.infinityPlace.map_sum_le
          (g := WithZero.exp (2 * ((p.natDegree - 1 : ℕ) : ℤ))) ?_).trans_lt ?_
        · intro i hi
          rw [Finset.mem_range] at hi
          rw [map_mul, map_pow, hvX', ← WithZero.exp_nsmul]
          refine (mul_le_of_le_one_left'
            (Valuation.IsTrivialOn.valuation_algebraMap_le_one W₁.infinityPlace _)).trans ?_
          rw [nsmul_eq_mul, WithZero.exp_le_exp]
          omega
        · rw [WithZero.exp_lt_exp]
          omega
      have hv_tot : W₁.infinityPlace (Polynomial.aeval X' p) =
          WithZero.exp (2 * (p.natDegree : ℤ)) := by
        rw [hsplit, Valuation.map_add_eq_of_lt_right _ hv_low, hv_lead]
      rw [hp, map_zero] at hv_tot
      exact WithZero.exp_ne_zero hv_tot.symm
  let lift := WeierstrassCurve.Affine.functionFieldLift hEq htrX'
  refine ⟨lift.comp (IsScalarTower.toAlgHom ℚ W₂.toAffine.CoordinateRing W₂.toAffine.FunctionField),
    ?_⟩
  refine TauCeti.CoordinatePullback.mapsInfinity_of_one_lt_infinityPlace _
    (algebraMap ℚ[X] W₂.toAffine.CoordinateRing Polynomial.X) ?_
  rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, ← IsScalarTower.algebraMap_apply,
    ← WeierstrassCurve.Affine.genericX_eq_algebraMap,
    WeierstrassCurve.Affine.functionFieldLift_genericX, hvX', ← WithZero.exp_zero,
    WithZero.exp_lt_exp]
  decide

/-- **Existence of isogenous rational elliptic curves in distinct $\mathbb{C}$-isomorphism
classes**: there exist elliptic curves $E_1, E_2$ over $\mathbb{Q}$ that are rationally isogenous
(hence share the same $L$-function and twist hash), yet have $j(E_1) \ne j(E_2)$ and are not
isomorphic even after base change to $\mathbb{C}$. -/
theorem exists_isIsogenous_j_ne_and_not_baseChange_iso :
    ∃ (E₁ E₂ : WeierstrassCurve ℚ) (_ : E₁.IsElliptic) (_ : E₂.IsElliptic),
      IsIsogenous E₁ E₂ ∧ E₁.j ≠ E₂.j ∧
        ¬ ∃ C : WeierstrassCurve.VariableChange ℂ,
          C • E₁.baseChange ℂ = E₂.baseChange ℂ := by
  have : twoIsogenySource.IsElliptic := isElliptic_twoIsogenySource
  have : twoIsogenyTarget.IsElliptic := isElliptic_twoIsogenyTarget
  have hj : twoIsogenySource.j ≠ twoIsogenyTarget.j := by
    rw [WeierstrassCurve.j_eq, WeierstrassCurve.j_eq]
    simp only [twoIsogenySource, twoIsogenyTarget, WeierstrassCurve.Δ, WeierstrassCurve.c₄,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  refine ⟨twoIsogenySource, twoIsogenyTarget, inferInstance, inferInstance,
    ⟨twoIsogenyWitness⟩, hj, ?_⟩
  rintro ⟨C, hC⟩
  have hjC : (C • twoIsogenySource.baseChange ℂ).j = (twoIsogenyTarget.baseChange ℂ).j := by
    simp_rw [hC]
  rw [WeierstrassCurve.variableChange_j] at hjC
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_j] at hjC
  exact hj ((algebraMap ℚ ℂ).injective hjC)

/-! ### 3. Quadratic Twists and Frobenius Trace Twist Identities -/

/-- The explicit quadratic twist $E^{(d)}$ of a rational Weierstrass curve $E$ by an integer
parameter $d \in \mathbb{Z}$, realized as `E.quadraticTwistOf 0 (-(d : ℚ))` corresponding to the
quadratic polynomial $X^2 - d$. -/
def quadraticTwistBy (E : WeierstrassCurve ℚ) (d : ℤ) : WeierstrassCurve ℚ :=
  E.quadraticTwistOf 0 (-(d : ℚ))

/-- Definitional unfolding of `quadraticTwistBy`. -/
theorem quadraticTwistBy_def (E : WeierstrassCurve ℚ) (d : ℤ) :
    quadraticTwistBy E d = E.quadraticTwistOf 0 (-(d : ℚ)) := by
  rfl

/-- The discriminant of `quadraticTwistBy E d` equals $(4 d)^6 \Delta(E)$. -/
@[simp, grind =]
theorem quadraticTwistBy_Δ (E : WeierstrassCurve ℚ) (d : ℤ) :
    (quadraticTwistBy E d).Δ = (4 * (d : ℚ)) ^ 6 * E.Δ := by
  rw [quadraticTwistBy_def, WeierstrassCurve.Δ_quadraticTwistOf]
  ring

private lemma four_mul_intCast_ne_zero {d : ℤ} (hd : d ≠ 0) :
    (0 : ℚ) ^ 2 - 4 * -(d : ℚ) ≠ 0 := by
  have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  ring_nf
  exact mul_ne_zero hdq (by norm_num)

/-- Twisting an elliptic curve $E/\mathbb{Q}$ by any nonzero integer $d \ne 0$ yields an elliptic
curve over $\mathbb{Q}$. -/
theorem isElliptic_quadraticTwistBy (E : WeierstrassCurve ℚ) [E.IsElliptic] {d : ℤ}
    (hd : d ≠ 0) : (quadraticTwistBy E d).IsElliptic := by
  rw [quadraticTwistBy_def]
  exact E.isElliptic_quadraticTwistOf 0 (-(d : ℚ)) (four_mul_intCast_ne_zero hd)

/-- **Invariance of the $j$-invariant under quadratic twists**: for any elliptic curve
$E/\mathbb{Q}$ and nonzero $d \in \mathbb{Z}$, $j(E^{(d)}) = j(E)$. -/
theorem quadraticTwistBy_j (E : WeierstrassCurve ℚ) [E.IsElliptic] {d : ℤ} (hd : d ≠ 0) :
    have : (quadraticTwistBy E d).IsElliptic := isElliptic_quadraticTwistBy E hd
    (quadraticTwistBy E d).j = E.j := by
  have htw : (E.quadraticTwistOf 0 (-(d : ℚ))).IsElliptic := isElliptic_quadraticTwistBy E hd
  exact E.j_quadraticTwistOf 0 (-(d : ℚ)) htw

/-- **Short Weierstrass model of a quadratic twist**: twisting $y^2 = x^3 + A x + B$ by $d \ne 0$
yields a curve $\mathbb{Q}$-isomorphic to $y^2 = x^3 + A d^2 x + B d^3$. -/
theorem exists_variableChange_quadraticTwistBy_ratShortCurve (A B : ℚ) (d : ℤ) :
    ∃ C : WeierstrassCurve.VariableChange ℚ,
      C • quadraticTwistBy (ratShortCurve A B) d =
        ratShortCurve (A * (d : ℚ) ^ 2) (B * (d : ℚ) ^ 3) := by
  refine ⟨⟨Units.mk0 (2 : ℚ) (by norm_num), 0, 0, 0⟩, ?_⟩
  rw [WeierstrassCurve.variableChange_def]
  ext <;> simp only [quadraticTwistBy_def, ratShortCurve_def,
    WeierstrassCurve.shortCurve_a₁, WeierstrassCurve.shortCurve_a₂,
    WeierstrassCurve.shortCurve_a₃, WeierstrassCurve.shortCurve_a₄,
    WeierstrassCurve.shortCurve_a₆, WeierstrassCurve.a₁_quadraticTwistOf,
    WeierstrassCurve.a₂_quadraticTwistOf, WeierstrassCurve.a₃_quadraticTwistOf,
    WeierstrassCurve.a₄_quadraticTwistOf, WeierstrassCurve.a₆_quadraticTwistOf,
    Units.val_inv_eq_inv_val, Units.val_mk0] <;> ring

/-- If $(d : \mathbb{Q})$ is a square in $\mathbb{Q}$ with $d \ne 0$, then `quadraticTwistBy E d`
is $\mathbb{Q}$-isomorphic to $E$. -/
theorem exists_variableChange_quadraticTwistBy_of_isSquare (E : WeierstrassCurve ℚ) {d : ℤ}
    (hd : d ≠ 0) (hsq : IsSquare (d : ℚ)) :
    ∃ C : WeierstrassCurve.VariableChange ℚ, C • E = quadraticTwistBy E d := by
  obtain ⟨r, hr⟩ := hsq
  have hr_ne : r ≠ 0 := fun h0 ↦ hd (Int.cast_eq_zero.mp (by rw [hr, h0, mul_zero]))
  have hrs_ne : -r - r ≠ 0 := by
    ring_nf; exact neg_ne_zero.mpr (mul_ne_zero hr_ne (by norm_num : (2 : ℚ) ≠ 0))
  have hrs : IsUnit (-r - r) :=
    ⟨⟨-r - r, (-r - r)⁻¹, mul_inv_cancel₀ hrs_ne, inv_mul_cancel₀ hrs_ne⟩, rfl⟩
  obtain ⟨C, hC⟩ := E.exists_smul_eq_quadraticTwistOf_add_mul r (-r) hrs
  refine ⟨C, ?_⟩
  rw [quadraticTwistBy_def]
  convert hC using 2
  · ring
  · rw [hr]; ring

/-- Over any extension field $L/\mathbb{Q}$ containing a square root $\alpha^2 = d$ ($d \ne 0$),
the base-changed quadratic twist $(E^{(d)})_L$ is $L$-isomorphic to $E_L$. -/
theorem exists_variableChange_quadraticTwistBy_baseChange_of_sq (E : WeierstrassCurve ℚ)
    (L : Type*) [Field L] [Algebra ℚ L] {d : ℤ} (hd : d ≠ 0) {α : L}
    (hα : α ^ 2 = algebraMap ℚ L (d : ℚ)) :
    ∃ C : WeierstrassCurve.VariableChange L,
      C • (E.baseChange L) = (quadraticTwistBy E d).baseChange L := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    have hdL : algebraMap ℚ L (d : ℚ) = 0 := by rw [← hα, h0, sq, mul_zero]
    have hdq : (d : ℚ) = 0 := (algebraMap ℚ L).injective (hdL.trans (map_zero _).symm)
    exact hd (Int.cast_eq_zero.mp hdq)
  have hrs_ne : -α - α ≠ 0 := by
    ring_nf; exact neg_ne_zero.mpr (mul_ne_zero hα_ne (by norm_num : (2 : L) ≠ 0))
  have hrs : IsUnit (-α - α) :=
    ⟨⟨-α - α, (-α - α)⁻¹, mul_inv_cancel₀ hrs_ne, inv_mul_cancel₀ hrs_ne⟩, rfl⟩
  obtain ⟨C, hC⟩ := (E.baseChange L).exists_smul_eq_quadraticTwistOf_add_mul α (-α) hrs
  refine ⟨C, ?_⟩
  rw [quadraticTwistBy_def, WeierstrassCurve.baseChange_quadraticTwistOf]
  convert hC using 2
  · simp
  · simp only [map_neg, ← hα, sq]
    ring

/-- Compatibility of `quadraticTwistBy E d` with `WeierstrassCurve.quadraticTwist E L`: for any
separable quadratic extension $L/\mathbb{Q}$ generated by an element $\theta \notin \mathbb{Q}$
with $\theta^2 = (d : L)$, `E.quadraticTwist L` is $\mathbb{Q}$-isomorphic to
`quadraticTwistBy E d`. -/
theorem exists_variableChange_quadraticTwist_eq_quadraticTwistBy (E : WeierstrassCurve ℚ)
    (L : Type*) [Field L] [Algebra ℚ L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra.IsSeparable ℚ L] {θ : L} (hθ : θ ∉ Set.range (algebraMap ℚ L)) {d : ℤ}
    (hθ_sq : θ ^ 2 = algebraMap ℚ L (d : ℚ)) :
    ∃ C : WeierstrassCurve.VariableChange ℚ,
      C • E.quadraticTwist L = quadraticTwistBy E d := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one ℚ L
  have hσθ : σ θ = -θ := by
    have hsq : (σ θ) ^ 2 = θ ^ 2 := by
      rw [← map_pow, hθ_sq, AlgEquiv.commutes]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
    · exfalso
      apply hθ
      refine ⟨Algebra.trace ℚ L θ / 2, ?_⟩
      have htr_eq := Algebra.IsQuadraticExtension.algebraMap_trace_eq_add ℚ L hσ θ
      have h2L : (2 : L) ≠ 0 := two_ne_zero
      rw [heq, ← two_mul] at htr_eq
      rw [map_div₀, map_ofNat, htr_eq, mul_div_cancel_left₀ _ h2L]
    · exact hneg
  have htr : Algebra.trace ℚ L θ = 0 := by
    apply (algebraMap ℚ L).injective
    rw [Algebra.IsQuadraticExtension.algebraMap_trace_eq_add ℚ L hσ θ, hσθ, add_neg_cancel,
      map_zero]
  have hnm : Algebra.norm ℚ θ = -(d : ℚ) := by
    apply (algebraMap ℚ L).injective
    rw [Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul ℚ L hσ θ, hσθ, map_neg, ← hθ_sq, sq]
    ring
  obtain ⟨C, hC⟩ := E.exists_smul_quadraticTwist_eq hθ
  rw [htr, hnm] at hC
  exact ⟨C, hC⟩

/-- **Quadratic twist Frobenius trace formula**: for any integral Weierstrass curve $W$ over
$\mathbb{Z}$, integer $d \in \mathbb{Z}$, and odd prime $p$ not dividing $\Delta(W) d$,
$$a_p(W_{\mathbb{Q}}^{(d)}) = \left(\frac{d}{p}\right) a_p(W_{\mathbb{Q}}).$$ -/
theorem frobeniusTraceAt_quadraticTwistBy_eq_legendreSym_mul (W : WeierstrassCurve ℤ) {d : ℤ}
    {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hp2 : p ≠ 2)
    (hΔ : ¬ (p : ℤ) ∣ W.Δ) (hdp : ¬ (p : ℤ) ∣ d) :
    frobeniusTraceAt (quadraticTwistBy (W.baseChange ℚ) d) p =
      (legendreSym p d : ℤ) * frobeniusTraceAt (W.baseChange ℚ) p := by
  let W' : WeierstrassCurve ℤ := W.quadraticTwistOf 0 (-d)
  have hW'_bc : W'.baseChange ℚ = quadraticTwistBy (W.baseChange ℚ) d := by
    simp [W', quadraticTwistBy_def, WeierstrassCurve.baseChange_quadraticTwistOf]
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_not_two : ¬ (p : ℤ) ∣ 2 := by
    intro h2
    have hle := Int.natAbs_le_of_dvd_ne_zero h2 (by decide : (2 : ℤ) ≠ 0)
    have hge := hp.two_le
    omega
  have hΔ' : ¬ (p : ℤ) ∣ W'.Δ := by
    rw [WeierstrassCurve.Δ_quadraticTwistOf]
    have h4d : (0 : ℤ) ^ 2 - 4 * -d = 2 ^ 2 * d := by ring
    rw [h4d, mul_pow, ← pow_mul]
    intro hdvd
    rcases hp_int.dvd_mul.mp hdvd with hpow | hW
    · rcases hp_int.dvd_mul.mp hpow with h2pow | hdp'
      · exact hp_not_two (hp_int.dvd_of_dvd_pow h2pow)
      · exact hdp (hp_int.dvd_of_dvd_pow hdp')
    · exact hΔ hW
  rw [← hW'_bc, frobeniusTraceAt_baseChange_eq_frobeniusTrace W' hp hΔ',
    frobeniusTraceAt_baseChange_eq_frobeniusTrace W hp hΔ]
  have hW'_mod : W'.map (Int.castRingHom (ZMod p)) =
      (W.map (Int.castRingHom (ZMod p))).quadraticTwistOf 0 (-(d : ZMod p)) := by
    simp [W', WeierstrassCurve.map_quadraticTwistOf]
  rw [hW'_mod]
  let Wp := W.map (Int.castRingHom (ZMod p))
  have : Wp.IsElliptic := isElliptic_map_zmod_of_not_dvd_Δ W hp hΔ
  have hd_mod_ne : (d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdp
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    rw [Ne, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
    intro h2
    have hle := Nat.le_of_dvd (by decide) h2
    have hge := hp.two_le
    omega
  have hdisc : (0 : ZMod p) ^ 2 - 4 * -(d : ZMod p) ≠ 0 := by
    have h4 : (4 : ZMod p) = 2 * 2 := by norm_num
    ring_nf
    rw [h4]
    exact mul_ne_zero hd_mod_ne (mul_ne_zero htwo_ne htwo_ne)
  by_cases hsq : IsSquare (d : ZMod p)
  · have hleg : legendreSym p d = 1 := (legendreSym.eq_one_iff p hd_mod_ne).mpr hsq
    obtain ⟨r, hr⟩ := hsq
    have hroot : ∃ x : ZMod p,
        (Polynomial.X ^ 2 - Polynomial.C (0 : ZMod p) * Polynomial.X +
          Polynomial.C (-(d : ZMod p))).IsRoot x := by
      refine ⟨r, ?_⟩
      simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        zero_mul, sub_zero, sq, ← hr, add_neg_cancel]
    rw [hleg, one_mul,
      Wp.frobeniusTrace_quadraticTwistOf_of_exists_isRoot hdisc hroot]
  · have hleg : legendreSym p d = -1 := (legendreSym.eq_neg_one_iff p).mpr hsq
    have hnoroot : ¬ ∃ x : ZMod p,
        (Polynomial.X ^ 2 - Polynomial.C (0 : ZMod p) * Polynomial.X +
          Polynomial.C (-(d : ZMod p))).IsRoot x := by
      rintro ⟨r, hr⟩
      simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        zero_mul, sub_zero, sq, add_neg_eq_zero] at hr
      exact hsq ⟨r, hr.symm⟩
    rw [hleg, neg_one_mul,
      Wp.frobeniusTrace_quadraticTwistOf_of_not_exists_isRoot hdisc hnoroot]

/-- **Quadratic character formulation of the Frobenius trace twist formula**: under the hypotheses
of `frobeniusTraceAt_quadraticTwistBy_eq_legendreSym_mul`,
$$a_p(W_{\mathbb{Q}}^{(d)}) = \chi_p(d) \, a_p(W_{\mathbb{Q}}).$$ -/
theorem frobeniusTraceAt_quadraticTwistBy_eq_quadraticChar_mul (W : WeierstrassCurve ℤ) {d : ℤ}
    {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hp2 : p ≠ 2)
    (hΔ : ¬ (p : ℤ) ∣ W.Δ) (hdp : ¬ (p : ℤ) ∣ d) :
    frobeniusTraceAt (quadraticTwistBy (W.baseChange ℚ) d) p =
      quadraticChar (ZMod p) (d : ZMod p) * frobeniusTraceAt (W.baseChange ℚ) p :=
  frobeniusTraceAt_quadraticTwistBy_eq_legendreSym_mul W hp hp2 hΔ hdp

/-- **Equality of Frobenius trace magnitudes for quadratic twists**: for any integral Weierstrass
curve $W/\mathbb{Z}$, integer $d \in \mathbb{Z}$, and odd prime $p \nmid \Delta(W) d$,
$|a_p(W_{\mathbb{Q}}^{(d)})| = |a_p(W_{\mathbb{Q}})|$. -/
theorem abs_frobeniusTraceAt_quadraticTwistBy_eq (W : WeierstrassCurve ℤ) {d : ℤ}
    {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hp2 : p ≠ 2)
    (hΔ : ¬ (p : ℤ) ∣ W.Δ) (hdp : ¬ (p : ℤ) ∣ d) :
    |frobeniusTraceAt (quadraticTwistBy (W.baseChange ℚ) d) p| =
      |frobeniusTraceAt (W.baseChange ℚ) p| := by
  rw [frobeniusTraceAt_quadraticTwistBy_eq_legendreSym_mul W hp hp2 hΔ hdp, abs_mul]
  have hd_mod_ne : (d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdp
  rcases legendreSym.eq_one_or_neg_one p hd_mod_ne with h1 | hm1
  · rw [h1]; norm_num
  · rw [hm1]; norm_num

/-- **Cofiniteness of trace-magnitude agreement for quadratic twists**: for any elliptic curve
$E/\mathbb{Q}$ and any nonzero $d \in \mathbb{Z}$, the set of primes $p$ where
$|a_p(E^{(d)})| \ne |a_p(E)|$ is finite. -/
theorem finite_primes_abs_frobeniusTraceAt_quadraticTwistBy_ne (E : WeierstrassCurve ℚ)
    [E.IsElliptic] {d : ℤ} (hd : d ≠ 0) :
    {p : ℕ | p.Prime ∧
      |frobeniusTraceAt (quadraticTwistBy E d) p| ≠ |frobeniusTraceAt E p|}.Finite := by
  let D : ℕ := E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den
  have hD_pos : 0 < D :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos E.a₁.den_pos E.a₂.den_pos)
      E.a₃.den_pos) E.a₄.den_pos) E.a₆.den_pos
  have hdvd_scale : ∀ (q : ℚ) (k : ℕ), 1 ≤ k → (q.den : ℤ) ∣ (D : ℤ) →
      (q.num : ℚ) * (((D : ℤ) ^ k / (q.den : ℤ) : ℤ) : ℚ) = (D : ℚ) ^ k * q := by
    intro q k hk hdvd
    have hdvd_pow : (q.den : ℤ) ∣ (D : ℤ) ^ k :=
      dvd_pow hdvd (Nat.one_le_iff_ne_zero.mp hk)
    have hmul : (q.den : ℤ) * ((D : ℤ) ^ k / (q.den : ℤ)) = (D : ℤ) ^ k :=
      Int.mul_ediv_cancel' hdvd_pow
    have hmul_q : (q.den : ℚ) * (((D : ℤ) ^ k / (q.den : ℤ) : ℤ) : ℚ) = (D : ℚ) ^ k := by
      have hc := congrArg (Int.cast : ℤ → ℚ) hmul
      push_cast at hc
      exact hc
    have hq_eq : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
    rw [hq_eq, mul_assoc, hmul_q, mul_comm]
  let W : WeierstrassCurve ℤ :=
    ⟨E.a₁.num * ((D : ℤ) / E.a₁.den),
     E.a₂.num * ((D : ℤ) ^ 2 / E.a₂.den),
     E.a₃.num * ((D : ℤ) ^ 3 / E.a₃.den),
     E.a₄.num * ((D : ℤ) ^ 4 / E.a₄.den),
     E.a₆.num * ((D : ℤ) ^ 6 / E.a₆.den)⟩
  let u : ℚˣ := Units.mk0 ((D : ℚ)⁻¹) (inv_ne_zero (Nat.cast_ne_zero.mpr hD_pos.ne'))
  let C : WeierstrassCurve.VariableChange ℚ := ⟨u, 0, 0, 0⟩
  have hCE : C • E = W.baseChange ℚ := by
    have hd1 : (E.a₁.den : ℤ) ∣ (D : ℤ) := Int.ofNat_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_right E.a₁.den _) _) _) _)
    have hd2 : (E.a₂.den : ℤ) ∣ (D : ℤ) := Int.ofNat_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_left E.a₂.den _) _) _) _)
    have hd3 : (E.a₃.den : ℤ) ∣ (D : ℤ) := Int.ofNat_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left E.a₃.den _) _) _)
    have hd4 : (E.a₄.den : ℤ) ∣ (D : ℤ) := Int.ofNat_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_mul_left E.a₄.den _) _)
    have hd6 : (E.a₆.den : ℤ) ∣ (D : ℤ) := Int.ofNat_dvd.mpr
      (dvd_mul_left E.a₆.den _)
    have hu : (↑C.u⁻¹ : ℚ) = (D : ℚ) := by simp [C, u]
    rw [WeierstrassCurve.variableChange_def]
    ext
    · simp only [C, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, W,
        eq_intCast, Int.cast_mul]
      rw [hu]; ring_nf
      simpa only [pow_one] using (hdvd_scale E.a₁ 1 le_rfl hd1).symm
    · simp only [C, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₂, W,
        eq_intCast, Int.cast_mul]
      rw [hu]; ring_nf; exact (hdvd_scale E.a₂ 2 (by decide) hd2).symm
    · simp only [C, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₃, W,
        eq_intCast, Int.cast_mul]
      rw [hu]; ring_nf; exact (hdvd_scale E.a₃ 3 (by decide) hd3).symm
    · simp only [C, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₄, W,
        eq_intCast, Int.cast_mul]
      rw [hu]; ring_nf; exact (hdvd_scale E.a₄ 4 (by decide) hd4).symm
    · simp only [C, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₆, W,
        eq_intCast, Int.cast_mul]
      rw [hu]; ring_nf; exact (hdvd_scale E.a₆ 6 (by decide) hd6).symm
  have hCtwist : C • quadraticTwistBy E d = quadraticTwistBy (W.baseChange ℚ) d := by
    rw [← hCE, WeierstrassCurve.variableChange_def, WeierstrassCurve.variableChange_def]
    ext <;> simp only [C, quadraticTwistBy_def, WeierstrassCurve.a₁_quadraticTwistOf,
      WeierstrassCurve.a₂_quadraticTwistOf, WeierstrassCurve.a₃_quadraticTwistOf,
      WeierstrassCurve.a₄_quadraticTwistOf, WeierstrassCurve.a₆_quadraticTwistOf,
      Units.val_inv_eq_inv_val] <;> ring
  have hWΔ_ne : W.Δ ≠ 0 := by
    have hEllW : (W.baseChange ℚ).IsElliptic :=
      hCE ▸ (inferInstance : (C • E).IsElliptic)
    have hΔq : (W.baseChange ℚ).Δ ≠ 0 :=
      ((WeierstrassCurve.isElliptic_iff (W.baseChange ℚ)).mp hEllW).ne_zero
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] at hΔq
    exact (map_ne_zero_iff (algebraMap ℤ ℚ) Int.cast_injective).mp hΔq
  have hM_ne : 2 * W.Δ.natAbs * d.natAbs ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr hWΔ_ne))
      (Int.natAbs_ne_zero.mpr hd)
  refine ((2 * W.Δ.natAbs * d.natAbs).primeFactors.finite_toSet).subset ?_
  intro p ⟨hp, hne⟩
  rw [Finset.mem_coe, Nat.mem_primeFactors]
  refine ⟨hp, ?_, hM_ne⟩
  by_contra hndvd
  have hp2 : p ≠ 2 := fun h2 ↦ hndvd (by rw [h2]; exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) _)
  have hΔp : ¬ (p : ℤ) ∣ W.Δ := fun hdvd ↦ hndvd
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mp hdvd) _) _)
  have hdp : ¬ (p : ℤ) ∣ d := fun hdvd ↦ hndvd
    (dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mp hdvd) _)
  have : Fact p.Prime := ⟨hp⟩
  have heqE : frobeniusTraceAt E p = frobeniusTraceAt (W.baseChange ℚ) p :=
    frobeniusTraceAt_eq_of_exists_variableChange ⟨C, hCE⟩ p
  have : (quadraticTwistBy E d).IsElliptic := isElliptic_quadraticTwistBy E hd
  have heqT : frobeniusTraceAt (quadraticTwistBy E d) p =
      frobeniusTraceAt (quadraticTwistBy (W.baseChange ℚ) d) p :=
    frobeniusTraceAt_eq_of_exists_variableChange ⟨C, hCtwist⟩ p
  exact hne (by
    rw [heqT, heqE]
    exact abs_frobeniusTraceAt_quadraticTwistBy_eq W hp hp2 hΔp hdp)

/-! ### 4. Booker–Sijsling–Sutherland–Voight–Yasaki Twist Hash -/

/-- The Mersenne prime modulus $P = 2^{61} - 1$ used in the twist hash. -/
def twistHashModulus : ℕ :=
  2 ^ 61 - 1

/-- The set of primes $p$ satisfying $2^{12} < p < 2^{13}$. -/
def twistHashPrimes : Finset ℕ :=
  (Finset.Ioo (2 ^ 12) (2 ^ 13)).filter Nat.Prime

/-- The prime-counting exponent $e_p = \#\{q \text{ prime} : 2^{12} < q \le p\}$. -/
def twistHashExp (p : ℕ) : ℕ :=
  ((Finset.Ioc (2 ^ 12) p).filter Nat.Prime).card

/-- The base-$P$ digit weight $c_p = \lfloor \pi P^{e_p} \rfloor$. -/
noncomputable def twistHashCoeff (p : ℕ) : ℕ :=
  Nat.floor (Real.pi * (twistHashModulus : ℝ) ^ twistHashExp p)

/-- The Booker–Sijsling–Sutherland–Voight–Yasaki twist hash
$$h(E) \equiv \sum_{2^{12} < p < 2^{13}} c_p |a_p(E)| \pmod{2^{61} - 1}.$$ -/
noncomputable def twistHash (E : WeierstrassCurve ℚ) : ZMod twistHashModulus :=
  ∑ p ∈ twistHashPrimes,
    (twistHashCoeff p : ZMod twistHashModulus) *
      (Int.natAbs (frobeniusTraceAt E p) : ZMod twistHashModulus)

/-- Definitional unfolding of `twistHash`. -/
theorem twistHash_def (E : WeierstrassCurve ℚ) :
    twistHash E =
      ∑ p ∈ twistHashPrimes,
        (twistHashCoeff p : ZMod twistHashModulus) *
          (Int.natAbs (frobeniusTraceAt E p) : ZMod twistHashModulus) := by
  rfl

/-- Base-$P$ fractional digit property of $\lfloor \pi P^k \rfloor$: for every $k \ge 1$,
$\lfloor \pi P^k \rfloor \bmod P = \lfloor \mathrm{fract}(\pi P^{k-1}) P \rfloor$. -/
theorem twistHash_pi_digit_mod {k : ℕ} (hk : 1 ≤ k) :
    Nat.floor (Real.pi * (twistHashModulus : ℝ) ^ k) % twistHashModulus =
      Nat.floor (Int.fract (Real.pi * (twistHashModulus : ℝ) ^ (k - 1)) *
        (twistHashModulus : ℝ)) := by
  have hP_pos : 0 < twistHashModulus := by decide
  have hP_real_pos : (0 : ℝ) < (twistHashModulus : ℝ) := Nat.cast_pos.mpr hP_pos
  set y : ℝ := Real.pi * (twistHashModulus : ℝ) ^ (k - 1)
  have hy_nn : 0 ≤ y := by positivity
  set q : ℕ := Nat.floor y
  set r : ℝ := Int.fract y
  have hr_nn : 0 ≤ r := Int.fract_nonneg y
  have hr_lt : r < 1 := Int.fract_lt_one y
  have hy_eq : y = (q : ℝ) + r := by
    have hfl := Int.floor_add_fract y
    have hq_int : (q : ℝ) = (Int.floor y : ℝ) := by
      exact_mod_cast Int.natCast_floor_eq_floor hy_nn
    rw [hq_int]
    exact hfl.symm
  set d : ℕ := Nat.floor (r * (twistHashModulus : ℝ))
  have hd_le : (d : ℝ) ≤ r * (twistHashModulus : ℝ) := Nat.floor_le (by positivity)
  have hd_lt : r * (twistHashModulus : ℝ) < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  have hfloor_eq : Nat.floor (Real.pi * (twistHashModulus : ℝ) ^ k) =
      q * twistHashModulus + d := by
    rw [Nat.floor_eq_iff (by positivity)]
    have hdecomp : Real.pi * (twistHashModulus : ℝ) ^ k =
        (q : ℝ) * (twistHashModulus : ℝ) + r * (twistHashModulus : ℝ) := by
      have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      rw [hk_eq, pow_succ, ← mul_assoc]
      change y * (twistHashModulus : ℝ) = _
      rw [hy_eq, add_mul]
    push_cast
    constructor <;> linarith
  have hd_lt_P : d < twistHashModulus := by
    rw [Nat.floor_lt (by positivity)]
    nlinarith
  rw [hfloor_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd_lt_P]

/-- **Isomorphism invariance of the twist hash**: isomorphic elliptic curves over $\mathbb{Q}$
have identical twist hashes. -/
theorem twistHash_eq_of_exists_variableChange {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic]
    (h : ∃ C : WeierstrassCurve.VariableChange ℚ, C • E₁ = E₂) :
    twistHash E₁ = twistHash E₂ := by
  rw [twistHash_def, twistHash_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [frobeniusTraceAt_eq_of_exists_variableChange h p]

/-- **Isogeny invariance of the twist hash**: any two rationally isogenous elliptic curves over
$\mathbb{Q}$ share the same twist hash. -/
theorem IsIsogenous.twistHash_eq {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (h : IsIsogenous E₁ E₂) :
    twistHash E₁ = twistHash E₂ := by
  rw [twistHash_def, twistHash_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [h.frobeniusTraceAt_eq p]

/-- **Quadratic twist invariance of the twist hash**: if $W/\mathbb{Z}$ is an integral Weierstrass
curve and $d \in \mathbb{Z}$ such that no prime $p \in (2^{12}, 2^{13})$ divides $\Delta(W)$ or $d$,
then $h((W_{\mathbb{Q}})^{(d)}) = h(W_{\mathbb{Q}})$. -/
theorem twistHash_quadraticTwistBy_eq (W : WeierstrassCurve ℤ) {d : ℤ}
    (hΔ : ∀ p ∈ twistHashPrimes, ¬ (p : ℤ) ∣ W.Δ)
    (hdp : ∀ p ∈ twistHashPrimes, ¬ (p : ℤ) ∣ d) :
    twistHash (quadraticTwistBy (W.baseChange ℚ) d) = twistHash (W.baseChange ℚ) := by
  rw [twistHash_def, twistHash_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
  have hp_gt : 2 ^ 12 < p := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1).1
  have hp2 : p ≠ 2 := by omega
  have : Fact p.Prime := ⟨hp_prime⟩
  have habs := abs_frobeniusTraceAt_quadraticTwistBy_eq W hp_prime hp2 (hΔ p hp) (hdp p hp)
  have hnatAbs : Int.natAbs (frobeniusTraceAt (quadraticTwistBy (W.baseChange ℚ) d) p) =
      Int.natAbs (frobeniusTraceAt (W.baseChange ℚ) p) :=
    Int.natAbs_eq_natAbs_iff.mpr (abs_eq_abs.mp habs)
  rw [hnatAbs]

/-- **Intended-domain instantiation on `11.a2` and its quadratic twist by $-3$**: the elliptic
curve `E₁₁` (`11.a2`) and its quadratic twist `E₁₁^{(-3)}` are both elliptic over $\mathbb{Q}$,
satisfy $N(E_{11}) = 11 < 10^6$, share the same $j$-invariant, have identical trace magnitudes at
every prime $p \notin \{2, 3, 11\}$, and have identical twist hashes. -/
theorem intended_domain_curve11a2_twist_neg_three :
    let E₁₁ := TauCeti.WorkedExamples.curve11a2.baseChange ℚ
    E₁₁.IsElliptic ∧
      (quadraticTwistBy E₁₁ (-3)).IsElliptic ∧
      curveConductorNorm E₁₁ = 11 ∧
      curveConductorNorm E₁₁ < 10 ^ 6 ∧
      (∃ hTw : (quadraticTwistBy E₁₁ (-3)).IsElliptic,
        @WeierstrassCurve.j ℚ _ (quadraticTwistBy E₁₁ (-3)) hTw = E₁₁.j) ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 11 →
        |frobeniusTraceAt (quadraticTwistBy E₁₁ (-3)) p| = |frobeniusTraceAt E₁₁ p|) ∧
      twistHash (quadraticTwistBy E₁₁ (-3)) = twistHash E₁₁ := by
  intro E₁₁
  have hEll : E₁₁.IsElliptic := inferInstance
  have hndvd_Δ : ∀ p : ℕ, p.Prime → p ≠ 11 → ¬ (p : ℤ) ∣ TauCeti.WorkedExamples.curve11a2.Δ := by
    intro p hp hp11 hdvd
    rw [TauCeti.WorkedExamples.Δ_curve11a2, dvd_neg] at hdvd
    have hp11_nat : p ∣ 11 ^ 5 := Int.ofNat_dvd.mp hdvd
    have hp11_div : p ∣ 11 := hp.dvd_of_dvd_pow hp11_nat
    rcases (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp hp11_div with rfl
    exact hp11 rfl
  have hndvd_3 : ∀ p : ℕ, p.Prime → p ≠ 3 → ¬ (p : ℤ) ∣ (-3 : ℤ) := by
    intro p hp hp3 hdvd
    rw [dvd_neg] at hdvd
    have hp3_nat : p ∣ 3 := Int.ofNat_dvd.mp hdvd
    rcases (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp hp3_nat with rfl
    exact hp3 rfl
  refine ⟨hEll, isElliptic_quadraticTwistBy E₁₁ (by decide), curveConductorNorm_curve11a2,
    curveConductorNorm_curve11a2_and_curve37a1_lt.1,
    ⟨isElliptic_quadraticTwistBy E₁₁ (by decide), quadraticTwistBy_j E₁₁ (by decide)⟩,
    ?_, ?_⟩
  · intro p hp hp2 hp3 hp11
    have : Fact p.Prime := ⟨hp⟩
    exact abs_frobeniusTraceAt_quadraticTwistBy_eq TauCeti.WorkedExamples.curve11a2
      hp hp2 (hndvd_Δ p hp hp11) (hndvd_3 p hp hp3)
  · refine twistHash_quadraticTwistBy_eq TauCeti.WorkedExamples.curve11a2 ?_ ?_
    · intro p hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hp_gt : 2 ^ 12 < p := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1).1
      exact hndvd_Δ p hp_prime (by omega)
    · intro p hp
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hp_gt : 2 ^ 12 < p := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1).1
      exact hndvd_3 p hp_prime (by omega)

end Papers.arxiv_2605_14288
