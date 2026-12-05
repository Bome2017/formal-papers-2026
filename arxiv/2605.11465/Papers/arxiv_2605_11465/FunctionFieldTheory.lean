module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hengfeng Liu, Sihem Mesnager, Chunming
   Tang, Xuemin Zheng, "Beyond Polynomials: Optimal Locally Recoverable Codes from Good Rational
   Functions", arXiv:2605.11465 (v2), https://arxiv.org/abs/2605.11465. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.RatFunc.Derivative
public import PaperLib.NumberTheory.FunctionField.HasseWeilSerre
public import Papers.arxiv_2605_11465.EvalP1
public import Papers.arxiv_2605_11465.GoodRationalLRC
public import TauCeti.FieldTheory.FunctionField.ConstantField
public import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
public import TauCeti.FieldTheory.FunctionField.Frobenius
public import TauCeti.FieldTheory.FunctionField.Place.ConstantField
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Decomposition
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Splitting.Compositum
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Unramified

import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero

/-!
# Function-Field Theory for Good Rational Functions

This module formalizes Section 2 (preliminaries bridges) and Section 4
of `arXiv:2605.11465v2`, establishing the algebraic function-field machinery for analyzing
`T^1_split(h)` via the Galois closure `M_h` of `K(X) / K(h)`.

## Main declarations

- `sum_ramificationIdx_mul_relativeDegree_eq_ratDeg`: fundamental equality specialized to
  `K(X) / K(h)`.
- `hurwitz_genus_formula_of_same_constants`, `hurwitz_tame_le_of_same_constants`,
  `hurwitz_tame_eq_iff_of_same_constants`, `genus_adjoin_eq_zero`: Hurwitz genus formula for
  same-constant-field extensions and zero genus of `K(h)`.
- `notMem_fieldRange_frobenius_of_deriv_ne_zero`, `separable_sub_C_mul_of_wronskian_ne_zero`,
  `isSeparable_adjoin_of_deriv_ne_zero`, `isSeparable_adjoin_of_wronskian_ne_zero`,
  `isSeparable_adjoin_of_notMem_expand`: separability of `K(X) / K(h)` and `f(X) - t g(X)`
  from nonvanishing Wronskian `f' g - g' f ∉ F_q[X^q]`.
- `exists_galoisClosure`: canonical construction of the Galois closure `(M, ι)` from
  `Algebra.IsSeparable K⟮h⟯ (RatFunc K)` without global `Algebra` instance diamonds.
- `isSplitCompletely_ratFunc_iff_isSplitCompletely`, `isUnramified_ratFunc_iff_isUnramified`,
  `branchPlaces_adjoin_eq_branchPlaces_ratFunc`: Lemma `\ref{M}` on invariance of complete
  splitting and unramifiedness in the Galois closure `M_h`.
- `isIntegrallyClosedIn_of_isGood`: Proposition `\ref{not good}` showing a good rational
  function forces `M_h` to have exact constant field `K`.
- `isGalois_residueField_of_finite`, `residueAut_surjective_and_ker_eq_inertia`,
  `decompositionQuotientInertiaEquiv_of_finite`, `card_inertiaSubgroup_of_finite`,
  `card_residueFieldAut_of_finite`, `exists_frobenius_of_degree_eq_one`,
  `relativeDegree_eq_one_iff_frobenius_one`: Theorem 4 (Stichtenoth 2009) residue Galois
  correspondence `D(P'|P) / I(P'|P) ≃* Gal(F'_{P'}/F_P)` and Frobenius elements at rational places.
- `relativeDegreeIn`, `ramifiedDegOneFinset`, `ramifiedDegOneRelativeOneFinset`,
  `natCard_rationalPlaces_galoisClosure`, `ncard_tSplitOne_eq_real`: Theorem `\ref{split}`
  proved purely by double counting over rational places of `M_h`.
- `hasse_weil_bound`, `ncard_tSplitOne_le_real`, `le_ncard_tSplitOne_real`,
  `estimate_tSplitOne`: Lemma `\ref{hasse}` (Hasse--Weil bound) and Corollary `\ref{estimate}`.

## Source correspondence

- `maina.tex:297-302`: `sum_ramificationIdx_mul_relativeDegree_eq_ratDeg`.
- `maina.tex:316-322`: `hurwitz_genus_formula_of_same_constants`,
  `hurwitz_tame_le_of_same_constants`, `hurwitz_tame_eq_iff_of_same_constants`.
- `maina.tex:369`: `IsGood`.
- `maina.tex:511-517`: `isSeparable_adjoin_of_deriv_ne_zero`,
  `isSeparable_adjoin_of_wronskian_ne_zero`, `isSeparable_adjoin_of_notMem_expand`,
  `separable_sub_C_mul_of_wronskian_ne_zero`.
- `maina.tex:521, 567-573`: `exists_galoisClosure`,
  `isSplitCompletely_ratFunc_iff_isSplitCompletely`, `isUnramified_ratFunc_iff_isUnramified`.
- `maina.tex:581-583`: `isIntegrallyClosedIn_of_isGood`.
- `maina.tex:635-662` (Theorem 4 and Frobenius): `isGalois_residueField_of_finite`,
  `residueAut_surjective_and_ker_eq_inertia`, `decompositionQuotientInertiaEquiv_of_finite`,
  `exists_frobenius_of_degree_eq_one`, `relativeDegree_eq_one_iff_frobenius_one`.
- `maina.tex:672-684`: `natCard_rationalPlaces_galoisClosure`,
  `ncard_tSplitOne_eq_real`.
- `maina.tex:841-846`: `hasse_weil_bound`.
- `maina.tex:852-861`: `ncard_tSplitOne_le_real`,
  `le_ncard_tSplitOne_real`, `estimate_tSplitOne`.
-/

public section

namespace Papers.arxiv_2605_11465

open scoped Polynomial IntermediateField IntermediateField.algebraAdjoinAdjoin

section PreliminariesBridges

/-- Fundamental equality for the rational-function extension `K(X) / K(h)` at any place `P` of
`K(h)`: the sum of `e(P' ∣ P) · f(P' ∣ P)` over all places `P'` of `K(X)` lying over `P` equals
`ratDeg h`. -/
theorem sum_ramificationIdx_mul_relativeDegree_eq_ratDeg {K : Type*} [Field K]
    (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c) (P : TauCeti.Place K K⟮h⟯)
    [FiniteDimensional K⟮h⟯ (RatFunc K)] [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    {s : Finset (TauCeti.Place K (RatFunc K))}
    (hs : ∀ P' : TauCeti.Place K (RatFunc K), P' ∈ s ↔ P'.restrict K K⟮h⟯ = P) :
    ∑ P' ∈ s, TauCeti.Place.ramificationIdx K⟮h⟯ P' *
        TauCeti.Place.relativeDegree K K⟮h⟯ P' = ratDeg h := by
  have hF : TauCeti.IsFunctionField K K⟮h⟯ :=
    Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
  rw [TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
    K K⟮h⟯ hF P hs, finrank_adjoin_eq_ratDeg]

/-- Hurwitz genus formula for a finite separable extension `F' / F` of function fields with the
same exact constant field `K`. -/
theorem hurwitz_genus_formula_of_same_constants {K F F' : Type*}
    [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F']
    [IsScalarTower K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    (hF : TauCeti.IsFunctionField K F) (hF' : TauCeti.IsFunctionField K F')
    (hex : IsIntegrallyClosedIn K F) (hex' : IsIntegrallyClosedIn K F') :
    2 * (TauCeti.genus K F' : ℤ) - 2 =
      Module.finrank F F' * (2 * TauCeti.genus K F - 2) +
        TauCeti.Divisor.degree (TauCeti.Divisor.different K F' hF) := by
  rw [TauCeti.hurwitz_genus_formula_geometricDegree hF hF' hex hex',
    TauCeti.geometricDegree_eq_finrank]

/-- Hurwitz tame lower bound for a finite separable extension `F' / F` of function fields with the
same exact constant field `K`. -/
theorem hurwitz_tame_le_of_same_constants {K F F' : Type*}
    [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F']
    [IsScalarTower K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    (hF : TauCeti.IsFunctionField K F) (hF' : TauCeti.IsFunctionField K F')
    (hex : IsIntegrallyClosedIn K F) (hex' : IsIntegrallyClosedIn K F') :
    Module.finrank F F' * (2 * TauCeti.genus K F - 2) +
        TauCeti.Divisor.degree (TauCeti.Divisor.tameDifferent K F' hF) ≤
      2 * (TauCeti.genus K F' : ℤ) - 2 := by
  rw [← TauCeti.geometricDegree_eq_finrank (F := F) (k' := K) (F' := F')]
  exact TauCeti.geometricDegree_mul_add_degree_tameDifferent_le hF hF' hex hex'

/-- Equality holds in the Hurwitz tame lower bound for `F' / F` over exact constant field `K` if
and only if every place of `F'` is tame over `F`. -/
theorem hurwitz_tame_eq_iff_of_same_constants {K F F' : Type*}
    [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F']
    [IsScalarTower K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    (hF : TauCeti.IsFunctionField K F) (hF' : TauCeti.IsFunctionField K F')
    (hex : IsIntegrallyClosedIn K F) (hex' : IsIntegrallyClosedIn K F') :
    2 * (TauCeti.genus K F' : ℤ) - 2 =
        Module.finrank F F' * (2 * TauCeti.genus K F - 2) +
          TauCeti.Divisor.degree (TauCeti.Divisor.tameDifferent K F' hF) ↔
      ∀ P' : TauCeti.Place K F', TauCeti.Place.IsTame K F P' := by
  rw [← TauCeti.geometricDegree_eq_finrank (F := F) (k' := K) (F' := F')]
  exact TauCeti.two_mul_genus_sub_two_eq_iff_forall_isTame hF hF' hex hex'

/-- For any non-constant `h ∈ K(X)`, the rational subfield `K(h)` has genus zero over `K`. -/
theorem genus_adjoin_eq_zero {K : Type*} [Field K] (h : RatFunc K)
    (_hh : ¬ ∃ c : K, h = RatFunc.C c) :
    TauCeti.genus K K⟮h⟯ = 0 :=
  TauCeti.genus_adjoin_simple_eq_zero

end PreliminariesBridges

section Separability

variable {K : Type*} [Field K]

/-- If `RatFunc.deriv h ≠ 0`, then `h` is not a constant in `K`. -/
theorem ne_C_of_deriv_ne_zero {h : RatFunc K} (hd : RatFunc.deriv h ≠ 0) :
    ¬ ∃ c : K, h = RatFunc.C c := by
  rintro ⟨c, rfl⟩
  exact hd (RatFunc.deriv_C c)

/-- In prime characteristic `p`, an element `h ∈ K(X)` with `RatFunc.deriv h ≠ 0` lies outside the
Frobenius subfield `K(X)^p`. -/
theorem notMem_fieldRange_frobenius_of_deriv_ne_zero {p : ℕ} [ExpChar (RatFunc K) p]
    [Fact p.Prime] {h : RatFunc K} (hd : RatFunc.deriv h ≠ 0) :
    h ∉ (frobenius (RatFunc K) p).fieldRange := by
  rintro ⟨z, rfl⟩
  have hchar : CharP (RatFunc K) p := by
    cases (inferInstance : ExpChar (RatFunc K) p) with
    | zero => exact (Nat.not_prime_one Fact.out).elim
    | prime _ => infer_instance
  apply hd
  rw [frobenius_def, RatFunc.deriv_pow, CharP.cast_eq_zero, zero_mul, zero_mul]

/-- For coprime `f, g ∈ K[X]` with `g ≠ 0` and nonvanishing Wronskian `f' g - g' f ≠ 0`, the
polynomial `f(X) - h · g(X)` is separable over `K(h)`. -/
theorem separable_sub_C_mul_of_wronskian_ne_zero {f g : K[X]} (hcop : IsCoprime f g)
    (hg : g ≠ 0) (hw : f.derivative * g - g.derivative * f ≠ 0) :
    let h := algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g
    Polynomial.Separable
      (f.map (algebraMap K K⟮h⟯) -
        Polynomial.C (IntermediateField.AdjoinSimple.gen K h) * g.map (algebraMap K K⟮h⟯)) := by
  intro h
  have hmax : 0 < max f.natDegree g.natDegree := by
    by_contra! h0
    have hf0 : f.natDegree = 0 := by omega
    have hg0 : g.natDegree = 0 := by omega
    apply hw
    rw [Polynomial.eq_C_of_natDegree_eq_zero hf0, Polynomial.eq_C_of_natDegree_eq_zero hg0,
      Polynomial.derivative_C, Polynomial.derivative_C, zero_mul, zero_mul, sub_self]
  have hh : ¬ ∃ c : K, h = RatFunc.C c := RatFunc.div_ne_C_of_isCoprime hcop hg hmax
  let P : K⟮h⟯[X] :=
    f.map (algebraMap K K⟮h⟯) -
      Polynomial.C (IntermediateField.AdjoinSimple.gen K h) * g.map (algebraMap K K⟮h⟯)
  have hnum := RatFunc.num_div_eq_of_isCoprime hcop hg
  have hden := RatFunc.denom_div_eq_of_isCoprime hcop hg
  have hlc_ne : g.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg)
  have hminpoly_eq :
      h.minpolyX K⟮h⟯ = Polynomial.C (algebraMap K K⟮h⟯ g.leadingCoeff⁻¹) * P := by
    change h.num.map (algebraMap K K⟮h⟯) -
        Polynomial.C (IntermediateField.AdjoinSimple.gen K h) * h.denom.map (algebraMap K K⟮h⟯) =
      Polynomial.C (algebraMap K K⟮h⟯ g.leadingCoeff⁻¹) *
        (f.map (algebraMap K K⟮h⟯) -
          Polynomial.C (IntermediateField.AdjoinSimple.gen K h) * g.map (algebraMap K K⟮h⟯))
    rw [hnum, hden, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C]
    ring
  have hirr : Irreducible (h.minpolyX K⟮h⟯) := h.irreducible_minpolyX hh
  have hunit : IsUnit (Polynomial.C (algebraMap K K⟮h⟯ g.leadingCoeff⁻¹)) :=
    ((map_ne_zero _).mpr hlc_ne).isUnit.map Polynomial.C
  have hassoc : Associated (h.minpolyX K⟮h⟯) P := by
    rw [hminpoly_eq, mul_comm]
    exact associated_mul_unit_left P _ hunit
  have hirrP : Irreducible P := hassoc.irreducible hirr
  rw [Polynomial.separable_iff_derivative_ne_zero hirrP]
  intro hderiv0
  have haev : Polynomial.aeval (RatFunc.X : RatFunc K) P.derivative = 0 := by
    rw [hderiv0, map_zero]
  have hderivP : P.derivative =
      f.derivative.map (algebraMap K K⟮h⟯) -
        Polynomial.C (IntermediateField.AdjoinSimple.gen K h) *
          g.derivative.map (algebraMap K K⟮h⟯) := by
    simp only [P, Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.derivative_map]
  rw [hderivP] at haev
  simp only [map_sub, map_mul, Polynomial.aeval_map_algebraMap, Polynomial.aeval_C,
    IntermediateField.algebraMap_apply, IntermediateField.AdjoinSimple.coe_gen,
    RatFunc.aeval_X_left_eq_algebraMap] at haev
  have hg_ne : algebraMap K[X] (RatFunc K) g ≠ 0 := RatFunc.algebraMap_ne_zero hg
  have hcross :
      algebraMap K[X] (RatFunc K) (f.derivative * g - g.derivative * f) = 0 := by
    have hmul := congrArg (· * algebraMap K[X] (RatFunc K) g) haev
    simp only [sub_mul, zero_mul] at hmul
    have hhg : h * algebraMap K[X] (RatFunc K) g = algebraMap K[X] (RatFunc K) f := by
      dsimp [h]
      exact div_mul_cancel₀ _ hg_ne
    rw [map_sub, map_mul, map_mul]
    linear_combination hmul + algebraMap K[X] (RatFunc K) g.derivative * hhg
  exact hw (RatFunc.algebraMap_injective K (hcross.trans (map_zero _).symm))

/-- Over any field `K`, if `RatFunc.deriv h ≠ 0`, then `K(X) / K(h)` is a finite separable
extension. -/
theorem isSeparable_adjoin_of_deriv_ne_zero {h : RatFunc K} (hd : RatFunc.deriv h ≠ 0) :
    Algebra.IsSeparable K⟮h⟯ (RatFunc K) := by
  have hh : ¬ ∃ c : K, h = RatFunc.C c := ne_C_of_deriv_ne_zero hd
  have hwr : h.num.derivative * h.denom - h.denom.derivative * h.num ≠ 0 := by
    intro hw0
    apply hd
    rw [RatFunc.deriv_def, show h.num.derivative * h.denom - h.num * h.denom.derivative =
      h.num.derivative * h.denom - h.denom.derivative * h.num by ring, hw0, map_zero, zero_div]
  have hsep : Polynomial.Separable
      (h.num.map (algebraMap K K⟮h⟯) -
        Polynomial.C (IntermediateField.AdjoinSimple.gen K h) *
          h.denom.map (algebraMap K K⟮h⟯)) := by
    have hsep0 :=
      separable_sub_C_mul_of_wronskian_ne_zero h.isCoprime_num_denom h.denom_ne_zero hwr
    dsimp only at hsep0
    have hsubst : ∀ (t : RatFunc K), t = h →
        Polynomial.Separable
          (h.num.map (algebraMap K K⟮t⟯) -
            Polynomial.C (IntermediateField.AdjoinSimple.gen K t) *
              h.denom.map (algebraMap K K⟮t⟯)) →
        Polynomial.Separable
          (h.num.map (algebraMap K K⟮h⟯) -
            Polynomial.C (IntermediateField.AdjoinSimple.gen K h) *
              h.denom.map (algebraMap K K⟮h⟯)) := by
      rintro _ rfl h0
      exact h0
    exact hsubst _ h.num_div_denom hsep0
  have hsep_min : (h.minpolyX K⟮h⟯).Separable := hsep
  have hmin_eq :
      minpoly K⟮h⟯ (RatFunc.X : RatFunc K) =
        h.minpolyX K⟮h⟯ * Polynomial.C (h.minpolyX K⟮h⟯).leadingCoeff⁻¹ :=
    (minpoly.eq_of_irreducible (h.irreducible_minpolyX hh) h.minpolyX_aeval_X).symm
  have hlc : (h.minpolyX K⟮h⟯).leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr
      (fun H ↦ hh ((RatFunc.minpolyX_eq_zero_iff h).mp H)))
  have hsepX : IsSeparable K⟮h⟯ (RatFunc.X : RatFunc K) := by
    change (minpoly K⟮h⟯ (RatFunc.X : RatFunc K)).Separable
    rw [hmin_eq]
    exact hsep_min.mul_unit (hlc.isUnit.map Polynomial.C)
  have hintX : IsIntegral K⟮h⟯ (RatFunc.X : RatFunc K) :=
    (h.isAlgebraic_adjoin_simple_X hh).isIntegral
  have : Algebra.IsSeparable K⟮h⟯ K⟮h⟯⟮(RatFunc.X : RatFunc K)⟯ := by
    rw [IntermediateField.isSeparable_adjoin_simple_iff_isSeparable]
    exact hsepX
  exact AlgEquiv.Algebra.isSeparable (RatFunc.IntermediateField.adjoinXEquiv K⟮h⟯)

/-- If `f, g ∈ K[X]` satisfy `g ≠ 0` and `f' g - g' f ≠ 0`, then `K(X) / K(f / g)` is separable. -/
theorem isSeparable_adjoin_of_wronskian_ne_zero {f g : K[X]} (hg : g ≠ 0)
    (hw : f.derivative * g - g.derivative * f ≠ 0) :
    Algebra.IsSeparable
      K⟮algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g⟯ (RatFunc K) := by
  refine isSeparable_adjoin_of_deriv_ne_zero ?_
  rw [RatFunc.deriv_div]
  refine div_ne_zero ?_ (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hg))
  intro h0
  apply hw
  have h1 := RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm)
  linear_combination h1

/-- Over a finite field `K` of cardinality `q`, the paper's condition
`f' g - g' f ∉ K[X^q]` ensures `K(X) / K(f / g)` is separable (`maina.tex:511-517`). -/
theorem isSeparable_adjoin_of_notMem_expand [Fintype K] {f g : K[X]} (hg : g ≠ 0)
    (hne : f.derivative * g - g.derivative * f ∉
      Set.range (Polynomial.expand K (Fintype.card K))) :
    Algebra.IsSeparable
      K⟮algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g⟯ (RatFunc K) := by
  refine isSeparable_adjoin_of_wronskian_ne_zero hg ?_
  intro h0
  exact hne ⟨0, by rw [map_zero, h0]⟩

/-- Over a finite field `K` of cardinality `q`, for coprime `f, g ∈ K[X]` with `g ≠ 0` and
`f' g - g' f ∉ K[X^q]`, `f(X) - t g(X)` is separable over `K(t)`. -/
theorem separable_sub_C_mul_of_notMem_expand [Fintype K] {f g : K[X]} (hcop : IsCoprime f g)
    (hg : g ≠ 0)
    (hne : f.derivative * g - g.derivative * f ∉
      Set.range (Polynomial.expand K (Fintype.card K))) :
    let h := algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g
    Polynomial.Separable
      (f.map (algebraMap K K⟮h⟯) -
        Polynomial.C (IntermediateField.AdjoinSimple.gen K h) * g.map (algebraMap K K⟮h⟯)) :=
  separable_sub_C_mul_of_wronskian_ne_zero hcop hg fun h0 ↦ hne ⟨0, by rw [map_zero, h0]⟩

end Separability

section GaloisClosure

universe u

private lemma normalClosure_codRestrict_eq_top {F K A : Type*} [Field F] [Field K] [Field A]
    [Algebra F K] [Algebra F A]
    (g₀ : K →ₐ[F] A) :
    let N := IntermediateField.normalClosure F K A
    let ι : K →ₐ[F] N :=
      g₀.codRestrict N.toSubalgebra fun x ↦ g₀.fieldRange_le_normalClosure ⟨x, rfl⟩
    IntermediateField.normalClosure F ι.fieldRange ↥N = ⊤ := by
  intro N ι
  rw [eq_top_iff]
  intro ⟨y, hy⟩ _
  have hy_mem : y ∈ IntermediateField.lift (IntermediateField.normalClosure F ι.fieldRange ↥N) := by
    have hle : N ≤
        IntermediateField.lift (IntermediateField.normalClosure F ι.fieldRange ↥N) := by
      rw [normalClosure_def]
      refine iSup_le fun f ↦ ?_
      let f' : K →ₐ[F] N :=
        f.codRestrict N.toSubalgebra fun x ↦ f.fieldRange_le_normalClosure ⟨x, rfl⟩
      let e : K ≃ₐ[F] ι.fieldRange := AlgEquiv.ofInjectiveField ι
      let σ : ι.fieldRange →ₐ[F] N := f'.comp e.symm.toAlgHom
      rintro _ ⟨x, rfl⟩
      refine ⟨σ (e x), σ.fieldRange_le_normalClosure ⟨e x, rfl⟩, ?_⟩
      change ((f' (e.symm (e x)) : ↥N) : A) = f x
      rw [e.symm_apply_apply]
      rfl
    exact hle hy
  obtain ⟨z, hz, hyz⟩ := hy_mem
  have hzy : z = ⟨y, hy⟩ := Subtype.ext hyz
  exact hzy ▸ hz

/-- Existence of a finite Galois closure `M` of `K(X) / K(h)` equipped with an embedding
`ι : K(X) →ₐ[K(h)] M` whose normal closure is `⊤`, constructed via `AlgebraicClosure K⟮h⟯`
without introducing global `Algebra` instances. -/
theorem exists_galoisClosure {K : Type u} [Field K] (h : RatFunc K)
    (hh : ¬ ∃ c : K, h = RatFunc.C c) [Algebra.IsSeparable K⟮h⟯ (RatFunc K)] :
    ∃ (M : Type u) (_ : Field M) (_ : Algebra K M) (_ : Algebra K⟮h⟯ M)
      (_ : IsScalarTower K K⟮h⟯ M) (_ : FiniteDimensional K⟮h⟯ M)
      (_ : IsGalois K⟮h⟯ M) (ι : RatFunc K →ₐ[K⟮h⟯] M),
      IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤ := by
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  have : Algebra.IsAlgebraic K⟮h⟯ (RatFunc K) := Algebra.IsAlgebraic.of_finite K⟮h⟯ (RatFunc K)
  let A := AlgebraicClosure ↥K⟮h⟯
  let N := IntermediateField.normalClosure ↥K⟮h⟯ (RatFunc K) A
  have hsepN : Algebra.IsSeparable ↥K⟮h⟯ N := by
    have hsep_range (f : RatFunc K →ₐ[↥K⟮h⟯] A) : Algebra.IsSeparable ↥K⟮h⟯ f.fieldRange :=
      AlgEquiv.Algebra.isSeparable (AlgEquiv.ofInjectiveField f)
    apply (le_separableClosure_iff ↥K⟮h⟯ A N).mp
    dsimp only [N]
    rw [normalClosure_def]
    exact iSup_le fun f ↦ le_separableClosure ↥K⟮h⟯ A f.fieldRange
  have hgalN : IsGalois ↥K⟮h⟯ N := ⟨⟩
  let g₀ : RatFunc K →ₐ[↥K⟮h⟯] A := IsAlgClosed.lift (R := ↥K⟮h⟯) (S := RatFunc K) (M := A)
  let ι : RatFunc K →ₐ[↥K⟮h⟯] N :=
    g₀.codRestrict N.toSubalgebra fun x ↦ g₀.fieldRange_le_normalClosure ⟨x, rfl⟩
  let instAlgKN : Algebra K ↥N := ((algebraMap ↥K⟮h⟯ ↥N).comp (algebraMap K ↥K⟮h⟯)).toAlgebra
  have instTower : IsScalarTower K ↥K⟮h⟯ ↥N := .of_algebraMap_eq fun _ ↦ rfl
  have hnorm : IntermediateField.normalClosure ↥K⟮h⟯ ι.fieldRange ↥N = ⊤ :=
    normalClosure_codRestrict_eq_top g₀
  exact ⟨↥N, inferInstance, instAlgKN, inferInstance, instTower, inferInstance, hgalN, ι, hnorm⟩

section LemmaM

variable {K M : Type*} [Field K] [Field M] (h : RatFunc K)
variable [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
variable [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]

/-- Lemma `\ref{M}` (i) (`maina.tex:570`): for a Galois closure `M` of `K(X) / K(h)`, a place `P`
of `K(h)` splits completely in `K(X)` if and only if it splits completely in `M`. -/
theorem isSplitCompletely_ratFunc_iff_isSplitCompletely (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤)
    (P : TauCeti.Place K K⟮h⟯) :
    P.IsSplitCompletely (k' := K) (F' := RatFunc K) ↔
      P.IsSplitCompletely (k' := K) (F' := M) := by
  have hF : TauCeti.IsFunctionField K K⟮h⟯ :=
    Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
  let e : RatFunc K ≃ₐ[K⟮h⟯] ↥ι.fieldRange :=
    AlgEquiv.ofBijective
      (ι.codRestrict ι.fieldRange.toSubalgebra fun x ↦ ⟨x, rfl⟩)
      ⟨fun _ _ hx ↦ ι.injective (congrArg Subtype.val hx), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩
  rw [TauCeti.Place.isSplitCompletely_iff_of_algEquiv P e,
    TauCeti.Place.isSplitCompletely_iff_forall_decompositionSubgroup_le hF P ι.fieldRange,
    ← TauCeti.Place.isSplitCompletely_iff_of_algEquiv P
      (IntermediateField.topEquiv (F := K⟮h⟯) (E := M)),
    TauCeti.Place.isSplitCompletely_iff_forall_decompositionSubgroup_le hF P ⊤,
    IntermediateField.fixingSubgroup_top]
  refine ⟨fun hsub Q hQ σ hσ ↦ ?_, fun hbot Q hQ ↦ (hbot Q hQ).trans bot_le⟩
  · have htop : (⊤ : IntermediateField K⟮h⟯ M) ≤
        IntermediateField.fixedField (Subgroup.zpowers σ) := by
      rw [← hnorm, IntermediateField.normalClosure_def'']
      refine iSup_le fun τ ↦ ?_
      rw [IntermediateField.le_fixedField_iff_le_fixingSubgroup, Subgroup.zpowers_le,
        IntermediateField.mem_fixingSubgroup_iff]
      rintro _ ⟨y, hy, rfl⟩
      have hQ' : (τ⁻¹ • Q).restrict K K⟮h⟯ = P := by
        rwa [TauCeti.Place.restrict_smul]
      have hconj : τ⁻¹ * σ * τ ∈ (τ⁻¹ • Q).integers.decompositionSubgroup K⟮h⟯ := by
        rw [TauCeti.Place.decompositionSubgroup_integers_smul]
        exact ⟨σ, hσ, rfl⟩
      have hfix : (τ⁻¹ * σ * τ) y = y := (hsub (τ⁻¹ • Q) hQ' hconj) ⟨y, hy⟩
      have happly := congrArg τ hfix
      simpa [AlgEquiv.mul_apply] using happly
    rw [IntermediateField.le_fixedField_iff_le_fixingSubgroup,
      IntermediateField.fixingSubgroup_top, Subgroup.zpowers_le] at htop
    exact htop

/-- Lemma `\ref{M}` (ii) (`maina.tex:571`): for a Galois closure `M` of `K(X) / K(h)`, a place `P`
of `K(h)` is unramified in `K(X)` if and only if it is unramified in `M`. -/
theorem isUnramified_ratFunc_iff_isUnramified (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤)
    (P : TauCeti.Place K K⟮h⟯) :
    P.IsUnramified (k' := K) (F' := RatFunc K) ↔
      P.IsUnramified (k' := K) (F' := M) := by
  have hF : TauCeti.IsFunctionField K K⟮h⟯ :=
    Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
  let e : RatFunc K ≃ₐ[K⟮h⟯] ↥ι.fieldRange :=
    AlgEquiv.ofBijective
      (ι.codRestrict ι.fieldRange.toSubalgebra fun x ↦ ⟨x, rfl⟩)
      ⟨fun _ _ hx ↦ ι.injective (congrArg Subtype.val hx), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩
  rw [TauCeti.Place.isUnramified_iff_of_algEquiv P e,
    ← TauCeti.Place.isUnramified_normalClosure_iff hF P ι.fieldRange,
    TauCeti.Place.isUnramified_iff_of_algEquiv P
      ((IntermediateField.equivOfEq hnorm).trans IntermediateField.topEquiv)]

/-- The branch locus of `M / K(h)` coincides with the branch locus of `K(X) / K(h)`. -/
theorem branchPlaces_adjoin_eq_branchPlaces_ratFunc (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤) :
    TauCeti.Place.branchPlaces (k := K) (F := K⟮h⟯) K M =
      TauCeti.Place.branchPlaces (k := K) (F := K⟮h⟯) K (RatFunc K) := by
  ext P
  simp only [TauCeti.Place.mem_branchPlaces_iff]
  exact (isUnramified_ratFunc_iff_isUnramified h hh ι hnorm P).not.symm

end LemmaM

section GoodConstantField

variable {K : Type*} [Field K]

/-- Proposition `\ref{not good}` (`maina.tex:581-583`): if a non-constant rational function `h` is
good, then the exact constant field of the Galois closure `M` of `K(X) / K(h)` is `K`. -/
theorem isIntegrallyClosedIn_of_isGood [DecidableEq K] (h : RatFunc K)
    (hh : ¬ ∃ c : K, h = RatFunc.C c) (M : Type*) [Field M] [Algebra K M] [Algebra K⟮h⟯ M]
    [IsScalarTower K K⟮h⟯ M] [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤)
    (hgood : IsGood h) :
    IsIntegrallyClosedIn K M := by
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  obtain ⟨b, hb⟩ := (isGood_def h).mp hgood
  have hsplit_rf : (placeAdjoin h hh b).IsSplitCompletely (k' := K) (F' := RatFunc K) :=
    (ncard_ratFiber_eq_ratDeg_iff_isSplitCompletely h hh b).mp hb
  have hsplit_M : (placeAdjoin h hh b).IsSplitCompletely (k' := K) (F' := M) :=
    (isSplitCompletely_ratFunc_iff_isSplitCompletely h hh ι hnorm (placeAdjoin h hh b)).mp hsplit_rf
  have hF : TauCeti.IsFunctionField K K⟮h⟯ :=
    Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
  have hM : TauCeti.IsFunctionField K M := hF.finite_extension
  obtain ⟨P', hP'⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hF hM
    (placeAdjoin h hh b)
  exact TauCeti.Place.isIntegrallyClosedIn_of_degree_eq_one P'
    (hsplit_M.degree_eq_one (placeAdjoin_degree h hh b) hP')

end GoodConstantField

end GaloisClosure

section ResidueAndFrobenius

variable {K F M : Type*} [Field K] [Field F] [Field M]
variable [Algebra K F] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
variable [FiniteDimensional F M] [IsGalois F M]

private lemma finite_residueField_of_isFunctionField [Finite K]
    (hF : TauCeti.IsFunctionField K F) (P : TauCeti.Place K F) : Finite P.ResidueField := by
  have : FiniteDimensional K P.ResidueField := TauCeti.Place.finiteDimensional_residueField P hF
  exact Module.finite_of_finite (R := K)

/-- Over a finite constant field `K`, every residue extension in `M / F` is separable (and hence
Galois, since it is normal). -/
theorem isSeparable_residueField_of_finite [Finite K] (hF : TauCeti.IsFunctionField K F)
    (P' : TauCeti.Place K M) :
    Algebra.IsSeparable (P'.restrict K F).ResidueField P'.ResidueField := by
  have hM : TauCeti.IsFunctionField K M := hF.finite_extension
  have : Finite (P'.restrict K F).ResidueField :=
    finite_residueField_of_isFunctionField hF (P'.restrict K F)
  have : Finite P'.ResidueField := finite_residueField_of_isFunctionField hM P'
  have : Algebra.IsAlgebraic (P'.restrict K F).ResidueField P'.ResidueField :=
    Algebra.IsAlgebraic.of_finite _ _
  exact inferInstance

/-- Over a finite constant field `K`, every residue extension in `M / F` is Galois. -/
theorem isGalois_residueField_of_finite [Finite K] (hF : TauCeti.IsFunctionField K F)
    (P' : TauCeti.Place K M) :
    IsGalois (P'.restrict K F).ResidueField P'.ResidueField := by
  have := TauCeti.Place.normal_residueField F P'
  have := isSeparable_residueField_of_finite (M := M) hF P'
  exact ⟨⟩

/-- **Theorem 4 (`maina.tex:635-648`, Stichtenoth 2009)**: for a place `P'` of a finite Galois
extension `M / F` over a finite constant field `K`, the residue field extension
`F'_{P'} / F_P` is Galois, and `D(P' ∣ P) → Gal(F'_{P'} / F_P)` (`σ ↦ (z(P') ↦ (σ z)(P'))`)
is a surjective homomorphism with kernel `I(P' ∣ P)`. -/
theorem residueAut_surjective_and_ker_eq_inertia [Finite K] (hF : TauCeti.IsFunctionField K F)
    (P' : TauCeti.Place K M) :
    IsGalois (P'.restrict K F).ResidueField P'.ResidueField ∧
      (∀ (σ : P'.integers.decompositionSubgroup F) (z : P'.integers),
        TauCeti.Place.residueAut F P' σ (IsLocalRing.residue P'.integers z) =
          IsLocalRing.residue P'.integers (σ • z)) ∧
      Function.Surjective (TauCeti.Place.residueAut F P') ∧
      (TauCeti.Place.residueAut F P').ker = P'.integers.inertiaSubgroup F :=
  ⟨isGalois_residueField_of_finite hF P',
    fun σ z ↦ TauCeti.Place.residueAut_residue F P' σ z,
    TauCeti.Place.residueAut_surjective F P',
    TauCeti.Place.ker_residueAut F P'⟩

/-- **Theorem 4 (`maina.tex:645-647`, Stichtenoth 2009)**: canonical group isomorphism
`D(P' ∣ P) / I(P' ∣ P) ≃* Gal(F'_{P'} / F_P)`. -/
noncomputable def decompositionQuotientInertiaEquiv_of_finite (P' : TauCeti.Place K M) :
    P'.integers.decompositionSubgroup F ⧸ P'.integers.inertiaSubgroup F ≃*
      (P'.ResidueField ≃ₐ[(P'.restrict K F).ResidueField] P'.ResidueField) :=
  TauCeti.Place.decompositionQuotientInertiaEquiv F P'

/-- Over a finite constant field `K`, the inertia group `I(P' ∣ P)` has order `e(P' ∣ P)`. -/
theorem card_inertiaSubgroup_of_finite [Finite K] (hF : TauCeti.IsFunctionField K F)
    (P' : TauCeti.Place K M) :
    Nat.card (P'.integers.inertiaSubgroup F) = TauCeti.Place.ramificationIdx F P' := by
  have := isSeparable_residueField_of_finite (M := M) hF P'
  exact TauCeti.Place.card_inertiaSubgroup F P'

/-- Over a finite constant field `K`, the residue automorphism group has order `f(P' ∣ P)`. -/
theorem card_residueFieldAut_of_finite [Finite K] (hF : TauCeti.IsFunctionField K F)
    (P' : TauCeti.Place K M) :
    Nat.card (P'.ResidueField ≃ₐ[(P'.restrict K F).ResidueField] P'.ResidueField) =
      TauCeti.Place.relativeDegree K F P' := by
  have := isSeparable_residueField_of_finite (M := M) hF P'
  exact TauCeti.Place.card_residueFieldAut F P'

/-- Existence of a Frobenius automorphism `τ ∈ D(P' ∣ P)` at a rational place `P` of `F / K`
inducing `z ↦ z ^ q` on `P'.ResidueField` and generating the residue Galois group
(`maina.tex:656-660`). -/
theorem exists_frobenius_of_degree_eq_one [Fintype K] (hF : TauCeti.IsFunctionField K F)
    (P' : TauCeti.Place K M) (hP : (P'.restrict K F).degree = 1) :
    ∃ τ : P'.integers.decompositionSubgroup F,
      (∀ z : P'.ResidueField,
        TauCeti.Place.residueAut F P' τ z = z ^ Fintype.card K) ∧
      orderOf (TauCeti.Place.residueAut F P' τ) = TauCeti.Place.relativeDegree K F P' := by
  have hM : TauCeti.IsFunctionField K M := hF.finite_extension
  have : Finite P'.ResidueField := finite_residueField_of_isFunctionField hM P'
  have : Fintype P'.ResidueField := Fintype.ofFinite _
  have : Algebra.IsAlgebraic K P'.ResidueField := Algebra.IsAlgebraic.of_finite K P'.ResidueField
  let φ : P'.ResidueField ≃ₐ[K] P'.ResidueField :=
    FiniteField.frobeniusAlgEquivOfAlgebraic K P'.ResidueField
  let φ' : P'.ResidueField ≃ₐ[(P'.restrict K F).ResidueField] P'.ResidueField :=
    AlgEquiv.ofRingEquiv (f := φ.toRingEquiv) fun y ↦ by
      obtain ⟨c, hc⟩ :=
        (TauCeti.Place.degree_eq_one_iff_algebraMap_surjective (P'.restrict K F)).mp hP y
      rw [← hc, TauCeti.Place.algebraMap_residueField_algebraMap P' c]
      exact φ.commutes c
  obtain ⟨τ, hτ⟩ := TauCeti.Place.residueAut_surjective F P' φ'
  refine ⟨τ, fun z ↦ ?_, ?_⟩
  · rw [hτ]
    exact FiniteField.coe_frobeniusAlgEquivOfAlgebraic K P'.ResidueField ▸ rfl
  · have hord_eq : orderOf φ' = orderOf φ := by
      have hpow_eq : ∀ (k : ℕ) (z : P'.ResidueField), (φ' ^ k) z = (φ ^ k) z := fun k z ↦ by
        induction k generalizing z with
        | zero => rfl
        | succ k ih =>
            rw [pow_succ, AlgEquiv.mul_apply, ih, pow_succ, AlgEquiv.mul_apply]
            rfl
      refine orderOf_eq_of_pow_and_pow_div_prime ?_ ?_
      · ext z
        rw [hpow_eq, pow_orderOf_eq_one, AlgEquiv.one_apply, AlgEquiv.one_apply]
      · intro r hr hdvd hpow
        have : φ ^ (orderOf φ / r) = 1 := by
          ext z
          rw [← hpow_eq, hpow, AlgEquiv.one_apply, AlgEquiv.one_apply]
        exact absurd this (pow_ne_one_of_lt_orderOf
          (Nat.div_pos (Nat.le_of_dvd (orderOf_pos φ) hdvd) hr.pos).ne'
          (Nat.div_lt_self (orderOf_pos φ) hr.one_lt))
    rw [hτ, hord_eq, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
      ← TauCeti.Place.degree_eq_finrank,
      TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree K F P', hP, one_mul]

/-- At a rational place `P` of `F / K`, the relative degree `f(P' ∣ P)` equals `1` if and only if
the identity automorphism acts as a Frobenius for `P` (`maina.tex:662`). -/
theorem relativeDegree_eq_one_iff_frobenius_one [Fintype K] (hF : TauCeti.IsFunctionField K F)
    (P' : TauCeti.Place K M) (hP : (P'.restrict K F).degree = 1) :
    TauCeti.Place.relativeDegree K F P' = 1 ↔
      ∀ z : P'.ResidueField, TauCeti.Place.residueAut F P' 1 z = z ^ Fintype.card K := by
  have hM : TauCeti.IsFunctionField K M := hF.finite_extension
  have : Finite P'.ResidueField := finite_residueField_of_isFunctionField hM P'
  have : Fintype P'.ResidueField := Fintype.ofFinite _
  have : Algebra.IsAlgebraic K P'.ResidueField := Algebra.IsAlgebraic.of_finite K P'.ResidueField
  simp only [map_one, AlgEquiv.one_apply]
  have hdeg : P'.degree = TauCeti.Place.relativeDegree K F P' := by
    rw [TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree K F P', hP, one_mul]
  constructor
  · intro hf z
    have hP'1 : P'.degree = 1 := hdeg.trans hf
    obtain ⟨c, rfl⟩ :=
      (TauCeti.Place.degree_eq_one_iff_algebraMap_surjective P').mp hP'1 z
    rw [← map_pow, FiniteField.pow_card]
  · intro hz
    have h1 : FiniteField.frobeniusAlgEquivOfAlgebraic K P'.ResidueField = 1 := by
      ext z
      rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
      exact (hz z).symm
    have hfin := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K P'.ResidueField
    rw [h1, orderOf_one, ← TauCeti.Place.degree_eq_finrank, hdeg] at hfin
    exact hfin.symm

end ResidueAndFrobenius

section SplittingCount

/-- The common relative degree `f(P)` of all places of a Galois extension `F' / F` lying over
`P : TauCeti.Place k F` (totalized to `0` when no place lies above `P`). -/
noncomputable def relativeDegreeIn {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : TauCeti.Place k F) (F' : Type*) [Field F'] [Algebra F F'] [Algebra k F']
    [IsScalarTower k F F'] [Algebra.IsIntegral F F'] : ℕ :=
  by
    classical
    exact if h : ∃ P' : TauCeti.Place k F', P'.restrict k F = P then
      TauCeti.Place.relativeDegree k F h.choose else 0

lemma relativeDegreeIn_def {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : TauCeti.Place k F) (F' : Type*) [Field F'] [Algebra F F'] [Algebra k F']
    [IsScalarTower k F F'] [Algebra.IsIntegral F F'] :
    relativeDegreeIn P F' =
      (by classical
        exact if h : ∃ P' : TauCeti.Place k F', P'.restrict k F = P then
          TauCeti.Place.relativeDegree k F h.choose else 0) := by rfl

lemma relativeDegreeIn_eq_relativeDegree {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra F F'] [Algebra k F'] [IsScalarTower k F F']
    [FiniteDimensional F F'] [IsGalois F F'] {P : TauCeti.Place k F} {P' : TauCeti.Place k F'}
    (hP' : P'.restrict k F = P) :
    relativeDegreeIn P F' = TauCeti.Place.relativeDegree k F P' := by
  classical
  rw [relativeDegreeIn_def]
  split_ifs with hex
  · exact TauCeti.Place.relativeDegree_eq_of_restrict_eq (by rw [hex.choose_spec, hP'])
  · exact absurd ⟨P', hP'⟩ hex

/-- Over finite `K`, `P : Place K F` is unramified in a Galois function-field extension `M / F`
if and only if `P.ramificationIdxIn M = 1`. -/
theorem isUnramified_iff_ramificationIdxIn_eq_one {K F M : Type*} [Field K] [Finite K]
    [Field F] [Field M] [Algebra K F] [Algebra K M] [Algebra F M] [IsScalarTower K F M]
    [FiniteDimensional F M] [IsGalois F M] (hF : TauCeti.IsFunctionField K F)
    (P : TauCeti.Place K F) :
    P.IsUnramified (k' := K) (F' := M) ↔ P.ramificationIdxIn M = 1 := by
  have hM : TauCeti.IsFunctionField K M := hF.finite_extension
  constructor
  · intro hU
    obtain ⟨P', hP'⟩ := hU.exists_restrict_eq
    rw [TauCeti.Place.ramificationIdxIn_eq_ramificationIdx hP']
    exact hU.ramificationIdx_eq_one hP'
  · intro h1
    rw [TauCeti.Place.isUnramified_iff]
    refine ⟨TauCeti.Place.restrict_surjective_of_finiteDimensional hF hM P, fun P' hP' ↦ ⟨?_, ?_⟩⟩
    · rw [← TauCeti.Place.ramificationIdxIn_eq_ramificationIdx hP']
      exact h1
    · exact isSeparable_residueField_of_finite (M := M) hF P'

/-- Finite set `R¹_h` of rational ramified places of `K(h)` in `K(X) / K(h)` (equivalently in any
Galois closure `M / K(h)` by Lemma `\ref{M}`). -/
noncomputable def ramifiedDegOneFinset {K : Type*} [Field K] [Finite K] (h : RatFunc K)
    (hh : ¬ ∃ c : K, h = RatFunc.C c) : Finset (TauCeti.Place K K⟮h⟯) :=
  by
    classical
    have : Fintype K := Fintype.ofFinite K
    have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
    have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
    exact (Finset.univ.image (placeAdjoin h hh)).filter
      fun P ↦ ¬ P.IsUnramified (k' := K) (F' := RatFunc K)

lemma mem_ramifiedDegOneFinset_iff {K : Type*} [Field K] [Finite K] (h : RatFunc K)
    (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra.IsIntegral K⟮h⟯ (RatFunc K)]
    (P : TauCeti.Place K K⟮h⟯) :
    P ∈ ramifiedDegOneFinset h hh ↔
      P.degree = 1 ∧ ¬ P.IsUnramified (k' := K) (F' := RatFunc K) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  simp only [ramifiedDegOneFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and]
  simp_rw [eq_comm (b := P), eq_placeAdjoin_iff_degree_eq_one h hh]

lemma mem_ramifiedDegOneFinset_iff_galois {K M : Type*} [Field K] [Finite K] [Field M]
    (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤)
    (P : TauCeti.Place K K⟮h⟯) :
    P ∈ ramifiedDegOneFinset h hh ↔
      P.degree = 1 ∧ ¬ P.IsUnramified (k' := K) (F' := M) := by
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  rw [mem_ramifiedDegOneFinset_iff h hh P,
    isUnramified_ratFunc_iff_isUnramified h hh ι hnorm P]

/-- The subset of `R¹_h` consisting of ramified rational places `P` of `K(h)` with relative
degree `f(P) = 1` in `M / K(h)`. -/
noncomputable def ramifiedDegOneRelativeOneFinset {K : Type*} [Field K] [Finite K]
    (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c) (M : Type*) [Field M]
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [IsGalois K⟮h⟯ M] : Finset (TauCeti.Place K K⟮h⟯) :=
  by
    classical
    exact (ramifiedDegOneFinset h hh).filter fun P ↦ relativeDegreeIn P M = 1

lemma mem_ramifiedDegOneRelativeOneFinset_iff {K M : Type*} [Field K] [Finite K] [Field M]
    (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [IsGalois K⟮h⟯ M] (P : TauCeti.Place K K⟮h⟯) :
    P ∈ ramifiedDegOneRelativeOneFinset h hh M ↔
      P ∈ ramifiedDegOneFinset h hh ∧ relativeDegreeIn P M = 1 := by
  classical
  simp [ramifiedDegOneRelativeOneFinset]

lemma ramifiedDegOneRelativeOneFinset_subset {K : Type*} [Field K] [Finite K]
    (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c) (M : Type*) [Field M]
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [IsGalois K⟮h⟯ M] :
    ramifiedDegOneRelativeOneFinset h hh M ⊆ ramifiedDegOneFinset h hh :=
  fun _ hP ↦ (mem_ramifiedDegOneRelativeOneFinset_iff h hh _).mp hP |>.1

/-- Over finite `K`, the set of rational places of `M` is finite. -/
theorem finite_rationalPlaces_of_finite {K : Type*} [Field K] [Finite K]
    (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c) (M : Type*) [Field M]
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [Algebra.IsIntegral K⟮h⟯ M] :
    Finite {P' : TauCeti.Place K M // P'.degree = 1} := by
  let SigmaT := Σ b : Option K, {P' : TauCeti.Place K M // P'.restrict K K⟮h⟯ = placeAdjoin h hh b}
  have : Finite SigmaT := inferInstance
  refine Finite.of_injective (β := SigmaT)
    (fun P' : {P' : TauCeti.Place K M // P'.degree = 1} ↦ ?_) ?_
  · have hPdeg : (P'.1.restrict K K⟮h⟯).degree = 1 := by
      have hmul := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree K K⟮h⟯ P'.1
      rw [P'.2] at hmul
      exact Nat.eq_one_of_mul_eq_one_right hmul.symm
    let b := ((eq_placeAdjoin_iff_degree_eq_one h hh (P'.1.restrict K K⟮h⟯)).mpr hPdeg).choose
    have hb : P'.1.restrict K K⟮h⟯ = placeAdjoin h hh b :=
      ((eq_placeAdjoin_iff_degree_eq_one h hh (P'.1.restrict K K⟮h⟯)).mpr hPdeg).choose_spec
    exact (⟨b, ⟨P'.1, hb⟩⟩ : SigmaT)
  · intro P₁ P₂ h12
    have hval := congrArg (fun x : SigmaT ↦ x.2.1) h12
    exact Subtype.ext hval

private lemma card_fib_eq_div_ramificationIdx {K M : Type*} [Field K] [Field M]
    (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    (P : TauCeti.Place K K⟮h⟯) (hrel : relativeDegreeIn P M = 1) :
    {P' : TauCeti.Place K M | P'.restrict K K⟮h⟯ = P}.ncard =
      Nat.card (M ≃ₐ[K⟮h⟯] M) / P.ramificationIdxIn M := by
  have hF : TauCeti.IsFunctionField K K⟮h⟯ :=
    Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
  have hM : TauCeti.IsFunctionField K M := hF.finite_extension
  obtain ⟨P', hP'⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hF hM P
  dsimp only at hP'
  have hfund := TauCeti.Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank
    (k := K) (F := K⟮h⟯) P'
  rw [hP', ← TauCeti.Place.ramificationIdxIn_eq_ramificationIdx hP',
    ← relativeDegreeIn_eq_relativeDegree hP', hrel, mul_one,
    ← IsGalois.card_aut_eq_finrank K⟮h⟯ M] at hfund
  have hpos : 0 < P.ramificationIdxIn M := TauCeti.Place.ramificationIdxIn_pos hM
  exact Nat.eq_div_of_mul_eq_left hpos.ne' hfund

private lemma ncard_ratFiber_eq_ratDeg_iff {K : Type*} [Field K] [DecidableEq K]
    (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c) (b : Option K)
    [Algebra.IsIntegral K⟮h⟯ (RatFunc K)] :
    (ratFiber h b).ncard = ratDeg h ↔
      (placeAdjoin h hh b).IsSplitCompletely (k' := K) (F' := RatFunc K) :=
  ncard_ratFiber_eq_ratDeg_iff_isSplitCompletely h hh b

/-- Cleared-denominator natural-number identity for Theorem `\ref{split}` (`maina.tex:672-684`):
proved by double counting rational places of `M` over rational places of `K(h)`. -/
theorem natCard_rationalPlaces_galoisClosure {K M : Type*} [Field K] [Finite K] [DecidableEq K]
    [Field M] (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤) :
    Nat.card {P' : TauCeti.Place K M // P'.degree = 1} =
      (tSplitOne h).ncard * Nat.card (M ≃ₐ[K⟮h⟯] M) +
        ∑ P ∈ ramifiedDegOneRelativeOneFinset h hh M,
          Nat.card (M ≃ₐ[K⟮h⟯] M) / P.ramificationIdxIn M := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  have hF : TauCeti.IsFunctionField K K⟮h⟯ :=
    Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
  have hM : TauCeti.IsFunctionField K M := hF.finite_extension
  let degOneK := Finset.univ.image (placeAdjoin h hh)
  have hbij : Set.BijOn (placeAdjoin h hh) (Finset.univ : Finset (Option K)) degOneK :=
    ⟨fun b _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ b),
      (placeAdjoin_injective h hh).injOn, fun P hP ↦ by
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hP
        exact ⟨b, Finset.mem_univ b, rfl⟩⟩
  let fibRat : TauCeti.Place K K⟮h⟯ → Finset (TauCeti.Place K M) := fun P ↦
    (TauCeti.Place.finite_setOf_restrict_eq (k' := K) K K⟮h⟯ P).toFinset.filter
      fun P' ↦ P'.degree = 1
  have hmem_fibRat (P : TauCeti.Place K K⟮h⟯) (P' : TauCeti.Place K M) :
      P' ∈ fibRat P ↔ P'.restrict K K⟮h⟯ = P ∧ P'.degree = 1 := by
    simp [fibRat]
  have hrat_eq : {P' : TauCeti.Place K M // P'.degree = 1} ≃
      ↥(degOneK.biUnion fibRat) := by
    refine ⟨fun P' ↦ ⟨P'.1, Finset.mem_biUnion.mpr ⟨P'.1.restrict K K⟮h⟯, ?_, ?_⟩⟩,
      fun P' ↦ ⟨P'.1, ?_⟩, fun P' ↦ Subtype.ext rfl, fun P' ↦ Subtype.ext rfl⟩
    · have hPdeg : (P'.1.restrict K K⟮h⟯).degree = 1 := by
        have hmul := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree K K⟮h⟯ P'.1
        rw [P'.2] at hmul
        exact Nat.eq_one_of_mul_eq_one_right hmul.symm
      obtain ⟨b, hb⟩ := (eq_placeAdjoin_iff_degree_eq_one h hh _).mpr hPdeg
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb.symm⟩
    · exact (hmem_fibRat _ _).mpr ⟨rfl, P'.2⟩
    · obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp P'.2
      exact ((hmem_fibRat _ _).mp hmem).2
  have hdisj : (degOneK : Set (TauCeti.Place K K⟮h⟯)).PairwiseDisjoint fibRat := by
    intro P _ Q _ hPQ
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro P' hP' hQ'
    exact hPQ (((hmem_fibRat P P').mp hP').1.symm.trans ((hmem_fibRat Q P').mp hQ').1)
  have hcard_total : Nat.card {P' : TauCeti.Place K M // P'.degree = 1} =
      ∑ P ∈ degOneK, (fibRat P).card := by
    rw [Nat.card_congr hrat_eq, Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_biUnion hdisj]
  have hdegOne_mem (P : TauCeti.Place K K⟮h⟯) : P ∈ degOneK ↔ P.degree = 1 := by
    simp only [degOneK, Finset.mem_image, Finset.mem_univ, true_and]
    simp_rw [eq_comm (b := P), eq_placeAdjoin_iff_degree_eq_one h hh]
  let splitDegOne : Finset (TauCeti.Place K K⟮h⟯) := tSplitOneFin h |>.image (placeAdjoin h hh)
  have hsplit_sub : splitDegOne ⊆ degOneK :=
    Finset.image_subset_image (Finset.subset_univ _)
  have hram_sub : ramifiedDegOneRelativeOneFinset h hh M ⊆ degOneK := by
    intro P hP
    rw [hdegOne_mem]
    exact ((mem_ramifiedDegOneFinset_iff h hh P).mp
      (ramifiedDegOneRelativeOneFinset_subset h hh M hP)).1
  have hsplit_ram_disj : Disjoint splitDegOne (ramifiedDegOneRelativeOneFinset h hh M) := by
    rw [Finset.disjoint_left]
    intro P hPs hPr
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hPs
    rw [← Finset.mem_coe, coe_tSplitOneFin, mem_tSplitOne_iff,
      ncard_ratFiber_eq_ratDeg_iff h hh b,
      isSplitCompletely_ratFunc_iff_isSplitCompletely h hh ι hnorm] at hb
    have hram := ((mem_ramifiedDegOneFinset_iff_galois h hh ι hnorm _).mp
      (ramifiedDegOneRelativeOneFinset_subset h hh M hPr)).2
    apply hram
    rw [isUnramified_iff_ramificationIdxIn_eq_one hF]
    obtain ⟨P', hP'⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hF hM
      (placeAdjoin h hh b)
    rw [TauCeti.Place.ramificationIdxIn_eq_ramificationIdx hP']
    exact hb.ramificationIdx_eq_one hP'
  have hcard_split : (tSplitOne h).ncard = splitDegOne.card := by
    rw [ncard_tSplitOne_eq_card_tSplitOneFin,
      Finset.card_image_of_injective _ (placeAdjoin_injective h hh)]
  have hsum_split :
      ∑ P ∈ splitDegOne, (fibRat P).card =
        (tSplitOne h).ncard * Nat.card (M ≃ₐ[K⟮h⟯] M) := by
    rw [hcard_split, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hP
    rw [← Finset.mem_coe, coe_tSplitOneFin, mem_tSplitOne_iff,
      ncard_ratFiber_eq_ratDeg_iff h hh b,
      isSplitCompletely_ratFunc_iff_isSplitCompletely h hh ι hnorm] at hb
    have hfib_eq : (fibRat (placeAdjoin h hh b) : Set (TauCeti.Place K M)) =
        {P' : TauCeti.Place K M | P'.restrict K K⟮h⟯ = placeAdjoin h hh b} := by
      ext P'
      simp only [Finset.mem_coe, hmem_fibRat, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hP'
      exact hb.degree_eq_one (placeAdjoin_degree h hh b) hP'
    rw [← Set.ncard_coe_finset, hfib_eq,
      (TauCeti.Place.isSplitCompletely_def (placeAdjoin h hh b)).mp hb,
      IsGalois.card_aut_eq_finrank K⟮h⟯ M]
  have hsum_ram :
      ∑ P ∈ ramifiedDegOneRelativeOneFinset h hh M, (fibRat P).card =
        ∑ P ∈ ramifiedDegOneRelativeOneFinset h hh M,
          Nat.card (M ≃ₐ[K⟮h⟯] M) / P.ramificationIdxIn M := by
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    obtain ⟨hPram, hrel⟩ := (mem_ramifiedDegOneRelativeOneFinset_iff h hh P).mp hP
    have hPdeg : P.degree = 1 := (mem_ramifiedDegOneFinset_iff h hh P).mp hPram |>.1
    have hfib_eq : (fibRat P : Set (TauCeti.Place K M)) =
        {P' : TauCeti.Place K M | P'.restrict K K⟮h⟯ = P} := by
      ext P'
      simp only [Finset.mem_coe, hmem_fibRat, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hP'
      rw [TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree K K⟮h⟯ P', hP', hPdeg,
        ← relativeDegreeIn_eq_relativeDegree hP', hrel, mul_one]
    rw [← Set.ncard_coe_finset, hfib_eq]
    exact card_fib_eq_div_ramificationIdx h hh P hrel
  have hrest_zero :
      ∀ P ∈ degOneK, P ∉ splitDegOne ∪ ramifiedDegOneRelativeOneFinset h hh M →
        (fibRat P).card = 0 := by
    intro P hP hnotin
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro P' hP'
    obtain ⟨hres, hdeg1⟩ := (hmem_fibRat P P').mp hP'
    have hPdeg1 : P.degree = 1 := (hdegOne_mem P).mp hP
    have hrel1 : relativeDegreeIn P M = 1 := by
      rw [relativeDegreeIn_eq_relativeDegree hres]
      have hmul := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree K K⟮h⟯ P'
      rw [hdeg1, hres, hPdeg1, one_mul] at hmul
      exact hmul.symm
    apply hnotin
    by_cases hU : P.IsUnramified (k' := K) (F' := M)
    · refine Finset.mem_union_left _ ?_
      obtain ⟨b, rfl⟩ := (eq_placeAdjoin_iff_degree_eq_one h hh P).mpr hPdeg1
      refine Finset.mem_image.mpr ⟨b, ?_, rfl⟩
      rw [← Finset.mem_coe, coe_tSplitOneFin, mem_tSplitOne_iff,
        ncard_ratFiber_eq_ratDeg_iff h hh b,
        isSplitCompletely_ratFunc_iff_isSplitCompletely h hh ι hnorm]
      have he1 : TauCeti.Place.ramificationIdx K⟮h⟯ P' = 1 := hU.ramificationIdx_eq_one hres
      have hf1 : TauCeti.Place.relativeDegree K K⟮h⟯ P' = 1 := by
        rwa [← relativeDegreeIn_eq_relativeDegree hres]
      rw [← hres]
      exact (TauCeti.Place.isSplitCompletely_iff_ramificationIdx_eq_one_and_relativeDegree_eq_one
        P').mpr ⟨he1, hf1⟩
    · refine Finset.mem_union_right _ ?_
      rw [mem_ramifiedDegOneRelativeOneFinset_iff]
      exact ⟨(mem_ramifiedDegOneFinset_iff_galois h hh ι hnorm P).mpr ⟨hPdeg1, hU⟩, hrel1⟩
  rw [hcard_total, ← Finset.sum_subset (Finset.union_subset hsplit_sub hram_sub) hrest_zero,
    Finset.sum_union hsplit_ram_disj, hsum_split, hsum_ram]

/-- Theorem `\ref{split}` (`maina.tex:672-684`): exact real formula for `#T^1_split(h)` via
double counting rational places of the Galois closure `M`. -/
theorem ncard_tSplitOne_eq_real {K M : Type*} [Field K] [Finite K] [DecidableEq K]
    [Field M] (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤) :
    ((tSplitOne h).ncard : ℝ) =
      (Nat.card {P' : TauCeti.Place K M // P'.degree = 1} : ℝ) / Nat.card (M ≃ₐ[K⟮h⟯] M) -
        ∑ P ∈ ramifiedDegOneRelativeOneFinset h hh M, (1 : ℝ) / P.ramificationIdxIn M := by
  have hF : TauCeti.IsFunctionField K K⟮h⟯ :=
    Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
  have hM : TauCeti.IsFunctionField K M := hF.finite_extension
  have hG_pos : 0 < Nat.card (M ≃ₐ[K⟮h⟯] M) := by
    rw [IsGalois.card_aut_eq_finrank K⟮h⟯ M]
    exact Module.finrank_pos
  have hG_ne : (Nat.card (M ≃ₐ[K⟮h⟯] M) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hG_pos.ne'
  have hnat := natCard_rationalPlaces_galoisClosure h hh ι hnorm
  have hcast := congrArg (fun n : ℕ ↦ (n : ℝ)) hnat
  push_cast at hcast
  have hsum_cast :
      (∑ P ∈ ramifiedDegOneRelativeOneFinset h hh M,
          ((Nat.card (M ≃ₐ[K⟮h⟯] M) / P.ramificationIdxIn M : ℕ) : ℝ)) =
        (Nat.card (M ≃ₐ[K⟮h⟯] M) : ℝ) *
          ∑ P ∈ ramifiedDegOneRelativeOneFinset h hh M, (1 : ℝ) / P.ramificationIdxIn M := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    obtain ⟨_, hrel⟩ := (mem_ramifiedDegOneRelativeOneFinset_iff h hh P).mp hP
    obtain ⟨P', hP'⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hF hM P
    dsimp only at hP'
    have hfund := TauCeti.Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank
      (k := K) (F := K⟮h⟯) P'
    rw [hP', ← TauCeti.Place.ramificationIdxIn_eq_ramificationIdx hP',
      ← relativeDegreeIn_eq_relativeDegree hP', hrel, mul_one,
      ← IsGalois.card_aut_eq_finrank K⟮h⟯ M] at hfund
    have hdvd : P.ramificationIdxIn M ∣ Nat.card (M ≃ₐ[K⟮h⟯] M) :=
      ⟨_, hfund.symm.trans (mul_comm _ _)⟩
    have he_pos : 0 < P.ramificationIdxIn M := TauCeti.Place.ramificationIdxIn_pos hM
    rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr he_pos.ne'), mul_one_div]
  rw [hsum_cast] at hcast
  have hdiv := congrArg (· / (Nat.card (M ≃ₐ[K⟮h⟯] M) : ℝ)) hcast
  field_simp [hG_ne] at hdiv ⊢
  linarith

/-- Lemma `\ref{hasse}` (`maina.tex:841-846`, Hasse--Weil bound): for any function field `F / k`
over a finite exact constant field `k`, `|N_1(F) - (|k| + 1)| ≤ 2 · genus(F) · √|k|`. -/
theorem hasse_weil_bound {k F : Type*} [Field k] [Fintype k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    |(Nat.card {P : TauCeti.Place k F // P.degree = 1} : ℝ) - (Fintype.card k + 1)| ≤
      2 * (TauCeti.genus k F : ℝ) * Real.sqrt (Fintype.card k) := by
  have hserre := TauCeti.abs_natCard_rationalPlaces_sub_le_genus_mul_natSqrt_four_mul hF hex
  rw [Nat.card_eq_fintype_card (α := k)] at hserre
  have hsqrt_le : (Nat.sqrt (4 * Fintype.card k) : ℝ) ≤ 2 * Real.sqrt (Fintype.card k) := by
    rw [TauCeti.natSqrt_four_mul_eq_floor_two_sqrt]
    exact Nat.floor_le (by positivity)
  have hmul : (TauCeti.genus k F : ℝ) * (Nat.sqrt (4 * Fintype.card k) : ℝ) ≤
      2 * (TauCeti.genus k F : ℝ) * Real.sqrt (Fintype.card k) := by
    calc
      (TauCeti.genus k F : ℝ) * (Nat.sqrt (4 * Fintype.card k) : ℝ)
          ≤ (TauCeti.genus k F : ℝ) * (2 * Real.sqrt (Fintype.card k)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (Nat.cast_nonneg _)
      _ = 2 * (TauCeti.genus k F : ℝ) * Real.sqrt (Fintype.card k) := by ring
  exact hserre.trans hmul

/-- Real-valued upper bound in Corollary `\ref{estimate}` (`maina.tex:857`). -/
theorem ncard_tSplitOne_le_real {K M : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Field M] (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤)
    (hex : IsIntegrallyClosedIn K M) :
    ((tSplitOne h).ncard : ℝ) ≤
      ((Fintype.card K : ℝ) + 1 + 2 * (TauCeti.genus K M : ℝ) * Real.sqrt (Fintype.card K)) /
        Nat.card (M ≃ₐ[K⟮h⟯] M) := by
  have hF : TauCeti.IsFunctionField K K⟮h⟯ :=
    Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
  have hM : TauCeti.IsFunctionField K M := hF.finite_extension
  have hhw := (abs_le.mp (hasse_weil_bound hM hex)).2
  have hG_pos : (0 : ℝ) < Nat.card (M ≃ₐ[K⟮h⟯] M) := by
    rw [IsGalois.card_aut_eq_finrank K⟮h⟯ M]
    exact_mod_cast Module.finrank_pos (R := K⟮h⟯) (M := M)
  have hsum_nonneg :
      0 ≤ ∑ P ∈ ramifiedDegOneRelativeOneFinset h hh M, (1 : ℝ) / P.ramificationIdxIn M :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [ncard_tSplitOne_eq_real h hh ι hnorm]
  have h1 : (Nat.card {P' : TauCeti.Place K M // P'.degree = 1} : ℝ) /
      Nat.card (M ≃ₐ[K⟮h⟯] M) ≤
      ((Fintype.card K : ℝ) + 1 + 2 * (TauCeti.genus K M : ℝ) * Real.sqrt (Fintype.card K)) /
        Nat.card (M ≃ₐ[K⟮h⟯] M) := by
    refine div_le_div_of_nonneg_right ?_ hG_pos.le
    linarith
  linarith

/-- Real-valued lower bound in Corollary `\ref{estimate}` (`maina.tex:856`). -/
theorem le_ncard_tSplitOne_real {K M : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Field M] (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤)
    (hex : IsIntegrallyClosedIn K M) :
    ((Fintype.card K : ℝ) + 1 - 2 * (TauCeti.genus K M : ℝ) * Real.sqrt (Fintype.card K)) /
        Nat.card (M ≃ₐ[K⟮h⟯] M) - ((ramifiedDegOneFinset h hh).card : ℝ) / 2 ≤
      ((tSplitOne h).ncard : ℝ) := by
  have hF : TauCeti.IsFunctionField K K⟮h⟯ :=
    Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
  have hM : TauCeti.IsFunctionField K M := hF.finite_extension
  have hhw := (abs_le.mp (hasse_weil_bound hM hex)).1
  have hG_pos : (0 : ℝ) < Nat.card (M ≃ₐ[K⟮h⟯] M) := by
    rw [IsGalois.card_aut_eq_finrank K⟮h⟯ M]
    exact_mod_cast Module.finrank_pos (R := K⟮h⟯) (M := M)
  have hsum_le :
      ∑ P ∈ ramifiedDegOneRelativeOneFinset h hh M, (1 : ℝ) / P.ramificationIdxIn M ≤
        ((ramifiedDegOneFinset h hh).card : ℝ) / 2 := by
    calc
      ∑ P ∈ ramifiedDegOneRelativeOneFinset h hh M, (1 : ℝ) / P.ramificationIdxIn M
          ≤ ∑ _P ∈ ramifiedDegOneRelativeOneFinset h hh M, (1 : ℝ) / 2 := by
            refine Finset.sum_le_sum fun P hP ↦ ?_
            have hnotU : ¬ P.IsUnramified (k' := K) (F' := M) :=
              ((mem_ramifiedDegOneFinset_iff_galois h hh ι hnorm P).mp
                (ramifiedDegOneRelativeOneFinset_subset h hh M hP)).2
            have hne1 : P.ramificationIdxIn M ≠ 1 := by
              rwa [ne_eq, ← isUnramified_iff_ramificationIdxIn_eq_one hF]
            have hpos : 0 < P.ramificationIdxIn M :=
              TauCeti.Place.ramificationIdxIn_pos hM
            have h2 : (2 : ℝ) ≤ P.ramificationIdxIn M := by
              exact_mod_cast (show 2 ≤ P.ramificationIdxIn M by omega)
            exact one_div_le_one_div_of_le (by norm_num) h2
      _ = ((ramifiedDegOneRelativeOneFinset h hh M).card : ℝ) / 2 := by
            simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ((ramifiedDegOneFinset h hh).card : ℝ) / 2 := by
            refine div_le_div_of_nonneg_right ?_ (by norm_num)
            exact_mod_cast Finset.card_le_card (ramifiedDegOneRelativeOneFinset_subset h hh M)
  rw [ncard_tSplitOne_eq_real h hh ι hnorm]
  have h1 : ((Fintype.card K : ℝ) + 1 - 2 * (TauCeti.genus K M : ℝ) * Real.sqrt (Fintype.card K)) /
      Nat.card (M ≃ₐ[K⟮h⟯] M) ≤
      (Nat.card {P' : TauCeti.Place K M // P'.degree = 1} : ℝ) / Nat.card (M ≃ₐ[K⟮h⟯] M) := by
    refine div_le_div_of_nonneg_right ?_ hG_pos.le
    linarith
  linarith

/-- Corollary `\ref{estimate}` (`maina.tex:852-861`): integer ceiling lower bound and floor upper
bound for `#T^1_split(h)`. -/
theorem estimate_tSplitOne {K M : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Field M] (h : RatFunc K) (hh : ¬ ∃ c : K, h = RatFunc.C c)
    [Algebra K M] [Algebra K⟮h⟯ M] [IsScalarTower K K⟮h⟯ M]
    [FiniteDimensional K⟮h⟯ M] [IsGalois K⟮h⟯ M]
    (ι : RatFunc K →ₐ[K⟮h⟯] M)
    (hnorm : IntermediateField.normalClosure K⟮h⟯ ι.fieldRange M = ⊤)
    (hex : IsIntegrallyClosedIn K M) :
    ⌈((Fintype.card K : ℝ) + 1 - 2 * (TauCeti.genus K M : ℝ) * Real.sqrt (Fintype.card K)) /
        Nat.card (M ≃ₐ[K⟮h⟯] M) - ((ramifiedDegOneFinset h hh).card : ℝ) / 2⌉ ≤
      ((tSplitOne h).ncard : ℤ) ∧
    ((tSplitOne h).ncard : ℤ) ≤
      ⌊((Fintype.card K : ℝ) + 1 + 2 * (TauCeti.genus K M : ℝ) * Real.sqrt (Fintype.card K)) /
        Nat.card (M ≃ₐ[K⟮h⟯] M)⌋ := by
  refine ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
  · simpa using le_ncard_tSplitOne_real h hh ι hnorm hex
  · simpa using ncard_tSplitOne_le_real h hh ι hnorm hex

end SplittingCount

end Papers.arxiv_2605_11465
