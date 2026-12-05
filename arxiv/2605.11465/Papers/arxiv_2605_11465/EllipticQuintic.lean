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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2605_11465.EvalP1
public import Papers.arxiv_2605_11465.FunctionFieldTheory
public import Papers.arxiv_2605_11465.GoodRationalLRC

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import TauCeti.FieldTheory.FunctionField.Different.Galois
import TauCeti.FieldTheory.FunctionField.Radical.Genus

/-!
# Non-Galois Elliptic Quintic Construction, `F_67` Witness, and Table 1 Counts

Formalizes the non-Galois `r = 4` quintic rational function construction via the elliptic curve
`E : y^2 - y = x^3 - x^2`, its dihedral `D_10` Galois closure, the Hasse--Weil/Hurwitz lower bound
on `#T^1_split(h)`, the `F_67` optimal `[35, 20, 12]_67`-LRC of locality `4`, and all 17 exact
`#T^1_split(h)` counts of Table 1 from `arXiv:2605.11465v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `quinticRatFunc`, `quinticRatFunc_eq_partial_fraction`, `ratDeg_quinticRatFunc`,
  `isSeparable_quinticRatFunc`, `not_isGalois_quinticRatFunc`,
  `quinticRatFunc_not_adjoin_eq_polynomial`
- `quinticEllipticPoly`, `QuinticEllipticField`, `irreducible_quinticEllipticPoly`,
  `finrank_quinticEllipticField`, `finrank_adjoin_quinticEllipticField`,
  `genus_quinticEllipticField`, `isIntegrallyClosedIn_quinticEllipticField`,
  `card_aut_quinticEllipticField`, `isGalois_quinticEllipticField`,
  `normalClosure_quinticEllipticField`
- `le_ncard_tSplitOne_quinticRatFunc`, `quinticRatFunc_lowerBound_gt_polyUpperBound`
- `countSplitFive`, `quinticTableRatFunc`, `ncard_tSplitOne_quinticTableRatFunc_eq`,
  `ncard_tSplitOne_quinticRatFunc_zmod67`, `witness_quintic_zmod67`,
  `table1_quintic_tSplitOne_counts`

## Source correspondence

- `maina.tex` (`arXiv:2605.11465v2`), lines 1475–1543, 1571–1591,
  and 1604–1685.
-/

public section

namespace Papers.arxiv_2605_11465

open scoped IntermediateField Polynomial

section QuinticRatFunc

private noncomputable def quinticNum (K : Type*) [Field K] : K[X] :=
  Polynomial.X ^ 5 - 2 * Polynomial.X ^ 4 + 3 * Polynomial.X ^ 3 - 2 * Polynomial.X + 1

private noncomputable def quinticDen (K : Type*) [Field K] : K[X] :=
  Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2

/-- The non-Galois degree-5 rational function (`maina.tex:1478`)
`h(x) = (x^5 - 2x^4 + 3x^3 - 2x + 1) / (x^2 (x - 1)^2)`. -/
noncomputable def quinticRatFunc (K : Type*) [Field K] : RatFunc K :=
  (RatFunc.X ^ 5 - 2 * RatFunc.X ^ 4 + 3 * RatFunc.X ^ 3 - 2 * RatFunc.X + 1) /
    (RatFunc.X ^ 2 * (RatFunc.X - 1) ^ 2)

lemma quinticRatFunc_def (K : Type*) [Field K] :
    quinticRatFunc K =
      (RatFunc.X ^ 5 - 2 * RatFunc.X ^ 4 + 3 * RatFunc.X ^ 3 - 2 * RatFunc.X + 1) /
        (RatFunc.X ^ 2 * (RatFunc.X - 1) ^ 2) := by rfl

private lemma quinticRatFunc_eq_div (K : Type*) [Field K] :
    quinticRatFunc K =
      algebraMap K[X] (RatFunc K) (quinticNum K) / algebraMap K[X] (RatFunc K) (quinticDen K) := by
  simp only [quinticRatFunc_def, quinticNum, quinticDen, map_add, map_sub, map_mul,
    map_pow, map_one, map_ofNat, RatFunc.algebraMap_X]

private lemma ratFunc_X_sub_one_ne_zero (K : Type*) [Field K] :
    (RatFunc.X - 1 : RatFunc K) ≠ 0 := fun h0 ↦
  RatFunc.transcendental_X (K := K) <|
    (show (RatFunc.X : RatFunc K) = RatFunc.C 1 by rw [map_one]; exact sub_eq_zero.mp h0) ▸
      isAlgebraic_algebraMap (1 : K)

/-- Partial-fraction expansion (`maina.tex:1479`):
`h(x) = x + 1/x^2 + 2/(x - 1) + 1/(x - 1)^2`. -/
theorem quinticRatFunc_eq_partial_fraction (K : Type*) [Field K] :
    quinticRatFunc K =
      RatFunc.X + 1 / RatFunc.X ^ 2 + 2 / (RatFunc.X - 1) + 1 / (RatFunc.X - 1) ^ 2 := by
  rw [quinticRatFunc_def]
  have hx : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hx1 : (RatFunc.X - 1 : RatFunc K) ≠ 0 := ratFunc_X_sub_one_ne_zero K
  field_simp [hx, hx1]; ring

private lemma isCoprime_quinticNum_quinticDen (K : Type*) [Field K] :
    IsCoprime (quinticNum K) (quinticDen K) := by
  have hX : IsCoprime (quinticNum K) Polynomial.X :=
    ⟨1, -(Polynomial.X ^ 4 - 2 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 - 2), by
      rw [quinticNum]; ring⟩
  have hX1 : IsCoprime (quinticNum K) (Polynomial.X - 1) :=
    ⟨1, -(Polynomial.X ^ 4 - Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X), by
      rw [quinticNum]; ring⟩
  exact (hX.pow_right (n := 2)).mul_right (hX1.pow_right (n := 2))

private lemma natDegree_monic_quintic {R : Type*} [Field R] (c0 c1 c2 c3 c4 : R) :
    (Polynomial.X ^ 5 + Polynomial.C c4 * Polynomial.X ^ 4 + Polynomial.C c3 * Polynomial.X ^ 3 +
      Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X +
      Polynomial.C c0).natDegree = 5 := by
  have hc (c : R) (n : ℕ) (hn : n < 5) : (Polynomial.C c * Polynomial.X ^ n).natDegree < 5 :=
    (Polynomial.natDegree_C_mul_le c _).trans_lt (by simp [hn])
  have hlt : (Polynomial.C c4 * Polynomial.X ^ 4 + Polynomial.C c3 * Polynomial.X ^ 3 +
      Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X +
      Polynomial.C c0).natDegree < (Polynomial.X ^ 5 : R[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt
      ((Polynomial.natDegree_add_le _ _).trans_lt (max_lt
        ((Polynomial.natDegree_add_le _ _).trans_lt (max_lt
          ((Polynomial.natDegree_add_le _ _).trans_lt (max_lt (hc c4 4 (by omega))
            (hc c3 3 (by omega)))) (hc c2 2 (by omega))))
        (by simpa using hc c1 1 (by omega)))) (by simp))
  rw [show Polynomial.X ^ 5 + Polynomial.C c4 * Polynomial.X ^ 4 +
        Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c2 * Polynomial.X ^ 2 +
        Polynomial.C c1 * Polynomial.X + Polynomial.C c0 = Polynomial.X ^ 5 +
        (Polynomial.C c4 * Polynomial.X ^ 4 + Polynomial.C c3 * Polynomial.X ^ 3 +
          Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X +
          Polynomial.C c0) by ring,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

private lemma natDegree_quinticNum (K : Type*) [Field K] : (quinticNum K).natDegree = 5 := by
  rw [show quinticNum K = Polynomial.X ^ 5 + Polynomial.C (-2 : K) * Polynomial.X ^ 4 +
      Polynomial.C 3 * Polynomial.X ^ 3 + Polynomial.C 0 * Polynomial.X ^ 2 +
      Polynomial.C (-2 : K) * Polynomial.X + Polynomial.C 1 by
        rw [quinticNum]; simp only [map_neg, map_zero, map_one, Polynomial.C_ofNat]; ring]
  exact natDegree_monic_quintic (1 : K) (-2) 0 3 (-2)

private lemma natDegree_quinticDen (K : Type*) [Field K] : (quinticDen K).natDegree = 4 := by
  have h1 : (Polynomial.X - 1 : K[X]) = Polynomial.X - Polynomial.C 1 := by simp
  rw [quinticDen, h1, Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero)
      (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 1)), Polynomial.natDegree_pow,
    Polynomial.natDegree_pow, Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]

private lemma quinticDen_ne_zero (K : Type*) [Field K] : quinticDen K ≠ 0 :=
  Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_quinticDen]; omega)

/-- The elliptic quintic rational function has degree `5` over every field `K`. -/
theorem ratDeg_quinticRatFunc (K : Type*) [Field K] : ratDeg (quinticRatFunc K) = 5 := by
  rw [quinticRatFunc_eq_div,
    ratDeg_eq_max_natDegree_of_isCoprime (isCoprime_quinticNum_quinticDen K) (quinticDen_ne_zero K),
    natDegree_quinticNum, natDegree_quinticDen]; decide

lemma quinticRatFunc_ne_C (K : Type*) [Field K] :
    ¬ ∃ c : K, quinticRatFunc K = RatFunc.C c := by
  rw [← ratDeg_pos_iff_ne_C, ratDeg_quinticRatFunc]; omega

/-- Over every field `K`, the extension `K(x) / K(h(x))` is separable (`maina.tex:1482`). -/
theorem isSeparable_quinticRatFunc (K : Type*) [Field K] :
    Algebra.IsSeparable K⟮quinticRatFunc K⟯ (RatFunc K) := by
  rw [quinticRatFunc_eq_div]
  refine isSeparable_adjoin_of_wronskian_ne_zero (quinticDen_ne_zero K) fun h0 ↦ ?_
  have hderiv : (quinticNum K).derivative * quinticDen K -
      (quinticDen K).derivative * quinticNum K = Polynomial.X ^ 8 - 4 * Polynomial.X ^ 7 +
      4 * Polynomial.X ^ 6 - 4 * Polynomial.X ^ 5 + 9 * Polynomial.X ^ 4 -
      12 * Polynomial.X ^ 3 + 8 * Polynomial.X ^ 2 - 2 * Polynomial.X := by
    rw [quinticNum, quinticDen]
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_one,
      Polynomial.derivative_ofNat, Nat.cast_ofNat, Polynomial.C_ofNat]; ring
  have hc8 := congrArg (fun p : K[X] ↦ p.coeff 8) (hderiv ▸ h0)
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X, Polynomial.coeff_zero] at hc8
  norm_num at hc8

/-- Over every field `K`, the extension `K(x) / K(h(x))` is not Galois
(`maina.tex:1482, 1498-1501`), since `∞` and `0` above `P_∞` have ramification indices `1` and `2`.
-/
theorem not_isGalois_quinticRatFunc (K : Type*) [Field K] :
    ¬ IsGalois K⟮quinticRatFunc K⟯ (RatFunc K) := by
  classical
  intro hgal; have hh := quinticRatFunc_ne_C K
  have : FiniteDimensional K⟮quinticRatFunc K⟯ (RatFunc K) := finiteDimensional_of_ne_C _ hh
  have : Algebra.IsIntegral K⟮quinticRatFunc K⟯ (RatFunc K) := Algebra.IsIntegral.of_finite _ _
  have hcop := isCoprime_quinticNum_quinticDen K; have hg := quinticDen_ne_zero K
  have heq := quinticRatFunc_eq_div K
  have hres_inf : (TauCeti.Place.infty K).restrict K K⟮quinticRatFunc K⟯ =
      placeAdjoin _ hh none := by
    rw [← placeP1_none]
    exact (restrict_placeP1_eq_placeAdjoin_iff _ hh none none).mpr (by
      rw [heq, ratEval_of_div_none hcop hg, natDegree_quinticDen, natDegree_quinticNum]; simp)
  have hirrX : Irreducible (Polynomial.X : K[X]) := Polynomial.irreducible_X
  have hres_zero : (TauCeti.Place.adicOfIrreducible hirrX).restrict K K⟮quinticRatFunc K⟯ =
      placeAdjoin _ hh none := by
    have h := (restrict_placeP1_eq_placeAdjoin_iff _ hh (some 0) none).mpr (by
      rw [heq, ratEval_of_div_some hcop hg]; simp [quinticDen])
    rw [placeP1_some] at h; convert h using 2
    exact (TauCeti.Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mpr (by simp)
  let e := RatFunc.algEquivOfTranscendental (quinticRatFunc K)
    (RatFunc.transcendental_of_ne_C _ hh)
  have heX : algebraMap K⟮quinticRatFunc K⟯ (RatFunc K) (e RatFunc.X) = quinticRatFunc K :=
    RatFunc.algEquivOfTranscendental_X _ _
  have hord_base : (placeAdjoin (quinticRatFunc K) hh none).ord (e RatFunc.X) = -1 := by
    rw [placeAdjoin_def, TauCeti.Place.ord_map_apply, placeP1_none, TauCeti.Place.ord_infty,
      RatFunc.intDegree_X]
  have hord_inf : (TauCeti.Place.infty K).ord (quinticRatFunc K) = -1 := by
    have hnd := RatFunc.natDegree_num_div_of_isCoprime hcop hg
    have hdd := RatFunc.natDegree_denom_div_of_isCoprime hcop hg
    rw [← heq] at hnd hdd; rw [TauCeti.Place.ord_infty]
    change -(((quinticRatFunc K).num.natDegree : ℤ) - (quinticRatFunc K).denom.natDegree) = -1
    rw [hnd, hdd, natDegree_quinticNum, natDegree_quinticDen]; norm_num
  have hord_zero : (TauCeti.Place.adicOfIrreducible hirrX).ord (quinticRatFunc K) = -2 := by
    have hnum := RatFunc.num_div_eq_of_isCoprime hcop hg
    have hden := RatFunc.denom_div_eq_of_isCoprime hcop hg; rw [← heq] at hnum hden
    have hlc : (quinticDen K).leadingCoeff⁻¹ ≠ 0 :=
      inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg)
    have hndvd_num : ¬ Polynomial.X ∣ (quinticRatFunc K).num := by
      rw [hnum, (hlc.isUnit.map Polynomial.C).dvd_mul_left]
      intro hd; have hev := congrArg (Polynomial.eval 0) hd.choose_spec; simp [quinticNum] at hev
    have hprimeX : Prime (Polynomial.X : K[X]) := Polynomial.prime_X
    have hndvd_sub : ¬ Polynomial.X ∣ (Polynomial.X - 1 : K[X]) ^ 2 := fun hd ↦ by
      have hev := congrArg (Polynomial.eval 0) (hprimeX.dvd_of_dvd_pow hd).choose_spec; simp at hev
    have hassoc : Associated (quinticRatFunc K).denom (quinticDen K) := by
      rw [hden, mul_comm]; exact associated_mul_unit_left _ _ (hlc.isUnit.map Polynomial.C)
    have hm_den : multiplicity (Polynomial.X : K[X]) (quinticRatFunc K).denom = 2 := by
      rw [multiplicity_eq_of_associated_right hassoc, quinticDen,
        multiplicity_mul hprimeX (.of_not_isUnit hprimeX.not_isUnit (by rwa [← quinticDen])),
        multiplicity_pow_self hprimeX.ne_zero hprimeX.not_isUnit,
        multiplicity_eq_zero_of_not_dvd hndvd_sub, add_zero]
    rw [TauCeti.Place.ord_adicOfIrreducible hirrX, multiplicity_eq_zero_of_not_dvd hndvd_num,
      hm_den]; norm_num
  have h1 := TauCeti.Place.ramificationIdxIn_eq_ramificationIdx hres_inf
  have h2 := TauCeti.Place.ramificationIdxIn_eq_ramificationIdx hres_zero
  have ho1 := TauCeti.Place.ord_algebraMap_restrict K K⟮quinticRatFunc K⟯
    (TauCeti.Place.infty K) (e RatFunc.X)
  have ho2 := TauCeti.Place.ord_algebraMap_restrict K K⟮quinticRatFunc K⟯
    (TauCeti.Place.adicOfIrreducible hirrX) (e RatFunc.X)
  rw [heX, hres_inf, hord_inf, hord_base] at ho1; rw [heX, hres_zero, hord_zero, hord_base] at ho2
  omega

/-- `quinticRatFunc K` has poles at both `∞` and `0`, hence is not equivalent to any polynomial. -/
theorem quinticRatFunc_not_adjoin_eq_polynomial {K : Type*} [Field K] (p : K[X]) :
    K⟮quinticRatFunc K⟯ ≠ K⟮algebraMap K[X] (RatFunc K) p⟯ := by
  classical
  have hcop := isCoprime_quinticNum_quinticDen K; have hg := quinticDen_ne_zero K
  exact not_adjoin_eq_polynomial_of_pole_none_and_some (quinticRatFunc_ne_C K) 0
    (by rw [quinticRatFunc_eq_div, ratEval_of_div_none hcop hg, natDegree_quinticDen,
      natDegree_quinticNum]; simp)
    (by rw [quinticRatFunc_eq_div, ratEval_of_div_some hcop hg]; simp [quinticDen]) p

end QuinticRatFunc

section EllipticClosure

/-- Defining polynomial `Y^2 - Y - (x^3 - x^2)` over `K(x)` of the elliptic curve
`E : y^2 - y = x^3 - x^2` (`maina.tex:1506`). -/
noncomputable abbrev quinticEllipticPoly (K : Type*) [Field K] : (RatFunc K)[X] :=
  Polynomial.X ^ 2 - Polynomial.X - Polynomial.C (RatFunc.X ^ 3 - RatFunc.X ^ 2)

/-- Function field `K(E) = K(x)[y] / (y^2 - y - (x^3 - x^2))` of the elliptic curve `E`. -/
abbrev QuinticEllipticField (K : Type*) [Field K] := AdjoinRoot (quinticEllipticPoly K)

private noncomputable abbrev xM (K : Type*) [Field K] : QuinticEllipticField K :=
  algebraMap (RatFunc K) (QuinticEllipticField K) RatFunc.X

private noncomputable abbrev yM (K : Type*) [Field K] : QuinticEllipticField K :=
  AdjoinRoot.root (quinticEllipticPoly K)

private lemma quinticEllipticPoly_monic_and_natDegree (K : Type*) [Field K] :
    (quinticEllipticPoly K).Monic ∧ (quinticEllipticPoly K).natDegree = 2 := by
  have hlt : (-Polynomial.X - Polynomial.C (RatFunc.X ^ 3 - RatFunc.X ^ 2) :
      (RatFunc K)[X]).degree < (Polynomial.X ^ 2 : (RatFunc K)[X]).degree := by
    rw [Polynomial.degree_X_pow]
    exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt
      (by rw [Polynomial.degree_neg, Polynomial.degree_X]; decide)
      (Polynomial.degree_C_le.trans_lt (by decide)))
  rw [show quinticEllipticPoly K = Polynomial.X ^ 2 +
      (-Polynomial.X - Polynomial.C (RatFunc.X ^ 3 - RatFunc.X ^ 2)) by ring]
  exact ⟨(Polynomial.monic_X_pow 2).add_of_left hlt, by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]⟩

private noncomputable def cubicRadicand (K : Type*) [Field K] : K[X] :=
  4 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 + 1

variable {K : Type*} [Field K]

private lemma natDegree_cubicRadicand (h2 : (2 : K) ≠ 0) : (cubicRadicand K).natDegree = 3 := by
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hdeg3 : (Polynomial.C (4 : K) * Polynomial.X ^ 3).natDegree = 3 := by
    rw [Polynomial.natDegree_C_mul h4, Polynomial.natDegree_X_pow]
  have hlt : (Polynomial.C (-4 : K) * Polynomial.X ^ 2 + Polynomial.C 1).natDegree <
      (Polynomial.C (4 : K) * Polynomial.X ^ 3).natDegree := by
    rw [hdeg3]; exact (Polynomial.natDegree_add_le _ _).trans_lt
      (max_lt ((Polynomial.natDegree_C_mul_le _ _).trans_lt (by simp)) (by simp))
  rw [show cubicRadicand K = Polynomial.C (4 : K) * Polynomial.X ^ 3 +
      (Polynomial.C (-4 : K) * Polynomial.X ^ 2 + Polynomial.C 1) by
        rw [cubicRadicand]; simp only [map_neg, map_one, Polynomial.C_ofNat]; ring,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hdeg3]

private lemma ord_infty_cubicRadicand (h2 : (2 : K) ≠ 0) :
    (TauCeti.Place.infty K).ord (algebraMap K[X] (RatFunc K) (cubicRadicand K)) = -3 := by
  rw [TauCeti.Place.ord_infty]
  change -(((algebraMap K[X] (RatFunc K) (cubicRadicand K)).num.natDegree : ℤ) -
    (algebraMap K[X] (RatFunc K) (cubicRadicand K)).denom.natDegree) = -3
  rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, natDegree_cubicRadicand h2,
    Polynomial.natDegree_one]; norm_num

/-- Whenever `2 ≠ 0` in `K`, `Y^2 - Y - (x^3 - x^2)` is irreducible over `K(x)`. -/
theorem irreducible_quinticEllipticPoly (h2 : (2 : K) ≠ 0) :
    Irreducible (quinticEllipticPoly K) := by
  obtain ⟨hmon, hdeg⟩ := quinticEllipticPoly_monic_and_natDegree K
  have hno_root : ∀ r : RatFunc K, (quinticEllipticPoly K).eval r ≠ 0 := fun r hr ↦ by
    simp only [quinticEllipticPoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hr
    have hsq : (2 * r - 1) ^ 2 = algebraMap K[X] (RatFunc K) (cubicRadicand K) := by
      have hmap : algebraMap K[X] (RatFunc K) (cubicRadicand K) =
          4 * RatFunc.X ^ 3 - 4 * RatFunc.X ^ 2 + 1 := by
        simp [cubicRadicand, map_ofNat, RatFunc.algebraMap_X]
      rw [hmap]; linear_combination 4 * hr
    have hord := congrArg (TauCeti.Place.infty K).ord hsq
    rw [ord_infty_cubicRadicand h2, TauCeti.Place.ord_pow] at hord; omega
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hmon.ne_zero)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hmon.ne_zero)
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  by_cases ha : a.natDegree = 0
  · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree ha0, ha]; rfl))
  · by_cases hb : b.natDegree = 0
    · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hb0, hb]; rfl))
    · have ha1 : a.natDegree = 1 := by omega
      set c1 := a.coeff 1; set c0 := a.coeff 0
      have hlc : c1 ≠ 0 := by rw [show c1 = a.coeff a.natDegree by rw [ha1]]; exact
        Polynomial.leadingCoeff_ne_zero.mpr ha0
      have haeq : a = Polynomial.C c1 * Polynomial.X + Polynomial.C c0 :=
        Polynomial.eq_X_add_C_of_degree_le_one
          (by rw [Polynomial.degree_eq_natDegree ha0, ha1]; rfl)
      exfalso; apply hno_root (-c0 / c1)
      rw [hab, Polynomial.eval_mul, show a.eval (-c0 / c1) = 0 by
        rw [haeq]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]; field_simp [hlc]; ring, zero_mul]

/-- The elliptic curve function field `K(E)` has degree `2` over `K(x)`. -/
theorem finrank_quinticEllipticField [Fact (Irreducible (quinticEllipticPoly K))] :
    Module.finrank (RatFunc K) (QuinticEllipticField K) = 2 := by
  obtain ⟨hmon, hdeg⟩ := quinticEllipticPoly_monic_and_natDegree K
  rw [(AdjoinRoot.powerBasis hmon.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg]

/-- The elliptic curve function field `K(E)` has degree `10` over `K(h(x))`
(`maina.tex:1519-1520`). -/
theorem finrank_adjoin_quinticEllipticField [Fact (Irreducible (quinticEllipticPoly K))] :
    Module.finrank K⟮quinticRatFunc K⟯ (QuinticEllipticField K) = 10 := by
  have : FiniteDimensional K⟮quinticRatFunc K⟯ (RatFunc K) :=
    finiteDimensional_of_ne_C _ (quinticRatFunc_ne_C K)
  have : FiniteDimensional (RatFunc K) (QuinticEllipticField K) :=
    Module.finite_of_finrank_pos (by rw [finrank_quinticEllipticField]; omega)
  rw [← Module.finrank_mul_finrank K⟮quinticRatFunc K⟯ (RatFunc K) (QuinticEllipticField K),
    finrank_adjoin_eq_ratDeg, ratDeg_quinticRatFunc, finrank_quinticEllipticField]

private lemma curve_eq [Fact (Irreducible (quinticEllipticPoly K))] :
    yM K ^ 2 - yM K = xM K ^ 3 - xM K ^ 2 := by
  have hroot := AdjoinRoot.eval₂_root (quinticEllipticPoly K)
  simp only [quinticEllipticPoly, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at hroot
  have hmap : algebraMap (RatFunc K) (QuinticEllipticField K) (RatFunc.X ^ 3 - RatFunc.X ^ 2) =
      xM K ^ 3 - xM K ^ 2 := by rw [map_sub, map_pow, map_pow]
  have h0 : yM K ^ 2 - yM K - algebraMap (RatFunc K) (QuinticEllipticField K)
      (RatFunc.X ^ 3 - RatFunc.X ^ 2) = 0 := hroot
  linear_combination h0 + hmap

private lemma adjoin_shifted_root_eq_top [Fact (Irreducible (quinticEllipticPoly K))]
    (h2 : (2 : K) ≠ 0) :
    (RatFunc K)⟮(2 * yM K - 1 : QuinticEllipticField K)⟯ = ⊤ := by
  set z : QuinticEllipticField K := 2 * yM K - 1
  have h2M : (2 : QuinticEllipticField K) ≠ 0 := by
    simpa [map_ofNat] using (map_ne_zero (algebraMap K (QuinticEllipticField K))).mpr h2
  have hy_mem : yM K ∈ (RatFunc K)⟮z⟯ := by
    rw [show yM K = (z + 1) / 2 by field_simp [h2M]; dsimp only [z]; ring]
    exact div_mem (add_mem (IntermediateField.mem_adjoin_simple_self _ z) (one_mem _))
      (by exact_mod_cast IntermediateField.algebraMap_mem (RatFunc K)⟮z⟯ (2 : RatFunc K))
  exact eq_top_iff.mpr fun w _ ↦
    (Algebra.adjoin_le_iff.mpr fun u hu ↦ (Set.mem_singleton_iff.mp hu) ▸ hy_mem)
      (by rw [AdjoinRoot.adjoinRoot_eq_top]; trivial)

private lemma shifted_root_sq [Fact (Irreducible (quinticEllipticPoly K))] :
    (2 * yM K - 1) ^ 2 = algebraMap (RatFunc K) (QuinticEllipticField K)
      (algebraMap K[X] (RatFunc K) (cubicRadicand K)) := by
  rw [show algebraMap K[X] (RatFunc K) (cubicRadicand K) = 4 * RatFunc.X ^ 3 - 4 * RatFunc.X ^ 2 +
      1 by simp [cubicRadicand, map_ofNat, RatFunc.algebraMap_X],
    map_add, map_sub, map_mul, map_mul, map_pow, map_pow, map_one, map_ofNat]
  linear_combination 4 * curve_eq (K := K)

private lemma squarefree_cubicRadicand (h11 : (11 : K) ≠ 0) : Squarefree (cubicRadicand K) := by
  refine Polynomial.Separable.squarefree ⟨Polynomial.C (11 : K)⁻¹ * (24 * Polynomial.X + 11),
    Polynomial.C (11 : K)⁻¹ * (-8 * Polynomial.X ^ 2 - Polynomial.X + 3), ?_⟩
  have hderiv : (cubicRadicand K).derivative = 12 * Polynomial.X ^ 2 - 8 * Polynomial.X := by
    rw [cubicRadicand]
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_one,
      Polynomial.derivative_ofNat, Nat.cast_ofNat, Polynomial.C_ofNat]; ring
  rw [hderiv, cubicRadicand]
  have hbez : (24 * Polynomial.X + 11 : K[X]) * (4 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 + 1) +
      (-8 * Polynomial.X ^ 2 - Polynomial.X + 3) * (12 * Polynomial.X ^ 2 - 8 * Polynomial.X) =
      Polynomial.C (11 : K) := by rw [Polynomial.C_ofNat]; ring
  calc _ = Polynomial.C (11 : K)⁻¹ * ((24 * Polynomial.X + 11) *
          (4 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 + 1) +
          (-8 * Polynomial.X ^ 2 - Polynomial.X + 3) * (12 * Polynomial.X ^ 2 - 8 * Polynomial.X))
        := by ring
    _ = 1 := by rw [hbez, ← map_mul, inv_mul_cancel₀ h11, map_one]

/-- When `2 ≠ 0` and `11 ≠ 0` in `K`, `QuinticEllipticField K` has genus `1`. -/
theorem genus_quinticEllipticField [Fact (Irreducible (quinticEllipticPoly K))]
    (h2 : (2 : K) ≠ 0) (h11 : (11 : K) ≠ 0) :
    TauCeti.genus K (QuinticEllipticField K) = 1 := by
  have hg := TauCeti.two_mul_genus_eq_of_pow_eq_of_squarefree (k := K)
    (F := QuinticEllipticField K) (y := 2 * yM K - 1) (n := 2) (f := cubicRadicand K)
    (adjoin_shifted_root_eq_top h2) shifted_root_sq (by exact_mod_cast h2)
    (squarefree_cubicRadicand h11) (by rw [natDegree_cubicRadicand h2]; decide)
  rw [natDegree_cubicRadicand h2] at hg; norm_num at hg; omega

/-- When `2 ≠ 0` in `K`, `K` is the exact constant field of `QuinticEllipticField K`. -/
theorem isIntegrallyClosedIn_quinticEllipticField [Fact (Irreducible (quinticEllipticPoly K))]
    (h2 : (2 : K) ≠ 0) : IsIntegrallyClosedIn K (QuinticEllipticField K) := by
  refine TauCeti.isIntegrallyClosedIn_of_pow_eq_of_gcd_ord_eq_one (k := K) (F := RatFunc K)
    (F' := QuinticEllipticField K) (y := 2 * yM K - 1) (n := 2)
    (u := algebraMap K[X] (RatFunc K) (cubicRadicand K)) (TauCeti.IsFunctionField.ratFunc K)
    inferInstance (adjoin_shifted_root_eq_top h2) shifted_root_sq (by exact_mod_cast h2)
    (TauCeti.Place.infty K) ?_
  rw [ord_infty_cubicRadicand h2]; decide

section DihedralGaloisGroup

variable [Fact (Irreducible (quinticEllipticPoly K))]

private lemma root_ne_algebraMap (u : RatFunc K) :
    yM K ≠ algebraMap (RatFunc K) (QuinticEllipticField K) u := by
  intro heq
  have hroot := AdjoinRoot.eval₂_root (quinticEllipticPoly K)
  change Polynomial.eval₂ (algebraMap (RatFunc K) (QuinticEllipticField K)) (yM K) _ = 0 at hroot
  rw [heq] at hroot
  have hev : (quinticEllipticPoly K).eval u = 0 := by
    apply (algebraMap (RatFunc K) (QuinticEllipticField K)).injective
    simpa [Polynomial.eval₂_at_apply, Polynomial.eval_map] using hroot
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hev
  rcases (Fact.out : Irreducible (quinticEllipticPoly K)).isUnit_or_isUnit hq with h1 | h2
  · have := Polynomial.natDegree_eq_zero_of_isUnit h1; rw [Polynomial.natDegree_X_sub_C] at this
    omega
  · have hq0 := Polynomial.natDegree_eq_zero_of_isUnit h2
    have hdeg := (quinticEllipticPoly_monic_and_natDegree K).2
    rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero u) h2.ne_zero,
      Polynomial.natDegree_X_sub_C, hq0] at hdeg; omega

private lemma xM_ne_zero : xM K ≠ 0 := (map_ne_zero _).mpr RatFunc.X_ne_zero

private lemma xM_sub_one_ne_zero : xM K - 1 ≠ 0 := by
  have h : xM K - 1 = algebraMap (RatFunc K) (QuinticEllipticField K) (RatFunc.X - 1) := by
    rw [map_sub, map_one]
  rw [h]; exact (map_ne_zero _).mpr (ratFunc_X_sub_one_ne_zero K)

private lemma yM_ne_zero : yM K ≠ 0 := by simpa using root_ne_algebraMap (K := K) 0

private lemma one_sub_yM_ne_zero : 1 - yM K ≠ 0 := fun h0 ↦
  root_ne_algebraMap (K := K) 1 (by rw [map_one]; exact (sub_eq_zero.mp h0).symm)

private lemma num2_ne_zero : xM K ^ 2 - xM K + 1 - yM K ≠ 0 := fun h0 ↦
  root_ne_algebraMap (K := K) (RatFunc.X ^ 2 - RatFunc.X + 1) (by
    simp only [map_add, map_sub, map_pow, map_one]; exact (sub_eq_zero.mp h0).symm)

private lemma trans_y_div_x_sq : Transcendental K (yM K / xM K ^ 2) := by
  set u : QuinticEllipticField K := yM K / xM K ^ 2
  intro halg
  have hy_eq : yM K = u * xM K ^ 2 := (div_eq_iff (pow_ne_zero 2 xM_ne_zero)).mp rfl
  let L := K⟮u⟯
  let uL : L := ⟨u, IntermediateField.mem_adjoin_simple_self K u⟩
  let P : L[X] := Polynomial.C (uL ^ 2) * Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (1 - uL)
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hc1 := congrArg (fun p : L[X] ↦ p.coeff 1) h0
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hc1
    norm_num at hc1
  have hPx : Polynomial.aeval (xM K) P = 0 := by
    simp only [P, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      IntermediateField.algebraMap_apply, map_one]
    change u ^ 2 * xM K ^ 2 - xM K + (1 - u) = 0
    have hmul : (u ^ 2 * xM K ^ 2 - xM K + (1 - u)) * xM K ^ 2 = 0 := by
      have h1 : (u ^ 2 * xM K ^ 2 - xM K + (1 - u)) * xM K ^ 2 =
          (u * xM K ^ 2) ^ 2 - u * xM K ^ 2 - (xM K ^ 3 - xM K ^ 2) := by ring
      rw [h1, ← hy_eq, curve_eq, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 xM_ne_zero)
  have hx_algL : IsAlgebraic L (xM K) := ⟨P, hP_ne, hPx⟩
  have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional halg.isIntegral
  have : FiniteDimensional L L⟮xM K⟯ :=
    IntermediateField.adjoin.finiteDimensional hx_algL.isIntegral
  have : FiniteDimensional K L⟮xM K⟯ := Module.Finite.trans L _
  obtain ⟨q, hq0, hqe⟩ :=
    (Algebra.IsAlgebraic.of_finite K L⟮xM K⟯).isAlgebraic
      ⟨xM K, IntermediateField.mem_adjoin_simple_self L (xM K)⟩
  apply RatFunc.transcendental_X (K := K)
  refine ⟨q, hq0, (algebraMap (RatFunc K) (QuinticEllipticField K)).injective ?_⟩
  have hqM := congrArg (algebraMap L⟮xM K⟯ (QuinticEllipticField K)) hqe
  rw [map_zero, ← Polynomial.aeval_algebraMap_apply] at hqM
  rw [map_zero, ← hqM, ← Polynomial.aeval_algebraMap_apply]; rfl

private noncomputable def shiftBaseHom : RatFunc K →ₐ[K] QuinticEllipticField K :=
  RatFunc.liftAlgHom (Polynomial.aeval (yM K / xM K ^ 2)) fun p hp ↦ by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact fun h0 ↦ trans_y_div_x_sq ⟨p, mem_nonZeroDivisors_iff_ne_zero.mp hp, h0⟩

private lemma shiftBaseHom_X : shiftBaseHom (K := K) RatFunc.X = yM K / xM K ^ 2 := by
  simp [shiftBaseHom, RatFunc.liftAlgHom_apply, RatFunc.num_X, RatFunc.denom_X]

private lemma inv_root_eq_zero :
    Polynomial.eval₂ (Algebra.ofId (RatFunc K) (QuinticEllipticField K)).toRingHom (1 - yM K)
      (quinticEllipticPoly K) = 0 := by
  simp only [quinticEllipticPoly, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Algebra.ofId_apply,
    map_sub, map_pow]
  linear_combination curve_eq (K := K)

private noncomputable def ellipticInvHom :
    QuinticEllipticField K →ₐ[RatFunc K] QuinticEllipticField K :=
  AdjoinRoot.liftAlgHom (quinticEllipticPoly K)
    (Algebra.ofId (RatFunc K) (QuinticEllipticField K)) (1 - yM K) inv_root_eq_zero

private lemma ellipticInvHom_y : ellipticInvHom (yM K) = 1 - yM K :=
  AdjoinRoot.liftAlgHom_root (quinticEllipticPoly K)
    (Algebra.ofId (RatFunc K) (QuinticEllipticField K)) (1 - yM K) inv_root_eq_zero

private lemma ellipticInvHom_comp_self :
    (ellipticInvHom (K := K)).comp ellipticInvHom = AlgHom.id _ _ := by
  apply AdjoinRoot.algHom_ext
  simp only [AlgHom.comp_apply, AlgHom.id_apply]
  change ellipticInvHom (ellipticInvHom (yM K)) = yM K
  rw [ellipticInvHom_y, map_sub, map_one, ellipticInvHom_y]; ring

private noncomputable def ellipticInvK : QuinticEllipticField K ≃ₐ[K] QuinticEllipticField K :=
  (AlgEquiv.ofAlgHom ellipticInvHom ellipticInvHom
    ellipticInvHom_comp_self ellipticInvHom_comp_self).restrictScalars K

private lemma ellipticInvK_x : ellipticInvK (xM K) = xM K := ellipticInvHom.commutes RatFunc.X

private lemma ellipticInvK_y : ellipticInvK (yM K) = 1 - yM K := ellipticInvHom_y

private noncomputable def ellipticShiftHom :
    QuinticEllipticField K →ₐ[K] QuinticEllipticField K :=
  AdjoinRoot.liftAlgHom (quinticEllipticPoly K) shiftBaseHom ((xM K ^ 2 - yM K) / xM K ^ 3) (by
    simp only [quinticEllipticPoly, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    change ((xM K ^ 2 - yM K) / xM K ^ 3) ^ 2 - (xM K ^ 2 - yM K) / xM K ^ 3 -
      shiftBaseHom (RatFunc.X ^ 3 - RatFunc.X ^ 2) = 0
    simp only [map_sub, map_pow, shiftBaseHom_X]
    field_simp [xM_ne_zero (K := K)]
    linear_combination (xM K ^ 2 - yM K) * curve_eq (K := K))

private lemma ellipticShiftHom_x : ellipticShiftHom (xM K) = yM K / xM K ^ 2 := by
  change AdjoinRoot.liftAlgHom (quinticEllipticPoly K) shiftBaseHom _ _
    (AdjoinRoot.of _ RatFunc.X) = _
  rw [AdjoinRoot.liftAlgHom_of, shiftBaseHom_X]

private lemma ellipticShiftHom_y : ellipticShiftHom (yM K) = (xM K ^ 2 - yM K) / xM K ^ 3 :=
  AdjoinRoot.liftAlgHom_root (quinticEllipticPoly K) _ _ _

private lemma elliptic_algHom_ext {f g : QuinticEllipticField K →ₐ[K] QuinticEllipticField K}
    (hx : f (xM K) = g (xM K)) (hy : f (yM K) = g (yM K)) : f = g := by
  have hrf : f.comp (IsScalarTower.toAlgHom K (RatFunc K) (QuinticEllipticField K)) =
      g.comp (IsScalarTower.toAlgHom K (RatFunc K) (QuinticEllipticField K)) :=
    RatFunc.algHom_ext hx
  exact AlgHom.toRingHom_injective (AdjoinRoot.ringHom_ext (RingHom.ext (AlgHom.congr_fun hrf)) hy)

private lemma inv_shift_inv_shift_eq_id :
    ((ellipticInvK.toAlgHom.comp ellipticShiftHom).comp
      (ellipticInvK.toAlgHom.comp ellipticShiftHom) :
        QuinticEllipticField K →ₐ[K] QuinticEllipticField K) = AlgHom.id K _ := by
  apply elliptic_algHom_ext
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.id_apply, ellipticShiftHom_x,
      map_div₀, map_pow, ellipticInvK_x, ellipticInvK_y, map_sub, map_one, ellipticShiftHom_y]
    field_simp [xM_ne_zero (K := K), one_sub_yM_ne_zero (K := K)]
    linear_combination -curve_eq (K := K)
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.id_apply, ellipticShiftHom_y,
      map_div₀, map_sub, map_pow, ellipticInvK_x, ellipticInvK_y, ellipticShiftHom_x, map_one]
    field_simp [xM_ne_zero (K := K), one_sub_yM_ne_zero (K := K)]
    linear_combination (xM K ^ 3 + yM K ^ 2 - 2 * yM K + 1) * curve_eq (K := K)

private noncomputable def ellipticShiftK : QuinticEllipticField K ≃ₐ[K] QuinticEllipticField K :=
  AlgEquiv.ofAlgHom ellipticShiftHom
    (ellipticInvK.toAlgHom.comp (ellipticShiftHom.comp ellipticInvK.toAlgHom))
    (by
      have hinv2 : ellipticInvK.toAlgHom.comp ellipticInvK.toAlgHom =
          AlgHom.id K (QuinticEllipticField K) :=
        AlgHom.ext fun w ↦ AlgHom.congr_fun (ellipticInvHom_comp_self (K := K)) w
      have h2 := congrArg (fun φ ↦ ellipticInvK.toAlgHom.comp (φ.comp ellipticInvK.toAlgHom))
        (inv_shift_inv_shift_eq_id (K := K))
      simp only [AlgHom.comp_assoc] at h2
      rw [← AlgHom.comp_assoc ellipticInvK.toAlgHom ellipticInvK.toAlgHom, hinv2,
        AlgHom.id_comp, AlgHom.id_comp, hinv2] at h2
      exact h2)
    (by simpa [AlgHom.comp_assoc] using inv_shift_inv_shift_eq_id (K := K))

private lemma ellipticShiftK_apply (w : QuinticEllipticField K) :
    ellipticShiftK w = ellipticShiftHom w := rfl

private lemma ellipticShiftK_x : ellipticShiftK (xM K) = yM K / xM K ^ 2 := ellipticShiftHom_x

private lemma ellipticShiftK_y : ellipticShiftK (yM K) = (xM K ^ 2 - yM K) / xM K ^ 3 :=
  ellipticShiftHom_y

private lemma ellipticShiftK_sq_x :
    (ellipticShiftK ^ 2) (xM K) = (xM K ^ 2 - xM K + 1 - yM K) / (xM K - 1) ^ 2 := by
  rw [sq, AlgEquiv.mul_apply, ellipticShiftK_x]
  simp only [map_div₀, map_pow, ellipticShiftK_x, ellipticShiftK_y]
  field_simp [xM_ne_zero (K := K), xM_sub_one_ne_zero (K := K), yM_ne_zero (K := K)]
  linear_combination (-xM K ^ 2 + xM K + yM K) * curve_eq (K := K)

private lemma ellipticShiftK_sq_y :
    (ellipticShiftK ^ 2) (yM K) = xM K * (xM K ^ 2 - xM K + 1 - yM K) / (xM K - 1) ^ 3 := by
  rw [sq, AlgEquiv.mul_apply, ellipticShiftK_y]
  simp only [map_div₀, map_sub, map_pow, ellipticShiftK_x, ellipticShiftK_y]
  field_simp [xM_ne_zero (K := K), xM_sub_one_ne_zero (K := K), yM_ne_zero (K := K)]
  linear_combination (xM K ^ 4 - 2 * xM K ^ 3 - xM K ^ 2 * yM K + xM K ^ 2 +
    xM K * yM K + yM K ^ 2) * curve_eq (K := K)

private lemma ellipticShiftK_cube_x :
    (ellipticShiftK ^ 3) (xM K) = (xM K ^ 2 - xM K + yM K) / (xM K - 1) ^ 2 := by
  rw [pow_succ, AlgEquiv.mul_apply, ellipticShiftK_x]
  simp only [map_div₀, map_pow, ellipticShiftK_sq_x, ellipticShiftK_sq_y]
  set N := xM K ^ 2 - xM K + 1 - yM K; have hN : N ≠ 0 := num2_ne_zero
  field_simp [xM_ne_zero (K := K), xM_sub_one_ne_zero (K := K), hN]
  dsimp only [N]; linear_combination curve_eq (K := K)

private lemma ellipticShiftK_cube_y :
    (ellipticShiftK ^ 3) (yM K) =
      (-2 * xM K ^ 2 + 3 * xM K - 1 - xM K * yM K) / (xM K - 1) ^ 3 := by
  rw [pow_succ, AlgEquiv.mul_apply, ellipticShiftK_y]
  simp only [map_div₀, map_sub, map_pow, ellipticShiftK_sq_x, ellipticShiftK_sq_y]
  set N := xM K ^ 2 - xM K + 1 - yM K; have hN : N ≠ 0 := num2_ne_zero
  field_simp [xM_ne_zero (K := K), xM_sub_one_ne_zero (K := K), hN]
  dsimp only [N]
  linear_combination (-2 * xM K ^ 3 + 4 * xM K ^ 2 + xM K * yM K - 4 * xM K + 1) *
    curve_eq (K := K)

private lemma inv_conj_shift :
    ellipticInvK (K := K) * ellipticShiftK * ellipticInvK = ellipticShiftK⁻¹ :=
  eq_inv_of_mul_eq_one_left <| AlgEquiv.ext fun w ↦ by
    simp only [AlgEquiv.mul_apply, AlgEquiv.one_apply, ellipticShiftK_apply]
    exact AlgHom.congr_fun (inv_shift_inv_shift_eq_id (K := K)) w

private lemma ellipticShiftK_pow_five : (ellipticShiftK (K := K)) ^ 5 = 1 := by
  have hinv_mul : ellipticInvK (K := K) * ellipticInvK = 1 :=
    AlgEquiv.ext fun w ↦ AlgHom.congr_fun (ellipticInvHom_comp_self (K := K)) w
  have hconj2 : ellipticInvK (K := K) * ellipticShiftK ^ 2 * ellipticInvK =
      (ellipticShiftK ^ 2)⁻¹ := by
    have h : (ellipticInvK (K := K) * ellipticShiftK * ellipticInvK) *
        (ellipticInvK * ellipticShiftK * ellipticInvK) =
        ellipticInvK * ellipticShiftK ^ 2 * ellipticInvK := by
      simp only [mul_assoc, sq]; rw [← mul_assoc ellipticInvK ellipticInvK, hinv_mul, one_mul]
    rw [← h, inv_conj_shift, sq, mul_inv_rev]
  have hcube_eq : (ellipticShiftK (K := K)) ^ 3 = (ellipticShiftK ^ 2)⁻¹ := by
    rw [← hconj2]
    have hhom : ((ellipticShiftK (K := K)) ^ 3).toAlgHom =
        (ellipticInvK * ellipticShiftK ^ 2 * ellipticInvK).toAlgHom := by
      apply elliptic_algHom_ext
      · simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.mul_apply, ellipticShiftK_cube_x, ellipticInvK_x,
          ellipticShiftK_sq_x, map_div₀, map_sub, map_add, map_pow, map_one, ellipticInvK_y]; ring
      · simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.mul_apply, ellipticShiftK_cube_y, ellipticInvK_y,
          map_sub, map_one, ellipticShiftK_sq_y, map_div₀, map_mul, map_add, map_pow,
          ellipticInvK_x]
        field_simp [xM_sub_one_ne_zero (K := K)]; ring
    exact AlgEquiv.ext (AlgHom.congr_fun hhom)
  rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, hcube_eq, inv_mul_cancel]

private lemma ellipticShiftK_pow_four_x :
    (ellipticShiftK ^ 4) (xM K) = (1 - yM K) / xM K ^ 2 := by
  have h4 : (ellipticShiftK (K := K)) ^ 4 = ellipticInvK * ellipticShiftK * ellipticInvK := by
    rw [inv_conj_shift]
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, ellipticShiftK_pow_five])
  rw [h4]; simp only [AlgEquiv.mul_apply, ellipticInvK_x, ellipticShiftK_x, map_div₀, map_pow,
    ellipticInvK_y]

private lemma quinticRatFunc_eq_sum_orbit :
    algebraMap (RatFunc K) (QuinticEllipticField K) (quinticRatFunc K) =
      xM K + ellipticShiftK (xM K) + (ellipticShiftK ^ 2) (xM K) +
        (ellipticShiftK ^ 3) (xM K) + (ellipticShiftK ^ 4) (xM K) - 2 := by
  rw [quinticRatFunc_eq_partial_fraction, map_add, map_add, map_add, map_div₀, map_div₀, map_div₀,
    map_pow, map_pow, map_sub, map_one, map_ofNat, ellipticShiftK_x, ellipticShiftK_sq_x,
    ellipticShiftK_cube_x, ellipticShiftK_pow_four_x]
  have hx0 : xM K ≠ 0 := xM_ne_zero; have hx1 : xM K - 1 ≠ 0 := xM_sub_one_ne_zero
  field_simp [hx0, hx1]; ring

private lemma ellipticShiftK_fixes_quinticRatFunc :
    ellipticShiftK (algebraMap (RatFunc K) (QuinticEllipticField K) (quinticRatFunc K)) =
      algebraMap (RatFunc K) (QuinticEllipticField K) (quinticRatFunc K) := by
  rw [quinticRatFunc_eq_sum_orbit]; simp only [map_sub, map_add, map_ofNat]
  have hstep (n : ℕ) : ellipticShiftK ((ellipticShiftK (K := K) ^ n) (xM K)) =
      (ellipticShiftK ^ (n + 1)) (xM K) := by rw [← AlgEquiv.mul_apply, ← pow_succ']
  have h1 : ellipticShiftK (ellipticShiftK (xM K)) = (ellipticShiftK ^ 2) (xM K) := by
    rw [sq, AlgEquiv.mul_apply]
  have h4 : ellipticShiftK ((ellipticShiftK ^ 4) (xM K)) = xM K := by
    rw [hstep 4, ellipticShiftK_pow_five, AlgEquiv.one_apply]
  rw [h1, hstep 2, hstep 3, h4]; ring

private noncomputable def ellipticInv :
    QuinticEllipticField K ≃ₐ[K⟮quinticRatFunc K⟯] QuinticEllipticField K :=
  (AlgEquiv.ofAlgHom ellipticInvHom ellipticInvHom
    ellipticInvHom_comp_self ellipticInvHom_comp_self).restrictScalars K⟮quinticRatFunc K⟯

private lemma ellipticInv_y : ellipticInv (yM K) = 1 - yM K := ellipticInvHom_y

private noncomputable def ellipticShift :
    QuinticEllipticField K ≃ₐ[K⟮quinticRatFunc K⟯] QuinticEllipticField K :=
  AlgEquiv.ofRingEquiv (f := ellipticShiftK.toRingEquiv) fun u ↦ by
    let S : IntermediateField K (RatFunc K) :=
      { carrier := {z | ellipticShiftK (algebraMap (RatFunc K) (QuinticEllipticField K) z) =
          algebraMap (RatFunc K) (QuinticEllipticField K) z}
        mul_mem' := fun ha hb ↦ by simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢; rw [ha, hb]
        one_mem' := by simp
        add_mem' := fun ha hb ↦ by simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; rw [ha, hb]
        zero_mem' := by simp
        inv_mem' := fun _ ha ↦ by simp only [Set.mem_ofPred_eq, map_inv₀] at ha ⊢; rw [ha]
        algebraMap_mem' := fun c ↦ by
          simp only [Set.mem_ofPred_eq, ← IsScalarTower.algebraMap_apply, ellipticShiftK.commutes] }
    exact (IntermediateField.adjoin_simple_le_iff.mpr (show quinticRatFunc K ∈ S from
      ellipticShiftK_fixes_quinticRatFunc)) u.2

private lemma ellipticShift_pow_apply (n : ℕ) (w : QuinticEllipticField K) :
    (ellipticShift (K := K) ^ n) w = (ellipticShiftK ^ n) w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, ih, pow_succ, AlgEquiv.mul_apply]; rfl

private lemma shift_pow_x_ne_x (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    (ellipticShift (K := K) ^ k) (xM K) ≠ xM K := by
  rw [ellipticShift_pow_apply]
  interval_cases k
  · rw [pow_one, ellipticShiftK_x]; intro h
    have hm := (div_eq_iff (pow_ne_zero 2 (xM_ne_zero (K := K)))).mp h
    apply root_ne_algebraMap (K := K) (RatFunc.X ^ 3); rw [map_pow]; linear_combination hm
  · rw [ellipticShiftK_sq_x]; intro h
    have hm := (div_eq_iff (pow_ne_zero 2 (xM_sub_one_ne_zero (K := K)))).mp h
    apply root_ne_algebraMap (K := K)
      (RatFunc.X ^ 2 - RatFunc.X + 1 - RatFunc.X * (RatFunc.X - 1) ^ 2)
    simp only [map_sub, map_add, map_mul, map_pow, map_one]; linear_combination -hm
  · rw [ellipticShiftK_cube_x]; intro h
    have hm := (div_eq_iff (pow_ne_zero 2 (xM_sub_one_ne_zero (K := K)))).mp h
    apply root_ne_algebraMap (K := K)
      (RatFunc.X * (RatFunc.X - 1) ^ 2 - (RatFunc.X ^ 2 - RatFunc.X))
    simp only [map_sub, map_mul, map_pow, map_one]; linear_combination hm
  · rw [ellipticShiftK_pow_four_x]; intro h
    have hm := (div_eq_iff (pow_ne_zero 2 (xM_ne_zero (K := K)))).mp h
    apply root_ne_algebraMap (K := K) (1 - RatFunc.X ^ 3)
    simp only [map_sub, map_one, map_pow]; linear_combination -hm

/-- The Galois group of `K(E) / K(h(x))` has order `10` (`maina.tex:1519-1522`). -/
theorem card_aut_quinticEllipticField :
    Nat.card (QuinticEllipticField K ≃ₐ[K⟮quinticRatFunc K⟯] QuinticEllipticField K) = 10 := by
  have : FiniteDimensional K⟮quinticRatFunc K⟯ (RatFunc K) :=
    finiteDimensional_of_ne_C _ (quinticRatFunc_ne_C K)
  have : FiniteDimensional (RatFunc K) (QuinticEllipticField K) :=
    Module.finite_of_finrank_pos (by rw [finrank_quinticEllipticField]; omega)
  have : FiniteDimensional K⟮quinticRatFunc K⟯ (QuinticEllipticField K) :=
    Module.Finite.trans (RatFunc K) (QuinticEllipticField K)
  have hle_hom :
      Nat.card (QuinticEllipticField K ≃ₐ[K⟮quinticRatFunc K⟯] QuinticEllipticField K) ≤ 10 := by
    rw [← finrank_adjoin_quinticEllipticField (K := K)]
    exact (Nat.card_le_card_of_injective AlgEquiv.toAlgHom
      (fun _ _ h ↦ AlgEquiv.ext (AlgHom.congr_fun h))).trans
      (card_algHom_le_finrank K⟮quinticRatFunc K⟯ (QuinticEllipticField K)
        (QuinticEllipticField K))
  have h5 : (ellipticShift (K := K)) ^ 5 = 1 :=
    AlgEquiv.ext fun w ↦ by rw [ellipticShift_pow_apply, ellipticShiftK_pow_five]; rfl
  have hpow_mod : ∀ k : ℕ, ellipticShift (K := K) ^ k = ellipticShift ^ (k % 5) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 5, pow_add, pow_mul, h5, one_pow, one_mul]
  have hpow_sub : ∀ (m n : Fin 5),
      ellipticShift (K := K) ^ m.1 * (ellipticShift ^ n.1)⁻¹ =
        ellipticShift ^ ((m.1 + 5 - n.1) % 5) := fun m n ↦ by
    rw [mul_inv_eq_iff_eq_mul, ← pow_add, hpow_mod (m.1), hpow_mod ((m.1 + 5 - n.1) % 5 + n.1)]
    have hm := m.2; have hn := n.2; congr 1; omega
  let d10 : Fin 2 × Fin 5 →
      (QuinticEllipticField K ≃ₐ[K⟮quinticRatFunc K⟯] QuinticEllipticField K) :=
    fun p ↦ ellipticInv ^ p.1.1 * ellipticShift ^ p.2.1
  have hd10_inj : Function.Injective d10 := by
    intro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ heq; dsimp only [d10] at heq
    by_cases ha : a₁ = a₂
    · subst ha
      have h1 : ellipticShift (K := K) ^ ((j₁.1 + 5 - j₂.1) % 5) = 1 := by
        rw [← hpow_sub, mul_left_cancel heq, mul_inv_cancel]
      have hk0 : (j₁.1 + 5 - j₂.1) % 5 = 0 := by
        by_contra hne
        apply shift_pow_x_ne_x (K := K) ((j₁.1 + 5 - j₂.1) % 5) (by omega) (by omega)
        rw [h1, AlgEquiv.one_apply]
      have hj : j₁.1 = j₂.1 := by have := j₁.2; have := j₂.2; omega
      exact Prod.ext rfl (Fin.ext hj)
    · exfalso
      have hinv_inv : (ellipticInv (K := K))⁻¹ = ellipticInv :=
        inv_eq_of_mul_eq_one_right
          (AlgEquiv.ext fun w ↦ AlgHom.congr_fun (ellipticInvHom_comp_self (K := K)) w)
      have hinv_eq : (ellipticInv (K := K) ^ a₂.1)⁻¹ * ellipticInv ^ a₁.1 = ellipticInv := by
        fin_cases a₁ <;> fin_cases a₂ <;> simp [hinv_inv] at ha ⊢
      have hι : ellipticInv (K := K) = ellipticShift ^ ((j₂.1 + 5 - j₁.1) % 5) := by
        rw [← hinv_eq, ← hpow_sub]
        have hm := congrArg (fun g ↦ (ellipticInv ^ a₂.1)⁻¹ * g * (ellipticShift ^ j₁.1)⁻¹) heq
        simpa [mul_assoc] using hm
      have hk0 : (j₂.1 + 5 - j₁.1) % 5 = 0 := by
        by_contra hne
        apply shift_pow_x_ne_x (K := K) ((j₂.1 + 5 - j₁.1) % 5) (by omega) (by omega)
        rw [← hι]; exact ellipticInvHom.commutes RatFunc.X
      rw [hk0, pow_zero] at hι
      have hy := congrArg (fun g ↦ g (yM K)) hι
      rw [ellipticInv_y, AlgEquiv.one_apply] at hy
      apply root_ne_algebraMap (RatFunc.C (2 : K)⁻¹)
      have hC2 : algebraMap (RatFunc K) (QuinticEllipticField K) (RatFunc.C (2 : K)⁻¹) =
          (2 : QuinticEllipticField K)⁻¹ := by
        rw [← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply, map_inv₀, map_ofNat]
      rw [hC2]; exact eq_inv_of_mul_eq_one_right (by linear_combination -hy)
  have hge10 : 10 ≤ Nat.card
      (QuinticEllipticField K ≃ₐ[K⟮quinticRatFunc K⟯] QuinticEllipticField K) := by
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective d10 hd10_inj
  omega

/-- `K(E) / K(h(x))` is a Galois extension (`maina.tex:1522-1523`). -/
theorem isGalois_quinticEllipticField :
    IsGalois K⟮quinticRatFunc K⟯ (QuinticEllipticField K) := by
  have : FiniteDimensional K⟮quinticRatFunc K⟯ (RatFunc K) :=
    finiteDimensional_of_ne_C _ (quinticRatFunc_ne_C K)
  have : FiniteDimensional (RatFunc K) (QuinticEllipticField K) :=
    Module.finite_of_finrank_pos (by rw [finrank_quinticEllipticField]; omega)
  have : FiniteDimensional K⟮quinticRatFunc K⟯ (QuinticEllipticField K) :=
    Module.Finite.trans (RatFunc K) (QuinticEllipticField K)
  exact IsGalois.of_card_aut_eq_finrank K⟮quinticRatFunc K⟯ (QuinticEllipticField K)
    (card_aut_quinticEllipticField.trans finrank_adjoin_quinticEllipticField.symm)

/-- `K(E)` is the exact Galois closure of `K(x) / K(h(x))` (`maina.tex:1523-1527`), since
`y = x^2 · σ(x)` lies in the normal closure of `K(x)` inside `K(E)`. -/
theorem normalClosure_quinticEllipticField :
    IntermediateField.normalClosure K⟮quinticRatFunc K⟯
      (IsScalarTower.toAlgHom K⟮quinticRatFunc K⟯ (RatFunc K)
        (QuinticEllipticField K)).fieldRange (QuinticEllipticField K) = ⊤ := by
  set L := (IsScalarTower.toAlgHom K⟮quinticRatFunc K⟯ (RatFunc K)
    (QuinticEllipticField K)).fieldRange
  set N := IntermediateField.normalClosure K⟮quinticRatFunc K⟯ L (QuinticEllipticField K)
  have hL_le : L ≤ N := fun z hz ↦ L.val.fieldRange_le_normalClosure ⟨⟨z, hz⟩, rfl⟩
  have hx_mem : xM K ∈ N := hL_le ⟨RatFunc.X, rfl⟩
  have hσx_mem : ellipticShift (xM K) ∈ N :=
    (ellipticShift.toAlgHom.comp L.val).fieldRange_le_normalClosure
      ⟨⟨xM K, ⟨RatFunc.X, rfl⟩⟩, rfl⟩
  have hy_mem : yM K ∈ N := by
    have hy_eq : yM K = ellipticShift (xM K) * xM K ^ 2 := by
      rw [show ellipticShift (xM K) = yM K / xM K ^ 2 from ellipticShiftHom_x,
        div_mul_cancel₀ _ (pow_ne_zero 2 xM_ne_zero)]
    rw [hy_eq]; exact mul_mem hσx_mem (pow_mem hx_mem 2)
  have hsub : ∀ u ∈ Algebra.adjoin (RatFunc K) ({yM K} : Set (QuinticEllipticField K)), u ∈ N := by
    intro u hu; induction hu using Algebra.adjoin_induction with
    | mem z hz => rw [Set.mem_singleton_iff.mp hz]; exact hy_mem
    | algebraMap r => exact hL_le ⟨r, rfl⟩
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | mul _ _ _ _ ha hb => exact mul_mem ha hb
  exact eq_top_iff.mpr fun w _ ↦ hsub w (by rw [AdjoinRoot.adjoinRoot_eq_top]; trivial)

end DihedralGaloisGroup

private lemma char_coprime_data [Fintype K] (hchar5 : 5 < ringChar K)
    (hq5 : Fintype.card K % 5 = 2 ∨ Fintype.card K % 5 = 3) :
    (2 : K) ≠ 0 ∧ (11 : K) ≠ 0 ∧ ¬ ringChar K ∣ 10 := by
  have hcharP : CharP K (ringChar K) := ringChar.charP K
  have hprime : (ringChar K).Prime :=
    (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right (by omega)
  have hndvd2 : ¬ ringChar K ∣ 2 := fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega
  have hndvd5 : ¬ ringChar K ∣ 5 := fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega
  have hndvd10 : ¬ ringChar K ∣ 10 := fun hd ↦
    (hprime.dvd_mul.mp (show ringChar K ∣ 2 * 5 from hd)).elim hndvd2 hndvd5
  have hne11 : ringChar K ≠ 11 := fun h11 ↦ by
    have : CharP K 11 := h11 ▸ hcharP; obtain ⟨n, _, hcard⟩ := FiniteField.card K 11
    have hpow : ∀ k : ℕ, 11 ^ k % 5 = 1 := fun k ↦ by
      induction k with | zero => rfl | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    rw [hcard, hpow] at hq5; omega
  have hndvd11 : ¬ ringChar K ∣ 11 := fun hd ↦
    ((by decide : Nat.Prime 11).eq_one_or_self_of_dvd _ hd).elim (by omega) hne11
  refine ⟨fun h0 ↦ hndvd2 ((CharP.cast_eq_zero_iff K (ringChar K) 2).mp (by exact_mod_cast h0)),
    fun h0 ↦ hndvd11 ((CharP.cast_eq_zero_iff K (ringChar K) 11).mp (by exact_mod_cast h0)),
    hndvd10⟩

/-- **Main lower bound (`maina.tex:1485-1487, 1537-1542`)**: over a finite field `K` of
characteristic `> 5` with `|K| ≡ 2, 3 (mod 5)`, the elliptic quintic rational function satisfies
`(q + 1 - 2√q - 20) / 10 ≤ #T^1_split(h)`. -/
theorem le_ncard_tSplitOne_quinticRatFunc [Fintype K] [DecidableEq K]
    (hchar5 : 5 < ringChar K) (hq5 : Fintype.card K % 5 = 2 ∨ Fintype.card K % 5 = 3) :
    ((Fintype.card K : ℝ) + 1 - 2 * Real.sqrt (Fintype.card K) - 20) / 10 ≤
      ((tSplitOne (quinticRatFunc K)).ncard : ℝ) := by
  classical
  obtain ⟨h2, h11, hndvd10⟩ := char_coprime_data hchar5 hq5
  have : Fact (Irreducible (quinticEllipticPoly K)) := ⟨irreducible_quinticEllipticPoly h2⟩
  set h := quinticRatFunc K; set M := QuinticEllipticField K; have hh := quinticRatFunc_ne_C K
  have : FiniteDimensional K⟮h⟯ (RatFunc K) := finiteDimensional_of_ne_C h hh
  have : Algebra.IsIntegral K⟮h⟯ (RatFunc K) := Algebra.IsIntegral.of_finite K⟮h⟯ (RatFunc K)
  have : FiniteDimensional (RatFunc K) M :=
    Module.finite_of_finrank_pos (by rw [finrank_quinticEllipticField]; omega)
  have : FiniteDimensional K⟮h⟯ M := Module.Finite.trans (RatFunc K) M
  have : IsGalois K⟮h⟯ M := isGalois_quinticEllipticField
  have hG10 : Nat.card (M ≃ₐ[K⟮h⟯] M) = 10 := card_aut_quinticEllipticField
  have hfin10 : Module.finrank K⟮h⟯ M = 10 := finrank_adjoin_quinticEllipticField
  let ιRF : RatFunc K →ₐ[K⟮h⟯] M := IsScalarTower.toAlgHom K⟮h⟯ (RatFunc K) M
  have hnorm : IntermediateField.normalClosure K⟮h⟯ ιRF.fieldRange M = ⊤ :=
    normalClosure_quinticEllipticField
  have hF : TauCeti.IsFunctionField K K⟮h⟯ :=
    Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
  have hM : TauCeti.IsFunctionField K M := hF.finite_extension
  have hexF : IsIntegrallyClosedIn K K⟮h⟯ :=
    TauCeti.Place.isIntegrallyClosedIn_of_degree_eq_one (placeAdjoin h hh none)
      (placeAdjoin_degree h hh none)
  have hexM : IsIntegrallyClosedIn K M := isIntegrallyClosedIn_quinticEllipticField h2
  have hgM : TauCeti.genus K M = 1 := genus_quinticEllipticField h2 h11
  have htame : ∀ P' : TauCeti.Place K M, TauCeti.Place.IsTame K K⟮h⟯ P' := fun P' ↦ by
    have : CharP K (ringChar K) := ringChar.charP K
    rw [TauCeti.Place.isTame_iff_not_dvd_ramificationIdx K K⟮h⟯ P' hF (ringChar K)]
    intro hdvd
    have hfund := TauCeti.Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank
      (k := K) (F := K⟮h⟯) P'
    rw [hfin10] at hfund
    exact hndvd10 (hdvd.trans
      ⟨{Q : TauCeti.Place K M | Q.restrict K K⟮h⟯ = P'.restrict K K⟮h⟯}.ncard *
        TauCeti.Place.relativeDegree K K⟮h⟯ P', by rw [← hfund]; ring⟩)
  have hhur := (hurwitz_tame_eq_iff_of_same_constants hF hM hexF hexM).mpr htame
  rw [genus_adjoin_eq_zero h hh, hgM, hfin10] at hhur
  have hdeg_diff : TauCeti.Divisor.degree (TauCeti.Divisor.tameDifferent K M hF) = 20 := by omega
  let s : Finset (TauCeti.Place K K⟮h⟯) :=
    (TauCeti.Divisor.different K M hF).support.image (fun P' ↦ P'.restrict K K⟮h⟯)
  have hmem_s {P' : TauCeti.Place K M} (hP' : ¬ (TauCeti.Place.ramificationIdx K⟮h⟯ P' = 1 ∧
      Algebra.IsSeparable (P'.restrict K K⟮h⟯).ResidueField P'.ResidueField)) :
      P'.restrict K K⟮h⟯ ∈ s :=
    Finset.mem_image.mpr ⟨P', by
      rw [TauCeti.Divisor.mem_support_different_iff_not_isUnramifiedAt,
        ← TauCeti.Place.ramificationIdx_eq_one_and_isSeparable_iff_isUnramifiedAt K K⟮h⟯ P']
      exact hP', rfl⟩
  have htame_rat := TauCeti.Divisor.degree_tameDifferent_eq_finrank_mul_sum hF hM s
    fun P' hP' ↦ hmem_s fun ⟨he1, _⟩ ↦ hP'.ne' he1
  rw [hdeg_diff, hfin10] at htame_rat
  have hsum_r : ∑ P ∈ s, (1 - 1 / (P.ramificationIdxIn M : ℝ)) * (P.degree : ℝ) = 2 := by
    have hq : ∑ P ∈ s, (1 - 1 / (P.ramificationIdxIn M : ℚ)) * (P.degree : ℚ) = 2 := by
      push_cast at htame_rat; linarith
    simpa using congrArg (fun q : ℚ ↦ (q : ℝ)) hq
  have hR1_sub : ramifiedDegOneRelativeOneFinset h hh M ⊆ s := fun P hP ↦ by
    have hnotU : ¬ P.IsUnramified (k' := K) (F' := M) :=
      ((mem_ramifiedDegOneFinset_iff_galois h hh ιRF hnorm P).mp
        (ramifiedDegOneRelativeOneFinset_subset h hh M hP)).2
    rw [TauCeti.Place.isUnramified_iff] at hnotU
    have hsurj := TauCeti.Place.restrict_surjective_of_finiteDimensional hF hM P
    simp only [hsurj, true_and, not_forall, not_and] at hnotU
    obtain ⟨P', rfl, hnot⟩ := hnotU
    exact hmem_s fun ⟨he1, hsep⟩ ↦ hnot he1 hsep
  have hram_sum_le :
      ∑ P ∈ ramifiedDegOneRelativeOneFinset h hh M, (1 : ℝ) / P.ramificationIdxIn M ≤ 2 := by
    calc _ ≤ ∑ P ∈ ramifiedDegOneRelativeOneFinset h hh M,
              (1 - 1 / (P.ramificationIdxIn M : ℝ)) * (P.degree : ℝ) :=
            Finset.sum_le_sum fun P hP ↦ by
              have hPram := ramifiedDegOneRelativeOneFinset_subset h hh M hP
              have hdeg1 : P.degree = 1 := (mem_ramifiedDegOneFinset_iff h hh P).mp hPram |>.1
              have hne1 : P.ramificationIdxIn M ≠ 1 := by
                rw [ne_eq, ← isUnramified_iff_ramificationIdxIn_eq_one hF]
                exact (mem_ramifiedDegOneFinset_iff_galois h hh ιRF hnorm P).mp hPram |>.2
              have hpos : 0 < P.ramificationIdxIn M := TauCeti.Place.ramificationIdxIn_pos hM
              have hle_half : (1 : ℝ) / P.ramificationIdxIn M ≤ 1 / 2 :=
                one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2 ≤ _ by omega))
              rw [hdeg1, Nat.cast_one, mul_one]; linarith
      _ ≤ ∑ P ∈ s, (1 - 1 / (P.ramificationIdxIn M : ℝ)) * (P.degree : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hR1_sub fun P _ _ ↦ by
              have hpos : (1 : ℝ) ≤ P.ramificationIdxIn M := by
                exact_mod_cast TauCeti.Place.ramificationIdxIn_pos hM
              exact mul_nonneg (by linarith [div_le_one_of_le₀ hpos (by positivity)])
                (Nat.cast_nonneg _)
      _ = 2 := hsum_r
  have hsplit := ncard_tSplitOne_eq_real h hh ιRF hnorm
  have hhw := (abs_le.mp (hasse_weil_bound hM hexM)).1
  rw [hgM, Nat.cast_one, mul_one] at hhw; rw [hG10] at hsplit; push_cast at hsplit; linarith

/-- Comparison threshold (`maina.tex:1492-1493, 1571-1580`): for all `q ≥ 163`, the elliptic
quintic lower bound strictly exceeds the quintic-polynomial upper bound `(q + 1 + 98√q) / 120`. -/
theorem quinticRatFunc_lowerBound_gt_polyUpperBound {q : ℝ} (hq : 163 ≤ q) :
    (q + 1 + 98 * Real.sqrt q) / 120 < (q + 1 - 2 * Real.sqrt q - 20) / 10 := by
  have hs0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt (by linarith)
  have hlt : 122 * Real.sqrt q < 11 * q - 229 := by nlinarith [sq_nonneg (q - 163)]
  linarith

end EllipticClosure

section ConcreteExamplesAndTable1

private def natPowModAux (base m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, exp =>
    if exp = 0 then 1 % m
    else
      let half := natPowModAux base m fuel (exp / 2)
      let sq := (half * half) % m
      if exp % 2 = 0 then sq else (sq * base) % m

private lemma natPowModAux_eq (base m : ℕ) (hm : 1 < m) :
    ∀ fuel exp, exp < 2 ^ fuel → natPowModAux base m fuel exp = base ^ exp % m
  | 0, exp, hexp => by obtain rfl : exp = 0 := Nat.lt_one_iff.mp hexp; rfl
  | fuel + 1, exp, hexp => by
      unfold natPowModAux; split_ifs with h0 hmod
      · subst h0; simp
      · have ih := natPowModAux_eq base m hm fuel (exp / 2) (by rw [pow_succ] at hexp; omega)
        dsimp only
        rw [ih, Nat.mul_mod_mod, Nat.mod_mul_mod, ← pow_add, show exp / 2 + exp / 2 = exp by omega]
      · have ih := natPowModAux_eq base m hm fuel (exp / 2) (by rw [pow_succ] at hexp; omega)
        have hmul : ∀ a b : ℕ, ((a % m * (a % m)) % m * b) % m = (a * a * b) % m := fun a b ↦ by
          simp [Nat.mul_mod]
        dsimp only; rw [ih, hmul, ← pow_add, ← pow_succ, show exp / 2 + exp / 2 + 1 = exp by omega]

private def evalQuinticNat (p c0 c1 c2 c3 c4 r1 r2 r3 r4 x : ℕ) : Option ℕ :=
  let g := ((((x + p - r1 % p) % p * ((x + p - r2 % p) % p)) % p) *
    (((x + p - r3 % p) % p * ((x + p - r4 % p) % p)) % p)) % p
  if g = 0 then none
  else
    let f := (((((x + c4) * x + c3) % p * x + c2) % p * x + c1) % p * x + c0) % p
    some ((f * natPowModAux g p 8 (p - 2)) % p)

private inductive CountTrie where
  | empty | leaf : ℕ → CountTrie | node : CountTrie → CountTrie → CountTrie

private def CountTrie.inc : ℕ → ℕ → CountTrie → CountTrie
  | 0, _, .empty => .leaf 1
  | 0, _, .leaf n => .leaf (n + 1)
  | d + 1, k, .empty =>
    if k % 2 = 0 then .node (CountTrie.inc d (k / 2) .empty) .empty
    else .node .empty (CountTrie.inc d (k / 2) .empty)
  | d + 1, k, .node l r =>
    if k % 2 = 0 then .node (CountTrie.inc d (k / 2) l) r
    else .node l (CountTrie.inc d (k / 2) r)
  | _, _, t => t

private def CountTrie.countEq5 : CountTrie → ℕ
  | .empty => 0 | .leaf n => if n = 5 then 1 else 0 | .node l r => l.countEq5 + r.countEq5

private def CountTrie.lookup : ℕ → ℕ → CountTrie → ℕ
  | _, _, .empty => 0
  | 0, _, .leaf n => n
  | d + 1, k, .node l r =>
    if k % 2 = 0 then CountTrie.lookup d (k / 2) l else CountTrie.lookup d (k / 2) r
  | _, _, _ => 0

private def CountTrie.WellFormed : ℕ → CountTrie → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | d + 1, .node l r => CountTrie.WellFormed d l ∧ CountTrie.WellFormed d r
  | _, _ => False

private lemma CountTrie.wellFormed_empty (d : ℕ) : CountTrie.WellFormed d .empty := by
  cases d <;> trivial

private lemma CountTrie.wellFormed_inc :
    ∀ d k t, CountTrie.WellFormed d t → CountTrie.WellFormed d (CountTrie.inc d k t)
  | 0, _, .empty, _ | 0, _, .leaf _, _ => trivial
  | 0, _, .node _ _, h | _ + 1, _, .leaf _, h => False.elim h
  | d + 1, k, .empty, _ => by
      unfold CountTrie.inc; split_ifs
      · exact ⟨CountTrie.wellFormed_inc d (k / 2) .empty (wellFormed_empty d), wellFormed_empty d⟩
      · exact ⟨wellFormed_empty d, CountTrie.wellFormed_inc d (k / 2) .empty (wellFormed_empty d)⟩
  | d + 1, k, .node l r, ⟨hl, hr⟩ => by
      unfold CountTrie.inc; split_ifs
      · exact ⟨CountTrie.wellFormed_inc d (k / 2) l hl, hr⟩
      · exact ⟨hl, CountTrie.wellFormed_inc d (k / 2) r hr⟩

private lemma CountTrie.lookup_inc :
    ∀ d k m t, CountTrie.WellFormed d t → k < 2 ^ d → m < 2 ^ d →
      CountTrie.lookup d m (CountTrie.inc d k t) =
        CountTrie.lookup d m t + if m = k then 1 else 0
  | 0, k, m, t, ht, hk, hm => by
      have hk0 : k = 0 := by simpa using hk
      have hm0 : m = 0 := by simpa using hm
      subst hk0; subst hm0; cases t <;> first | rfl | exact False.elim ht
  | d + 1, k, m, t, ht, hk, hm => by
      have hk' : k / 2 < 2 ^ d := by rw [pow_succ] at hk; omega
      have hm' : m / 2 < 2 ^ d := by rw [pow_succ] at hm; omega
      cases t with
      | leaf _ => exact False.elim ht
      | empty =>
          by_cases hke : k % 2 = 0 <;> by_cases hme : m % 2 = 0 <;>
            simp only [CountTrie.inc, CountTrie.lookup, hke, hme, ↓reduceIte]
          · rw [CountTrie.lookup_inc d (k / 2) (m / 2) .empty (wellFormed_empty d) hk' hm']
            simp [CountTrie.lookup, show (m / 2 = k / 2) ↔ (m = k) by omega]
          · simp [show m ≠ k by omega]
          · simp [show m ≠ k by omega]
          · rw [CountTrie.lookup_inc d (k / 2) (m / 2) .empty (wellFormed_empty d) hk' hm']
            simp [CountTrie.lookup, show (m / 2 = k / 2) ↔ (m = k) by omega]
      | node l r =>
          obtain ⟨hl, hr⟩ := ht
          by_cases hke : k % 2 = 0 <;> by_cases hme : m % 2 = 0 <;>
            simp only [CountTrie.inc, CountTrie.lookup, hke, hme, ↓reduceIte]
          · rw [CountTrie.lookup_inc d (k / 2) (m / 2) l hl hk' hm']
            simp [show (m / 2 = k / 2) ↔ (m = k) by omega]
          · simp [show m ≠ k by omega]
          · simp [show m ≠ k by omega]
          · rw [CountTrie.lookup_inc d (k / 2) (m / 2) r hr hk' hm']
            simp [show (m / 2 = k / 2) ↔ (m = k) by omega]

private lemma CountTrie.countEq5_eq :
    ∀ d t, CountTrie.WellFormed d t →
      t.countEq5 = ((Finset.range (2 ^ d)).filter fun k ↦ CountTrie.lookup d k t = 5).card
  | d, .empty, _ => by simp [CountTrie.countEq5, CountTrie.lookup]
  | 0, .leaf n, _ => by
      simp only [CountTrie.countEq5, CountTrie.lookup, pow_zero, Finset.range_one,
        Finset.filter_singleton]; split_ifs <;> simp
  | 0, .node _ _, h | _ + 1, .leaf _, h => False.elim h
  | d + 1, .node l r, ⟨hl, hr⟩ => by
      rw [CountTrie.countEq5, CountTrie.countEq5_eq d l hl, CountTrie.countEq5_eq d r hr]
      let Se := ((Finset.range (2 ^ d)).filter fun j ↦ CountTrie.lookup d j l = 5).image (2 * ·)
      let So := ((Finset.range (2 ^ d)).filter fun j ↦ CountTrie.lookup d j r = 5).image
        (fun j ↦ 2 * j + 1)
      have hdisj : Disjoint Se So := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2; omega
      have hS_eq : ((Finset.range (2 ^ (d + 1))).filter
          fun k ↦ CountTrie.lookup (d + 1) k (.node l r) = 5) = Se ∪ So := by
        ext k; simp only [Se, So, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_range]
        refine ⟨fun ⟨hk, hlk⟩ ↦ ?_, fun h ↦ ?_⟩
        · by_cases he : k % 2 = 0
          · exact Or.inl ⟨k / 2, ⟨by rw [pow_succ] at hk; omega,
              by simpa [CountTrie.lookup, he] using hlk⟩, by omega⟩
          · exact Or.inr ⟨k / 2, ⟨by rw [pow_succ] at hk; omega,
              by simpa [CountTrie.lookup, he] using hlk⟩, by omega⟩
        · rcases h with ⟨j, ⟨hj, hlj⟩, rfl⟩ | ⟨j, ⟨hj, hrj⟩, rfl⟩
          · exact ⟨by rw [pow_succ]; omega, by simpa [CountTrie.lookup] using hlj⟩
          · exact ⟨by rw [pow_succ]; omega, by
              simpa [CountTrie.lookup, show (2 * j + 1) / 2 = j by omega] using hrj⟩
      rw [hS_eq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h ↦ by omega),
        Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]

private def buildTrie (p c0 c1 c2 c3 c4 r1 r2 r3 r4 : ℕ) : ℕ → ℕ × CountTrie → ℕ × CountTrie
  | 0, acc => acc
  | n + 1, (cn, tr) =>
    match evalQuinticNat p c0 c1 c2 c3 c4 r1 r2 r3 r4 n with
    | none => buildTrie p c0 c1 c2 c3 c4 r1 r2 r3 r4 n (cn + 1, tr)
    | some b => buildTrie p c0 c1 c2 c3 c4 r1 r2 r3 r4 n (cn, CountTrie.inc 7 b tr)

/-- Computable counter of `#T^1_split(h)` for monic degree-5 / split-degree-4 rational functions
over `ZMod p` (`p < 128`). -/
def countSplitFive (p c0 c1 c2 c3 c4 r1 r2 r3 r4 : ℕ) : ℕ :=
  match buildTrie p c0 c1 c2 c3 c4 r1 r2 r3 r4 p (1, .empty) with
  | (cn, tr) => (if cn = 5 then 1 else 0) + tr.countEq5

/-- Computable coprimality check: verifies `f(r_i) ≢ 0 (mod p)` for each denominator root `r_i`. -/
def checkCoprimeNat (p c0 c1 c2 c3 c4 r1 r2 r3 r4 : ℕ) : Bool :=
  let evalF (x : ℕ) := (((((x + c4) * x + c3) % p * x + c2) % p * x + c1) % p * x + c0) % p
  evalF (r1 % p) != 0 && evalF (r2 % p) != 0 && evalF (r3 % p) != 0 && evalF (r4 % p) != 0

private noncomputable def quinticMonicPoly (p c0 c1 c2 c3 c4 : ℕ) : (ZMod p)[X] :=
  Polynomial.X ^ 5 + Polynomial.C (c4 : ZMod p) * Polynomial.X ^ 4 +
    Polynomial.C (c3 : ZMod p) * Polynomial.X ^ 3 + Polynomial.C (c2 : ZMod p) * Polynomial.X ^ 2 +
    Polynomial.C (c1 : ZMod p) * Polynomial.X + Polynomial.C (c0 : ZMod p)

private noncomputable def quarticSplitDenom (p r1 r2 r3 r4 : ℕ) : (ZMod p)[X] :=
  (Polynomial.X - Polynomial.C (r1 : ZMod p)) * (Polynomial.X - Polynomial.C (r2 : ZMod p)) *
    (Polynomial.X - Polynomial.C (r3 : ZMod p)) * (Polynomial.X - Polynomial.C (r4 : ZMod p))

/-- Rational function `(x^5 + c4 x^4 + c3 x^3 + c2 x^2 + c1 x + c0) / ∏ (x - r_i)` over `ZMod p`. -/
noncomputable def quinticTableRatFunc (p c0 c1 c2 c3 c4 r1 r2 r3 r4 : ℕ) [Fact p.Prime] :
    RatFunc (ZMod p) :=
  algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (quinticMonicPoly p c0 c1 c2 c3 c4) /
    algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (quarticSplitDenom p r1 r2 r3 r4)

private lemma natDegree_quarticSplitDenom {p : ℕ} [Fact p.Prime] (r1 r2 r3 r4 : ℕ) :
    (quarticSplitDenom p r1 r2 r3 r4).natDegree = 4 := by
  have hne (r : ℕ) : (Polynomial.X - Polynomial.C (r : ZMod p)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  rw [quarticSplitDenom,
    Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero (hne r1) (hne r2)) (hne r3)) (hne r4),
    Polynomial.natDegree_mul (mul_ne_zero (hne r1) (hne r2)) (hne r3),
    Polynomial.natDegree_mul (hne r1) (hne r2), Polynomial.natDegree_X_sub_C,
    Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]

private lemma eval_quinticMonicPoly_cast {p : ℕ} [Fact p.Prime] (c0 c1 c2 c3 c4 x : ℕ) :
    (((((((x + c4) * x + c3) % p * x + c2) % p * x + c1) % p * x + c0) % p : ℕ) : ZMod p) =
      (quinticMonicPoly p c0 c1 c2 c3 c4).eval (x : ZMod p) := by
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, quinticMonicPoly,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]; ring

private lemma isCoprime_of_checkCoprimeNat {p : ℕ} [Fact p.Prime]
    {c0 c1 c2 c3 c4 r1 r2 r3 r4 : ℕ}
    (hcheck : checkCoprimeNat p c0 c1 c2 c3 c4 r1 r2 r3 r4 = true) :
    IsCoprime (quinticMonicPoly p c0 c1 c2 c3 c4) (quarticSplitDenom p r1 r2 r3 r4) := by
  have h1 : ∀ r : ℕ,
      (((((r % p + c4) * (r % p) + c3) % p * (r % p) + c2) % p * (r % p) + c1) % p * (r % p) +
        c0) % p ≠ 0 →
      IsCoprime (quinticMonicPoly p c0 c1 c2 c3 c4) (Polynomial.X - Polynomial.C (r : ZMod p)) := by
    intro r hne
    have hev : (quinticMonicPoly p c0 c1 c2 c3 c4).eval (r : ZMod p) ≠ 0 := fun h0 ↦ by
      have hc : (((((((r % p + c4) * (r % p) + c3) % p * (r % p) + c2) % p * (r % p) + c1) % p *
          (r % p) + c0) % p : ℕ) : ZMod p) = 0 := by
        rw [eval_quinticMonicPoly_cast, ZMod.natCast_mod]; exact h0
      exact hne (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hc)
        (Nat.mod_lt _ (Fact.out : p.Prime).pos))
    exact ((Polynomial.irreducible_X_sub_C (r : ZMod p)).coprime_iff_not_dvd.mpr fun hd ↦
      hev (Polynomial.dvd_iff_isRoot.mp hd)).symm
  simp only [checkCoprimeNat, Bool.and_eq_true, bne_iff_ne, ne_eq] at hcheck
  obtain ⟨⟨⟨hr1, hr2⟩, hr3⟩, hr4⟩ := hcheck
  exact (((h1 r1 hr1).mul_right (h1 r2 hr2)).mul_right (h1 r3 hr3)).mul_right (h1 r4 hr4)

private lemma evalQuinticNat_lt {p : ℕ} [Fact p.Prime] {c0 c1 c2 c3 c4 r1 r2 r3 r4 x b : ℕ}
    (hb : evalQuinticNat p c0 c1 c2 c3 c4 r1 r2 r3 r4 x = some b) : b < p := by
  unfold evalQuinticNat at hb; dsimp only at hb; split_ifs at hb
  rw [← Option.some.inj hb]; exact Nat.mod_lt _ (Fact.out : p.Prime).pos

private lemma evalQuinticNat_eq_ratEval {p : ℕ} [Fact p.Prime] (hp128 : p < 128)
    {c0 c1 c2 c3 c4 r1 r2 r3 r4 : ℕ}
    (hcop : IsCoprime (quinticMonicPoly p c0 c1 c2 c3 c4) (quarticSplitDenom p r1 r2 r3 r4))
    (x : ℕ) :
    Option.map (fun b : ℕ ↦ (b : ZMod p)) (evalQuinticNat p c0 c1 c2 c3 c4 r1 r2 r3 r4 x) =
      ratEval (quinticTableRatFunc p c0 c1 c2 c3 c4 r1 r2 r3 r4) (some (x : ZMod p)) := by
  have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
  have hden_ne : quarticSplitDenom p r1 r2 r3 r4 ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_quarticSplitDenom]; omega)
  rw [quinticTableRatFunc, ratEval_of_div_some hcop hden_ne]
  have hsub (r : ℕ) : (((x + p - r % p) % p : ℕ) : ZMod p) = (x : ZMod p) - (r : ZMod p) := by
    have hlt : r % p < p := Nat.mod_lt r (Fact.out : p.Prime).pos; rw [ZMod.natCast_mod]
    have hc := congrArg (fun n : ℕ ↦ (n : ZMod p)) (Nat.sub_add_cancel (by omega : r % p ≤ x + p))
    simp only [Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_self, add_zero] at hc
    exact eq_sub_of_add_eq hc
  unfold evalQuinticNat; dsimp only
  set g := ((((x + p - r1 % p) % p * ((x + p - r2 % p) % p)) % p) *
    (((x + p - r3 % p) % p * ((x + p - r4 % p) % p)) % p)) % p
  have hg_cast : (g : ZMod p) = (quarticSplitDenom p r1 r2 r3 r4).eval (x : ZMod p) := by
    simp only [g, ZMod.natCast_mod, Nat.cast_mul, hsub, quarticSplitDenom, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring
  have hg_zero : g = 0 ↔ (quarticSplitDenom p r1 r2 r3 r4).eval (x : ZMod p) = 0 := by
    rw [← hg_cast, ZMod.natCast_eq_zero_iff]
    exact ⟨fun h ↦ h ▸ dvd_zero p,
      fun h ↦ Nat.eq_zero_of_dvd_of_lt h (Nat.mod_lt _ (Fact.out : p.Prime).pos)⟩
  by_cases hg0 : g = 0
  · simp [hg0, hg_zero.mp hg0]
  · have hg0' : (quarticSplitDenom p r1 r2 r3 r4).eval (x : ZMod p) ≠ 0 := hg_zero.not.mp hg0
    simp only [hg0, hg0', ↓reduceIte, Option.map_some, Option.some.injEq]
    rw [ZMod.natCast_mod, Nat.cast_mul, eval_quinticMonicPoly_cast,
      natPowModAux_eq g p hp_gt 8 (p - 2) (by omega), ZMod.natCast_mod, Nat.cast_pow, hg_cast]
    have hinv : ((quarticSplitDenom p r1 r2 r3 r4).eval (x : ZMod p)) ^ (p - 2) =
        ((quarticSplitDenom p r1 r2 r3 r4).eval (x : ZMod p))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by
        rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]; exact ZMod.pow_card_sub_one_eq_one hg0')
    rw [hinv, div_eq_mul_inv]

private lemma buildTrie_spec {p : ℕ} [Fact p.Prime] (hp128 : p < 128)
    (c0 c1 c2 c3 c4 r1 r2 r3 r4 : ℕ) :
    ∀ n cn tr, CountTrie.WellFormed 7 tr →
      let res := buildTrie p c0 c1 c2 c3 c4 r1 r2 r3 r4 n (cn, tr)
      CountTrie.WellFormed 7 res.2 ∧
      res.1 = cn + ((Finset.range n).filter
        fun x ↦ evalQuinticNat p c0 c1 c2 c3 c4 r1 r2 r3 r4 x = none).card ∧
      ∀ k < 128, CountTrie.lookup 7 k res.2 =
        CountTrie.lookup 7 k tr + ((Finset.range n).filter
          fun x ↦ evalQuinticNat p c0 c1 c2 c3 c4 r1 r2 r3 r4 x = some k).card
  | 0, cn, tr, hwf => by simp [buildTrie, hwf]
  | n + 1, cn, tr, hwf => by
      dsimp only [buildTrie]
      cases hev : evalQuinticNat p c0 c1 c2 c3 c4 r1 r2 r3 r4 n with
      | none =>
          obtain ⟨hwf', hcn', hlk'⟩ := buildTrie_spec hp128 c0 c1 c2 c3 c4 r1 r2 r3 r4 n
            (cn + 1) tr hwf
          refine ⟨hwf', ?_, fun k hk ↦ ?_⟩
          · have hnot : n ∉ (Finset.range n).filter
                fun x ↦ evalQuinticNat p c0 c1 c2 c3 c4 r1 r2 r3 r4 x = none := by simp
            rw [hcn', Finset.range_add_one, Finset.filter_insert]
            simp only [hev, ↓reduceIte, Finset.card_insert_of_notMem hnot]; omega
          · rw [hlk' k hk, Finset.range_add_one, Finset.filter_insert]
            simp only [hev, reduceCtorEq, ↓reduceIte]
      | some b =>
          have hb : b < 128 := (evalQuinticNat_lt hev).trans hp128
          obtain ⟨hwf', hcn', hlk'⟩ := buildTrie_spec hp128 c0 c1 c2 c3 c4 r1 r2 r3 r4 n
            cn (CountTrie.inc 7 b tr) (CountTrie.wellFormed_inc 7 b tr hwf)
          refine ⟨hwf', ?_, fun k hk ↦ ?_⟩
          · rw [hcn', Finset.range_add_one, Finset.filter_insert]
            simp only [hev, reduceCtorEq, ↓reduceIte]
          · rw [hlk' k hk, CountTrie.lookup_inc 7 b k tr hwf hb hk, Finset.range_add_one,
              Finset.filter_insert]
            by_cases hkb : k = b
            · subst hkb
              have hnot : n ∉ (Finset.range n).filter
                  fun x ↦ evalQuinticNat p c0 c1 c2 c3 c4 r1 r2 r3 r4 x = some k := by simp
              simp only [hev, ↓reduceIte, Finset.card_insert_of_notMem hnot]; omega
            · have hne : some b ≠ some k := fun h ↦ hkb (Option.some.inj h).symm
              simp only [hev, hne, hkb, ↓reduceIte, add_zero]

/-- General bridge theorem: for prime `p < 128`, whenever `checkCoprimeNat` holds, the exact
cardinality `#T^1_split` of `quinticTableRatFunc` equals `countSplitFive`. -/
theorem ncard_tSplitOne_quinticTableRatFunc_eq {p : ℕ} [Fact p.Prime] (hp128 : p < 128)
    {c0 c1 c2 c3 c4 r1 r2 r3 r4 : ℕ}
    (hcheck : checkCoprimeNat p c0 c1 c2 c3 c4 r1 r2 r3 r4 = true) :
    (tSplitOne (quinticTableRatFunc p c0 c1 c2 c3 c4 r1 r2 r3 r4)).ncard =
      countSplitFive p c0 c1 c2 c3 c4 r1 r2 r3 r4 := by
  have hcop := isCoprime_of_checkCoprimeNat hcheck
  have hden_ne : quarticSplitDenom p r1 r2 r3 r4 ≠ 0 :=
    Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_quarticSplitDenom]; omega)
  set h := quinticTableRatFunc p c0 c1 c2 c3 c4 r1 r2 r3 r4
  have hdeg5 : (quinticMonicPoly p c0 c1 c2 c3 c4).natDegree = 5 :=
    natDegree_monic_quintic (c0 : ZMod p) c1 c2 c3 c4
  have hdeg : ratDeg h = 5 := by
    rw [show h = algebraMap _ _ (quinticMonicPoly p c0 c1 c2 c3 c4) /
        algebraMap _ _ (quarticSplitDenom p r1 r2 r3 r4) from rfl,
      ratDeg_eq_max_natDegree_of_isCoprime hcop hden_ne, hdeg5, natDegree_quarticSplitDenom]; decide
  have hnone : ratEval h none = none := by
    rw [show h = algebraMap _ _ (quinticMonicPoly p c0 c1 c2 c3 c4) /
        algebraMap _ _ (quarticSplitDenom p r1 r2 r3 r4) from rfl,
      ratEval_of_div_none hcop hden_ne, hdeg5, natDegree_quarticSplitDenom]; simp
  have hcast_inj : Set.InjOn (fun x : ℕ ↦ (x : ZMod p)) (Finset.range p : Set ℕ) :=
    fun a ha b hb hab ↦ by
      have hval := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at hval
  have hmem_fib (a b : Option (ZMod p)) : a ∈ ratFiberFin h b ↔ ratEval h a = b := by
    rw [← Finset.mem_coe, coe_ratFiberFin, mem_ratFiber_iff]
  have himg_card (P : ℕ → Prop) [DecidablePred P] :
      (((Finset.range p).filter P).image fun x : ℕ ↦ some (x : ZMod p)).card =
        ((Finset.range p).filter P).card :=
    Finset.card_image_of_injOn fun a ha b hb hab ↦
      hcast_inj (Finset.filter_subset _ _ ha) (Finset.filter_subset _ _ hb) (Option.some.inj hab)
  obtain ⟨hwf, hcn, hlk⟩ := buildTrie_spec hp128 c0 c1 c2 c3 c4 r1 r2 r3 r4 p 1 .empty
    (CountTrie.wellFormed_empty 7)
  set res := buildTrie p c0 c1 c2 c3 c4 r1 r2 r3 r4 p (1, .empty)
  have hfib_none : (ratFiberFin h none).card = res.1 := by
    rw [hcn, ← himg_card, show ratFiberFin h none =
        insert none (((Finset.range p).filter
          fun x ↦ evalQuinticNat p c0 c1 c2 c3 c4 r1 r2 r3 r4 x = none).image
          fun x : ℕ ↦ some (x : ZMod p)) by
      ext u; rw [hmem_fib]; cases u with
      | none => simp [hnone]
      | some z =>
          simp only [Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image,
            Option.some.injEq, Finset.mem_filter, Finset.mem_range]
          refine ⟨fun hz ↦ ⟨z.val, ⟨z.val_lt, ?_⟩, ZMod.natCast_zmod_val z⟩,
            fun ⟨x, ⟨_, hx⟩, hx'⟩ ↦ ?_⟩
          · have hmp := evalQuinticNat_eq_ratEval hp128 hcop z.val
            rw [ZMod.natCast_zmod_val, hz] at hmp; exact Option.map_eq_none_iff.mp hmp
          · rw [← hx']; have hmp := evalQuinticNat_eq_ratEval hp128 hcop x
            rw [hx] at hmp; exact hmp.symm,
      Finset.card_insert_of_notMem (by simp)]; omega
  have hfib_some : ∀ k < p, (ratFiberFin h (some (k : ZMod p))).card =
      CountTrie.lookup 7 k res.2 := fun k hk ↦ by
    rw [hlk k (hk.trans hp128)]; simp only [CountTrie.lookup, zero_add]; rw [← himg_card]
    congr 1; ext u; rw [hmem_fib]; cases u with
    | none => simp [hnone]
    | some z =>
        simp only [Finset.mem_image, Option.some.injEq, Finset.mem_filter, Finset.mem_range]
        refine ⟨fun hz ↦ ⟨z.val, ⟨z.val_lt, ?_⟩, ZMod.natCast_zmod_val z⟩,
          fun ⟨x, ⟨_, hx⟩, hx'⟩ ↦ ?_⟩
        · have hmp := evalQuinticNat_eq_ratEval hp128 hcop z.val
          rw [ZMod.natCast_zmod_val, hz] at hmp
          cases hev : evalQuinticNat p c0 c1 c2 c3 c4 r1 r2 r3 r4 z.val with
          | none => rw [hev] at hmp; simp at hmp
          | some b =>
              rw [hev] at hmp; simp only [Option.map_some, Option.some.injEq] at hmp
              have hval := congrArg ZMod.val hmp
              rw [ZMod.val_natCast_of_lt (evalQuinticNat_lt hev), ZMod.val_natCast_of_lt hk] at hval
              rw [hval]
        · rw [← hx']; have hmp := evalQuinticNat_eq_ratEval hp128 hcop x
          rw [hx] at hmp; exact hmp.symm
  have hcount_fin : res.2.countEq5 =
      ((Finset.univ : Finset (ZMod p)).filter fun b ↦ (ratFiberFin h (some b)).card = 5).card := by
    rw [CountTrie.countEq5_eq 7 res.2 hwf,
      show (Finset.range (2 ^ 7)).filter (fun k ↦ CountTrie.lookup 7 k res.2 = 5) =
          (Finset.range p).filter (fun k ↦ CountTrie.lookup 7 k res.2 = 5) by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨fun ⟨_, h5⟩ ↦ ⟨?_, h5⟩, fun ⟨_, h5⟩ ↦ ⟨by omega, h5⟩⟩
        by_contra hge
        have h0 : CountTrie.lookup 7 k res.2 = 0 := by
          rw [hlk k (by omega)]
          simp only [CountTrie.lookup, zero_add, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro _ _ hev; have := evalQuinticNat_lt hev; omega
        omega,
      show (Finset.univ : Finset (ZMod p)).filter (fun b ↦ (ratFiberFin h (some b)).card = 5) =
          ((Finset.range p).filter fun k ↦ CountTrie.lookup 7 k res.2 = 5).image
            (fun k : ℕ ↦ (k : ZMod p)) by
        ext b; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_univ,
          true_and]
        exact ⟨fun hb5 ↦ ⟨b.val, ⟨b.val_lt, by rw [← hfib_some b.val b.val_lt,
            ZMod.natCast_zmod_val, hb5]⟩, ZMod.natCast_zmod_val b⟩,
          fun ⟨k, ⟨hk, h5⟩, hb⟩ ↦ by rw [← hb, hfib_some k hk, h5]⟩,
      Finset.card_image_of_injOn (hcast_inj.mono (Finset.filter_subset _ _))]
  rw [ncard_tSplitOne_eq_card_tSplitOneFin]
  change _ = (if res.1 = 5 then 1 else 0) + res.2.countEq5; rw [hcount_fin]
  let Sfin : Finset (Option (ZMod p)) :=
    ((Finset.univ : Finset (ZMod p)).filter fun b ↦ (ratFiberFin h (some b)).card = 5).image some
  have hSfin_card : Sfin.card =
      ((Finset.univ : Finset (ZMod p)).filter fun b ↦ (ratFiberFin h (some b)).card = 5).card :=
    Finset.card_image_of_injective _ (Option.some_injective _)
  have hmem_ts (b : Option (ZMod p)) : b ∈ tSplitOneFin h ↔ (ratFiberFin h b).card = ratDeg h := by
    rw [← Finset.mem_coe, coe_tSplitOneFin, mem_tSplitOne_iff, ncard_ratFiber_eq_card_ratFiberFin]
  by_cases h5 : res.1 = 5
  · simp only [h5, ↓reduceIte]
    rw [show tSplitOneFin h = insert none Sfin by
        ext u; rw [hmem_ts]; cases u <;> simp [hdeg, hfib_none, h5, Sfin],
      Finset.card_insert_of_notMem (by simp [Sfin]), hSfin_card, add_comm]
  · simp only [h5, ↓reduceIte, zero_add]
    rw [show tSplitOneFin h = Sfin by
        ext u; rw [hmem_ts]; cases u <;> simp [hdeg, hfib_none, h5, Sfin], hSfin_card]

local instance instFactPrime37 : Fact (Nat.Prime 37) := ⟨by decide⟩
local instance instFactPrime43 : Fact (Nat.Prime 43) := ⟨by decide⟩
local instance instFactPrime47 : Fact (Nat.Prime 47) := ⟨by decide⟩
local instance instFactPrime53 : Fact (Nat.Prime 53) := ⟨by decide⟩
local instance instFactPrime67 : Fact (Nat.Prime 67) := ⟨by decide⟩
local instance instFactPrime73 : Fact (Nat.Prime 73) := ⟨by decide⟩
local instance instFactPrime97 : Fact (Nat.Prime 97) := ⟨by decide⟩
local instance instFactPrime103 : Fact (Nat.Prime 103) := ⟨by decide⟩

private lemma quinticNum_zmod67_eq : quinticNum (ZMod 67) = quinticMonicPoly 67 1 65 0 3 65 := by
  rw [quinticNum, quinticMonicPoly]
  have h65 : ((65 : ℕ) : ZMod 67) = -2 := by decide
  simp only [Nat.cast_zero, map_zero, zero_mul, add_zero, h65, map_neg, map_ofNat,
    Nat.cast_ofNat, Nat.cast_one, map_one]; ring

/-- Over `ZMod 67`, the elliptic quintic rational function has exactly `7` totally split rational
places (`maina.tex:1586-1587`). -/
theorem ncard_tSplitOne_quinticRatFunc_zmod67 :
    (tSplitOne (quinticRatFunc (ZMod 67))).ncard = 7 := by
  have heq : quinticRatFunc (ZMod 67) = quinticTableRatFunc 67 1 65 0 3 65 0 0 1 1 := by
    rw [quinticRatFunc_eq_div, quinticTableRatFunc, quinticNum_zmod67_eq]
    congr 2; rw [quinticDen, quarticSplitDenom]
    simp only [Nat.cast_zero, map_zero, sub_zero, Nat.cast_one, map_one]; ring
  rw [heq, ncard_tSplitOne_quinticTableRatFunc_eq (by decide) (by decide)]; decide

/-- Concrete `F_67` example (`maina.tex:1585-1591`): `quinticRatFunc (ZMod 67)` avoids `b = 0` and
yields an optimal `[35, 20, 12]_{67}`-LRC of locality `4` (`r = 4`, `l = 7`, `t = 5`). -/
theorem witness_quintic_zmod67 :
    ∃ (A : Fin 7 → Finset (Option (ZMod 67)))
      (hgood : IsGoodRationalFor (quinticRatFunc (ZMod 67)) 4 7 A),
      (∀ a : Option (ZMod 67), ratEval (quinticRatFunc (ZMod 67)) a ≠ some 0) ∧
      (∀ p : (ZMod 67)[X],
        (ZMod 67)⟮quinticRatFunc (ZMod 67)⟯ ≠
          (ZMod 67)⟮algebraMap (ZMod 67)[X] (RatFunc (ZMod 67)) p⟯) ∧
      Fintype.card (evalIndex A) = 35 ∧
      Module.finrank (ZMod 67)
        (goodRationalCode (quinticRatFunc (ZMod 67)) (by omega : 1 ≤ 4) 5 hgood 0) = 20 ∧
      (goodRationalCode (quinticRatFunc (ZMod 67)) (by omega : 1 ≤ 4) 5 hgood 0 :
        Set (evalIndex A → ZMod 67)).hammingMinDist = 12 ∧
      TauCeti.IsOptimalLRC
        (goodRationalCode (quinticRatFunc (ZMod 67)) (by omega : 1 ≤ 4) 5 hgood 0) 4 := by
  obtain ⟨A, hgood⟩ := (isGoodRational_def _ 4 7).mp <|
    (isGoodRational_iff_le_ncard_tSplitOne _ 4 7).mpr
      ⟨ratDeg_quinticRatFunc (ZMod 67), by decide, ncard_tSplitOne_quinticRatFunc_zmod67.ge⟩
  have hno_root : ∀ x : ZMod 67, (quinticNum (ZMod 67)).eval x ≠ 0 := fun x hx ↦ by
    rw [quinticNum_zmod67_eq, ← ZMod.natCast_zmod_val x, ← eval_quinticMonicPoly_cast,
      ZMod.natCast_eq_zero_iff] at hx
    have h0 := Nat.eq_zero_of_dvd_of_lt hx (Nat.mod_lt _ (by decide))
    exact (by decide : ∀ n : Fin 67,
      (((((n.1 + 65) * n.1 + 3) % 67 * n.1 + 0) % 67 * n.1 + 65) % 67 * n.1 + 1) % 67 ≠ 0)
      ⟨x.val, x.val_lt⟩ h0
  have hb : ∀ a : Option (ZMod 67), ratEval (quinticRatFunc (ZMod 67)) a ≠ some 0 := fun a ↦ by
    rw [quinticRatFunc_eq_div]
    cases a with
    | none => rw [ratEval_of_div_none (isCoprime_quinticNum_quinticDen _) (quinticDen_ne_zero _),
        natDegree_quinticDen, natDegree_quinticNum]; simp
    | some x => rw [ratEval_of_div_some (isCoprime_quinticNum_quinticDen _) (quinticDen_ne_zero _)]
                split_ifs with hx <;> simp [div_eq_zero_iff, hno_root x, hx]
  exact ⟨A, hgood, hb, quinticRatFunc_not_adjoin_eq_polynomial,
    card_evalIndex hgood.card_eq hgood.pairwise_disjoint,
    finrank_goodRationalCode (by omega) (by decide : 5 ≤ 7) hgood hb,
    hammingMinDist_goodRationalCode (by omega) (by decide : 1 ≤ 5) (by decide : 5 ≤ 7) hgood hb,
    isOptimalLRC_goodRationalCode (by omega) (by decide : 1 ≤ 5) (by decide : 5 ≤ 7) hgood hb⟩

/-- **Table 1 (`maina.tex:1604-1685`)**: exact `#T^1_split(h)` counts for all 17 degree-5 rational
functions listed in Table 1 over `F_37, F_43, F_47, F_53, F_67, F_73, F_97, F_103`. -/
theorem table1_quintic_tSplitOne_counts :
    (tSplitOne (quinticTableRatFunc 37 0 0 18 1 0 1 2 3 11)).ncard = 4 ∧
    (tSplitOne (quinticTableRatFunc 37 33 31 16 15 36 3 4 5 30)).ncard = 4 ∧
    (tSplitOne (quinticTableRatFunc 37 28 13 13 36 15 11 23 27 31)).ncard = 4 ∧
    (tSplitOne (quinticTableRatFunc 43 23 12 7 36 10 2 19 24 36)).ncard = 5 ∧
    (tSplitOne (quinticTableRatFunc 43 27 7 25 35 6 5 18 33 42)).ncard = 5 ∧
    (tSplitOne (quinticTableRatFunc 47 19 28 37 22 1 1 10 20 21)).ncard = 6 ∧
    (tSplitOne (quinticTableRatFunc 47 34 15 25 32 4 18 23 42 44)).ncard = 5 ∧
    (tSplitOne (quinticTableRatFunc 53 0 0 8 0 0 1 2 3 49)).ncard = 5 ∧
    -- Row 9 (q = 53): denominator x(x - 2)(x + 1)(x + 2) = x(x - 2)(x - 52)(x - 51)
    (tSplitOne (quinticTableRatFunc 53 18 13 32 40 15 0 2 52 51)).ncard = 5 ∧
    (tSplitOne (quinticTableRatFunc 53 20 15 42 16 22 22 35 47 51)).ncard = 5 ∧
    (tSplitOne (quinticTableRatFunc 53 47 9 14 3 42 16 18 24 35)).ncard = 5 ∧
    (tSplitOne (quinticTableRatFunc 67 27 2 24 53 3 16 17 50 58)).ncard = 6 ∧
    (tSplitOne (quinticTableRatFunc 73 24 2 60 3 61 15 22 40 65)).ncard = 6 ∧
    (tSplitOne (quinticTableRatFunc 73 42 17 4 52 18 5 42 47 49)).ncard = 6 ∧
    (tSplitOne (quinticTableRatFunc 97 0 0 76 46 0 1 2 3 67)).ncard = 7 ∧
    (tSplitOne (quinticTableRatFunc 97 91 44 71 80 39 18 32 49 58)).ncard = 7 ∧
    (tSplitOne (quinticTableRatFunc 103 0 97 0 23 0 1 2 3 81)).ncard = 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [ncard_tSplitOne_quinticTableRatFunc_eq (by decide) (by decide)]; decide)

end ConcreteExamplesAndTable1

end Papers.arxiv_2605_11465
