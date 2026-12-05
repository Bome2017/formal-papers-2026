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
public import Papers.arxiv_2605_11465.EvalP1
public import Papers.arxiv_2605_11465.FunctionFieldTheory
public import Papers.arxiv_2605_11465.GenusRamificationBounds

import Papers.arxiv_2605_11465.TameInertia
import TauCeti.FieldTheory.FunctionField.Different.Galois

/-!
# Sharpness Example for Theorem 6 (Remark 1)

This module formalizes Remark 1 (`maina.tex:1006-1053`) of
`arXiv:2605.11465v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
proving sharpness of both parts (i) and (ii) of Theorem `\ref{21e}` over `ZMod 17` via the
degree-`3` rational function `h(x) = x(x - 1)(x - 2) / (x - 3)`.

## Main definitions

- `Papers.arxiv_2605_11465.sharpnessRatFunc17`: `x(x - 1)(x - 2) / (x - 3) ∈ (ZMod 17)(X)`.

## Main results

- `Papers.arxiv_2605_11465.sharpnessRatFunc17_deriv`: explicit derivative formula
  `h'(x) = 2(x - 5)(x - 6)(x - 12) / (x - 3)^2`.
- `Papers.arxiv_2605_11465.sharpnessRatFunc17_eval_ramification_points`: evaluations
  `h(5) = 13`, `h(6) = 6`, `h(12) = 5`, and full rational zero fiber `h⁻¹(0) = {0, 1, 2}`.
- `Papers.arxiv_2605_11465.sharpnessRemark_theorem6_sharp`: existence and universal
  characterization of every Galois closure `M` of `(ZMod 17)(X) / (ZMod 17)(h)`, showing exact
  constant field `ZMod 17`, `#Gal(M / (ZMod 17)(h)) = 6`,
  `R_h = R_h^1 = {P_5, P_6, P_13, P_∞}` with all ramification indices `2`, `#R_h = #R_h^1 = 4`
  attaining both upper bounds in Theorem `\ref{21e}` (i), and `genus(M) = 1` attaining equality
  in Theorem `\ref{21e}` (ii).
-/

public section

namespace Papers.arxiv_2605_11465

open scoped Polynomial IntermediateField

local instance instFactPrimeSeventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The rational function `h(x) = x(x - 1)(x - 2) / (x - 3)` over `ZMod 17` from Remark 1
(`maina.tex:1006-1010`). -/
noncomputable def sharpnessRatFunc17 : RatFunc (ZMod 17) :=
  algebraMap (ZMod 17)[X] (RatFunc (ZMod 17))
      (Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2)) /
    algebraMap (ZMod 17)[X] (RatFunc (ZMod 17)) (Polynomial.X - 3)

private noncomputable def sharpnessNum17 : (ZMod 17)[X] :=
  Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2)

private noncomputable def sharpnessDen17 : (ZMod 17)[X] :=
  Polynomial.X - 3

private lemma sharpnessRatFunc17_eq_div :
    sharpnessRatFunc17 =
      algebraMap (ZMod 17)[X] (RatFunc (ZMod 17)) sharpnessNum17 /
        algebraMap (ZMod 17)[X] (RatFunc (ZMod 17)) sharpnessDen17 :=
  rfl

private lemma seventeen_eq_zero_poly : (17 : (ZMod 17)[X]) = 0 := by
  have h : (17 : (ZMod 17)[X]) = Polynomial.C (17 : ZMod 17) := (map_ofNat Polynomial.C 17).symm
  rw [h, show (17 : ZMod 17) = 0 by decide, map_zero]

private lemma sharpnessDen17_eq_X_sub_C :
    sharpnessDen17 = Polynomial.X - Polynomial.C (3 : ZMod 17) := by
  rw [sharpnessDen17, map_ofNat]

private lemma sharpnessDen17_ne_zero : sharpnessDen17 ≠ 0 := by
  rw [sharpnessDen17_eq_X_sub_C]; exact Polynomial.X_sub_C_ne_zero 3

private lemma sharpnessDen17_monic : sharpnessDen17.Monic := by
  rw [sharpnessDen17_eq_X_sub_C]; exact Polynomial.monic_X_sub_C 3

private lemma sharpnessDen17_natDegree : sharpnessDen17.natDegree = 1 := by
  rw [sharpnessDen17_eq_X_sub_C]; exact Polynomial.natDegree_X_sub_C 3

private lemma sharpnessNum17_natDegree : sharpnessNum17.natDegree = 3 := by
  have h1 : (Polynomial.X : (ZMod 17)[X]).Monic := Polynomial.monic_X
  have h2 : (Polynomial.X - 1 : (ZMod 17)[X]).Monic := by
    rw [← map_one Polynomial.C]; exact Polynomial.monic_X_sub_C (1 : ZMod 17)
  have h3 : (Polynomial.X - 2 : (ZMod 17)[X]).Monic := by
    rw [← map_ofNat Polynomial.C 2]; exact Polynomial.monic_X_sub_C (2 : ZMod 17)
  have hd2 : (Polynomial.X - 1 : (ZMod 17)[X]).natDegree = 1 := by
    rw [← map_one Polynomial.C]; exact Polynomial.natDegree_X_sub_C (1 : ZMod 17)
  have hd3 : (Polynomial.X - 2 : (ZMod 17)[X]).natDegree = 1 := by
    rw [← map_ofNat Polynomial.C 2]; exact Polynomial.natDegree_X_sub_C (2 : ZMod 17)
  rw [sharpnessNum17,
    Polynomial.natDegree_mul' (by rw [(h1.mul h2).leadingCoeff, h3.leadingCoeff]; simp),
    Polynomial.natDegree_mul' (by rw [h1.leadingCoeff, h2.leadingCoeff]; simp),
    Polynomial.natDegree_X, hd2, hd3]

private lemma isCoprime_sharpnessPoly : IsCoprime sharpnessNum17 sharpnessDen17 := by
  refine ⟨3, -(3 * (Polynomial.X ^ 2 + 2)), ?_⟩
  rw [sharpnessNum17, sharpnessDen17]; linear_combination seventeen_eq_zero_poly

private lemma sharpnessRatFunc17_ratDeg : ratDeg sharpnessRatFunc17 = 3 := by
  rw [sharpnessRatFunc17_eq_div,
    ratDeg_eq_max_natDegree_of_isCoprime isCoprime_sharpnessPoly sharpnessDen17_ne_zero,
    sharpnessNum17_natDegree, sharpnessDen17_natDegree]
  decide

private lemma sharpnessRatFunc17_ne_C : ¬ ∃ c : ZMod 17, sharpnessRatFunc17 = RatFunc.C c := by
  rw [← ratDeg_pos_iff_ne_C, sharpnessRatFunc17_ratDeg]; decide

private lemma sharpnessRatFunc17_isSeparable :
    Algebra.IsSeparable (ZMod 17)⟮sharpnessRatFunc17⟯ (RatFunc (ZMod 17)) := by
  refine isSeparable_adjoin_of_coprime_card_factorial (r := 2) sharpnessRatFunc17_ratDeg ?_
  rw [ZMod.card]; decide

/-- Explicit derivative formula for `h(x) = x(x - 1)(x - 2) / (x - 3)` over `ZMod 17`
(`maina.tex:1012-1015`). -/
theorem sharpnessRatFunc17_deriv :
    RatFunc.deriv sharpnessRatFunc17 =
      algebraMap (ZMod 17)[X] (RatFunc (ZMod 17))
          (2 * (Polynomial.X - 5) * (Polynomial.X - 6) * (Polynomial.X - 12)) /
        algebraMap (ZMod 17)[X] (RatFunc (ZMod 17)) ((Polynomial.X - 3) ^ 2) := by
  rw [sharpnessRatFunc17, RatFunc.deriv_div]
  congr 2
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_one, Polynomial.derivative_ofNat]
  linear_combination (2 * Polynomial.X ^ 2 - 18 * Polynomial.X + 42) * seventeen_eq_zero_poly

/-- Evaluations at the three finite ramification points `x = 5, 6, 12` and exact rational fiber
over `0` (`maina.tex:1016-1020`, `1032`). -/
theorem sharpnessRatFunc17_eval_ramification_points :
    ratEval sharpnessRatFunc17 (some 5) = some 13 ∧
      ratEval sharpnessRatFunc17 (some 6) = some 6 ∧
      ratEval sharpnessRatFunc17 (some 12) = some 5 ∧
      ratFiber sharpnessRatFunc17 (some 0) = {some 0, some 1, some 2} := by
  have heval (x : ZMod 17) :
      ratEval sharpnessRatFunc17 (some x) =
        if x - 3 = 0 then none else some (x * (x - 1) * (x - 2) / (x - 3)) := by
    rw [sharpnessRatFunc17_eq_div,
      ratEval_of_div_some isCoprime_sharpnessPoly sharpnessDen17_ne_zero x]
    simp [sharpnessNum17, sharpnessDen17]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heval, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
    congr 1; rw [div_eq_iff (by decide)]; decide
  · rw [heval, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
    congr 1; rw [div_eq_iff (by decide)]; decide
  · rw [heval, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
    congr 1; rw [div_eq_iff (by decide)]; decide
  · ext a
    rw [mem_ratFiber_iff]
    cases a with
    | none =>
        have hnone : ratEval sharpnessRatFunc17 none = none := by
          rw [sharpnessRatFunc17_eq_div,
            ratEval_of_div_none isCoprime_sharpnessPoly sharpnessDen17_ne_zero,
            sharpnessNum17_natDegree, sharpnessDen17_natDegree]
          decide
        simp [hnone]
    | some x =>
        rw [heval]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq]
        by_cases hx3 : x - 3 = 0
        · obtain rfl : x = 3 := sub_eq_zero.mp hx3
          simp only [sub_self, ↓reduceIte, reduceCtorEq, false_iff, not_or]; decide
        · simp only [hx3, ↓reduceIte, Option.some.injEq, div_eq_zero_iff, mul_eq_zero,
            sub_eq_zero, or_false]; tauto

private lemma sharpnessRatFunc17_isGood : IsGood sharpnessRatFunc17 := by
  rw [isGood_def]
  refine ⟨some 0, ?_⟩
  rw [sharpnessRatFunc17_eval_ramification_points.2.2.2, sharpnessRatFunc17_ratDeg]
  have h1 : (some (0 : ZMod 17)) ∉ ({some (1 : ZMod 17), some 2} : Set (Option (ZMod 17))) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq, not_or]; decide
  have h2 : (some (1 : ZMod 17)) ∉ ({some (2 : ZMod 17)} : Set (Option (ZMod 17))) := by
    simp only [Set.mem_singleton_iff, Option.some.injEq]; decide
  rw [Set.ncard_insert_of_notMem h1 (Set.toFinite _),
    Set.ncard_insert_of_notMem h2 (Set.toFinite _), Set.ncard_singleton]

private lemma ord_placeAdjoin_sub_C {h : RatFunc (ZMod 17)}
    (hh : ¬ ∃ c : ZMod 17, h = RatFunc.C c) (b : ZMod 17) :
    let e := RatFunc.algEquivOfTranscendental h (RatFunc.transcendental_of_ne_C h hh)
    (placeAdjoin h hh (some b)).ord (e (RatFunc.X - RatFunc.C b)) = 1 := by
  intro e
  rw [placeAdjoin_def, TauCeti.Place.ord_map_apply, placeP1_some]
  have hXsub : (RatFunc.X - RatFunc.C b : RatFunc (ZMod 17)) =
      algebraMap (ZMod 17)[X] (RatFunc (ZMod 17)) (Polynomial.X - Polynomial.C b) := by
    rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [hXsub, TauCeti.Place.ord_adicOfIrreducible (Polynomial.irreducible_X_sub_C b),
    RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
  have hm1 : multiplicity (Polynomial.X - Polynomial.C b) (Polynomial.X - Polynomial.C b) = 1 := by
    refine multiplicity_eq_of_dvd_of_not_dvd (by simp) fun hdvd ↦ ?_
    have hle := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_sub_C_ne_zero b)
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at hle; omega
  have hm0 : multiplicity (Polynomial.X - Polynomial.C b) (1 : (ZMod 17)[X]) = 0 :=
    multiplicity_eq_zero_of_not_dvd fun hdvd ↦
      (Polynomial.irreducible_X_sub_C b).not_isUnit (isUnit_of_dvd_one hdvd)
  rw [hm1, hm0]; norm_num

private lemma multiplicity_X_sub_C_sq_mul {a c : ZMod 17} (hac : a ≠ c) :
    multiplicity (Polynomial.X - Polynomial.C a)
        ((Polynomial.X - Polynomial.C a) ^ 2 * (Polynomial.X - Polynomial.C c)) = 2 := by
  refine multiplicity_eq_of_dvd_of_not_dvd ⟨Polynomial.X - Polynomial.C c, rfl⟩ fun ⟨q, hq⟩ ↦ ?_
  have hfac := mul_left_cancel₀ (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero a))
    (show (Polynomial.X - Polynomial.C a) ^ 2 * (Polynomial.X - Polynomial.C c) =
      (Polynomial.X - Polynomial.C a) ^ 2 * ((Polynomial.X - Polynomial.C a) * q) by rw [hq]; ring)
  have hev := congrArg (Polynomial.eval a) hfac
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_self, zero_mul] at hev
  exact hac (sub_eq_zero.mp hev)

private lemma multiplicity_X_sub_C_mul_sq {a c : ZMod 17} (hac : a ≠ c) :
    multiplicity (Polynomial.X - Polynomial.C c)
        ((Polynomial.X - Polynomial.C a) ^ 2 * (Polynomial.X - Polynomial.C c)) = 1 := by
  refine multiplicity_eq_of_dvd_of_not_dvd
    ⟨(Polynomial.X - Polynomial.C a) ^ 2, by ring⟩ fun ⟨q, hq⟩ ↦ ?_
  have hfac := mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero c)
    (show (Polynomial.X - Polynomial.C c) * (Polynomial.X - Polynomial.C a) ^ 2 =
      (Polynomial.X - Polynomial.C c) * ((Polynomial.X - Polynomial.C c) * q) by
        linear_combination hq)
  have hev := congrArg (Polynomial.eval c) hfac
  simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, sq_eq_zero_iff] at hev
  exact hac (sub_eq_zero.mp hev).symm

private lemma multiplicity_X_sub_C_X_sub_C_eq_zero {x y : ZMod 17} (hxy : x ≠ y) :
    multiplicity (Polynomial.X - Polynomial.C x) (Polynomial.X - Polynomial.C y) = 0 := by
  refine multiplicity_eq_zero_of_not_dvd fun hdvd ↦ ?_
  have hev := Polynomial.dvd_iff_isRoot.mp hdvd
  simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at hev
  exact hxy hev

private lemma finite_branch_data (b a c : ZMod 17)
    (hfac : sharpnessNum17 - Polynomial.C b * sharpnessDen17 =
      (Polynomial.X - Polynomial.C a) ^ 2 * (Polynomial.X - Polynomial.C c))
    (hac : a ≠ c) (ha3 : a ≠ 3) (hc3 : c ≠ 3) :
    let h := sharpnessRatFunc17
    let hh := sharpnessRatFunc17_ne_C
    have : FiniteDimensional (ZMod 17)⟮h⟯ (RatFunc (ZMod 17)) := finiteDimensional_of_ne_C h hh
    have : Algebra.IsIntegral (ZMod 17)⟮h⟯ (RatFunc (ZMod 17)) :=
      Algebra.IsIntegral.of_finite (ZMod 17)⟮h⟯ (RatFunc (ZMod 17))
    have : Algebra.IsSeparable (ZMod 17)⟮h⟯ (RatFunc (ZMod 17)) := sharpnessRatFunc17_isSeparable
    let hF : TauCeti.IsFunctionField (ZMod 17) (ZMod 17)⟮h⟯ :=
      Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
    (TauCeti.Place.finite_setOf_restrict_eq (k' := ZMod 17) (F' := RatFunc (ZMod 17))
        (ZMod 17) (ZMod 17)⟮h⟯ (placeAdjoin h hh (some b))).toFinset =
      (by classical exact {placeP1 (ZMod 17) (some a), placeP1 (ZMod 17) (some c)}) ∧
    TauCeti.Place.ramificationIdx (ZMod 17)⟮h⟯ (placeP1 (ZMod 17) (some a)) = 2 ∧
    TauCeti.Place.ramificationIdx (ZMod 17)⟮h⟯ (placeP1 (ZMod 17) (some c)) = 1 ∧
    placeAdjoin h hh (some b) ∈
      branchPlacesFinset (ZMod 17) (ZMod 17)⟮h⟯ (RatFunc (ZMod 17)) hF := by
  classical
  intro h hh _ _ _ hF
  have hcop_sub : IsCoprime (sharpnessNum17 - Polynomial.C b * sharpnessDen17) sharpnessDen17 := by
    obtain ⟨u, v, huv⟩ := isCoprime_sharpnessPoly
    exact ⟨u, v + u * Polynomial.C b, by linear_combination huv⟩
  have hsub_eq : h - RatFunc.C b =
      algebraMap (ZMod 17)[X] (RatFunc (ZMod 17))
          (sharpnessNum17 - Polynomial.C b * sharpnessDen17) /
        algebraMap (ZMod 17)[X] (RatFunc (ZMod 17)) sharpnessDen17 := by
    have hg0 := RatFunc.algebraMap_ne_zero sharpnessDen17_ne_zero
    dsimp only [h]
    rw [sharpnessRatFunc17_eq_div, map_sub, map_mul, RatFunc.algebraMap_C, sub_div,
      mul_div_cancel_right₀ _ hg0]
  have hnum : (h - RatFunc.C b).num =
      (Polynomial.X - Polynomial.C a) ^ 2 * (Polynomial.X - Polynomial.C c) := by
    have hn := RatFunc.num_div_eq_of_isCoprime hcop_sub sharpnessDen17_ne_zero
    rw [← hsub_eq, sharpnessDen17_monic.leadingCoeff, inv_one, map_one, one_mul, hfac] at hn
    exact hn
  have hden : (h - RatFunc.C b).denom = Polynomial.X - Polynomial.C 3 := by
    have hd := RatFunc.denom_div_eq_of_isCoprime hcop_sub sharpnessDen17_ne_zero
    rw [← hsub_eq, sharpnessDen17_monic.leadingCoeff, inv_one, map_one, one_mul,
      sharpnessDen17_eq_X_sub_C] at hd
    exact hd
  have hres_of_root (x : ZMod 17) (hx3 : x ≠ 3)
      (hroot : (sharpnessNum17 - Polynomial.C b * sharpnessDen17).eval x = 0) :
      (placeP1 (ZMod 17) (some x)).restrict (ZMod 17) (ZMod 17)⟮h⟯ =
        placeAdjoin h hh (some b) := by
    refine (restrict_placeP1_eq_placeAdjoin_iff h hh (some x) (some b)).mpr ?_
    dsimp only [h]
    rw [sharpnessRatFunc17_eq_div,
      ratEval_of_div_some isCoprime_sharpnessPoly sharpnessDen17_ne_zero x]
    have hgx : sharpnessDen17.eval x ≠ 0 := by
      rw [sharpnessDen17_eq_X_sub_C]; simp [sub_eq_zero, hx3]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, sub_eq_zero] at hroot
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hgx, hroot, mul_div_cancel_right₀ b hgx]
  have hres_a := hres_of_root a ha3 (by rw [hfac]; simp)
  have hres_c := hres_of_root c hc3 (by rw [hfac]; simp)
  let e := RatFunc.algEquivOfTranscendental h (RatFunc.transcendental_of_ne_C h hh)
  let u : (ZMod 17)⟮h⟯ := e (RatFunc.X - RatFunc.C b)
  have hu_alg : algebraMap (ZMod 17)⟮h⟯ (RatFunc (ZMod 17)) u = h - RatFunc.C b := by
    change ((e (RatFunc.X - RatFunc.C b) : (ZMod 17)⟮h⟯) : RatFunc (ZMod 17)) = h - RatFunc.C b
    rw [map_sub, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
    exact congrArg (· - RatFunc.C b) (RatFunc.algEquivOfTranscendental_X h _)
  have hu_ord : (placeAdjoin h hh (some b)).ord u = 1 := ord_placeAdjoin_sub_C hh b
  have hram_a : TauCeti.Place.ramificationIdx (ZMod 17)⟮h⟯ (placeP1 (ZMod 17) (some a)) = 2 := by
    have hord := TauCeti.Place.ord_algebraMap_restrict (ZMod 17) (ZMod 17)⟮h⟯
      (placeP1 (ZMod 17) (some a)) u
    rw [hu_alg, hres_a, hu_ord, mul_one, placeP1_some,
      TauCeti.Place.ord_adicOfIrreducible (Polynomial.irreducible_X_sub_C a), hnum, hden,
      multiplicity_X_sub_C_sq_mul hac, multiplicity_X_sub_C_X_sub_C_eq_zero ha3] at hord
    exact_mod_cast (show ((TauCeti.Place.ramificationIdx (ZMod 17)⟮h⟯
      (placeP1 (ZMod 17) (some a)) : ℕ) : ℤ) = (2 : ℕ) by simpa using hord.symm)
  have hram_c : TauCeti.Place.ramificationIdx (ZMod 17)⟮h⟯ (placeP1 (ZMod 17) (some c)) = 1 := by
    have hord := TauCeti.Place.ord_algebraMap_restrict (ZMod 17) (ZMod 17)⟮h⟯
      (placeP1 (ZMod 17) (some c)) u
    rw [hu_alg, hres_c, hu_ord, mul_one, placeP1_some,
      TauCeti.Place.ord_adicOfIrreducible (Polynomial.irreducible_X_sub_C c), hnum, hden,
      multiplicity_X_sub_C_mul_sq hac, multiplicity_X_sub_C_X_sub_C_eq_zero hc3] at hord
    exact_mod_cast (show ((TauCeti.Place.ramificationIdx (ZMod 17)⟮h⟯
      (placeP1 (ZMod 17) (some c)) : ℕ) : ℤ) = (1 : ℕ) by simpa using hord.symm)
  let fib := (TauCeti.Place.finite_setOf_restrict_eq (k' := ZMod 17) (F' := RatFunc (ZMod 17))
    (ZMod 17) (ZMod 17)⟮h⟯ (placeAdjoin h hh (some b))).toFinset
  have hmem_fib (P' : TauCeti.Place (ZMod 17) (RatFunc (ZMod 17))) :
      P' ∈ fib ↔ P'.restrict (ZMod 17) (ZMod 17)⟮h⟯ = placeAdjoin h hh (some b) :=
    Set.Finite.mem_toFinset _
  have hne_ac : placeP1 (ZMod 17) (some a) ≠ placeP1 (ZMod 17) (some c) :=
    fun heq ↦ hac (Option.some.inj (placeP1_injective (ZMod 17) heq))
  have hsub_fib : ({placeP1 (ZMod 17) (some a), placeP1 (ZMod 17) (some c)} :
      Finset (TauCeti.Place (ZMod 17) (RatFunc (ZMod 17)))) ⊆ fib := fun P' hP' ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP'
    rcases hP' with rfl | rfl
    · exact (hmem_fib _).mpr hres_a
    · exact (hmem_fib _).mpr hres_c
  have hrel (x : ZMod 17)
      (hres : (placeP1 (ZMod 17) (some x)).restrict (ZMod 17) (ZMod 17)⟮h⟯ =
        placeAdjoin h hh (some b)) :
      TauCeti.Place.relativeDegree (ZMod 17) (ZMod 17)⟮h⟯ (placeP1 (ZMod 17) (some x)) = 1 := by
    have hm := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree
      (ZMod 17) (ZMod 17)⟮h⟯ (placeP1 (ZMod 17) (some x))
    rw [placeP1_degree, hres, placeAdjoin_degree, one_mul] at hm; exact hm.symm
  have hfib_eq : fib = {placeP1 (ZMod 17) (some a), placeP1 (ZMod 17) (some c)} := by
    refine Finset.Subset.antisymm (fun P' hP' ↦ ?_) hsub_fib
    by_contra hnot
    have hfund := sum_ramificationIdx_mul_relativeDegree_eq_ratDeg h hh
      (placeAdjoin h hh (some b)) hmem_fib
    rw [sharpnessRatFunc17_ratDeg] at hfund
    have hsum_le :
        ∑ Q ∈ insert P' {placeP1 (ZMod 17) (some a), placeP1 (ZMod 17) (some c)},
            TauCeti.Place.ramificationIdx (ZMod 17)⟮h⟯ Q *
              TauCeti.Place.relativeDegree (ZMod 17) (ZMod 17)⟮h⟯ Q ≤ 3 :=
      hfund ▸ Finset.sum_le_sum_of_subset (Finset.insert_subset hP' hsub_fib)
    rw [Finset.sum_insert hnot, Finset.sum_pair hne_ac, hram_a, hrel a hres_a, hram_c,
      hrel c hres_c] at hsum_le
    have hpos : 1 ≤ TauCeti.Place.ramificationIdx (ZMod 17)⟮h⟯ P' *
        TauCeti.Place.relativeDegree (ZMod 17) (ZMod 17)⟮h⟯ P' :=
      Nat.mul_pos (TauCeti.Place.ramificationIdx_pos _ P')
        (TauCeti.Place.one_le_relativeDegree _ _ P')
    omega
  have hbranch : placeAdjoin h hh (some b) ∈
      branchPlacesFinset (ZMod 17) (ZMod 17)⟮h⟯ (RatFunc (ZMod 17)) hF := by
    rw [mem_branchPlacesFinset_iff, TauCeti.Place.isUnramified_iff]
    rintro ⟨_, hall⟩; have h1 := (hall (placeP1 (ZMod 17) (some a)) hres_a).1; omega
  exact ⟨hfib_eq, hram_a, hram_c, hbranch⟩

private lemma infty_branch_data :
    let h := sharpnessRatFunc17
    let hh := sharpnessRatFunc17_ne_C
    have : FiniteDimensional (ZMod 17)⟮h⟯ (RatFunc (ZMod 17)) := finiteDimensional_of_ne_C h hh
    have : Algebra.IsIntegral (ZMod 17)⟮h⟯ (RatFunc (ZMod 17)) :=
      Algebra.IsIntegral.of_finite (ZMod 17)⟮h⟯ (RatFunc (ZMod 17))
    have : Algebra.IsSeparable (ZMod 17)⟮h⟯ (RatFunc (ZMod 17)) := sharpnessRatFunc17_isSeparable
    let hF : TauCeti.IsFunctionField (ZMod 17) (ZMod 17)⟮h⟯ :=
      Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
    (TauCeti.Place.finite_setOf_restrict_eq (k' := ZMod 17) (F' := RatFunc (ZMod 17))
        (ZMod 17) (ZMod 17)⟮h⟯ (placeAdjoin h hh none)).toFinset =
      (by classical exact
        {TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (3 : ZMod 17)),
         TauCeti.Place.infty (ZMod 17)}) ∧
    TauCeti.Place.ramificationIdx (ZMod 17)⟮h⟯
      (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (3 : ZMod 17))) = 1 ∧
    TauCeti.Place.ramificationIdx (ZMod 17)⟮h⟯ (TauCeti.Place.infty (ZMod 17)) = 2 ∧
    placeAdjoin h hh none ∈
      branchPlacesFinset (ZMod 17) (ZMod 17)⟮h⟯ (RatFunc (ZMod 17)) hF := by
  classical
  intro h hh _ _ _ hF
  have hg_irr := Polynomial.irreducible_X_sub_C (3 : ZMod 17)
  have hcop : IsCoprime sharpnessNum17 (Polynomial.X - Polynomial.C (3 : ZMod 17)) := by
    rw [← sharpnessDen17_eq_X_sub_C]; exact isCoprime_sharpnessPoly
  have hg_ne := Polynomial.X_sub_C_ne_zero (3 : ZMod 17)
  have heq : h = algebraMap (ZMod 17)[X] (RatFunc (ZMod 17)) sharpnessNum17 /
      algebraMap (ZMod 17)[X] (RatFunc (ZMod 17)) (Polynomial.X - Polynomial.C (3 : ZMod 17)) := by
    rw [← sharpnessDen17_eq_X_sub_C]; exact sharpnessRatFunc17_eq_div
  have hlt : (Polynomial.X - Polynomial.C (3 : ZMod 17)).natDegree < sharpnessNum17.natDegree := by
    rw [Polynomial.natDegree_X_sub_C, sharpnessNum17_natDegree]; decide
  have hfib : (TauCeti.Place.finite_setOf_restrict_eq (k' := ZMod 17) (F' := RatFunc (ZMod 17))
      (ZMod 17) (ZMod 17)⟮h⟯ (placeAdjoin h hh none)).toFinset =
      {TauCeti.Place.adicOfIrreducible hg_irr, TauCeti.Place.infty (ZMod 17)} := by
    ext P'
    rw [Set.Finite.mem_toFinset]
    change P'.restrict (ZMod 17) (ZMod 17)⟮h⟯ = placeAdjoin h hh none ↔ _
    rw [restrict_eq_placeAdjoin_none_iff hcop hg_ne heq hh P',
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨q, hqm, _, rfl⟩ | ⟨_, rfl⟩)
      · rw [monicIrreducibleFactors_X_sub_C, Finset.mem_singleton] at hqm
        subst hqm; exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl ⟨Polynomial.X - Polynomial.C 3,
          by rw [monicIrreducibleFactors_X_sub_C]; exact Finset.mem_singleton_self _, hg_irr, rfl⟩
      · exact Or.inr ⟨hlt, rfl⟩
  have hram_3 : TauCeti.Place.ramificationIdx (ZMod 17)⟮h⟯
      (TauCeti.Place.adicOfIrreducible hg_irr) = 1 := by
    rw [ramificationIdx_adicOfIrreducible_of_dvd hcop hg_ne heq hh hg_irr dvd_rfl]
    refine multiplicity_eq_of_dvd_of_not_dvd (by simp) fun hdvd ↦ ?_
    have hle := Polynomial.natDegree_le_of_dvd hdvd hg_ne
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at hle; omega
  have hram_inf :
      TauCeti.Place.ramificationIdx (ZMod 17)⟮h⟯ (TauCeti.Place.infty (ZMod 17)) = 2 := by
    rw [ramificationIdx_infty_of_lt hcop hg_ne heq hh hlt, sharpnessNum17_natDegree,
      Polynomial.natDegree_X_sub_C]
  have hres_inf : (TauCeti.Place.infty (ZMod 17)).restrict (ZMod 17) (ZMod 17)⟮h⟯ =
      placeAdjoin h hh none :=
    (restrict_infty_eq_placeAdjoin_none_iff hcop hg_ne heq hh).mpr hlt
  have hbranch : placeAdjoin h hh none ∈
      branchPlacesFinset (ZMod 17) (ZMod 17)⟮h⟯ (RatFunc (ZMod 17)) hF := by
    rw [mem_branchPlacesFinset_iff, TauCeti.Place.isUnramified_iff]
    rintro ⟨_, hall⟩; have h1 := (hall (TauCeti.Place.infty (ZMod 17)) hres_inf).1; omega
  exact ⟨hfib, hram_3, hram_inf, hbranch⟩

universe u

private lemma sharpness17_hfac5 :
    sharpnessNum17 - Polynomial.C (5 : ZMod 17) * sharpnessDen17 =
      (Polynomial.X - Polynomial.C (12 : ZMod 17)) ^ 2 *
        (Polynomial.X - Polynomial.C (13 : ZMod 17)) := by
  simp only [sharpnessNum17, sharpnessDen17, map_ofNat]
  linear_combination (2 * Polynomial.X ^ 2 - 27 * Polynomial.X + 111) * seventeen_eq_zero_poly

private lemma sharpness17_hfac6 :
    sharpnessNum17 - Polynomial.C (6 : ZMod 17) * sharpnessDen17 =
      (Polynomial.X - Polynomial.C (6 : ZMod 17)) ^ 2 *
        (Polynomial.X - Polynomial.C (8 : ZMod 17)) := by
  simp only [sharpnessNum17, sharpnessDen17, map_ofNat]
  linear_combination (Polynomial.X ^ 2 - 8 * Polynomial.X + 18) * seventeen_eq_zero_poly

private lemma sharpness17_hfac13 :
    sharpnessNum17 - Polynomial.C (13 : ZMod 17) * sharpnessDen17 =
      (Polynomial.X - Polynomial.C (5 : ZMod 17)) ^ 2 *
        (Polynomial.X - Polynomial.C (10 : ZMod 17)) := by
  simp only [sharpnessNum17, sharpnessDen17, map_ofNat]
  linear_combination (Polynomial.X ^ 2 - 8 * Polynomial.X + 17) * seventeen_eq_zero_poly

private lemma sharpness17_galois_branch_and_group {M : Type u}
    [Field M] [Algebra (ZMod 17) M] [Algebra (ZMod 17)⟮sharpnessRatFunc17⟯ M]
    [IsScalarTower (ZMod 17) (ZMod 17)⟮sharpnessRatFunc17⟯ M]
    [FiniteDimensional (ZMod 17)⟮sharpnessRatFunc17⟯ M]
    [IsGalois (ZMod 17)⟮sharpnessRatFunc17⟯ M]
    (ι : RatFunc (ZMod 17) →ₐ[(ZMod 17)⟮sharpnessRatFunc17⟯] M)
    (hnorm : IntermediateField.normalClosure (ZMod 17)⟮sharpnessRatFunc17⟯ ι.fieldRange M = ⊤) :
    let h := sharpnessRatFunc17
    let hh := sharpnessRatFunc17_ne_C
    let hF : TauCeti.IsFunctionField (ZMod 17) (ZMod 17)⟮h⟯ :=
      Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
    IsIntegrallyClosedIn (ZMod 17) M ∧
      Nat.card (M ≃ₐ[(ZMod 17)⟮h⟯] M) = 6 ∧
      branchPlacesFinset (ZMod 17) (ZMod 17)⟮h⟯ M hF =
        (by classical exact
          {placeAdjoin h hh (some 5), placeAdjoin h hh (some 6),
           placeAdjoin h hh (some 13), placeAdjoin h hh none}) ∧
      (∀ P ∈ branchPlacesFinset (ZMod 17) (ZMod 17)⟮h⟯ M hF,
        P.ramificationIdxIn M = 2) := by
  classical
  intro h hh hF
  have : FiniteDimensional (ZMod 17)⟮h⟯ (RatFunc (ZMod 17)) := finiteDimensional_of_ne_C h hh
  have : Algebra.IsIntegral (ZMod 17)⟮h⟯ (RatFunc (ZMod 17)) :=
    Algebra.IsIntegral.of_finite (ZMod 17)⟮h⟯ (RatFunc (ZMod 17))
  have : Algebra.IsSeparable (ZMod 17)⟮h⟯ (RatFunc (ZMod 17)) := sharpnessRatFunc17_isSeparable
  have hM : TauCeti.IsFunctionField (ZMod 17) M := hF.finite_extension
  have hex : IsIntegrallyClosedIn (ZMod 17) M :=
    isIntegrallyClosedIn_of_isGood h hh M ι hnorm sharpnessRatFunc17_isGood
  have hG_dvd6 : Nat.card (M ≃ₐ[(ZMod 17)⟮h⟯] M) ∣ 6 := by
    simpa [Nat.factorial_succ] using
      card_aut_galoisClosure_dvd_factorial h (r := 2) sharpnessRatFunc17_ratDeg ι hnorm
  have hchar : ¬ ringChar (ZMod 17) ∣ Nat.card (M ≃ₐ[(ZMod 17)⟮h⟯] M) := by
    rw [ZMod.ringChar_zmod_n]; intro hdvd; have h17 := hdvd.trans hG_dvd6; omega
  obtain ⟨hfib5, hram5a, hram5c, hbr5⟩ :=
    finite_branch_data 5 12 13 sharpness17_hfac5 (by decide) (by decide) (by decide)
  obtain ⟨hfib6, hram6a, hram6c, hbr6⟩ :=
    finite_branch_data 6 6 8 sharpness17_hfac6 (by decide) (by decide) (by decide)
  obtain ⟨hfib13, hram13a, hram13c, hbr13⟩ :=
    finite_branch_data 13 5 10 sharpness17_hfac13 (by decide) (by decide) (by decide)
  obtain ⟨hfibInf, hramInf3, hramInf, hbrInf⟩ := infty_branch_data
  have he5 : (placeAdjoin h hh (some 5)).ramificationIdxIn M = 2 := by
    rw [ramificationIdxIn_galoisClosure_eq_lcm h hh ι hnorm hchar, hfib5,
      Finset.lcm_insert, Finset.lcm_singleton, hram5a, hram5c]; decide
  have he6 : (placeAdjoin h hh (some 6)).ramificationIdxIn M = 2 := by
    rw [ramificationIdxIn_galoisClosure_eq_lcm h hh ι hnorm hchar, hfib6,
      Finset.lcm_insert, Finset.lcm_singleton, hram6a, hram6c]; decide
  have he13 : (placeAdjoin h hh (some 13)).ramificationIdxIn M = 2 := by
    rw [ramificationIdxIn_galoisClosure_eq_lcm h hh ι hnorm hchar, hfib13,
      Finset.lcm_insert, Finset.lcm_singleton, hram13a, hram13c]; decide
  have heInf : (placeAdjoin h hh none).ramificationIdxIn M = 2 := by
    rw [ramificationIdxIn_galoisClosure_eq_lcm h hh ι hnorm hchar, hfibInf,
      Finset.lcm_insert, Finset.lcm_singleton, hramInf3, hramInf]; decide
  have h3_dvd : 3 ∣ Nat.card (M ≃ₐ[(ZMod 17)⟮h⟯] M) := by
    have hmul := Module.finrank_mul_finrank (ZMod 17)⟮h⟯ ι.fieldRange M
    let e₀ : RatFunc (ZMod 17) ≃ₐ[(ZMod 17)⟮h⟯] ↥ι.fieldRange := AlgEquiv.ofInjectiveField ι
    have hfr : Module.finrank (ZMod 17)⟮h⟯ ι.fieldRange = 3 := by
      rw [← LinearEquiv.finrank_eq e₀.toLinearEquiv, finrank_adjoin_eq_ratDeg,
        sharpnessRatFunc17_ratDeg]
    rw [IsGalois.card_aut_eq_finrank (ZMod 17)⟮h⟯ M, ← hmul, hfr]; exact dvd_mul_right 3 _
  have h2_dvd : 2 ∣ Nat.card (M ≃ₐ[(ZMod 17)⟮h⟯] M) := by
    obtain ⟨Q, hQ⟩ := TauCeti.Place.restrict_surjective_of_finiteDimensional hF hM
      (placeAdjoin h hh none)
    dsimp only at hQ
    have hfund := TauCeti.Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank
      (k := ZMod 17) (F := (ZMod 17)⟮h⟯) Q
    rw [← TauCeti.Place.ramificationIdxIn_eq_ramificationIdx hQ, heInf,
      ← IsGalois.card_aut_eq_finrank (ZMod 17)⟮h⟯ M] at hfund
    exact ⟨{Q' : TauCeti.Place (ZMod 17) M | Q'.restrict (ZMod 17) (ZMod 17)⟮h⟯ = Q.restrict
      (ZMod 17) (ZMod 17)⟮h⟯}.ncard * TauCeti.Place.relativeDegree (ZMod 17) (ZMod 17)⟮h⟯ Q,
      by rw [← hfund]; ring⟩
  have hG_eq6 : Nat.card (M ≃ₐ[(ZMod 17)⟮h⟯] M) = 6 :=
    Nat.dvd_antisymm hG_dvd6
      ((show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2_dvd h3_dvd)
  let S4 : Finset (TauCeti.Place (ZMod 17) (ZMod 17)⟮h⟯) :=
    {placeAdjoin h hh (some 5), placeAdjoin h hh (some 6),
     placeAdjoin h hh (some 13), placeAdjoin h hh none}
  have hne (x y : Option (ZMod 17)) (hxy : x ≠ y) :
      placeAdjoin h hh x ≠ placeAdjoin h hh y := fun e ↦ hxy (placeAdjoin_injective h hh e)
  have hS4_card : S4.card = 4 := by
    simp [S4, hne (some 5) (some 6) (by decide), hne (some 5) (some 13) (by decide),
      hne (some 5) none (by decide), hne (some 6) (some 13) (by decide),
      hne (some 6) none (by decide), hne (some 13) none (by decide)]
  have hS4_sub : S4 ⊆ branchPlacesFinset (ZMod 17) (ZMod 17)⟮h⟯ M hF := by
    rw [branchPlacesFinset_galoisClosure_eq h hh ι hnorm hF]
    intro P hP
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact hbr5
    · exact hbr6
    · exact hbr13
    · exact hbrInf
  have hsum_g : ∑ q ∈ monicIrreducibleFactors sharpnessDen17, q.natDegree = 1 := by
    rw [sharpnessDen17_eq_X_sub_C]; exact sum_natDegree_monicIrreducibleFactors_X_sub_C 3
  have hdelta : deltaGT sharpnessNum17 sharpnessDen17 = 1 :=
    deltaGT_of_lt (by rw [sharpnessNum17_natDegree, sharpnessDen17_natDegree]; decide)
  have hbound := card_ramifiedDegOneFinset_le_and_card_branchPlacesFinset_le
    (h := h) isCoprime_sharpnessPoly sharpnessDen17_ne_zero sharpnessRatFunc17_eq_div hh ι hnorm
  dsimp only at hbound
  have hR_le4 : (branchPlacesFinset (ZMod 17) (ZMod 17)⟮h⟯ M hF).card ≤ 4 := by
    have hmin_eq : 4 = min (2 * ratDeg h - 2)
        (ratDeg h + (∑ q ∈ monicIrreducibleFactors sharpnessDen17, q.natDegree) +
          deltaGT sharpnessNum17 sharpnessDen17 - 1) := by
      rw [sharpnessRatFunc17_ratDeg, hsum_g, hdelta]; decide
    rw [hmin_eq]; exact hbound.2
  have hR_eq : branchPlacesFinset (ZMod 17) (ZMod 17)⟮h⟯ M hF = S4 :=
    (Finset.eq_of_subset_of_card_le hS4_sub (hR_le4.trans_eq hS4_card.symm)).symm
  have hall_e2 : ∀ P ∈ branchPlacesFinset (ZMod 17) (ZMod 17)⟮h⟯ M hF,
      P.ramificationIdxIn M = 2 := fun P hP ↦ by
    rw [hR_eq] at hP; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact he5
    · exact he6
    · exact he13
    · exact heInf
  refine ⟨hex, hG_eq6, ?_, hall_e2⟩
  convert hR_eq

private lemma sharpness17_galois_genus_eq_one {M : Type u}
    [Field M] [Algebra (ZMod 17) M] [Algebra (ZMod 17)⟮sharpnessRatFunc17⟯ M]
    [IsScalarTower (ZMod 17) (ZMod 17)⟮sharpnessRatFunc17⟯ M]
    [FiniteDimensional (ZMod 17)⟮sharpnessRatFunc17⟯ M]
    [IsGalois (ZMod 17)⟮sharpnessRatFunc17⟯ M]
    (hex : IsIntegrallyClosedIn (ZMod 17) M)
    (hG_eq6 : Nat.card (M ≃ₐ[(ZMod 17)⟮sharpnessRatFunc17⟯] M) = 6)
    (hR_eq : branchPlacesFinset (ZMod 17) (ZMod 17)⟮sharpnessRatFunc17⟯ M
      (Transcendental.isFunctionField_adjoin
        (RatFunc.transcendental_of_ne_C sharpnessRatFunc17 sharpnessRatFunc17_ne_C)) =
      (by classical exact
        {placeAdjoin sharpnessRatFunc17 sharpnessRatFunc17_ne_C (some 5),
         placeAdjoin sharpnessRatFunc17 sharpnessRatFunc17_ne_C (some 6),
         placeAdjoin sharpnessRatFunc17 sharpnessRatFunc17_ne_C (some 13),
         placeAdjoin sharpnessRatFunc17 sharpnessRatFunc17_ne_C none}))
    (hall_e2 : ∀ P ∈ branchPlacesFinset (ZMod 17) (ZMod 17)⟮sharpnessRatFunc17⟯ M
      (Transcendental.isFunctionField_adjoin
        (RatFunc.transcendental_of_ne_C sharpnessRatFunc17 sharpnessRatFunc17_ne_C)),
      P.ramificationIdxIn M = 2) :
    TauCeti.genus (ZMod 17) M = 1 := by
  classical
  let h := sharpnessRatFunc17
  let hh := sharpnessRatFunc17_ne_C
  let hF : TauCeti.IsFunctionField (ZMod 17) (ZMod 17)⟮h⟯ :=
    Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
  have hM : TauCeti.IsFunctionField (ZMod 17) M := hF.finite_extension
  let S4 : Finset (TauCeti.Place (ZMod 17) (ZMod 17)⟮h⟯) :=
    {placeAdjoin h hh (some 5), placeAdjoin h hh (some 6),
     placeAdjoin h hh (some 13), placeAdjoin h hh none}
  have hR_eq' : branchPlacesFinset (ZMod 17) (ZMod 17)⟮h⟯ M hF = S4 := by
    convert hR_eq
  have hne (x y : Option (ZMod 17)) (hxy : x ≠ y) :
      placeAdjoin h hh x ≠ placeAdjoin h hh y := fun e ↦ hxy (placeAdjoin_injective h hh e)
  have hS4_card : S4.card = 4 := by
    simp [S4, hne (some 5) (some 6) (by decide), hne (some 5) (some 13) (by decide),
      hne (some 5) none (by decide), hne (some 6) (some 13) (by decide),
      hne (some 6) none (by decide), hne (some 13) none (by decide)]
  have hexF : IsIntegrallyClosedIn (ZMod 17) (ZMod 17)⟮h⟯ :=
    TauCeti.Place.isIntegrallyClosedIn_of_degree_eq_one (placeAdjoin h hh none)
      (placeAdjoin_degree h hh none)
  have htame :
      ∀ P' : TauCeti.Place (ZMod 17) M, TauCeti.Place.IsTame (ZMod 17) (ZMod 17)⟮h⟯ P' :=
    fun P' ↦ by
      rw [TauCeti.Place.isTame_iff_not_dvd_ramificationIdx (ZMod 17) (ZMod 17)⟮h⟯ P' hF 17]
      intro hdvd
      have hfund := TauCeti.Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank
        (k := ZMod 17) (F := (ZMod 17)⟮h⟯) P'
      rw [← IsGalois.card_aut_eq_finrank (ZMod 17)⟮h⟯ M, hG_eq6] at hfund
      have h17_6 : 17 ∣ 6 := hdvd.trans
        ⟨{Q : TauCeti.Place (ZMod 17) M | Q.restrict (ZMod 17) (ZMod 17)⟮h⟯ =
          P'.restrict (ZMod 17) (ZMod 17)⟮h⟯}.ncard *
          TauCeti.Place.relativeDegree (ZMod 17) (ZMod 17)⟮h⟯ P', by rw [← hfund]; ring⟩
      omega
  have hhur := (hurwitz_tame_eq_iff_of_same_constants hF hM hexF hex).mpr htame
  rw [genus_adjoin_eq_zero h hh, ← IsGalois.card_aut_eq_finrank (ZMod 17)⟮h⟯ M, hG_eq6] at hhur
  have hs_spec : ∀ P' : TauCeti.Place (ZMod 17) M,
      1 < TauCeti.Place.ramificationIdx (ZMod 17)⟮h⟯ P' →
      P'.restrict (ZMod 17) (ZMod 17)⟮h⟯ ∈ S4 := fun P' hP' ↦ by
    rw [← hR_eq', mem_branchPlacesFinset_iff, TauCeti.Place.isUnramified_iff]
    rintro ⟨_, hall⟩; exact hP'.ne' (hall P' rfl).1
  have hdeg_diff := TauCeti.Divisor.degree_tameDifferent_eq_finrank_mul_sum hF hM S4 hs_spec
  rw [← IsGalois.card_aut_eq_finrank (ZMod 17)⟮h⟯ M, hG_eq6] at hdeg_diff
  have hsum_S4 : ∑ P ∈ S4, (1 - 1 / (P.ramificationIdxIn M : ℚ)) * P.degree = 2 := by
    have hterm :
        ∀ P ∈ S4, (1 - 1 / (P.ramificationIdxIn M : ℚ)) * P.degree = (1 / 2 : ℚ) := by
      intro P hP
      have he2 : P.ramificationIdxIn M = 2 := hall_e2 P (hR_eq'.symm ▸ hP)
      have hd1 : P.degree = 1 := by
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hP
        rcases hP with rfl | rfl | rfl | rfl <;> exact placeAdjoin_degree h hh _
      rw [he2, hd1]; norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hS4_card, nsmul_eq_mul]; norm_num
  rw [hsum_S4] at hdeg_diff
  have hhur_q : (2 * (TauCeti.genus (ZMod 17) M : ℚ) - 2) =
      (6 : ℚ) * (2 * ((0 : ℕ) : ℚ) - 2) +
        (TauCeti.Divisor.degree (TauCeti.Divisor.tameDifferent (ZMod 17) M hF) : ℚ) := by
    exact_mod_cast hhur
  rw [hdeg_diff] at hhur_q; push_cast at hhur_q
  have hgq : (TauCeti.genus (ZMod 17) M : ℚ) = 1 := by linarith
  exact_mod_cast hgq

/-- **Remark 1 (`maina.tex:1006-1053`)**: sharpness of both parts (i) and (ii) of
Theorem `\ref{21e}` over `ZMod 17` via `h(x) = x(x - 1)(x - 2) / (x - 3)`. Proves `deg(h) = 3`,
non-constancy, separability of `(ZMod 17)(X) / (ZMod 17)(h)`, existence of a Galois closure `M`,
and for every Galois closure `(M, ι, hnorm)` that `M` has exact constant field `ZMod 17`,
`#G_h = 6`, `R_h = R_h^1 = {P_5, P_6, P_13, P_∞}` with ramification index `2` at all four branch
places, `#R_h^1 = #R_h = 4 = min(2 deg(h) - 2, deg(h) + ∑_i deg(g_i) + δ_g^f - 1)`, and
`g_h = 1 = ((deg(h) - 3) / 2) · #G_h + 1`. -/
theorem sharpnessRemark_theorem6_sharp :
    let h := sharpnessRatFunc17
    let f : (ZMod 17)[X] := Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2)
    let g : (ZMod 17)[X] := Polynomial.X - 3
    ratDeg h = 3 ∧
      ∃ (hh : ¬ ∃ c : ZMod 17, h = RatFunc.C c),
        Algebra.IsSeparable (ZMod 17)⟮h⟯ (RatFunc (ZMod 17)) ∧
          let hF : TauCeti.IsFunctionField (ZMod 17) (ZMod 17)⟮h⟯ :=
            Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
          (∃ (M : Type) (_ : Field M) (_ : Algebra (ZMod 17) M) (_ : Algebra (ZMod 17)⟮h⟯ M)
              (_ : IsScalarTower (ZMod 17) (ZMod 17)⟮h⟯ M) (_ : FiniteDimensional (ZMod 17)⟮h⟯ M)
              (_ : IsGalois (ZMod 17)⟮h⟯ M) (ι : RatFunc (ZMod 17) →ₐ[(ZMod 17)⟮h⟯] M),
              IntermediateField.normalClosure (ZMod 17)⟮h⟯ ι.fieldRange M = ⊤) ∧
          (∀ (M : Type u) [Field M] [Algebra (ZMod 17) M] [Algebra (ZMod 17)⟮h⟯ M]
              [IsScalarTower (ZMod 17) (ZMod 17)⟮h⟯ M] [FiniteDimensional (ZMod 17)⟮h⟯ M]
              [IsGalois (ZMod 17)⟮h⟯ M] (ι : RatFunc (ZMod 17) →ₐ[(ZMod 17)⟮h⟯] M),
              IntermediateField.normalClosure (ZMod 17)⟮h⟯ ι.fieldRange M = ⊤ →
              IsIntegrallyClosedIn (ZMod 17) M ∧
              Nat.card (M ≃ₐ[(ZMod 17)⟮h⟯] M) = 6 ∧
              branchPlacesFinset (ZMod 17) (ZMod 17)⟮h⟯ M hF =
                (by classical exact
                  {placeAdjoin h hh (some 5), placeAdjoin h hh (some 6),
                   placeAdjoin h hh (some 13), placeAdjoin h hh none}) ∧
              ramifiedDegOneFinset h hh = branchPlacesFinset (ZMod 17) (ZMod 17)⟮h⟯ M hF ∧
              (ramifiedDegOneFinset h hh).card = 4 ∧
              (branchPlacesFinset (ZMod 17) (ZMod 17)⟮h⟯ M hF).card = 4 ∧
              4 = min (2 * ratDeg h - 2)
                (ratDeg h + (∑ q ∈ monicIrreducibleFactors g, q.natDegree) + deltaGT f g - 1) ∧
              (∀ P ∈ branchPlacesFinset (ZMod 17) (ZMod 17)⟮h⟯ M hF,
                P.ramificationIdxIn M = 2) ∧
              TauCeti.genus (ZMod 17) M = 1 ∧
              (TauCeti.genus (ZMod 17) M : ℝ) =
                ((ratDeg h : ℝ) - 3) / 2 * (Nat.card (M ≃ₐ[(ZMod 17)⟮h⟯] M) : ℝ) + 1) := by
  classical
  intro h f g
  refine ⟨sharpnessRatFunc17_ratDeg, sharpnessRatFunc17_ne_C, sharpnessRatFunc17_isSeparable, ?_,
    ?_⟩
  · have : Algebra.IsSeparable (ZMod 17)⟮h⟯ (RatFunc (ZMod 17)) := sharpnessRatFunc17_isSeparable
    exact exists_galoisClosure h sharpnessRatFunc17_ne_C
  · intro M _ _ _ _ _ _ ι hnorm
    let hh := sharpnessRatFunc17_ne_C
    let hF : TauCeti.IsFunctionField (ZMod 17) (ZMod 17)⟮h⟯ :=
      Transcendental.isFunctionField_adjoin (RatFunc.transcendental_of_ne_C h hh)
    have : FiniteDimensional (ZMod 17)⟮h⟯ (RatFunc (ZMod 17)) := finiteDimensional_of_ne_C h hh
    have : Algebra.IsIntegral (ZMod 17)⟮h⟯ (RatFunc (ZMod 17)) :=
      Algebra.IsIntegral.of_finite (ZMod 17)⟮h⟯ (RatFunc (ZMod 17))
    have : Algebra.IsSeparable (ZMod 17)⟮h⟯ (RatFunc (ZMod 17)) := sharpnessRatFunc17_isSeparable
    obtain ⟨hex, hG_eq6, hR_eq, hall_e2⟩ := sharpness17_galois_branch_and_group ι hnorm
    have hgenus : TauCeti.genus (ZMod 17) M = 1 :=
      sharpness17_galois_genus_eq_one hex hG_eq6 hR_eq hall_e2
    have hne (x y : Option (ZMod 17)) (hxy : x ≠ y) :
        placeAdjoin h hh x ≠ placeAdjoin h hh y := fun e ↦ hxy (placeAdjoin_injective h hh e)
    have hR_card : (branchPlacesFinset (ZMod 17) (ZMod 17)⟮h⟯ M hF).card = 4 := by
      have hS4 : ({placeAdjoin h hh (some 5), placeAdjoin h hh (some 6),
          placeAdjoin h hh (some 13), placeAdjoin h hh none} :
            Finset (TauCeti.Place (ZMod 17) (ZMod 17)⟮h⟯)).card = 4 := by
        simp [hne (some 5) (some 6) (by decide), hne (some 5) (some 13) (by decide),
          hne (some 5) none (by decide), hne (some 6) (some 13) (by decide),
          hne (some 6) none (by decide), hne (some 13) none (by decide)]
      rw [hR_eq]
      convert hS4
    have hR1_eq :
        ramifiedDegOneFinset h hh = branchPlacesFinset (ZMod 17) (ZMod 17)⟮h⟯ M hF := by
      refine Finset.Subset.antisymm ?_ fun P hP ↦ ?_
      · rw [branchPlacesFinset_galoisClosure_eq h hh ι hnorm hF]
        exact ramifiedDegOneFinset_subset_branchPlacesFinset h hh hF
      · rw [mem_ramifiedDegOneFinset_iff_galois h hh ι hnorm P]
        refine ⟨?_, (mem_branchPlacesFinset_iff hF P).mp hP⟩
        rw [hR_eq] at hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP
        rcases hP with rfl | rfl | rfl | rfl <;> exact placeAdjoin_degree h hh _
    have hsum_g : ∑ q ∈ monicIrreducibleFactors g, q.natDegree = 1 := by
      change ∑ q ∈ monicIrreducibleFactors sharpnessDen17, q.natDegree = 1
      rw [sharpnessDen17_eq_X_sub_C]; exact sum_natDegree_monicIrreducibleFactors_X_sub_C 3
    have hdelta : deltaGT f g = 1 := by
      change deltaGT sharpnessNum17 sharpnessDen17 = 1
      exact deltaGT_of_lt (by rw [sharpnessNum17_natDegree, sharpnessDen17_natDegree]; decide)
    have hmin_eq : 4 = min (2 * ratDeg h - 2)
        (ratDeg h + (∑ q ∈ monicIrreducibleFactors g, q.natDegree) + deltaGT f g - 1) := by
      rw [sharpnessRatFunc17_ratDeg, hsum_g, hdelta]; decide
    have hgenus_real : (TauCeti.genus (ZMod 17) M : ℝ) =
        ((ratDeg h : ℝ) - 3) / 2 * (Nat.card (M ≃ₐ[(ZMod 17)⟮h⟯] M) : ℝ) + 1 := by
      rw [hgenus, sharpnessRatFunc17_ratDeg, hG_eq6]; norm_num
    exact ⟨hex, hG_eq6, hR_eq, hR1_eq, by rw [hR1_eq, hR_card], hR_card,
      hmin_eq, hall_e2, hgenus, hgenus_real⟩

end Papers.arxiv_2605_11465
