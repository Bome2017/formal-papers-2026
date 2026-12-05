module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Chen, Chuangqiang Hu, Guorui Ma,
   "Length Bounds for MDS Algebraic Geometry Codes of Arbitrary Positive Genus",
   arXiv:2610.39434 (v1), https://arxiv.org/abs/2610.39434v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.BombieriWeilCurve
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.DegreeZero

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveRiemannHypothesis
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveZetaEuler
import PaperLib.FieldTheory.FunctionField.LinearSeries
import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero

/-!
# Jacobians, Abel–Jacobi Map, and Weil Bounds (`arXiv:2610.39434v1`)

This module formalizes the Jacobian, Abel–Jacobi map, and Weil bound foundations from
Subsection 1.3 of Haojie Chen, Chuangqiang Hu, and Guorui Ma, *Length Bounds for MDS Algebraic
Geometry Codes of Arbitrary Positive Genus* (`arXiv:2610.39434v1`):

* The degree-zero divisor class group `PicZero`, rational places finset `rationalPlaceFinset`,
  the Abel–Jacobi map `abelJacobiMap`, and its injectivity `abelJacobiMap_injOn` for positive
  genus.
* The Hasse–Weil rational point bound `abs_card_rationalPlaceFinset_sub_le` and the Jacobian
  order bound `card_picZero_le`.

## Main declarations

* `Papers.arxiv_2610_39434.PicZero`, `Papers.arxiv_2610_39434.instFintypePicZero`,
  `Papers.arxiv_2610_39434.card_picZero_eq_classNumber`
* `Papers.arxiv_2610_39434.rationalPlaceFinset`,
  `Papers.arxiv_2610_39434.rationalPlaceFinset_def`,
  `Papers.arxiv_2610_39434.mem_rationalPlaceFinset_iff`,
  `Papers.arxiv_2610_39434.card_rationalPlaceFinset_eq`
* `Papers.arxiv_2610_39434.abelJacobiMap`, `Papers.arxiv_2610_39434.abelJacobiMap_def`,
  `Papers.arxiv_2610_39434.coe_abelJacobiMap_of_degree_eq_one`,
  `Papers.arxiv_2610_39434.abelJacobiMap_injOn`
* `Papers.arxiv_2610_39434.abs_card_rationalPlaceFinset_sub_le`,
  `Papers.arxiv_2610_39434.card_picZero_le`

## Source correspondence

* Subsection 1.3 (`\eqref{eq:J-h-N}`, `\eqref{eq:Abel-Jacobi}`, `\eqref{eq:Weil}`):
  `PicZero`, `rationalPlaceFinset`, `abelJacobiMap`, `abelJacobiMap_injOn`,
  `abs_card_rationalPlaceFinset_sub_le`, `card_picZero_le`.

## Formalization Notes

None.
-/

@[expose] public section

open TauCeti AlgebraicGeometry
open scoped BigOperators

namespace Papers.arxiv_2610_39434

/-- Degree-zero divisor class group `Pic⁰(F/k)` of an algebraic function field `F / k`. -/
abbrev PicZero {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) : Type _ :=
  (Divisor.degreeClass hF).ker

/-- Scoped finite instance on `PicZero hF` over a finite constant field. -/
noncomputable scoped instance instFintypePicZero {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) : Fintype (PicZero hF) :=
  let _ := Divisor.finite_ker_degreeClass hF
  Fintype.ofFinite (PicZero hF)

/-- Cardinality of `PicZero hF` equals `Divisor.classNumber hF`. -/
theorem card_picZero_eq_classNumber {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) :
    Fintype.card (PicZero hF) = Divisor.classNumber hF := by
  rw [Divisor.classNumber_def, Nat.card_eq_fintype_card]

/-- Finite set of all `k`-rational places (`deg P = 1`) of `F / k`. -/
noncomputable def rationalPlaceFinset {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) : Finset (Place k F) :=
  (TauCeti.finite_rationalPlaces hF).toFinset

/-- Unfolding identity for `rationalPlaceFinset`. -/
theorem rationalPlaceFinset_def {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) :
    rationalPlaceFinset hF = (TauCeti.finite_rationalPlaces hF).toFinset :=
  rfl

@[simp]
theorem mem_rationalPlaceFinset_iff {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (P : Place k F) :
    P ∈ rationalPlaceFinset hF ↔ P.degree = 1 :=
  Set.Finite.mem_toFinset _

/-- Cardinality of `rationalPlaceFinset hF` equals `TauCeti.rationalPlaceCard hF`. -/
theorem card_rationalPlaceFinset_eq {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) :
    (rationalPlaceFinset hF).card = TauCeti.rationalPlaceCard hF := by
  rw [rationalPlaceFinset_def, TauCeti.rationalPlaceCard_def,
    Set.ncard_eq_toFinset_card _ (TauCeti.finite_rationalPlaces hF)]

/-- The Abel–Jacobi map sending a place `P` (with rational base point `P₀`) to
`[P - (deg P) • P₀] ∈ Pic⁰(F/k)`. For `deg P = 1` this is `[P - P₀]`. -/
noncomputable def abelJacobiMap {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {P₀ : Place k F} (hP₀ : P₀.degree = 1) :
    Place k F → PicZero hF :=
  fun P ↦ ⟨(Place.orderSystem hF).divisorClass
      (WeilDivisor.ofPoint P - (P.degree : ℤ) • WeilDivisor.ofPoint P₀), by
    rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, Divisor.degree_sub,
      Divisor.degree_ofPoint, Divisor.degree_zsmul, Divisor.degree_ofPoint, hP₀,
      Nat.cast_one, mul_one, sub_self]⟩

/-- Unfolding identity for `abelJacobiMap`. -/
theorem abelJacobiMap_def {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {P₀ : Place k F} (hP₀ : P₀.degree = 1) (P : Place k F) :
    (abelJacobiMap hF hP₀ P).1 =
      (Place.orderSystem hF).divisorClass
        (WeilDivisor.ofPoint P - (P.degree : ℤ) • WeilDivisor.ofPoint P₀) :=
  rfl

@[simp]
theorem coe_abelJacobiMap_of_degree_eq_one {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    {P : Place k F} (hP : P.degree = 1) :
    (abelJacobiMap hF hP₀ P).1 =
      (Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P - WeilDivisor.ofPoint P₀) := by
  rw [abelJacobiMap_def, hP, Nat.cast_one, one_zsmul]

/-- For a curve of positive genus `g ≥ 1`, the Abel–Jacobi map is injective on `k`-rational places
(`deg P = 1`). -/
theorem abelJacobiMap_injOn {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hg : 1 ≤ genus k F)
    {P₀ : Place k F} (hP₀ : P₀.degree = 1) :
    Set.InjOn (abelJacobiMap hF hP₀) {P : Place k F | P.degree = 1} := by
  intro P hP Q hQ heq
  by_contra hPQ
  have hcl_sub : (Place.orderSystem hF).divisorClass
      (WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q) = 0 := by
    have hcoe : (abelJacobiMap hF hP₀ P).1 = (abelJacobiMap hF hP₀ Q).1 :=
      congrArg Subtype.val heq
    rw [coe_abelJacobiMap_of_degree_eq_one hF hP₀ hP,
      coe_abelJacobiMap_of_degree_eq_one hF hP₀ hQ,
      ← sub_eq_zero, ← map_sub] at hcoe
    convert hcoe using 2
    abel
  obtain ⟨u, hu⟩ := (Divisor.divisorClass_eq_zero_iff hF).mp hcl_sub
  have hu_mem : (u : F) ∈ riemannRochSpace (WeilDivisor.ofPoint Q) := by
    rw [mem_riemannRochSpace_units_iff hF, hu]
    intro R
    change 0 ≤ (WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q + WeilDivisor.ofPoint Q).coeff R
    rw [sub_add_cancel]
    exact WeilDivisor.coeff_nonneg (WeilDivisor.ofPoint_nonneg P) R
  have _ := finiteDimensional_riemannRochSpace hF (WeilDivisor.ofPoint Q)
  have hdim_ge : 2 ≤ Divisor.dim (WeilDivisor.ofPoint Q) := by
    have h1mem : (1 : F) ∈ riemannRochSpace (WeilDivisor.ofPoint Q) :=
      one_mem_riemannRochSpace_iff.mpr (WeilDivisor.ofPoint_nonneg Q)
    have hnot_span : (⟨(u : F), hu_mem⟩ : riemannRochSpace (WeilDivisor.ofPoint Q)) ∉
        Submodule.span k {(⟨1, h1mem⟩ : riemannRochSpace (WeilDivisor.ofPoint Q))} := by
      rw [Submodule.mem_span_singleton]
      rintro ⟨c, hc⟩
      have huc : (u : F) = algebraMap k F c := by
        simpa [Algebra.smul_def] using (congrArg Subtype.val hc).symm
      rcases eq_or_ne c 0 with rfl | hc0
      · rw [map_zero] at huc
        exact u.ne_zero huc
      · have hprin0 : Divisor.principal hF u = 0 :=
          Divisor.principal_eq_zero_of_isAlgebraic hF (huc ▸ isAlgebraic_algebraMap c)
        rw [hprin0] at hu
        have hcoeff := congrArg (fun D : Divisor k F ↦ D.coeff P) hu
        rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self,
          WeilDivisor.coeff_ofPoint_of_ne hPQ] at hcoeff
        omega
    have hlin : LinearIndependent k ![
        (⟨1, h1mem⟩ : riemannRochSpace (WeilDivisor.ofPoint Q)),
        (⟨(u : F), hu_mem⟩ : riemannRochSpace (WeilDivisor.ofPoint Q))] :=
      LinearIndependent.pair_iff.mpr fun a b hab ↦ by
        rcases eq_or_ne b 0 with rfl | hb0
        · rw [zero_smul, add_zero] at hab
          exact ⟨(smul_eq_zero.mp hab).resolve_right (fun h ↦ one_ne_zero (congrArg Subtype.val h)),
            rfl⟩
        · exfalso
          apply hnot_span
          rw [Submodule.mem_span_singleton]
          refine ⟨-b⁻¹ * a, ?_⟩
          have hab' : algebraMap k F b * (u : F) = -(algebraMap k F a) := by
            have hval := congrArg Subtype.val hab
            change a • (1 : F) + b • (u : F) = 0 at hval
            rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hval
            exact eq_neg_of_add_eq_zero_right hval
          apply Subtype.ext
          change (-b⁻¹ * a) • (1 : F) = (u : F)
          rw [Algebra.smul_def, mul_one, map_mul, map_neg, map_inv₀]
          have hbF : algebraMap k F b ≠ 0 := (map_ne_zero (algebraMap k F)).mpr hb0
          calc -(algebraMap k F b)⁻¹ * algebraMap k F a
              = (algebraMap k F b)⁻¹ * (-(algebraMap k F a)) := by ring
            _ = (algebraMap k F b)⁻¹ * (algebraMap k F b * (u : F)) := by rw [hab']
            _ = (u : F) := inv_mul_cancel_left₀ hbF (u : F)
    simpa [Divisor.dim_def] using hlin.fintype_card_le_finrank
  have hex_const :=
    isIntegrallyClosedIn_of_exists_divisor_degree_eq_one
      ⟨WeilDivisor.ofPoint Q, by rw [Divisor.degree_ofPoint, hQ, Nat.cast_one]⟩
  have hgon2 : 2 ≤ TauCeti.gonality k F :=
    TauCeti.two_le_gonality_of_one_le_genus hF hg
  have hgon1 : TauCeti.gonality k F ≤ 1 :=
    (TauCeti.gonality_le_iff_exists_divisor hF hex_const (d := 1) le_rfl).mpr
      ⟨WeilDivisor.ofPoint Q, by rw [Divisor.degree_ofPoint, hQ, Nat.cast_one], hdim_ge⟩
  omega

/-- First Weil bound: for a geometric function field `F / k` with `q = |k|` and
`N = |X(k)|`, `|N - (q + 1)| ≤ 2 * g * √q`. -/
theorem abs_card_rationalPlaceFinset_sub_le {k F : Type*} [Field k] [Fintype k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    |((rationalPlaceFinset hF).card : ℝ) - ((Fintype.card k : ℝ) + 1)| ≤
      2 * (genus k F : ℝ) * Real.sqrt (Fintype.card k) := by
  have hw := TauCeti.abs_rationalPlaceCount_sub_le_two_mul_genus_mul_sqrt hF hex
  rwa [← card_rationalPlaceFinset_eq hF, Nat.card_eq_fintype_card] at hw

/-- Second Weil bound: for a geometric function field `F / k` with `q = |k|` and
`h = |Pic⁰(F/k)|`, `h ≤ (√q + 1) ^ (2 * g)`. -/
theorem card_picZero_le {k F : Type*} [Field k] [Fintype k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    (Fintype.card (PicZero hF) : ℝ) ≤
      (Real.sqrt (Fintype.card k) + 1) ^ (2 * genus k F) := by
  obtain ⟨R, hRcard, hRne, hRprod, _⟩ :=
    TauCeti.exists_reciprocalRoots_and_trace_formula hF hex
  have hD₁ := TauCeti.exists_divisor_degree_eq_one hF hex
  have heval1_poly :
      ((TauCeti.zetaPolynomial k F).map (Int.castRingHom ℂ)).eval (1 : ℂ) =
        (Divisor.classNumber hF : ℂ) := by
    have h := (Polynomial.hom_eval₂ (TauCeti.zetaPolynomial k F)
      (RingHom.id ℤ) (Int.castRingHom ℂ) 1).symm
    rw [RingHom.comp_id, map_one] at h
    rw [Polynomial.eval_map, h]
    change (Int.castRingHom ℂ) ((TauCeti.zetaPolynomial k F).eval 1) = _
    rw [TauCeti.eval_one_zetaPolynomial hF hD₁]
    simp
  have heval1_prod :
      ((R.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod).eval (1 : ℂ) =
        (R.map fun α ↦ 1 - α).prod := by
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun α _ ↦ by simp
  have hclass_eq : (Divisor.classNumber hF : ℂ) = (R.map fun α ↦ 1 - α).prod := by
    rw [← heval1_poly, hRprod, heval1_prod]
  have hroot_norm : ∀ α ∈ R, ‖α‖ = Real.sqrt (Fintype.card k) := by
    intro α hα
    have hn := TauCeti.norm_eq_sqrt_of_mem_reciprocalRoots hF hex hRprod hα (hRne α hα)
    rwa [Nat.card_eq_fintype_card] at hn
  have hnorm_prod : ∀ T : Multiset ℂ,
      (∀ x ∈ T, ‖x‖ ≤ Real.sqrt (Fintype.card k) + 1) →
      ‖T.prod‖ ≤ (Real.sqrt (Fintype.card k) + 1) ^ T.card := fun T hT ↦ by
    induction T using Multiset.induction with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.prod_cons, Multiset.card_cons, pow_succ', norm_mul]
      have h1 : ‖a‖ ≤ Real.sqrt (Fintype.card k) + 1 := hT a (Multiset.mem_cons_self _ _)
      have h2 : ‖t.prod‖ ≤ (Real.sqrt (Fintype.card k) + 1) ^ t.card :=
        ih fun b hb ↦ hT b (Multiset.mem_cons_of_mem hb)
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  rw [card_picZero_eq_classNumber hF]
  calc (Divisor.classNumber hF : ℝ)
      = ‖(Divisor.classNumber hF : ℂ)‖ := (Complex.norm_natCast _).symm
    _ = ‖(R.map fun α ↦ 1 - α).prod‖ := by rw [hclass_eq]
    _ ≤ (Real.sqrt (Fintype.card k) + 1) ^ (R.map fun α ↦ 1 - α).card := by
        refine hnorm_prod (R.map fun α ↦ 1 - α) fun x hx ↦ ?_
        obtain ⟨α, hα, hxa⟩ := Multiset.mem_map.mp hx
        rw [← hxa]
        calc ‖1 - α‖ ≤ ‖(1 : ℂ)‖ + ‖α‖ := norm_sub_le 1 α
          _ = 1 + Real.sqrt (Fintype.card k) := by rw [norm_one, hroot_norm α hα]
          _ = Real.sqrt (Fintype.card k) + 1 := add_comm _ _
    _ = (Real.sqrt (Fintype.card k) + 1) ^ (2 * genus k F) := by
        rw [Multiset.card_map, hRcard]

end Papers.arxiv_2610_39434
