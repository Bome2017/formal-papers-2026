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

public import Papers.arxiv_2610_39434.JacobianWeil

import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldEuler
import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldL
import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldPoly
import Mathlib.Analysis.Complex.Norm
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Unramified Character Sums on the Jacobian (`arXiv:2610.39434v1`)

This module formalizes the character-sum results in Subsection 1.3 of Haojie Chen, Chuangqiang Hu,
and Guorui Ma, *Length Bounds for MDS Algebraic Geometry Codes of Arbitrary Positive Genus*
(`arXiv:2610.39434v1`):

* The Weil bound `norm_sum_char_abelJacobi_le` for nontrivial characters of `Pic⁰(F/k)`
  restricted to the rational points of the curve.
* The maximum nontrivial character sum `charSumMax` and the restricted character sum bound
  `charSumMax_abelJacobi_le`.

## Main declarations

* `Papers.arxiv_2610_39434.norm_sum_char_abelJacobi_le`
* `Papers.arxiv_2610_39434.charSumMax`, `Papers.arxiv_2610_39434.charSumMax_def`
* `Papers.arxiv_2610_39434.norm_sum_char_le_charSumMax`,
  `Papers.arxiv_2610_39434.charSumMax_le_of_forall`
* `Papers.arxiv_2610_39434.charSumMax_abelJacobi_le`

## Source correspondence

* Subsection 1.3 (`\label{thm:character-Weil}`, `\eqref{eq:curve-character}`,
  `\eqref{eq:Phi}`, `\eqref{eq:restricted-character}`):
  `norm_sum_char_abelJacobi_le`, `charSumMax`, `charSumMax_abelJacobi_le`.

## Formalization Notes

None.
-/

@[expose] public section

open TauCeti AlgebraicGeometry
open scoped BigOperators RestrictedProduct

namespace Papers.arxiv_2610_39434

private lemma norm_char_ofAdd_eq_one {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : 0 < Fintype.card A) (χ : Multiplicative A →* ℂˣ) (a : A) :
    ‖((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ)‖ = 1 := by
  have hpow : ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ) ^ Fintype.card A = 1 := by
    have h1 : (Multiplicative.ofAdd a) ^ Fintype.card A = 1 := by
      have hg1 : (Multiplicative.ofAdd a) ^ Fintype.card (Multiplicative A) = 1 :=
        pow_card_eq_one
      simpa [Fintype.card_multiplicative] using hg1
    calc ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ) ^ Fintype.card A
        = ((χ ((Multiplicative.ofAdd a) ^ Fintype.card A) : ℂˣ) : ℂ) := by
            rw [← Units.val_pow_eq_pow_val, ← map_pow]
      _ = 1 := by rw [h1, map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one hpow hA.ne'

private lemma abelJacobiMap_surjective_of_genus_eq_one {k F : Type*} [Field k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (hg : genus k F = 1)
    {P₀ : Place k F} (hP₀ : P₀.degree = 1) :
    ∀ c : PicZero hF, ∃ P : Place k F, P.degree = 1 ∧ abelJacobiMap hF hP₀ P = c := by
  intro c
  obtain ⟨D, hDcl⟩ := (Place.orderSystem hF).divisorClass_surjective c.1
  have hDdeg : Divisor.degree D = 0 := by
    rw [← Divisor.degreeClass_divisorClass hF D, hDcl]
    exact AddMonoidHom.mem_ker.mp c.2
  have hRR : 1 ≤ Divisor.dim (D + WeilDivisor.ofPoint P₀) := by
    have h := Divisor.degree_add_one_sub_genus_le_dim hF (D + WeilDivisor.ofPoint P₀)
    rw [Divisor.degree_add, hDdeg, Divisor.degree_ofPoint, hP₀, hg, Nat.cast_one] at h
    omega
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF _).mp hRR)
  let z : Fˣ := Units.mk0 u hu0
  let E : Divisor k F := Divisor.principal hF z + (D + WeilDivisor.ofPoint P₀)
  have hE0 : 0 ≤ E := (mem_riemannRochSpace_units_iff hF).mp hu
  have hEdeg : Divisor.degree E = 1 := by
    rw [Divisor.degree_add, Divisor.degree_principal hF, Divisor.degree_add, hDdeg,
      Divisor.degree_ofPoint, hP₀, Nat.cast_one]
    ring
  obtain ⟨P, hPdeg, hEeq⟩ :=
    Divisor.exists_eq_ofPoint_of_degree_eq_one hF hE0 hEdeg
  refine ⟨P, hPdeg, Subtype.ext ?_⟩
  rw [coe_abelJacobiMap_of_degree_eq_one hF hP₀ hPdeg, ← hDcl, ← sub_eq_zero, ← map_sub,
    Divisor.divisorClass_eq_zero_iff hF]
  refine ⟨z, ?_⟩
  rw [← hEeq]
  dsimp only [E]
  abel

private lemma sum_char_eq_zero_of_ne_one {A : Type*} [AddCommGroup A] [Fintype A]
    {χ : Multiplicative A →* ℂˣ} (hχ : χ ≠ 1) :
    ∑ c : A, ((χ (Multiplicative.ofAdd c) : ℂˣ) : ℂ) = 0 := by
  have hex_c : ∃ c₀ : A, ((χ (Multiplicative.ofAdd c₀) : ℂˣ) : ℂ) ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hχ
    exact MonoidHom.ext fun g ↦ Units.ext (by simpa using hall (Multiplicative.toAdd g))
  obtain ⟨c₀, hc₀⟩ := hex_c
  have hshift :
      ((χ (Multiplicative.ofAdd c₀) : ℂˣ) : ℂ) *
          ∑ c : A, ((χ (Multiplicative.ofAdd c) : ℂˣ) : ℂ) =
        ∑ c : A, ((χ (Multiplicative.ofAdd c) : ℂˣ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft c₀) _ _ fun c ↦ ?_
    change ((χ (Multiplicative.ofAdd c₀) : ℂˣ) : ℂ) *
        ((χ (Multiplicative.ofAdd c) : ℂˣ) : ℂ) =
      ((χ (Multiplicative.ofAdd (c₀ + c)) : ℂˣ) : ℂ)
    rw [ofAdd_add, map_mul, Units.val_mul]
  have hzero : (((χ (Multiplicative.ofAdd c₀) : ℂˣ) : ℂ) - 1) *
      ∑ c : A, ((χ (Multiplicative.ofAdd c) : ℂˣ) : ℂ) = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hc₀)

private lemma exists_unique_place_of_effective_degree_one {k F : Type*} [Field k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) {D : Divisor k F}
    (hD0 : 0 ≤ D) (hDdeg : Divisor.degree D = 1) :
    ∃! P : Place k F, P.degree = 1 ∧ D = WeilDivisor.ofPoint P := by
  obtain ⟨P, hPdeg, rfl⟩ :=
    Divisor.exists_eq_ofPoint_of_degree_eq_one hF hD0 hDdeg
  refine ⟨P, ⟨hPdeg, rfl⟩, fun Q ⟨_, hDQ⟩ ↦ ?_⟩
  exact WeilDivisor.ofPoint_injective hDQ.symm

private noncomputable def ideleOfDivisor {k F : Type*} [Field k] [Field F] [Algebra k F]
    [DecidableEq (Place k F)] (π : ∀ P : Place k F, P.Completionˣ) (D : Divisor k F) :
    FunctionField.FunctionFieldIdeleGroup k F :=
  { val := ⟨fun P ↦
        if P ∈ D.support then ((π P ^ D.coeff P : P.Completionˣ) : P.Completion) else 1, by
      rw [Filter.eventually_cofinite]
      refine D.support.finite_toSet.subset fun P hP ↦ ?_
      rw [Set.mem_ofPred_eq] at hP ⊢
      by_contra hnot
      by_cases hmem : P ∈ D.support
      · exact absurd hmem hnot
      · simp only [hmem, ↓reduceIte] at hP
        exact hP P.completionPlace.integers.one_mem⟩
    inv := ⟨fun P ↦
        if P ∈ D.support then (((π P ^ D.coeff P)⁻¹ : P.Completionˣ) : P.Completion) else 1, by
      rw [Filter.eventually_cofinite]
      refine D.support.finite_toSet.subset fun P hP ↦ ?_
      rw [Set.mem_ofPred_eq] at hP ⊢
      by_contra hnot
      by_cases hmem : P ∈ D.support
      · exact absurd hmem hnot
      · simp only [hmem, ↓reduceIte] at hP
        exact hP P.completionPlace.integers.one_mem⟩
    val_inv := Subtype.ext <| funext fun P ↦ by
      change (if P ∈ D.support then ((π P ^ D.coeff P : P.Completionˣ) : P.Completion) else 1) *
          (if P ∈ D.support then (((π P ^ D.coeff P)⁻¹ : P.Completionˣ) : P.Completion) else 1) = 1
      by_cases hP : P ∈ D.support
      · simp only [hP, ↓reduceIte, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      · simp [hP]
    inv_val := Subtype.ext <| funext fun P ↦ by
      change (if P ∈ D.support then (((π P ^ D.coeff P)⁻¹ : P.Completionˣ) : P.Completion) else 1) *
          (if P ∈ D.support then ((π P ^ D.coeff P : P.Completionˣ) : P.Completion) else 1) = 1
      by_cases hP : P ∈ D.support
      · simp only [hP, ↓reduceIte, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      · simp [hP] }

@[simp]
private lemma ideleOfDivisor_val_apply {k F : Type*} [Field k] [Field F] [Algebra k F]
    [DecidableEq (Place k F)] (π : ∀ P : Place k F, P.Completionˣ) (D : Divisor k F)
    (P : Place k F) :
    (ideleOfDivisor π D).val P =
      if P ∈ D.support then ((π P ^ D.coeff P : P.Completionˣ) : P.Completion) else 1 :=
  rfl

private lemma ideleOfDivisor_ofPoint {k F : Type*} [Field k] [Field F] [Algebra k F]
    [DecidableEq (Place k F)] (π : ∀ P : Place k F, P.Completionˣ) (P : Place k F) :
    ideleOfDivisor π (WeilDivisor.ofPoint P) = FunctionField.ofPlaceCompletionUnits P (π P) := by
  ext Q
  simp only [ideleOfDivisor_val_apply]
  by_cases hQP : Q = P
  · subst hQP
    have hQmem : Q ∈ (WeilDivisor.ofPoint Q).support :=
      WeilDivisor.mem_support_iff.mpr (by rw [WeilDivisor.coeff_ofPoint_self]; exact one_ne_zero)
    rw [ite_eq_left hQmem, WeilDivisor.coeff_ofPoint_self, zpow_one,
      FunctionField.ofPlaceCompletionUnits_val_same]
  · have hQnot : Q ∉ (WeilDivisor.ofPoint P).support := fun hmem ↦
      (WeilDivisor.mem_support_iff.mp hmem) (WeilDivisor.coeff_ofPoint_of_ne hQP)
    rw [ite_eq_right hQnot, FunctionField.ofPlaceCompletionUnits_val_of_ne hQP]

private noncomputable def ideleToDivisor {k F : Type*} [Field k] [Field F] [Algebra k F] :
    Additive (FunctionField.FunctionFieldIdeleGroup k F) →+ Divisor k F where
  toFun z :=
    let x := Additive.toMul z
    Finsupp.ofSupportFinite (fun P : Place k F ↦ P.completionPlace.ord (x.val P)) (by
      have hfin : {P : Place k F |
          ¬ (x.val P ∈ P.completionPlace.integers ∧
            x⁻¹.val P ∈ P.completionPlace.integers)}.Finite :=
        ((Filter.eventually_cofinite.mp x.val.2).union
          (Filter.eventually_cofinite.mp x⁻¹.val.2)).subset fun P hP ↦ by
          simp only [Set.mem_union, Set.mem_ofPred_eq]
          tauto
      exact hfin.subset fun P hP ↦ by_contra fun hint ↦ by
        simp only [Set.mem_ofPred_eq, not_not] at hint
        exact hP (FunctionField.ord_eq_zero_of_idele_mem_integers hint.1 hint.2))
  map_zero' := WeilDivisor.ext fun P ↦ by
    change P.completionPlace.ord ((1 : FunctionField.FunctionFieldIdeleGroup k F).val P) = 0
    simp
  map_add' x y := WeilDivisor.ext fun P ↦ by
    rw [WeilDivisor.coeff_add]
    change P.completionPlace.ord ((Additive.toMul (x + y)).val P) =
      P.completionPlace.ord ((Additive.toMul x).val P) +
        P.completionPlace.ord ((Additive.toMul y).val P)
    have hx0 : (Additive.toMul x).val P ≠ 0 := left_ne_zero_of_mul_eq_one
      (congrArg (fun a : FunctionField.FunctionFieldAdeleRing k F ↦ a P)
        (Additive.toMul x).val_inv)
    have hy0 : (Additive.toMul y).val P ≠ 0 := left_ne_zero_of_mul_eq_one
      (congrArg (fun a : FunctionField.FunctionFieldAdeleRing k F ↦ a P)
        (Additive.toMul y).val_inv)
    have hmul : (Additive.toMul (x + y)).val P =
        (Additive.toMul x).val P * (Additive.toMul y).val P := rfl
    rw [hmul, P.completionPlace.ord_mul hx0 hy0]

@[simp]
private lemma coeff_ideleToDivisor {k F : Type*} [Field k] [Field F] [Algebra k F]
    (x : FunctionField.FunctionFieldIdeleGroup k F) (P : Place k F) :
    (ideleToDivisor (Additive.ofMul x)).coeff P = P.completionPlace.ord (x.val P) := rfl

private lemma ideleToDivisor_principal {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (α : Fˣ) :
    ideleToDivisor (Additive.ofMul (FunctionField.functionFieldPrincipalIdeleHom hF α)) =
      Divisor.principal hF α := by
  ext P
  rw [coeff_ideleToDivisor, FunctionField.functionFieldPrincipalIdeleHom_val_apply,
    P.ord_completionEmbedding, Divisor.coeff_principal]

private lemma ideleToDivisor_ideleOfDivisor {k F : Type*} [Field k] [Field F] [Algebra k F]
    [DecidableEq (Place k F)] (π : ∀ P : Place k F, P.Completionˣ)
    (hπ : ∀ P : Place k F, P.completionPlace.ord (π P : P.Completion) = 1) (D : Divisor k F) :
    ideleToDivisor (Additive.ofMul (ideleOfDivisor π D)) = D := by
  ext P
  rw [coeff_ideleToDivisor, ideleOfDivisor_val_apply]
  by_cases hP : P ∈ D.support
  · rw [ite_eq_left hP, Units.val_zpow_eq_zpow_val, P.completionPlace.ord_zpow, hπ P, mul_one]
  · rw [ite_eq_right hP, P.completionPlace.ord_one]
    exact (Finsupp.notMem_support_iff.mp hP).symm

private lemma ideleDegree_eq_degree_ideleToDivisor {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (x : FunctionField.FunctionFieldIdeleGroup k F) :
    FunctionField.ideleDegree x = Divisor.degree (ideleToDivisor (Additive.ofMul x)) := by
  classical
  rw [FunctionField.ideleDegree_def, Divisor.degree_apply]
  have hfin := FunctionField.hasFiniteSupport_completionOrd_mul_degree x
  rw [finsum_eq_sum _ hfin]
  have hsupp_eq : hfin.toFinset = (ideleToDivisor (Additive.ofMul x)).support := by
    ext P
    rw [Set.Finite.mem_toFinset, Finsupp.mem_support_iff]
    change (P.degree : ℤ) * P.completionPlace.ord (x.val P) ≠ 0 ↔
      (ideleToDivisor (Additive.ofMul x)).coeff P ≠ 0
    rw [coeff_ideleToDivisor, mul_ne_zero_iff]
    have hdeg_pos : (P.degree : ℤ) ≠ 0 :=
      Int.ofNat_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (P.one_le_degree_of_isFunctionField hF))
    exact and_iff_right hdeg_pos
  rw [hsupp_eq]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  change (P.degree : ℤ) * P.completionPlace.ord (x.val P) =
    P.completionPlace.ord (x.val P) * (P.degree : ℤ)
  rw [mul_comm]

private lemma coeff_one_prod_one_sub_C_mul_X (S : Multiset ℂ) :
    ((S.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod).coeff 1 = -S.sum := by
  have hev0 : ∀ T : Multiset ℂ,
      ((T.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod).coeff 0 = 1 := fun T ↦ by
    induction T using Multiset.induction with
    | empty => simp
    | cons b u ih => simp [Polynomial.mul_coeff_zero, ih]
  induction S using Multiset.induction with
  | empty => simp [Polynomial.coeff_one]
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, one_mul, mul_assoc,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      ih, hev0 t, Multiset.sum_cons]
    ring

private lemma norm_sum_multiset_le {S : Multiset ℂ} {M : ℝ} (hM : ∀ α ∈ S, ‖α‖ ≤ M) :
    ‖S.sum‖ ≤ (S.card : ℝ) * M := by
  induction S using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    have h1 : ‖a‖ ≤ M := hM a (Multiset.mem_cons_self _ _)
    have h2 : ‖t.sum‖ ≤ (t.card : ℝ) * M := ih fun b hb ↦ hM b (Multiset.mem_cons_of_mem hb)
    exact (norm_add_le a t.sum).trans ((add_le_add h1 h2).trans_eq (by ring))

private noncomputable def projPicHom {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {P₀ : Place k F} (hP₀ : P₀.degree = 1) :
    Divisor k F →+ PicZero hF where
  toFun D := ⟨(Place.orderSystem hF).divisorClass
      (D - Divisor.degree D • WeilDivisor.ofPoint P₀), by
    rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, Divisor.degree_sub,
      Divisor.degree_zsmul, Divisor.degree_ofPoint, hP₀, Nat.cast_one, mul_one, sub_self]⟩
  map_zero' := Subtype.ext (by simp)
  map_add' D₁ D₂ := Subtype.ext (by
    change (Place.orderSystem hF).divisorClass
        ((D₁ + D₂) - Divisor.degree (D₁ + D₂) • WeilDivisor.ofPoint P₀) =
      (Place.orderSystem hF).divisorClass
        (D₁ - Divisor.degree D₁ • WeilDivisor.ofPoint P₀) +
      (Place.orderSystem hF).divisorClass
        (D₂ - Divisor.degree D₂ • WeilDivisor.ofPoint P₀)
    rw [← map_add, Divisor.degree_add, add_zsmul]
    congr 1
    abel)

private lemma projPicHom_ofPoint {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    {P : Place k F} (hP : P.degree = 1) :
    projPicHom hF hP₀ (WeilDivisor.ofPoint P) = abelJacobiMap hF hP₀ P :=
  Subtype.ext (by
    change (Place.orderSystem hF).divisorClass
        (WeilDivisor.ofPoint P -
          Divisor.degree (WeilDivisor.ofPoint P) • WeilDivisor.ofPoint P₀) =
      (abelJacobiMap hF hP₀ P).1
    rw [coe_abelJacobiMap_of_degree_eq_one hF hP₀ hP, Divisor.degree_ofPoint, hP,
      Nat.cast_one, one_zsmul])

private noncomputable def heckeCharOfPicZeroChar {k F : Type*} [Field k] [Fintype k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    (χ : Multiplicative (PicZero hF) →* ℂˣ) :
    FunctionField.FunctionFieldIdeleGroup k F →* Circle where
  toFun x :=
    let c := projPicHom hF hP₀ (ideleToDivisor (Additive.ofMul x))
    ⟨((χ (Multiplicative.ofAdd c) : ℂˣ) : ℂ),
      mem_sphere_zero_iff_norm.mpr (norm_char_ofAdd_eq_one Fintype.card_pos χ c)⟩
  map_one' := Circle.ext (by simp)
  map_mul' x y := Circle.ext (by
    change ((χ (Multiplicative.ofAdd
        (projPicHom hF hP₀ (ideleToDivisor (Additive.ofMul (x * y))))) : ℂˣ) : ℂ) =
      ((χ (Multiplicative.ofAdd
        (projPicHom hF hP₀ (ideleToDivisor (Additive.ofMul x)))) : ℂˣ) : ℂ) *
      ((χ (Multiplicative.ofAdd
        (projPicHom hF hP₀ (ideleToDivisor (Additive.ofMul y)))) : ℂˣ) : ℂ)
    rw [ofMul_mul, map_add, map_add, ofAdd_add, map_mul, Units.val_mul])

private lemma heckeCharOfPicZeroChar_eq_one_of_integers {k F : Type*} [Field k] [Fintype k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    (χ : Multiplicative (PicZero hF) →* ℂˣ) (x : FunctionField.FunctionFieldIdeleGroup k F)
    (hx : ∀ P, x.val P ∈ P.completionPlace.integers ∧ x⁻¹.val P ∈ P.completionPlace.integers) :
    heckeCharOfPicZeroChar hF hP₀ χ x = 1 := by
  have hdiv0 : ideleToDivisor (Additive.ofMul x) = 0 := by
    ext P
    rw [coeff_ideleToDivisor, WeilDivisor.coeff_zero]
    exact FunctionField.ord_eq_zero_of_idele_mem_integers (hx P).1 (hx P).2
  ext1
  change ((χ (Multiplicative.ofAdd
      (projPicHom hF hP₀ (ideleToDivisor (Additive.ofMul x)))) : ℂˣ) : ℂ) = 1
  rw [hdiv0, map_zero, ofAdd_zero, map_one, Units.val_one]

private lemma isIdelicHeckeChar_heckeCharOfPicZeroChar {k F : Type*} [Field k] [Fintype k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    (χ : Multiplicative (PicZero hF) →* ℂˣ) :
    FunctionField.IsIdelicHeckeChar hF (heckeCharOfPicZeroChar hF hP₀ χ) := by
  classical
  have hcont : Continuous (heckeCharOfPicZeroChar hF hP₀ χ) := by
    have hU_nhds : {y : FunctionField.FunctionFieldIdeleGroup k F |
        (∀ P ∈ (∅ : Finset (Place k F)),
          let _ := FunctionField.isNonarchimedeanLocalField_completion hF P
          FunctionField.ideleCoordUnit P y ∈ TauCeti.unitFiltration P.Completion 0) ∧
        (∀ P, y.val P ∈ P.completionPlace.integers ∧ y⁻¹.val P ∈ P.completionPlace.integers)} ∈
        nhds (1 : FunctionField.FunctionFieldIdeleGroup k F) :=
      (FunctionField.isOpen_ideleCongruenceSubgroup hF ∅ (fun _ ↦ 0)).mem_nhds
        ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ ↦ ⟨one_mem _, one_mem _⟩⟩
    refine continuous_of_continuousAt_one _ ((continuousAt_const (y := (1 : Circle))).congr ?_)
    filter_upwards [hU_nhds] with y hy
    exact (heckeCharOfPicZeroChar_eq_one_of_integers hF hP₀ χ y hy.2).symm
  refine ⟨hcont, fun α ↦ ?_⟩
  have hp0 : projPicHom hF hP₀ (Divisor.principal hF α) = 0 := by
    ext1
    change (Place.orderSystem hF).divisorClass
        (Divisor.principal hF α -
          Divisor.degree (Divisor.principal hF α) • WeilDivisor.ofPoint P₀) = 0
    rw [Divisor.degree_principal hF, zero_zsmul, sub_zero,
      (Divisor.divisorClass_eq_zero_iff hF).mpr ⟨α, rfl⟩]
  ext1
  change ((χ (Multiplicative.ofAdd
      (projPicHom hF hP₀ (ideleToDivisor
        (Additive.ofMul (FunctionField.functionFieldPrincipalIdeleHom hF α))))) : ℂˣ) : ℂ) = 1
  rw [ideleToDivisor_principal hF α, hp0, ofAdd_zero, map_one, Units.val_one]

private lemma localConductorExp_heckeCharOfPicZeroChar {k F : Type*} [Field k] [Fintype k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    (χ : Multiplicative (PicZero hF) →* ℂˣ) (P : Place k F) :
    FunctionField.localConductorExp hF (heckeCharOfPicZeroChar hF hP₀ χ) P = 0 := by
  classical
  have hcont := (isIdelicHeckeChar_heckeCharOfPicZeroChar hF hP₀ χ).continuous
  rw [← FunctionField.isUnramifiedAt_def, FunctionField.isUnramifiedAt_iff hF hcont P]
  let _ := FunctionField.isNonarchimedeanLocalField_completion hF P
  dsimp only
  rw [IsConcreteLE.le_iff]
  intro u hu
  rw [MonoidHom.mem_ker, FunctionField.localComponent_apply]
  apply heckeCharOfPicZeroChar_eq_one_of_integers hF hP₀ χ
  intro Q
  by_cases hQP : Q = P
  · subst hQP
    have hord : Q.completionPlace.ord (u : Q.Completion) = 0 :=
      (FunctionField.mem_unitFiltration_zero_completion_iff_ord_eq_zero Q).mp hu
    refine ⟨Q.completionPlace.mem_integers_iff_ord_nonneg.mpr ?_,
      Q.completionPlace.mem_integers_iff_ord_nonneg.mpr ?_⟩
    · rw [FunctionField.ofPlaceCompletionUnits_val_same, hord]
    · rw [← map_inv, FunctionField.ofPlaceCompletionUnits_val_same,
        Units.val_inv_eq_inv_val, Q.completionPlace.ord_inv, hord, neg_zero]
  · refine ⟨?_, ?_⟩
    · rw [FunctionField.ofPlaceCompletionUnits_val_of_ne hQP]
      exact one_mem _
    · rw [← map_inv, FunctionField.ofPlaceCompletionUnits_val_of_ne hQP]
      exact one_mem _

private lemma not_isNormTwist_heckeCharOfPicZeroChar {k F : Type*} [Field k] [Fintype k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    {χ : Multiplicative (PicZero hF) →* ℂˣ} (hχ : χ ≠ 1) :
    ¬ FunctionField.IsNormTwist k F (heckeCharOfPicZeroChar hF hP₀ χ) := by
  classical
  rintro ⟨t, ht⟩
  have hπ_ex : ∀ P : Place k F, ∃ u : P.Completionˣ,
      P.completionPlace.ord (u : P.Completion) = 1 := fun P ↦ by
    obtain ⟨ϖ, hϖ0, hϖ1⟩ := P.completionPlace.exists_ne_zero_ord_eq 1
    exact ⟨Units.mk0 ϖ hϖ0, hϖ1⟩
  choose π hπ_ord using hπ_ex
  have hex_c : ∃ c₀ : PicZero hF, χ (Multiplicative.ofAdd c₀) ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hχ
    exact MonoidHom.ext fun g ↦ by simpa using hall (Multiplicative.toAdd g)
  obtain ⟨c₀, hc₀⟩ := hex_c
  obtain ⟨D₀, hD₀cl⟩ := (Place.orderSystem hF).divisorClass_surjective c₀.1
  have hD₀deg : Divisor.degree D₀ = 0 := by
    rw [← Divisor.degreeClass_divisorClass hF D₀, hD₀cl]
    exact AddMonoidHom.mem_ker.mp c₀.2
  let z₀ := ideleOfDivisor π D₀
  have hdeg_z₀ : FunctionField.ideleDegree z₀ = 0 := by
    rw [ideleDegree_eq_degree_ideleToDivisor hF, ideleToDivisor_ideleOfDivisor π hπ_ord, hD₀deg]
  have hval1 : heckeCharOfPicZeroChar hF hP₀ χ z₀ = 1 := by
    rw [ht, FunctionField.normTwistChar_apply, hdeg_z₀, Int.cast_zero, mul_zero, neg_zero,
      Circle.exp_zero]
  have hp0 : projPicHom hF hP₀ D₀ = c₀ := by
    ext1
    change (Place.orderSystem hF).divisorClass
        (D₀ - Divisor.degree D₀ • WeilDivisor.ofPoint P₀) = c₀.1
    rw [hD₀deg, zero_zsmul, sub_zero, hD₀cl]
  have hval_c₀ : ((heckeCharOfPicZeroChar hF hP₀ χ z₀ : Circle) : ℂ) =
      ((χ (Multiplicative.ofAdd c₀) : ℂˣ) : ℂ) := by
    change ((χ (Multiplicative.ofAdd
        (projPicHom hF hP₀ (ideleToDivisor (Additive.ofMul z₀)))) : ℂˣ) : ℂ) = _
    rw [ideleToDivisor_ideleOfDivisor π hπ_ord, hp0]
  rw [hval1, Circle.coe_one] at hval_c₀
  exact hc₀ (Units.ext hval_c₀.symm)

private lemma heckeLSeriesCoeff_one_heckeCharOfPicZeroChar {k F : Type*} [Field k] [Fintype k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    (χ : Multiplicative (PicZero hF) →* ℂˣ) :
    FunctionField.heckeLSeriesCoeff hF (heckeCharOfPicZeroChar hF hP₀ χ) 1 =
      ∑ P ∈ rationalPlaceFinset hF,
        ((χ (Multiplicative.ofAdd (abelJacobiMap hF hP₀ P)) : ℂˣ) : ℂ) := by
  classical
  set ξ := heckeCharOfPicZeroChar hF hP₀ χ
  have hcont := (isIdelicHeckeChar_heckeCharOfPicZeroChar hF hP₀ χ).continuous
  have hunram := localConductorExp_heckeCharOfPicZeroChar hF hP₀ χ
  have hπ_ex : ∀ P : Place k F, ∃ u : P.Completionˣ,
      P.completionPlace.ord (u : P.Completion) = 1 := fun P ↦ by
    obtain ⟨ϖ, hϖ0, hϖ1⟩ := P.completionPlace.exists_ne_zero_ord_eq 1
    exact ⟨Units.mk0 ϖ hϖ0, hϖ1⟩
  choose π hπ_ord using hπ_ex
  have hplace_val : ∀ {P : Place k F} (hP : P.degree = 1),
      FunctionField.heckePlaceValue hF ξ P =
        ((χ (Multiplicative.ofAdd (abelJacobiMap hF hP₀ P)) : ℂˣ) : ℂ) := by
    intro P hP
    rw [FunctionField.heckePlaceValue_eq_of_isUnramified hF hcont (hunram P) (hπ_ord P),
      FunctionField.localComponent_apply, ← ideleOfDivisor_ofPoint π P]
    change ((χ (Multiplicative.ofAdd
        (projPicHom hF hP₀ (ideleToDivisor
          (Additive.ofMul (ideleOfDivisor π (WeilDivisor.ofPoint P)))))) : ℂˣ) : ℂ) = _
    rw [ideleToDivisor_ideleOfDivisor π hπ_ord, projPicHom_ofPoint hF hP₀ hP]
  have _ : Finite (Divisor.effectiveDivisorsOfDegree k F 1) :=
    (Divisor.finite_effectiveDivisorsOfDegree hF 1).to_subtype
  let _ : Fintype (Divisor.effectiveDivisorsOfDegree k F 1) := Fintype.ofFinite _
  rw [FunctionField.heckeLSeriesCoeff_def]
  refine Finset.sum_bij'
    (fun D _ ↦ (exists_unique_place_of_effective_degree_one hF D.2.1 D.2.2).choose)
    (fun P hP ↦ ⟨WeilDivisor.ofPoint P, WeilDivisor.ofPoint_nonneg P, by
      rw [Divisor.degree_ofPoint, (mem_rationalPlaceFinset_iff hF P).mp hP, Nat.cast_one]⟩)
    (fun D _ ↦ (mem_rationalPlaceFinset_iff hF _).mpr
      (exists_unique_place_of_effective_degree_one hF D.2.1 D.2.2).choose_spec.1.1)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun D _ ↦ Subtype.ext
      (exists_unique_place_of_effective_degree_one hF D.2.1 D.2.2).choose_spec.1.2.symm)
    (fun P hP ↦
      ((exists_unique_place_of_effective_degree_one hF (WeilDivisor.ofPoint_nonneg P)
        (by rw [Divisor.degree_ofPoint, (mem_rationalPlaceFinset_iff hF P).mp hP,
          Nat.cast_one])).choose_spec.2
        P ⟨(mem_rationalPlaceFinset_iff hF P).mp hP, rfl⟩).symm)
    (fun D _ ↦ by
      have hPdeg :=
        (exists_unique_place_of_effective_degree_one hF D.2.1 D.2.2).choose_spec.1.1
      have hDeq :=
        (exists_unique_place_of_effective_degree_one hF D.2.1 D.2.2).choose_spec.1.2
      conv_lhs => rw [hDeq]
      rw [FunctionField.heckeDivisorValue_ofPoint, hplace_val hPdeg])

/-- Weil bound for unramified characters on the Jacobian: for a geometric function field `F / k`
of genus `g ≥ 1` with `q = |k|`, rational base point `P₀`, and any nontrivial character `χ` of
`Pic⁰(F/k)`, `‖∑_{P ∈ X(k)} χ([P - P₀])‖ ≤ (2 * g - 2) * √q`. -/
theorem norm_sum_char_abelJacobi_le {k F : Type*} [Field k] [Fintype k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : 1 ≤ genus k F) {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    {χ : Multiplicative (PicZero hF) →* ℂˣ} (hχ : χ ≠ 1) :
    ‖∑ P ∈ rationalPlaceFinset hF,
        ((χ (Multiplicative.ofAdd (abelJacobiMap hF hP₀ P)) : ℂˣ) : ℂ)‖ ≤
      (2 * (genus k F : ℝ) - 2) * Real.sqrt (Fintype.card k) := by
  rcases eq_or_lt_of_le hg with hg1 | hg2
  · have hsum_eq : ∑ P ∈ rationalPlaceFinset hF,
          ((χ (Multiplicative.ofAdd (abelJacobiMap hF hP₀ P)) : ℂˣ) : ℂ) =
        ∑ c : PicZero hF, ((χ (Multiplicative.ofAdd c) : ℂˣ) : ℂ) := by
      refine Finset.sum_bij'
        (fun P _ ↦ abelJacobiMap hF hP₀ P)
        (fun c _ ↦ (abelJacobiMap_surjective_of_genus_eq_one hF hg1.symm hP₀ c).choose)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun c _ ↦ (mem_rationalPlaceFinset_iff hF _).mpr
          (abelJacobiMap_surjective_of_genus_eq_one hF hg1.symm hP₀ c).choose_spec.1)
        (fun P hP ↦ abelJacobiMap_injOn hF hg hP₀
          ((abelJacobiMap_surjective_of_genus_eq_one hF hg1.symm hP₀ _).choose_spec.1)
          ((mem_rationalPlaceFinset_iff hF P).mp hP)
          ((abelJacobiMap_surjective_of_genus_eq_one hF hg1.symm hP₀ _).choose_spec.2))
        (fun c _ ↦
          (abelJacobiMap_surjective_of_genus_eq_one hF hg1.symm hP₀ c).choose_spec.2)
        (fun _ _ ↦ rfl)
    rw [hsum_eq, sum_char_eq_zero_of_ne_one hχ, norm_zero, ← hg1]
    norm_num
  · classical
    set ξ := heckeCharOfPicZeroChar hF hP₀ χ
    have hξ_hecke := isIdelicHeckeChar_heckeCharOfPicZeroChar hF hP₀ χ
    have hξ_unram := localConductorExp_heckeCharOfPicZeroChar hF hP₀ χ
    have hξ_not_nt := not_isNormTwist_heckeCharOfPicZeroChar hF hP₀ hχ
    have hcond0 : FunctionField.conductorDivisor hF ξ = 0 := by
      ext P
      rw [FunctionField.coeff_conductorDivisor hF hξ_hecke.continuous P, hξ_unram P, Nat.cast_zero,
        WeilDivisor.coeff_zero]
    have hdeg_L : FunctionField.heckeLDegree hF ξ = 2 * genus k F - 2 := by
      rw [FunctionField.heckeLDegree_def, hcond0, Divisor.degree_zero, add_zero]
      omega
    have ha1_eq := heckeLSeriesCoeff_one_heckeCharOfPicZeroChar hF hP₀ χ
    have hcoeff1_eq :
        (FunctionField.heckeCompleteLPoly hF ξ).coeff 1 =
          FunctionField.heckeLSeriesCoeff hF ξ 1 := by
      rw [FunctionField.coeff_heckeCompleteLPoly, ite_eq_left (by omega)]
    have hfac := FunctionField.heckeCompleteLPoly_eq_prod_roots hF hex hξ_hecke hξ_not_nt
    have ⟨_, _, hRcard⟩ :=
      FunctionField.heckeCompleteLRecipPoly_monic_and_degree hF hex hξ_hecke hξ_not_nt
    have hcoeff1_neg :
        (FunctionField.heckeCompleteLPoly hF ξ).coeff 1 =
          -(FunctionField.heckeCompleteLRecipPoly hF ξ).roots.sum := by
      rw [hfac, coeff_one_prod_one_sub_C_mul_X]
    calc ‖∑ P ∈ rationalPlaceFinset hF,
            ((χ (Multiplicative.ofAdd (abelJacobiMap hF hP₀ P)) : ℂˣ) : ℂ)‖
        = ‖FunctionField.heckeLSeriesCoeff hF ξ 1‖ := by rw [ha1_eq]
      _ = ‖-(FunctionField.heckeCompleteLRecipPoly hF ξ).roots.sum‖ := by
          rw [← hcoeff1_eq, hcoeff1_neg]
      _ = ‖(FunctionField.heckeCompleteLRecipPoly hF ξ).roots.sum‖ := norm_neg _
      _ ≤ ((FunctionField.heckeCompleteLRecipPoly hF ξ).roots.card : ℝ) *
            Real.sqrt (Fintype.card k) :=
          norm_sum_multiset_le fun α hα ↦ by
            have hn := FunctionField.norm_root_heckeCompleteLRecipPoly_eq_sqrt
              hF hex hξ_hecke hξ_not_nt hα
            rw [Nat.card_eq_fintype_card] at hn
            exact hn.le
      _ = (2 * (genus k F : ℝ) - 2) * Real.sqrt (Fintype.card k) := by
          rw [hRcard, hdeg_L, Nat.cast_sub (by omega), Nat.cast_mul]
          norm_num

/-- Maximum nontrivial character sum: for a subset `S` of an additive commutative group `A`,
`charSumMax S = sup_{χ ≠ 1} ‖∑_{a ∈ S} χ(a)‖`. -/
noncomputable def charSumMax {A : Type*} [AddCommGroup A] (S : Finset A) : ℝ :=
  ⨆ χ : {χ : Multiplicative A →* ℂˣ // χ ≠ 1},
    ‖∑ a ∈ S, ((χ.1 (Multiplicative.ofAdd a) : ℂˣ) : ℂ)‖

/-- Unfolding identity for `charSumMax`. -/
theorem charSumMax_def {A : Type*} [AddCommGroup A] (S : Finset A) :
    charSumMax S =
      ⨆ χ : {χ : Multiplicative A →* ℂˣ // χ ≠ 1},
        ‖∑ a ∈ S, ((χ.1 (Multiplicative.ofAdd a) : ℂˣ) : ℂ)‖ :=
  rfl

private lemma finite_charGroup {A : Type*} [AddCommGroup A] [Finite A] :
    Finite (Multiplicative A →* ℂˣ) :=
  let _ := Fintype.ofFinite A
  let _ : NeZero (Monoid.exponent (Multiplicative A)) := inferInstance
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (Multiplicative A)) :=
    IsSepClosed.hasEnoughRootsOfUnity ℂ (Monoid.exponent (Multiplicative A))
  Nat.finite_of_card_ne_zero (by
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative A) ℂ,
      Nat.card_eq_fintype_card, Fintype.card_multiplicative]
    exact Fintype.card_pos.ne')

private lemma nonempty_nontrivChar {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : 2 ≤ Fintype.card A) :
    Nonempty {χ : Multiplicative A →* ℂˣ // χ ≠ 1} := by
  have _ : Finite (Multiplicative A →* ℂˣ) := finite_charGroup
  let _ : Fintype (Multiplicative A →* ℂˣ) := Fintype.ofFinite _
  have hcard : 2 ≤ Fintype.card (Multiplicative A →* ℂˣ) := by
    have _ : NeZero (Monoid.exponent (Multiplicative A)) := inferInstance
    have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (Multiplicative A)) :=
      IsSepClosed.hasEnoughRootsOfUnity ℂ (Monoid.exponent (Multiplicative A))
    rw [← Nat.card_eq_fintype_card,
      CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative A) ℂ,
      Nat.card_eq_fintype_card, Fintype.card_multiplicative]
    exact hA
  have hnt : Nontrivial (Multiplicative A →* ℂˣ) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨χ, hχ⟩ := exists_ne (1 : Multiplicative A →* ℂˣ)
  exact ⟨⟨χ, hχ⟩⟩

/-- For every nontrivial character `χ` of `A`, `‖∑ a ∈ S, χ(a)‖ ≤ charSumMax S`. -/
theorem norm_sum_char_le_charSumMax {A : Type*} [AddCommGroup A] [Finite A] (S : Finset A)
    {χ : Multiplicative A →* ℂˣ} (hχ : χ ≠ 1) :
    ‖∑ a ∈ S, ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ)‖ ≤ charSumMax S := by
  have _ : Finite {χ : Multiplicative A →* ℂˣ // χ ≠ 1} :=
    @Subtype.finite _ finite_charGroup _
  let _ : Fintype {χ : Multiplicative A →* ℂˣ // χ ≠ 1} := Fintype.ofFinite _
  let f : {χ : Multiplicative A →* ℂˣ // χ ≠ 1} → ℝ :=
    fun ψ ↦ ‖∑ a ∈ S, ((ψ.1 (Multiplicative.ofAdd a) : ℂˣ) : ℂ)‖
  have hbdd : BddAbove (Set.range f) :=
    (Finset.univ.image f).bddAbove.mono
      (Set.range_subset_iff.mpr fun ψ ↦ Finset.mem_image_of_mem f (Finset.mem_univ ψ))
  exact le_ciSup hbdd ⟨χ, hχ⟩

/-- If `‖∑ a ∈ S, χ(a)‖ ≤ B` for every nontrivial character `χ` of `A`, then `charSumMax S ≤ B`
(when `|A| ≥ 2`). -/
theorem charSumMax_le_of_forall {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : 2 ≤ Fintype.card A) (S : Finset A) {B : ℝ}
    (hB : ∀ χ : Multiplicative A →* ℂˣ, χ ≠ 1 →
      ‖∑ a ∈ S, ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ)‖ ≤ B) :
    charSumMax S ≤ B := by
  have _ : Nonempty {χ : Multiplicative A →* ℂˣ // χ ≠ 1} := nonempty_nontrivChar hA
  exact ciSup_le fun ⟨χ, hχ⟩ ↦ hB χ hχ

/-- Restricted character sum estimate: for `n` distinct rational places `P_1, ..., P_n` with image
`S = {[P_i - P₀]} ⊆ Pic⁰(F/k)` and `|Pic⁰(F/k)| ≥ 2`, one has `|S| = n` and
`charSumMax S ≤ N - n + (2 * g - 2) * √q`. -/
theorem charSumMax_abelJacobi_le {k F : Type*} [Field k] [Fintype k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hg : 1 ≤ genus k F) (hh : 2 ≤ Fintype.card (PicZero hF))
    {P₀ : Place k F} (hP₀ : P₀.degree = 1)
    {n : ℕ} {P : Fin n → Place k F} (hPinj : Function.Injective P)
    (hPdeg : ∀ i, (P i).degree = 1)
    {S : Finset (PicZero hF)} (hS : ∀ x, x ∈ S ↔ ∃ i, abelJacobiMap hF hP₀ (P i) = x) :
    S.card = n ∧
      charSumMax S ≤
        ((rationalPlaceFinset hF).card : ℝ) - (n : ℝ) +
          (2 * (genus k F : ℝ) - 2) * Real.sqrt (Fintype.card k) := by
  classical
  have hS_inj : Function.Injective (fun i ↦ abelJacobiMap hF hP₀ (P i)) := fun i j hij ↦
    hPinj (abelJacobiMap_injOn hF hg hP₀ (hPdeg i) (hPdeg j) hij)
  have hSeq : S = Finset.univ.image (fun i ↦ abelJacobiMap hF hP₀ (P i)) := by
    ext x
    simp [hS]
  subst hSeq
  have hS_card : (Finset.univ.image (fun i ↦ abelJacobiMap hF hP₀ (P i))).card = n := by
    rw [Finset.card_image_of_injective _ hS_inj, Finset.card_fin]
  refine ⟨hS_card, charSumMax_le_of_forall hh _ fun χ hχ ↦ ?_⟩
  let P_set : Finset (Place k F) := Finset.univ.image P
  have hP_sub : P_set ⊆ rationalPlaceFinset hF := fun Q hQ ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ
    exact (mem_rationalPlaceFinset_iff hF (P i)).mpr (hPdeg i)
  have hP_card : P_set.card = n := by
    rw [Finset.card_image_of_injective _ hPinj, Finset.card_fin]
  have hsum_Pset :
      ∑ Q ∈ P_set, ((χ (Multiplicative.ofAdd (abelJacobiMap hF hP₀ Q)) : ℂˣ) : ℂ) =
        ∑ a ∈ Finset.univ.image (fun i ↦ abelJacobiMap hF hP₀ (P i)),
          ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ) := by
    rw [Finset.sum_image (fun i _ j _ hij ↦ hPinj hij),
      Finset.sum_image (fun i _ j _ hij ↦ hS_inj hij)]
  have hsplit := Finset.sum_sdiff hP_sub
    (f := fun Q ↦ ((χ (Multiplicative.ofAdd (abelJacobiMap hF hP₀ Q)) : ℂˣ) : ℂ))
  have hdiff_eq :
      ∑ a ∈ Finset.univ.image (fun i ↦ abelJacobiMap hF hP₀ (P i)),
          ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ) =
        (∑ Q ∈ rationalPlaceFinset hF,
          ((χ (Multiplicative.ofAdd (abelJacobiMap hF hP₀ Q)) : ℂˣ) : ℂ)) -
        (∑ Q ∈ rationalPlaceFinset hF \ P_set,
          ((χ (Multiplicative.ofAdd (abelJacobiMap hF hP₀ Q)) : ℂˣ) : ℂ)) := by
    rw [← hsplit, hsum_Pset]
    ring
  have hrem_norm :
      ‖∑ Q ∈ rationalPlaceFinset hF \ P_set,
          ((χ (Multiplicative.ofAdd (abelJacobiMap hF hP₀ Q)) : ℂˣ) : ℂ)‖ ≤
        ((rationalPlaceFinset hF).card : ℝ) - (n : ℝ) := by
    have hcard_sdiff : (rationalPlaceFinset hF \ P_set).card =
        (rationalPlaceFinset hF).card - n := by
      rw [Finset.card_sdiff_of_subset hP_sub, hP_card]
    have hle_sum :
        ‖∑ Q ∈ rationalPlaceFinset hF \ P_set,
            ((χ (Multiplicative.ofAdd (abelJacobiMap hF hP₀ Q)) : ℂˣ) : ℂ)‖ ≤
          ∑ _Q ∈ rationalPlaceFinset hF \ P_set, (1 : ℝ) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun Q _ ↦
        (norm_char_ofAdd_eq_one (by omega) χ (abelJacobiMap hF hP₀ Q)).le)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_sdiff,
      Nat.cast_sub (hP_card ▸ Finset.card_le_card hP_sub)] at hle_sum
    exact hle_sum
  have hcurve := norm_sum_char_abelJacobi_le hF hex hg hP₀ hχ
  calc ‖∑ a ∈ Finset.univ.image (fun i ↦ abelJacobiMap hF hP₀ (P i)),
          ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ)‖
      = ‖(∑ Q ∈ rationalPlaceFinset hF,
            ((χ (Multiplicative.ofAdd (abelJacobiMap hF hP₀ Q)) : ℂˣ) : ℂ)) -
          (∑ Q ∈ rationalPlaceFinset hF \ P_set,
            ((χ (Multiplicative.ofAdd (abelJacobiMap hF hP₀ Q)) : ℂˣ) : ℂ))‖ := by
          rw [hdiff_eq]
    _ ≤ ‖∑ Q ∈ rationalPlaceFinset hF,
            ((χ (Multiplicative.ofAdd (abelJacobiMap hF hP₀ Q)) : ℂˣ) : ℂ)‖ +
          ‖∑ Q ∈ rationalPlaceFinset hF \ P_set,
            ((χ (Multiplicative.ofAdd (abelJacobiMap hF hP₀ Q)) : ℂˣ) : ℂ)‖ :=
          norm_sub_le _ _
    _ ≤ (2 * (genus k F : ℝ) - 2) * Real.sqrt (Fintype.card k) +
          (((rationalPlaceFinset hF).card : ℝ) - (n : ℝ)) :=
          add_le_add hcurve hrem_norm
    _ = ((rationalPlaceFinset hF).card : ℝ) - (n : ℝ) +
          (2 * (genus k F : ℝ) - 2) * Real.sqrt (Fintype.card k) := by
          ring

end Papers.arxiv_2610_39434
