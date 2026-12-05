module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyu Lin, Xiaodong Wang, "Reconstruction
   of Torsion-Free Abelian Groups from Rational Group Fields", arXiv:2608.10381v1,
   https://arxiv.org/abs/2608.10381v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Papers.arxiv_2608_10381.Defs

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Papers.arxiv_2608_10381.FreeAbelian
import Papers.arxiv_2608_10381.PuiseuxQuotient
import Papers.arxiv_2608_10381.TranscendenceDegree

/-!
# Freeness of the Monomial Defect Group (Section 4)

This module formalizes Proposition 4.4 (`prop:defect-vector-space`) and Theorem 4.5
(`thm:defect-free`) of Jinyu Lin and Xiaodong Wang, *Reconstruction of Torsion-Free Abelian Groups
from Rational Group Fields* (`arXiv:2608.10381`), using only standard Lean axioms:

* `monomialDefect_divisible_free` (Proposition 4.4, `prop:defect-vector-space`): if `char k = 0`
  and `V` is a `ℚ`-vector space viewed as an additive group, then `Δ_k(V)` is free abelian.
* `monomialDefect_free` (Theorem 4.5, `thm:defect-free`): if `char k = 0` and `G` is any
  torsion-free abelian group, then `Δ_k(G)` is free abelian.
-/

public section

namespace Papers.arxiv_2608_10381

universe u v

open Function
open scoped TensorProduct

section ProductSplitting

variable (k : Type u) {H : Type v} [Field k] [AddCommGroup H]

private theorem addMonoidAlgebra_eq_sum_single' {R G : Type*} [CommSemiring R]
    (a : AddMonoidAlgebra R G) :
    a = ∑ g ∈ a.coeff.support, AddMonoidAlgebra.single g (a.coeff g) := by
  classical
  apply AddMonoidAlgebra.ext; ext g
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  by_cases hg : g ∈ a.coeff.support
  · rw [Finset.sum_eq_single g]
    · simp
    · intro x _ hxg; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hxg.symm]
    · intro hnot; exact absurd hg hnot
  · rw [Finsupp.notMem_support_iff.mp hg]; symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (by rintro rfl; exact hg hx)]

private noncomputable def prodRatGroupAlgebraHom :
    AddMonoidAlgebra k (H × ℚ) →+* AddMonoidAlgebra (RationalGroupField k H) ℚ :=
  AddMonoidAlgebra.liftNCRingHom
    ((algebraMap (RationalGroupField k H) (AddMonoidAlgebra (RationalGroupField k H) ℚ)).comp
      (algebraMap k (RationalGroupField k H)))
    { toFun := fun p ↦
        AddMonoidAlgebra.single (Multiplicative.toAdd p).2 (monomial k (Multiplicative.toAdd p).1)
      map_one' := by
        change AddMonoidAlgebra.single (0 : ℚ) (monomial k (0 : H)) = 1
        rw [monomial_zero]; rfl
      map_mul' := fun p q ↦ by
        change AddMonoidAlgebra.single ((Multiplicative.toAdd p).2 + (Multiplicative.toAdd q).2)
            (monomial k ((Multiplicative.toAdd p).1 + (Multiplicative.toAdd q).1)) =
          AddMonoidAlgebra.single (Multiplicative.toAdd p).2
            (monomial k (Multiplicative.toAdd p).1) *
          AddMonoidAlgebra.single (Multiplicative.toAdd q).2
            (monomial k (Multiplicative.toAdd q).1)
        rw [AddMonoidAlgebra.single_mul_single, monomial_add] }
    (fun _ _ ↦ Commute.all _ _)

private theorem prodRatGroupAlgebraHom_single (c : k) (h : H) (q : ℚ) :
    prodRatGroupAlgebraHom k (AddMonoidAlgebra.single (h, q) c) =
      AddMonoidAlgebra.single q (algebraMap k (RationalGroupField k H) c * monomial k h) := by
  change AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single (h, q) c) = _
  rw [AddMonoidAlgebra.liftNCRingHom_single]
  change AddMonoidAlgebra.single (0 : ℚ) (algebraMap k (RationalGroupField k H) c) *
      AddMonoidAlgebra.single q (monomial k h) = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add]

private theorem inl_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B] :
    Injective (AddMonoidHom.inl A B) :=
  fun _ _ h ↦ congrArg Prod.fst h

private theorem prodRatGroupAlgebraHom_injective :
    Injective (prodRatGroupAlgebraHom k (H := H)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro a ha
  apply AddMonoidAlgebra.ext; ext ⟨h, q⟩
  have hq : (prodRatGroupAlgebraHom k a).coeff q = 0 := by rw [ha]; simp
  let fiber : Finset (H × ℚ) := a.coeff.support.filter (fun p ↦ p.2 = q)
  let slice : AddMonoidAlgebra k H := ∑ p ∈ fiber, AddMonoidAlgebra.single p.1 (a.coeff p)
  have hslice_map : algebraMap (AddMonoidAlgebra k H) (RationalGroupField k H) slice =
      (prodRatGroupAlgebraHom k a).coeff q := by
    conv_rhs => rw [addMonoidAlgebra_eq_sum_single' a, map_sum, AddMonoidAlgebra.coeff_sum,
      Finset.sum_apply']
    rw [map_sum]
    have hsplit :
        ∑ x ∈ a.coeff.support,
          (prodRatGroupAlgebraHom k (AddMonoidAlgebra.single x (a.coeff x))).coeff q =
        ∑ x ∈ fiber,
          (prodRatGroupAlgebraHom k (AddMonoidAlgebra.single x (a.coeff x))).coeff q := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpnot ↦ ?_
      have hne : p.2 ≠ q := fun heq ↦ hpnot (Finset.mem_filter.mpr ⟨hp, heq⟩)
      rw [prodRatGroupAlgebraHom_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne hne.symm]
    rw [hsplit]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpq : p.2 = q := (Finset.mem_filter.mp hp).2
    rw [prodRatGroupAlgebraHom_single, AddMonoidAlgebra.coeff_single, hpq, Finsupp.single_eq_same,
      algebraMap_single_eq_scalar_mul_monomial]
  have hslice0 : slice = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (AddMonoidAlgebra k H)
      (RationalGroupField k H))).mp (hslice_map.trans hq)
  have hcoeff_h : slice.coeff h = 0 := by rw [hslice0]; simp
  dsimp only [slice] at hcoeff_h
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply'] at hcoeff_h
  by_cases hmem : (h, q) ∈ a.coeff.support
  · have hmf : (h, q) ∈ fiber := Finset.mem_filter.mpr ⟨hmem, rfl⟩
    rw [Finset.sum_eq_single (h, q)] at hcoeff_h
    · simpa using hcoeff_h
    · intro p hp hpne
      have hp1 : p.1 ≠ h := fun h1 ↦ hpne (Prod.ext h1 (Finset.mem_filter.mp hp).2)
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hp1.symm]
    · intro hnot; exact absurd hmf hnot
  · exact Finsupp.notMem_support_iff.mp hmem

variable [IsAddTorsionFree H]

private noncomputable def prodRatFieldHom :
    RationalGroupField k (H × ℚ) →+* RationalGroupField (RationalGroupField k H) ℚ :=
  IsFractionRing.lift
    (g := (algebraMap (AddMonoidAlgebra (RationalGroupField k H) ℚ)
      (RationalGroupField (RationalGroupField k H) ℚ)).comp
      (prodRatGroupAlgebraHom k (H := H)))
    ((IsFractionRing.injective (AddMonoidAlgebra (RationalGroupField k H) ℚ)
      (RationalGroupField (RationalGroupField k H) ℚ)).comp
      (prodRatGroupAlgebraHom_injective k (H := H)))

private theorem prodRatFieldHom_algebraMap (a : AddMonoidAlgebra k (H × ℚ)) :
    prodRatFieldHom k (algebraMap (AddMonoidAlgebra k (H × ℚ)) (RationalGroupField k (H × ℚ)) a) =
      algebraMap (AddMonoidAlgebra (RationalGroupField k H) ℚ)
        (RationalGroupField (RationalGroupField k H) ℚ) (prodRatGroupAlgebraHom k a) :=
  IsFractionRing.lift_algebraMap _ a

private theorem prodRatFieldHom_monomial (h : H) (q : ℚ) :
    prodRatFieldHom k (monomial (G := H × ℚ) k (h, q)) =
      algebraMap (RationalGroupField k H) (RationalGroupField (RationalGroupField k H) ℚ)
        (monomial (G := H) k h) * monomial (G := ℚ) (RationalGroupField k H) q := by
  rw [monomial_def, prodRatFieldHom_algebraMap, groupAlgebraMonomial_def,
    prodRatGroupAlgebraHom_single, map_one, one_mul, algebraMap_single_eq_scalar_mul_monomial]

private theorem prodRatFieldHom_scalar (c : k) :
    prodRatFieldHom k (algebraMap k (RationalGroupField k (H × ℚ)) c) =
      algebraMap (RationalGroupField k H) (RationalGroupField (RationalGroupField k H) ℚ)
        (algebraMap k (RationalGroupField k H) c) := by
  have h1 : algebraMap k (RationalGroupField k (H × ℚ)) c =
      algebraMap (AddMonoidAlgebra k (H × ℚ)) (RationalGroupField k (H × ℚ))
        (AddMonoidAlgebra.single (0 : H × ℚ) c) := by
    rw [algebraMap_single_eq_scalar_mul_monomial, monomial_zero, mul_one]
  rw [h1, prodRatFieldHom_algebraMap]
  change algebraMap (AddMonoidAlgebra (RationalGroupField k H) ℚ)
      (RationalGroupField (RationalGroupField k H) ℚ)
      (prodRatGroupAlgebraHom k (AddMonoidAlgebra.single ((0 : H), (0 : ℚ)) c)) = _
  rw [prodRatGroupAlgebraHom_single, monomial_zero, mul_one,
    algebraMap_single_eq_scalar_mul_monomial, monomial_zero, mul_one]

private theorem prodRatFieldHom_inl (x : RationalGroupField k H) :
    prodRatFieldHom k (rationalGroupFieldMap k (inl_injective (A := H) (B := ℚ)) x) =
      algebraMap (RationalGroupField k H) (RationalGroupField (RationalGroupField k H) ℚ) x := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra k H) x
  simp only [map_div₀, rationalGroupFieldMap_algebraMap, prodRatFieldHom_algebraMap]
  have hbase : ∀ c : AddMonoidAlgebra k H,
      algebraMap (AddMonoidAlgebra (RationalGroupField k H) ℚ)
          (RationalGroupField (RationalGroupField k H) ℚ)
          (prodRatGroupAlgebraHom k
            (AddMonoidAlgebra.mapDomainRingHom k (AddMonoidHom.inl H ℚ) c)) =
        algebraMap (RationalGroupField k H) (RationalGroupField (RationalGroupField k H) ℚ)
          (algebraMap (AddMonoidAlgebra k H) (RationalGroupField k H) c) := fun c ↦ by
    classical
    conv_lhs => rw [addMonoidAlgebra_eq_sum_single' c]
    conv_rhs => rw [addMonoidAlgebra_eq_sum_single' c]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
    change algebraMap (AddMonoidAlgebra (RationalGroupField k H) ℚ)
        (RationalGroupField (RationalGroupField k H) ℚ)
        (prodRatGroupAlgebraHom k (AddMonoidAlgebra.single (h, 0) (c.coeff h))) = _
    rw [prodRatGroupAlgebraHom_single, algebraMap_single_eq_scalar_mul_monomial,
      monomial_zero, mul_one, algebraMap_single_eq_scalar_mul_monomial]
  rw [hbase a, hbase b]

private noncomputable def prodRatFieldEquiv :
    RationalGroupField k (H × ℚ) ≃+* RationalGroupField (RationalGroupField k H) ℚ :=
  RingEquiv.ofBijective (prodRatFieldHom k) ⟨(prodRatFieldHom k).injective, by
    intro z
    obtain ⟨a, b, _, rfl⟩ :=
      IsFractionRing.div_surjective (A := AddMonoidAlgebra (RationalGroupField k H) ℚ) z
    have hmem : ∀ c : AddMonoidAlgebra (RationalGroupField k H) ℚ,
        ∃ x, prodRatFieldHom k x =
          algebraMap (AddMonoidAlgebra (RationalGroupField k H) ℚ)
            (RationalGroupField (RationalGroupField k H) ℚ) c := fun c ↦ by
      classical
      rw [addMonoidAlgebra_eq_sum_single' c, map_sum]
      refine ⟨∑ q ∈ c.coeff.support,
        rationalGroupFieldMap k (inl_injective (A := H) (B := ℚ)) (c.coeff q) *
          monomial k (0, q), ?_⟩
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_mul, prodRatFieldHom_inl, prodRatFieldHom_monomial, monomial_zero, map_one, one_mul,
        algebraMap_single_eq_scalar_mul_monomial]
    obtain ⟨xa, hxa⟩ := hmem a
    obtain ⟨xb, hxb⟩ := hmem b
    exact ⟨xa / xb, by rw [map_div₀, hxa, hxb]⟩⟩

private theorem prodRatFieldEquiv_apply (x : RationalGroupField k (H × ℚ)) :
    prodRatFieldEquiv k x = prodRatFieldHom k x :=
  rfl

private noncomputable def prodRatDefectProj :
    MonomialDefect k (H × ℚ) →* MonomialDefect (RationalGroupField k H) ℚ :=
  QuotientGroup.lift (monomialSubgroup k (H × ℚ))
    ((monomialDefectMk (RationalGroupField k H) ℚ).comp
      (Units.map (prodRatFieldEquiv k (H := H)).toMonoidHom))
    fun u hu ↦ by
      rcases (mem_monomialSubgroup_iff (k := k)).mp hu with ⟨c, ⟨h, q⟩, rfl⟩
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, monomialDefectMk_eq_one_iff,
        mem_monomialSubgroup_iff]
      let fU : (RationalGroupField k H)ˣ :=
        scalarUnit k H c * monomialUnit k (Multiplicative.ofAdd h)
      refine ⟨fU, q, ?_⟩
      apply Units.ext
      change prodRatFieldHom k ((scalarUnit k (H × ℚ) c : RationalGroupField k (H × ℚ)) *
          (monomialUnit k (Multiplicative.ofAdd (h, q)) : RationalGroupField k (H × ℚ))) =
        (scalarUnit (RationalGroupField k H) ℚ fU : RationalGroupField (RationalGroupField k H) ℚ) *
          (monomialUnit (RationalGroupField k H) (Multiplicative.ofAdd q) :
            RationalGroupField (RationalGroupField k H) ℚ)
      rw [val_scalarUnit, val_monomialUnit_ofAdd, val_scalarUnit, val_monomialUnit_ofAdd,
        map_mul, prodRatFieldHom_scalar, prodRatFieldHom_monomial]
      change _ = algebraMap (RationalGroupField k H) (RationalGroupField (RationalGroupField k H) ℚ)
          ((scalarUnit k H c : RationalGroupField k H) *
            (monomialUnit k (Multiplicative.ofAdd h) : RationalGroupField k H)) * _
      rw [val_scalarUnit, val_monomialUnit_ofAdd, map_mul, mul_assoc]

private theorem prodRatDefectProj_mk (u : (RationalGroupField k (H × ℚ))ˣ) :
    prodRatDefectProj k (monomialDefectMk k (H × ℚ) u) =
      monomialDefectMk (RationalGroupField k H) ℚ
        (Units.map (prodRatFieldEquiv k (H := H)).toMonoidHom u) := by
  rw [monomialDefectMk_def, prodRatDefectProj]
  rfl

private theorem prodRatDefectProj_surjective :
    Surjective (prodRatDefectProj k (H := H)) := by
  intro y
  obtain ⟨v, rfl⟩ := monomialDefectMk_surjective y
  let u : (RationalGroupField k (H × ℚ))ˣ :=
    Units.map (prodRatFieldEquiv k (H := H)).symm.toMonoidHom v
  refine ⟨monomialDefectMk k (H × ℚ) u, ?_⟩
  rw [prodRatDefectProj_mk]
  congr 1; apply Units.ext
  exact (prodRatFieldEquiv k).apply_symm_apply v.1

private theorem prodRatDefectProj_ker :
    (prodRatDefectProj k (H := H)).ker =
      (monomialDefectMap k (inl_injective (A := H) (B := ℚ))).range := by
  ext x
  obtain ⟨u, rfl⟩ := monomialDefectMk_surjective x
  simp only [MonoidHom.mem_ker, MonoidHom.mem_range, prodRatDefectProj_mk]
  rw [monomialDefectMk_eq_one_iff, mem_monomialSubgroup_iff]
  constructor
  · rintro ⟨fU, q, hfq⟩
    refine ⟨monomialDefectMk k H fU, ?_⟩
    rw [monomialDefectMap_mk]
    symm
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, monomialDefectMk_eq_one_iff]
    have hval : (u : RationalGroupField k (H × ℚ)) =
        rationalGroupFieldMap k (inl_injective (A := H) (B := ℚ)) (fU : _) *
          monomial k (0, q) := by
      apply (prodRatFieldEquiv k).injective
      have hfq_val := congrArg Units.val hfq
      rw [Units.coe_map, Units.val_mul, val_scalarUnit, val_monomialUnit_ofAdd] at hfq_val
      change (prodRatFieldEquiv k) u.1 =
        algebraMap (RationalGroupField k H) (RationalGroupField (RationalGroupField k H) ℚ) fU.1 *
          monomial (G := ℚ) (RationalGroupField k H) q at hfq_val
      rw [prodRatFieldEquiv_apply] at hfq_val
      rw [prodRatFieldEquiv_apply, prodRatFieldEquiv_apply, map_mul, prodRatFieldHom_inl,
        prodRatFieldHom_monomial, monomial_zero, map_one, one_mul]
      exact hfq_val
    have hu_eq : u * (Units.map (rationalGroupFieldMap k
        (inl_injective (A := H) (B := ℚ))).toMonoidHom fU)⁻¹ =
        monomialUnit k (Multiplicative.ofAdd (0, q)) := by
      apply Units.ext
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, val_monomialUnit_ofAdd]
      change u.1 * (rationalGroupFieldMap k (inl_injective (A := H) (B := ℚ)) fU.1)⁻¹ =
        monomial (G := H × ℚ) k (0, q)
      have hne : rationalGroupFieldMap k (inl_injective (A := H) (B := ℚ)) fU.1 ≠ 0 :=
        (map_ne_zero_iff _
          (rationalGroupFieldMap k (inl_injective (A := H) (B := ℚ))).injective).mpr fU.ne_zero
      rw [hval, mul_comm (rationalGroupFieldMap k _ fU.1), mul_assoc, mul_inv_cancel₀ hne, mul_one]
    rw [hu_eq]
    exact monomialUnit_mem_monomialSubgroup (k := k) (0, q)
  · rintro ⟨y, hy⟩
    obtain ⟨fU, rfl⟩ := monomialDefectMk_surjective y
    rw [monomialDefectMap_mk] at hy
    have hquot : u * (Units.map (rationalGroupFieldMap k
        (inl_injective (A := H) (B := ℚ))).toMonoidHom fU)⁻¹ ∈
        monomialSubgroup k (H × ℚ) := by
      rw [← monomialDefectMk_eq_one_iff, map_mul, map_inv, hy, mul_inv_cancel]
    rcases (mem_monomialSubgroup_iff (k := k)).mp hquot with ⟨c, ⟨h, q⟩, hchq⟩
    let gU : (RationalGroupField k H)ˣ :=
      fU * (scalarUnit k H c * monomialUnit k (Multiplicative.ofAdd h))
    refine ⟨gU, q, ?_⟩
    apply Units.ext
    have hu_val : u.1 =
        rationalGroupFieldMap k (inl_injective (A := H) (B := ℚ)) fU.1 *
          (algebraMap k (RationalGroupField k (H × ℚ)) (c : k) * monomial k (h, q)) := by
      have h1 := congrArg Units.val hchq
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, Units.val_mul, val_scalarUnit,
        val_monomialUnit_ofAdd] at h1
      have hne : rationalGroupFieldMap k (inl_injective (A := H) (B := ℚ)) fU.1 ≠ 0 :=
        (map_ne_zero_iff _
          (rationalGroupFieldMap k (inl_injective (A := H) (B := ℚ))).injective).mpr fU.ne_zero
      change u.1 * (rationalGroupFieldMap k (inl_injective (A := H) (B := ℚ)) fU.1)⁻¹ = _ at h1
      calc u.1 = rationalGroupFieldMap k (inl_injective (A := H) (B := ℚ)) fU.1 *
              (u.1 * (rationalGroupFieldMap k (inl_injective (A := H) (B := ℚ)) fU.1)⁻¹) := by
            rw [mul_comm u.1, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
        _ = _ := by rw [h1]
    rw [Units.coe_map, Units.val_mul, val_scalarUnit, val_monomialUnit_ofAdd]
    change (prodRatFieldEquiv k) u.1 =
      algebraMap (RationalGroupField k H) (RationalGroupField (RationalGroupField k H) ℚ) gU.1 *
        monomial (G := ℚ) (RationalGroupField k H) q
    rw [prodRatFieldEquiv_apply, hu_val, map_mul, map_mul, prodRatFieldHom_inl,
      prodRatFieldHom_scalar, prodRatFieldHom_monomial]
    dsimp only [gU]
    rw [Units.val_mul, Units.val_mul, val_scalarUnit, val_monomialUnit_ofAdd]
    simp only [map_mul, mul_assoc]

/-- The quotient `Δ_k(H × ℚ) / Δ_k(H)` is canonically isomorphic to `Δ_{K_k(H)}(ℚ)`, which is
free abelian whenever `char k = 0`. -/
private theorem moduleFree_monomialDefect_prod_rat_quotient [CharZero k] :
    Module.Free ℤ (Additive (MonomialDefect k (H × ℚ) ⧸
      (monomialDefectMap k (inl_injective (A := H) (B := ℚ))).range)) := by
  have : CharZero (RationalGroupField k H) :=
    charZero_of_injective_algebraMap (algebraMap k (RationalGroupField k H)).injective
  let e : MonomialDefect k (H × ℚ) ⧸
      (monomialDefectMap k (inl_injective (A := H) (B := ℚ))).range ≃*
      MonomialDefect (RationalGroupField k H) ℚ :=
    (QuotientGroup.quotientMulEquivOfEq (prodRatDefectProj_ker k (H := H)).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (prodRatDefectProj k (H := H))
        (prodRatDefectProj_surjective k (H := H)))
  exact Module.Free.of_equiv' (monomialDefect_rat_free (RationalGroupField k H))
    (MulEquiv.toAdditive e.symm).toIntLinearEquiv

end ProductSplitting

/-! ### Proposition 4.4 (`prop:defect-vector-space`) and Theorem 4.5 (`thm:defect-free`) -/

section MainDefectFreeness

private theorem isAddTorsionFree_of_module_rat {V : Type v} [AddCommGroup V] [Module ℚ V] :
    IsAddTorsionFree V :=
  ⟨fun n hn a b _ hab ↦ by
    have hq : (n : ℚ) • a = (n : ℚ) • b := by
      simpa [Nat.cast_smul_eq_nsmul] using hab
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    calc a = ((n : ℚ)⁻¹ * (n : ℚ)) • a := by rw [inv_mul_cancel₀ hn0, one_smul]
      _ = (n : ℚ)⁻¹ • ((n : ℚ) • a) := mul_smul _ _ _
      _ = (n : ℚ)⁻¹ • ((n : ℚ) • b) := by rw [hq]
      _ = ((n : ℚ)⁻¹ * (n : ℚ)) • b := (mul_smul _ _ _).symm
      _ = b := by rw [inv_mul_cancel₀ hn0, one_smul]⟩

private theorem monomialDefectMap_comp {k A B C : Type*} [Field k]
    [AddCommGroup A] [IsAddTorsionFree A] [AddCommGroup B] [IsAddTorsionFree B]
    [AddCommGroup C] [IsAddTorsionFree C]
    {f : A →+ B} (hf : Injective f) {g : B →+ C} (hg : Injective g) :
    monomialDefectMap k (ι := g.comp f) (hg.comp hf) =
      (monomialDefectMap k hg).comp (monomialDefectMap k hf) := by
  apply MonoidHom.ext; intro x
  obtain ⟨u, rfl⟩ := monomialDefectMk_surjective x
  simp only [MonoidHom.comp_apply, monomialDefectMap_mk]
  congr 1; apply Units.ext
  change rationalGroupFieldMap k (ι := g.comp f) (hg.comp hf) u.1 =
    rationalGroupFieldMap k hg (rationalGroupFieldMap k hf u.1)
  obtain ⟨a, b, _, huab⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra k A) u.1
  rw [← huab]
  simp only [map_div₀, rationalGroupFieldMap_algebraMap]
  have hcomp : ∀ c : AddMonoidAlgebra k A,
      AddMonoidAlgebra.mapDomainRingHom k (g.comp f) c =
        AddMonoidAlgebra.mapDomainRingHom k g (AddMonoidAlgebra.mapDomainRingHom k f c) :=
          fun c ↦ by
    rw [← RingHom.comp_apply, ← AddMonoidAlgebra.mapDomainRingHom_comp]
  rw [hcomp a, hcomp b]

private theorem monomialDefect_subsingleton_of_subsingleton (k : Type u) {G : Type v} [Field k]
    [AddCommGroup G] [IsAddTorsionFree G] [Subsingleton G] :
    Subsingleton (MonomialDefect k G) := by
  refine ⟨fun x y ↦ ?_⟩
  have h1 : ∀ z : MonomialDefect k G, z = 1 := fun z ↦ by
    obtain ⟨u, rfl⟩ := monomialDefectMk_surjective z
    rw [monomialDefectMk_eq_one_iff, mem_monomialSubgroup_iff]
    obtain ⟨a, b, hb, huab⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra k G) u.1
    have hcoeff_single : ∀ c : AddMonoidAlgebra k G,
        c = AddMonoidAlgebra.single (0 : G) (c.coeff 0) := fun c ↦ by
      apply AddMonoidAlgebra.ext; ext g
      rw [Subsingleton.elim g 0, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    have ha_eq : algebraMap (AddMonoidAlgebra k G) (RationalGroupField k G) a =
        algebraMap k (RationalGroupField k G) (a.coeff 0) := by
      conv_lhs => rw [hcoeff_single a]
      rw [algebraMap_single_eq_scalar_mul_monomial, monomial_zero, mul_one]
    have hb_eq : algebraMap (AddMonoidAlgebra k G) (RationalGroupField k G) b =
        algebraMap k (RationalGroupField k G) (b.coeff 0) := by
      conv_lhs => rw [hcoeff_single b]
      rw [algebraMap_single_eq_scalar_mul_monomial, monomial_zero, mul_one]
    have hb0 : b.coeff 0 ≠ 0 := fun h0 ↦
      mem_nonZeroDivisors_iff_ne_zero.mp hb (by rw [hcoeff_single b, h0]; simp)
    have ha0 : a.coeff 0 ≠ 0 := fun h0 ↦
      u.ne_zero (by rw [← huab, ha_eq, h0, map_zero, zero_div])
    refine ⟨Units.mk0 (a.coeff 0 / b.coeff 0) (div_ne_zero ha0 hb0), 0, ?_⟩
    apply Units.ext
    rw [Units.val_mul, val_scalarUnit, val_monomialUnit_ofAdd, monomial_zero, mul_one,
      Units.val_mk0, map_div₀, ← ha_eq, ← hb_eq, huab]
  rw [h1 x, h1 y]

/-- **Proposition 4.4 (`prop:defect-vector-space`, Divisible case)**:
Let `k` be a field of characteristic zero and let `V` be a `ℚ`-vector space, viewed as an additive
group. Then the monomial defect group `Δ_k(V)` is free abelian. -/
theorem monomialDefect_divisible_free (k : Type u) (V : Type v) [Field k] [CharZero k]
    [AddCommGroup V] [Module ℚ V] :
    Module.Free ℤ (Additive (MonomialDefect k V)) := by
  classical
  have : IsAddTorsionFree V := isAddTorsionFree_of_module_rat
  let b := Module.Basis.ofVectorSpace ℚ V
  let ι := Module.Basis.ofVectorSpaceIndex ℚ V
  let r : ι → ι → Prop := @WellOrderingRel ι
  let κ : Ordinal.{v} := Ordinal.type r
  let V_sub : Ordinal.{v} → AddSubgroup V := fun α ↦
    { carrier := {v : V | ∀ i : ι, α ≤ Ordinal.typein r i → b.repr v i = 0}
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi]
      neg_mem' := fun hx i hi ↦ by simp [hx i hi] }
  let D : Ordinal.{v} → Subgroup (MonomialDefect k V) := fun α ↦
    (monomialDefectMap k (V_sub α).subtype_injective).range
  have hV_mono : Monotone V_sub := fun _ _ hαβ _ hv i hi ↦ hv i (le_trans hαβ hi)
  have h0 : D 0 = ⊥ := by
    have : Subsingleton (V_sub 0) := ⟨fun x y ↦ Subtype.ext <| b.repr.injective <|
      Finsupp.ext fun i ↦ by rw [x.2 i bot_le, y.2 i bot_le]⟩
    have := monomialDefect_subsingleton_of_subsingleton k (G := V_sub 0)
    rw [eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x 1, map_one]
    exact Subgroup.one_mem _
  have hκ : D κ = ⊤ := by
    have hVκ : V_sub κ = ⊤ := by
      ext v; simp only [AddSubgroup.mem_top, iff_true]
      exact fun i hi ↦ absurd (Ordinal.typein_lt_type r i) (not_lt.mpr hi)
    rw [eq_top_iff]; intro x _
    let eV : V ≃+ V_sub κ :=
      { toFun := fun v ↦ ⟨v, hVκ.symm ▸ trivial⟩
        invFun := fun v ↦ v.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    have heV_inj : Injective eV.toAddMonoidHom := eV.injective
    have hcomp : (V_sub κ).subtype.comp eV.toAddMonoidHom = AddMonoidHom.id V := rfl
    have hcomp_def :
        monomialDefectMap k (ι := (V_sub κ).subtype.comp eV.toAddMonoidHom)
          ((V_sub κ).subtype_injective.comp heV_inj) =
        (monomialDefectMap k (V_sub κ).subtype_injective).comp (monomialDefectMap k heV_inj) :=
      monomialDefectMap_comp heV_inj (V_sub κ).subtype_injective
    refine ⟨monomialDefectMap k heV_inj x, ?_⟩
    have hid :
        monomialDefectMap k (ι := (V_sub κ).subtype.comp eV.toAddMonoidHom)
          ((V_sub κ).subtype_injective.comp heV_inj) x = x := by
      obtain ⟨u, rfl⟩ := monomialDefectMk_surjective x
      rw [monomialDefectMap_mk]; congr 1; apply Units.ext
      obtain ⟨a, c, _, huac⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra k V) u.1
      change rationalGroupFieldMap k _ u.1 = u.1
      rw [← huac, map_div₀, rationalGroupFieldMap_algebraMap, rationalGroupFieldMap_algebraMap]
      have hmap : ∀ w : AddMonoidAlgebra k V,
          AddMonoidAlgebra.mapDomainRingHom k ((V_sub κ).subtype.comp eV.toAddMonoidHom) w = w := by
        intro w; rw [hcomp, AddMonoidAlgebra.mapDomainRingHom_id]; rfl
      rw [hmap a, hmap c]
    rw [← MonoidHom.comp_apply, ← hcomp_def, hid]
  have hmono : Monotone D := by
    intro α β hαβ x hx
    rcases hx with ⟨y, rfl⟩
    let inc : V_sub α →+ V_sub β := AddSubgroup.inclusion (hV_mono hαβ)
    have hinc_inj : Injective inc := AddSubgroup.inclusion_injective (hV_mono hαβ)
    refine ⟨monomialDefectMap k hinc_inj y, ?_⟩
    rw [← MonoidHom.comp_apply, ← monomialDefectMap_comp hinc_inj (V_sub β).subtype_injective]
    rfl
  have hlim : ∀ o, Order.IsSuccLimit o → o ≤ κ → D o = ⨆ α < o, D α := by
    intro o ho _
    refine le_antisymm ?_ (iSup₂_le fun α hα ↦ hmono (le_of_lt hα))
    rintro x ⟨y, rfl⟩
    obtain ⟨u, rfl⟩ := monomialDefectMk_surjective y
    obtain ⟨a, d, hd, huad⟩ := IsFractionRing.div_surjective (A := AddMonoidAlgebra k (V_sub o)) u.1
    let supp : Finset (V_sub o) := a.coeff.support ∪ d.coeff.support
    let ords : Finset Ordinal.{v} :=
      supp.biUnion fun v ↦ (b.repr v.1).support.image (Ordinal.typein r)
    have hords_lt : ∀ γ ∈ ords, γ < o := fun γ hγ ↦ by
      obtain ⟨v, _, hγv⟩ := Finset.mem_biUnion.mp hγ
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hγv
      by_contra hnot
      exact (Finsupp.mem_support_iff.mp hi) (v.2 i (not_lt.mp hnot))
    let α : Ordinal.{v} := if hne : ords.Nonempty then Order.succ (ords.max' hne) else 0
    have hα_lt : α < o := by
      dsimp only [α]
      split_ifs with hne
      · exact ho.succ_lt (hords_lt _ (Finset.max'_mem ords hne))
      · exact bot_lt_iff_ne_bot.mpr ho.ne_bot
    have hmem_α : ∀ v ∈ supp, v.1 ∈ V_sub α := fun v hv i hi ↦ by
      by_contra hne0
      have hγ : Ordinal.typein r i ∈ ords :=
        Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hne0)⟩
      have hords_ne : ords.Nonempty := ⟨_, hγ⟩
      have hα_eq : α = Order.succ (ords.max' hords_ne) := by simp [α, hords_ne]
      rw [hα_eq] at hi
      exact not_lt.mpr (Finset.le_max' ords _ hγ) (lt_of_lt_of_le (Order.lt_succ _) hi)
    let inc : V_sub α →+ V_sub o := AddSubgroup.inclusion (hV_mono (le_of_lt hα_lt))
    have hinc_inj : Injective inc := AddSubgroup.inclusion_injective (hV_mono (le_of_lt hα_lt))
    have hlift : ∀ c : AddMonoidAlgebra k (V_sub o), c.coeff.support ⊆ supp →
        ∃ c' : AddMonoidAlgebra k (V_sub α),
          AddMonoidAlgebra.mapDomainRingHom k inc c' = c := fun c hc ↦ by
      refine ⟨∑ v ∈ c.coeff.support.attach,
        AddMonoidAlgebra.single ⟨v.1.1, hmem_α v.1 (hc v.2)⟩ (c.coeff v.1), ?_⟩
      rw [map_sum]
      conv_rhs => rw [addMonoidAlgebra_eq_sum_single' c, ← Finset.sum_attach c.coeff.support]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
      rfl
    obtain ⟨a', ha'⟩ := hlift a Finset.subset_union_left
    obtain ⟨d', hd'⟩ := hlift d Finset.subset_union_right
    have hd'_ne : d' ≠ 0 := fun h0 ↦
      mem_nonZeroDivisors_iff_ne_zero.mp hd (by rw [← hd', h0, map_zero])
    have ha'_ne : a' ≠ 0 := fun h0 ↦
      u.ne_zero (by rw [← huad, ← ha', h0, map_zero, map_zero, zero_div])
    have hα_inj := IsFractionRing.injective (AddMonoidAlgebra k (V_sub α))
      (RationalGroupField k (V_sub α))
    let u' : (RationalGroupField k (V_sub α))ˣ :=
      Units.mk0 (algebraMap (AddMonoidAlgebra k (V_sub α)) (RationalGroupField k (V_sub α)) a' /
        algebraMap (AddMonoidAlgebra k (V_sub α)) (RationalGroupField k (V_sub α)) d')
        (div_ne_zero ((map_ne_zero_iff _ hα_inj).mpr ha'_ne)
          ((map_ne_zero_iff _ hα_inj).mpr hd'_ne))
    have hu_eq : monomialDefectMap k hinc_inj
        (monomialDefectMk k (V_sub α) u') = monomialDefectMk k (V_sub o) u := by
      rw [monomialDefectMap_mk]; congr 1; apply Units.ext
      change rationalGroupFieldMap k hinc_inj u'.1 = u.1
      rw [← huad]
      simp only [u', Units.val_mk0, map_div₀, rationalGroupFieldMap_algebraMap, ha', hd']
    have hmem_Dα :
        monomialDefectMap k (V_sub o).subtype_injective (monomialDefectMk k (V_sub o) u) ∈
          D α := by
      refine ⟨monomialDefectMk k (V_sub α) u', ?_⟩
      rw [← hu_eq]
      symm
      rw [← MonoidHom.comp_apply, ← monomialDefectMap_comp hinc_inj (V_sub o).subtype_injective]
      rfl
    exact (show D α ≤ ⨆ β < o, D β from le_iSup₂_of_le α hα_lt le_rfl) hmem_Dα
  have hfree : ∀ α < κ,
      Module.Free ℤ (Additive (D (Order.succ α) ⧸ (D α).subgroupOf (D (Order.succ α)))) := by
    intro α hα
    let i₀ : ι := Ordinal.enum r ⟨α, hα⟩
    have hi₀ : Ordinal.typein r i₀ = α := Ordinal.typein_enum r hα
    let eV : V_sub α × ℚ ≃+ V_sub (Order.succ α) :=
      { toFun := fun p ↦ ⟨p.1.1 + p.2 • b i₀, fun i hi ↦ by
          have hne : i ≠ i₀ := fun heq ↦ by
            subst heq; rw [hi₀] at hi; exact not_lt.mpr hi (Order.lt_succ α)
          have hlt : α ≤ Ordinal.typein r i := le_trans (Order.le_succ α) hi
          rw [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, p.1.2 i hlt,
            b.repr_self, Finsupp.single_eq_of_ne hne, smul_zero, add_zero]⟩
        invFun := fun v ↦ (⟨v.1 - b.repr v.1 i₀ • b i₀, fun i hi ↦ by
          rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, b.repr_self]
          rcases eq_or_lt_of_le hi with heq | hlt
          · have hieq : i = i₀ := Ordinal.typein_injective r (heq.symm.trans hi₀.symm)
            subst hieq; simp
          · have hne : i ≠ i₀ := fun h ↦ by subst h; rw [hi₀] at hlt; exact lt_irrefl _ hlt
            rw [Finsupp.single_eq_of_ne hne, smul_zero, sub_zero]
            exact v.2 i (Order.succ_le_of_lt hlt)⟩, b.repr v.1 i₀)
        left_inv := fun ⟨⟨v, hv⟩, q⟩ ↦ by
          have hv0 : b.repr v i₀ = 0 := hv i₀ (le_of_eq hi₀.symm)
          have hq : b.repr (v + q • b i₀) i₀ = q := by
            rw [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, hv0,
              b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one, zero_add]
          apply Prod.ext
          · apply Subtype.ext; change (v + q • b i₀) - b.repr (v + q • b i₀) i₀ • b i₀ = v
            rw [hq, add_sub_cancel_right]
          · exact hq
        right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (sub_add_cancel v _)
        map_add' := fun ⟨⟨v₁, _⟩, q₁⟩ ⟨⟨v₂, _⟩, q₂⟩ ↦ Subtype.ext <| by
          change (v₁ + v₂) + (q₁ + q₂) • b i₀ = (v₁ + q₁ • b i₀) + (v₂ + q₂ • b i₀)
          rw [add_smul]; abel }
    have heV_inj : Injective eV.toAddMonoidHom := eV.injective
    have heVs_inj : Injective eV.symm.toAddMonoidHom := eV.symm.injective
    let ι_succ := monomialDefectMap k (V_sub (Order.succ α)).subtype_injective
    let eRange : MonomialDefect k (V_sub (Order.succ α)) ≃* D (Order.succ α) :=
      MulEquiv.ofBijective ι_succ.rangeRestrict
        ⟨fun _ _ h ↦ monomialDefectMap_injective k _ (congrArg Subtype.val h),
          ι_succ.rangeRestrict_surjective⟩
    let eProd : MonomialDefect k (V_sub α × ℚ) ≃* D (Order.succ α) :=
      (MulEquiv.ofBijective (monomialDefectMap k heV_inj)
        ⟨monomialDefectMap_injective k heV_inj, by
          intro y
          refine ⟨monomialDefectMap k heVs_inj y, ?_⟩
          rw [← MonoidHom.comp_apply, ← monomialDefectMap_comp heVs_inj heV_inj]
          obtain ⟨u, rfl⟩ := monomialDefectMk_surjective y
          rw [monomialDefectMap_mk]; congr 1; apply Units.ext
          obtain ⟨a, c, _, huac⟩ :=
            IsFractionRing.div_surjective (A := AddMonoidAlgebra k (V_sub (Order.succ α))) u.1
          change rationalGroupFieldMap k _ u.1 = u.1
          rw [← huac, map_div₀, rationalGroupFieldMap_algebraMap, rationalGroupFieldMap_algebraMap]
          have hcomp_id : eV.toAddMonoidHom.comp eV.symm.toAddMonoidHom = AddMonoidHom.id _ := by
            ext x; exact congrArg Subtype.val (eV.apply_symm_apply x)
          have hmap : ∀ w : AddMonoidAlgebra k (V_sub (Order.succ α)),
              AddMonoidAlgebra.mapDomainRingHom k
                (eV.toAddMonoidHom.comp eV.symm.toAddMonoidHom) w = w := fun w ↦ by
            rw [hcomp_id, AddMonoidAlgebra.mapDomainRingHom_id]; rfl
          rw [hmap a, hmap c]⟩).trans eRange
    have hcomp_inl :
        ((V_sub (Order.succ α)).subtype.comp eV.toAddMonoidHom).comp (AddMonoidHom.inl _ ℚ) =
          (V_sub α).subtype := by
      ext ⟨v, hv⟩; change v + (0 : ℚ) • b i₀ = v; simp
    have heProd_val : ∀ z : MonomialDefect k (V_sub α × ℚ),
        (eProd z).1 = monomialDefectMap k
          (ι := (V_sub (Order.succ α)).subtype.comp eV.toAddMonoidHom)
          ((V_sub (Order.succ α)).subtype_injective.comp heV_inj) z := fun z ↦ by
      change ι_succ (monomialDefectMap k heV_inj z) = _
      rw [← MonoidHom.comp_apply,
        ← monomialDefectMap_comp heV_inj (V_sub (Order.succ α)).subtype_injective]
    have hmap :
        ((monomialDefectMap k (inl_injective (A := V_sub α) (B := ℚ))).range).map
          eProd.toMonoidHom = (D α).subgroupOf (D (Order.succ α)) := by
      ext y; simp only [Subgroup.mem_map, MonoidHom.mem_range, Subgroup.mem_subgroupOf]
      constructor
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        change (eProd (monomialDefectMap k (inl_injective (A := V_sub α) (B := ℚ)) z)).1
          ∈ D α
        rw [heProd_val, ← MonoidHom.comp_apply,
          ← monomialDefectMap_comp (inl_injective (A := V_sub α) (B := ℚ))
            ((V_sub (Order.succ α)).subtype_injective.comp heV_inj)]
        refine ⟨z, ?_⟩
        have heq : monomialDefectMap k
            (ι := ((V_sub (Order.succ α)).subtype.comp eV.toAddMonoidHom).comp
              (AddMonoidHom.inl (V_sub α) ℚ))
            (((V_sub (Order.succ α)).subtype_injective.comp heV_inj).comp
              (inl_injective (A := V_sub α) (B := ℚ))) z =
            monomialDefectMap k (V_sub α).subtype_injective z := by
          obtain ⟨u, rfl⟩ := monomialDefectMk_surjective z
          simp only [monomialDefectMap_mk]; congr 1; apply Units.ext
          obtain ⟨a, c, _, huac⟩ := IsFractionRing.div_surjective (A :=
            AddMonoidAlgebra k (V_sub α)) u.1
          change rationalGroupFieldMap k _ u.1 = rationalGroupFieldMap k _ u.1
          rw [← huac]; simp only [map_div₀, rationalGroupFieldMap_algebraMap, hcomp_inl]
        exact heq.symm
      · rintro ⟨z, hz⟩
        refine ⟨monomialDefectMap k (inl_injective (A := V_sub α) (B := ℚ)) z,
          ⟨z, rfl⟩, ?_⟩
        apply Subtype.ext
        change (eProd (monomialDefectMap k _ z)).1 = y.1
        rw [heProd_val, ← MonoidHom.comp_apply,
          ← monomialDefectMap_comp (inl_injective (A := V_sub α) (B := ℚ))
            ((V_sub (Order.succ α)).subtype_injective.comp heV_inj), ← hz]
        obtain ⟨u, rfl⟩ := monomialDefectMk_surjective z
        simp only [monomialDefectMap_mk]; congr 1; apply Units.ext
        obtain ⟨a, c, _, huac⟩ := IsFractionRing.div_surjective (A :=
          AddMonoidAlgebra k (V_sub α)) u.1
        change rationalGroupFieldMap k _ u.1 = rationalGroupFieldMap k _ u.1
        rw [← huac]; simp only [map_div₀, rationalGroupFieldMap_algebraMap, hcomp_inl]
    let eQ := QuotientGroup.congr _ _ eProd hmap
    exact Module.Free.of_equiv' (moduleFree_monomialDefect_prod_rat_quotient k (H := V_sub α))
      (MulEquiv.toAdditive eQ).toIntLinearEquiv
  exact moduleFree_additive_of_continuous_chain κ D h0 hκ hmono hlim hfree

/-- **Theorem 4.5 (`thm:defect-free`, Defect freeness)**:
Let `k` be a field of characteristic zero and let `G` be any torsion-free abelian group.
Then the monomial defect group `Δ_k(G)` is free abelian. -/
theorem monomialDefect_free (k : Type u) (G : Type v) [Field k] [CharZero k]
    [AddCommGroup G] [IsAddTorsionFree G] :
    Module.Free ℤ (Additive (MonomialDefect k G)) := by
  have : IsAddTorsionFree (ℚ ⊗[ℤ] G) := isAddTorsionFree_of_module_rat
  let ι : G →+ (ℚ ⊗[ℤ] G) :=
    { toFun := fun g ↦ (1 : ℚ) ⊗ₜ[ℤ] g
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [TensorProduct.tmul_add] }
  have hι : Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    obtain ⟨n, hn, hng⟩ := (one_tmul_eq_zero_iff_exists_pos_nsmul_eq_zero g).mp hg
    exact IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute hn.ne' (AddCommute.all g 0)
      (by simpa using hng)
  have : Module.Free ℤ (Additive (MonomialDefect k (ℚ ⊗[ℤ] G))) :=
    monomialDefect_divisible_free k (ℚ ⊗[ℤ] G)
  exact moduleFree_additive_of_injective (monomialDefectMap_injective k hι)

end MainDefectFreeness

end Papers.arxiv_2608_10381
