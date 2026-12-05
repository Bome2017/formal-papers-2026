module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, "Cyclic-by-abelian
   counterexamples to the second and third Zassenhaus conjectures", arXiv:2608.03254v1,
   https://arxiv.org/abs/2608.03254v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03254.DoublePullback

import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Boundary Quotients and Chinese-Remainder Splitting of `Ω` for Verbeken's Construction

This module formalizes Part 4 of `\label{lem:globalpullback}`, the boundary quotients
`\eqref{eq:boundaryquotients}`, and the Chinese-remainder splitting
`Ω ≃+* (Λ₃ / 5Λ₃) × (Λ₅ / 3Λ₅)` (`\eqref{eq:Omega-splitting}`) from Section 4 of Brecht F.
Verbeken's paper (`arXiv:2608.03254v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.03254».idealK3`, `Papers.«arxiv-2608.03254».idealK5`,
  `Papers.«arxiv-2608.03254».Lambda3Mod5`, `Papers.«arxiv-2608.03254».Lambda5Mod3`.
- `Papers.«arxiv-2608.03254».lambda3ToMod5`, `Papers.«arxiv-2608.03254».lambda5ToMod3`,
  `Papers.«arxiv-2608.03254».toLambda3Mod5`, `Papers.«arxiv-2608.03254».toLambda5Mod3`,
  `Papers.«arxiv-2608.03254».ker_toLambda3Mod5`, `Papers.«arxiv-2608.03254».ker_toLambda5Mod3`,
  `Papers.«arxiv-2608.03254».lambda3Mod5Equiv`, `Papers.«arxiv-2608.03254».lambda5Mod3Equiv`.
- `Papers.«arxiv-2608.03254».idealI_sup_idealJ_le_idealK3`,
  `Papers.«arxiv-2608.03254».idealI_sup_idealJ_le_idealK5`,
  `Papers.«arxiv-2608.03254».omegaToLambda3Mod5`,
  `Papers.«arxiv-2608.03254».omegaToLambda5Mod3`.
- `Papers.«arxiv-2608.03254».fifteen_eq_zero_in_omega`,
  `Papers.«arxiv-2608.03254».six_mul_idealK3_eq_zero`,
  `Papers.«arxiv-2608.03254».ten_mul_idealK5_eq_zero`,
  `Papers.«arxiv-2608.03254».omegaSplittingEquiv`.

## Source correspondence (`arXiv:2608.03254v1`)

- `\label{lem:globalpullback}` (Part 4), `\eqref{eq:boundaryquotients}`,
  `\eqref{eq:Omega-splitting}`: `idealK3`, `idealK5`, `Lambda3Mod5`, `Lambda5Mod3`,
  `lambda3Mod5Equiv`, `lambda5Mod3Equiv`, `omegaToLambda3Mod5`, `omegaToLambda5Mod3`,
  `fifteen_eq_zero_in_omega`, `six_mul_idealK3_eq_zero`, `ten_mul_idealK5_eq_zero`,
  `omegaSplittingEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03254

/-! ### 1. Boundary Ideals `K₃`, `K₅` and Quotients (`\eqref{eq:boundaryquotients}`) -/

/-- Boundary kernel ideal `K₃ = I_M ⊔ (N̂) ⊔ (5)` in `ℤ[G_r]`. -/
noncomputable def idealK3 (r : ℕ) : Ideal (IntG r) :=
  idealIM r ⊔ Ideal.span {MonoidAlgebra.subgroupNorm ℤ (nSubgroup r)} ⊔ Ideal.span {(5 : IntG r)}

theorem idealK3_def (r : ℕ) :
    idealK3 r =
      idealIM r ⊔ Ideal.span {MonoidAlgebra.subgroupNorm ℤ (nSubgroup r)} ⊔
        Ideal.span {(5 : IntG r)} := by rfl

/-- `idealK3 r` is a two-sided ideal of `ℤ[G_r]`. -/
instance instIsTwoSidedIdealK3 (r : ℕ) : (idealK3 r).IsTwoSided := by
  have _ : (Ideal.span {(5 : IntG r)}).IsTwoSided :=
    Ideal.isTwoSided_span_of_subset_center (Set.singleton_subset_iff.mpr (natCast_mem_center _ 5))
  rw [idealK3_def]; infer_instance

/-- Boundary kernel ideal `K₅ = I_N ⊔ (M̂) ⊔ (3)` in `ℤ[G_r]`. -/
noncomputable def idealK5 (r : ℕ) : Ideal (IntG r) :=
  idealIN r ⊔ Ideal.span {MonoidAlgebra.subgroupNorm ℤ (mSubgroup r)} ⊔ Ideal.span {(3 : IntG r)}

theorem idealK5_def (r : ℕ) :
    idealK5 r =
      idealIN r ⊔ Ideal.span {MonoidAlgebra.subgroupNorm ℤ (mSubgroup r)} ⊔
        Ideal.span {(3 : IntG r)} := by rfl

/-- `idealK5 r` is a two-sided ideal of `ℤ[G_r]`. -/
instance instIsTwoSidedIdealK5 (r : ℕ) : (idealK5 r).IsTwoSided := by
  have _ : (Ideal.span {(3 : IntG r)}).IsTwoSided :=
    Ideal.isTwoSided_span_of_subset_center (Set.singleton_subset_iff.mpr (natCast_mem_center _ 3))
  rw [idealK5_def]; infer_instance

/-- `Ideal.span {(5 : Lambda3Ring r)}` is a two-sided ideal of `Lambda3Ring r`. -/
instance instIsTwoSidedSpanFiveLambda3 (r : ℕ) :
    (Ideal.span {(5 : Lambda3Ring r)}).IsTwoSided :=
  Ideal.isTwoSided_span_of_subset_center (Set.singleton_subset_iff.mpr (natCast_mem_center _ 5))

/-- `Ideal.span {(3 : Lambda5Ring r)}` is a two-sided ideal of `Lambda5Ring r`. -/
instance instIsTwoSidedSpanThreeLambda5 (r : ℕ) :
    (Ideal.span {(3 : Lambda5Ring r)}).IsTwoSided :=
  Ideal.isTwoSided_span_of_subset_center (Set.singleton_subset_iff.mpr (natCast_mem_center _ 3))

/-- Boundary factor ring `Λ₃ / 5Λ₃`. -/
abbrev Lambda3Mod5 (r : ℕ) : Type :=
  Lambda3Ring r ⧸ Ideal.span {(5 : Lambda3Ring r)}

/-- Boundary factor ring `Λ₅ / 3Λ₅`. -/
abbrev Lambda5Mod3 (r : ℕ) : Type :=
  Lambda5Ring r ⧸ Ideal.span {(3 : Lambda5Ring r)}

/-- Canonical quotient homomorphism `Λ₃ →+* Λ₃ / 5Λ₃`. -/
noncomputable def lambda3ToMod5 (r : ℕ) : Lambda3Ring r →+* Lambda3Mod5 r :=
  Ideal.Quotient.mk (Ideal.span {(5 : Lambda3Ring r)})

theorem lambda3ToMod5_def (r : ℕ) :
    lambda3ToMod5 r = Ideal.Quotient.mk (Ideal.span {(5 : Lambda3Ring r)}) := by rfl

theorem lambda3ToMod5_surjective (r : ℕ) :
    Function.Surjective (lambda3ToMod5 r) :=
  Ideal.Quotient.mk_surjective

/-- Canonical quotient homomorphism `Λ₅ →+* Λ₅ / 3Λ₅`. -/
noncomputable def lambda5ToMod3 (r : ℕ) : Lambda5Ring r →+* Lambda5Mod3 r :=
  Ideal.Quotient.mk (Ideal.span {(3 : Lambda5Ring r)})

theorem lambda5ToMod3_def (r : ℕ) :
    lambda5ToMod3 r = Ideal.Quotient.mk (Ideal.span {(3 : Lambda5Ring r)}) := by rfl

theorem lambda5ToMod3_surjective (r : ℕ) :
    Function.Surjective (lambda5ToMod3 r) :=
  Ideal.Quotient.mk_surjective

/-- Canonical projection `ℤ[G_r] →+* Λ₃ / 5Λ₃`. -/
noncomputable def toLambda3Mod5 (r : ℕ) : IntG r →+* Lambda3Mod5 r :=
  (lambda3ToMod5 r).comp
    ((Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.subgroupNorm ℤ (g3NSubgroup r)})).comp
      (MonoidAlgebra.mapDomainRingHom ℤ (toG3Hom r)))

theorem toLambda3Mod5_def (r : ℕ) :
    toLambda3Mod5 r =
      (lambda3ToMod5 r).comp
        ((Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.subgroupNorm ℤ (g3NSubgroup r)})).comp
          (MonoidAlgebra.mapDomainRingHom ℤ (toG3Hom r))) := by rfl

theorem toLambda3Mod5_surjective (r : ℕ) :
    Function.Surjective (toLambda3Mod5 r) :=
  (lambda3ToMod5_surjective r).comp
    (Ideal.Quotient.mk_surjective.comp
      (mapDomainRingHom_surjective_of_surjective (toG3Hom r) (toG3Hom_surjective r)))

/-- Canonical projection `ℤ[G_r] →+* Λ₅ / 3Λ₅`. -/
noncomputable def toLambda5Mod3 (r : ℕ) : IntG r →+* Lambda5Mod3 r :=
  (lambda5ToMod3 r).comp
    ((Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.subgroupNorm ℤ (g5MSubgroup r)})).comp
      (MonoidAlgebra.mapDomainRingHom ℤ (toG5Hom r)))

theorem toLambda5Mod3_def (r : ℕ) :
    toLambda5Mod3 r =
      (lambda5ToMod3 r).comp
        ((Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.subgroupNorm ℤ (g5MSubgroup r)})).comp
          (MonoidAlgebra.mapDomainRingHom ℤ (toG5Hom r))) := by rfl

theorem toLambda5Mod3_surjective (r : ℕ) :
    Function.Surjective (toLambda5Mod3 r) :=
  (lambda5ToMod3_surjective r).comp
    (Ideal.Quotient.mk_surjective.comp
      (mapDomainRingHom_surjective_of_surjective (toG5Hom r) (toG5Hom_surjective r)))

private def nSubgroupToG3NSubgroupEquiv (r : ℕ) : nSubgroup r ≃ g3NSubgroup r where
  toFun x := ⟨toG3Hom r x.1, map_toG3Hom_nSubgroup r ▸ Subgroup.mem_map_of_mem _ x.2⟩
  invFun y := ⟨⟨(1, y.1.left.1, 1), 1⟩, by simp⟩
  left_inv x := Subtype.ext <| by
    obtain ⟨h1, h2, h3⟩ := (mem_nSubgroup_iff r x.1).mp x.2
    ext <;> simp [h1, h2, h3]
  right_inv y := Subtype.ext <| by
    obtain ⟨h1, h2⟩ := (mem_g3NSubgroup_iff r y.1).mp y.2
    ext <;> simp [h1, h2]

private def mSubgroupToG5MSubgroupEquiv (r : ℕ) : mSubgroup r ≃ g5MSubgroup r where
  toFun x := ⟨toG5Hom r x.1, map_toG5Hom_mSubgroup r ▸ Subgroup.mem_map_of_mem _ x.2⟩
  invFun y := ⟨⟨(y.1.left.1, 1, 1), 1⟩, by simp⟩
  left_inv x := Subtype.ext <| by
    obtain ⟨h1, h2, h3⟩ := (mem_mSubgroup_iff r x.1).mp x.2
    ext <;> simp [h1, h2, h3]
  right_inv y := Subtype.ext <| by
    obtain ⟨h1, h2⟩ := (mem_g5MSubgroup_iff r y.1).mp y.2
    ext <;> simp [h1, h2]

private lemma mapDomainRingHom_toG3Hom_subgroupNorm_n (r : ℕ) :
    MonoidAlgebra.mapDomainRingHom ℤ (toG3Hom r)
        (MonoidAlgebra.subgroupNorm ℤ (nSubgroup r)) =
      MonoidAlgebra.subgroupNorm ℤ (g3NSubgroup r) := by
  rw [MonoidAlgebra.subgroupNorm_def, MonoidAlgebra.subgroupNorm_def, map_sum]
  exact Fintype.sum_equiv (nSubgroupToG3NSubgroupEquiv r) _ _ fun x ↦ by
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]; rfl

private lemma mapDomainRingHom_toG5Hom_subgroupNorm_m (r : ℕ) :
    MonoidAlgebra.mapDomainRingHom ℤ (toG5Hom r)
        (MonoidAlgebra.subgroupNorm ℤ (mSubgroup r)) =
      MonoidAlgebra.subgroupNorm ℤ (g5MSubgroup r) := by
  rw [MonoidAlgebra.subgroupNorm_def, MonoidAlgebra.subgroupNorm_def, map_sum]
  exact Fintype.sum_equiv (mSubgroupToG5MSubgroupEquiv r) _ _ fun x ↦ by
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]; rfl

/-- `ker (toLambda3Mod5 r) = idealK3 r`. -/
theorem ker_toLambda3Mod5 (r : ℕ) :
    RingHom.ker (toLambda3Mod5 r) = idealK3 r := by
  apply le_antisymm
  · intro a ha
    rw [RingHom.mem_ker, toLambda3Mod5_def, RingHom.comp_apply, RingHom.comp_apply,
      lambda3ToMod5_def, Ideal.Quotient.eq_zero_iff_mem] at ha
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp ha
    obtain ⟨b0, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨b1, rfl⟩ :=
      mapDomainRingHom_surjective_of_surjective (toG3Hom r) (toG3Hom_surjective r) b0
    have ha1 : Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.subgroupNorm ℤ (g3NSubgroup r)})
        (MonoidAlgebra.mapDomainRingHom ℤ (toG3Hom r) (a - b1 * 5)) = 0 := by
      rw [map_sub, map_mul, map_ofNat, map_sub, map_mul, map_ofNat, hb, sub_self]
    rw [Ideal.Quotient.eq_zero_iff_mem] at ha1
    obtain ⟨c0, hc0⟩ := Ideal.mem_span_singleton'.mp ha1
    obtain ⟨c1, rfl⟩ :=
      mapDomainRingHom_surjective_of_surjective (toG3Hom r) (toG3Hom_surjective r) c0
    have ha2 : a - b1 * 5 - c1 * MonoidAlgebra.subgroupNorm ℤ (nSubgroup r) ∈ idealIM r := by
      rw [idealIM_eq_ker, RingHom.mem_ker, map_sub, map_mul,
        mapDomainRingHom_toG3Hom_subgroupNorm_n, hc0, sub_self]
    have hmem : a - b1 * 5 ∈
        idealIM r ⊔ Ideal.span {MonoidAlgebra.subgroupNorm ℤ (nSubgroup r)} := by
      have hsum := Submodule.add_mem_sup ha2
        (Ideal.mem_span_singleton'.mpr ⟨c1, rfl⟩ :
          c1 * MonoidAlgebra.subgroupNorm ℤ (nSubgroup r) ∈
            Ideal.span {MonoidAlgebra.subgroupNorm ℤ (nSubgroup r)})
      rwa [sub_add_cancel] at hsum
    have hsum2 := Submodule.add_mem_sup hmem
      (Ideal.mem_span_singleton'.mpr ⟨b1, rfl⟩ : b1 * 5 ∈ Ideal.span {(5 : IntG r)})
    rwa [sub_add_cancel, ← idealK3_def] at hsum2
  · rw [idealK3_def]
    refine sup_le (sup_le ?_ ?_) ?_
    · rw [idealIM_eq_ker]
      intro a ha
      rw [RingHom.mem_ker, toLambda3Mod5_def, RingHom.comp_apply, RingHom.comp_apply,
        RingHom.mem_ker.mp ha, map_zero, map_zero]
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, toLambda3Mod5_def, RingHom.comp_apply,
        RingHom.comp_apply, mapDomainRingHom_toG3Hom_subgroupNorm_n,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, toLambda3Mod5_def, RingHom.comp_apply,
        RingHom.comp_apply, map_ofNat, map_ofNat, lambda3ToMod5_def,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]

/-- `ker (toLambda5Mod3 r) = idealK5 r`. -/
theorem ker_toLambda5Mod3 (r : ℕ) :
    RingHom.ker (toLambda5Mod3 r) = idealK5 r := by
  apply le_antisymm
  · intro a ha
    rw [RingHom.mem_ker, toLambda5Mod3_def, RingHom.comp_apply, RingHom.comp_apply,
      lambda5ToMod3_def, Ideal.Quotient.eq_zero_iff_mem] at ha
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp ha
    obtain ⟨b0, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨b1, rfl⟩ :=
      mapDomainRingHom_surjective_of_surjective (toG5Hom r) (toG5Hom_surjective r) b0
    have ha1 : Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.subgroupNorm ℤ (g5MSubgroup r)})
        (MonoidAlgebra.mapDomainRingHom ℤ (toG5Hom r) (a - b1 * 3)) = 0 := by
      rw [map_sub, map_mul, map_ofNat, map_sub, map_mul, map_ofNat, hb, sub_self]
    rw [Ideal.Quotient.eq_zero_iff_mem] at ha1
    obtain ⟨c0, hc0⟩ := Ideal.mem_span_singleton'.mp ha1
    obtain ⟨c1, rfl⟩ :=
      mapDomainRingHom_surjective_of_surjective (toG5Hom r) (toG5Hom_surjective r) c0
    have ha2 : a - b1 * 3 - c1 * MonoidAlgebra.subgroupNorm ℤ (mSubgroup r) ∈ idealIN r := by
      rw [idealIN_eq_ker, RingHom.mem_ker, map_sub, map_mul,
        mapDomainRingHom_toG5Hom_subgroupNorm_m, hc0, sub_self]
    have hmem : a - b1 * 3 ∈
        idealIN r ⊔ Ideal.span {MonoidAlgebra.subgroupNorm ℤ (mSubgroup r)} := by
      have hsum := Submodule.add_mem_sup ha2
        (Ideal.mem_span_singleton'.mpr ⟨c1, rfl⟩ :
          c1 * MonoidAlgebra.subgroupNorm ℤ (mSubgroup r) ∈
            Ideal.span {MonoidAlgebra.subgroupNorm ℤ (mSubgroup r)})
      rwa [sub_add_cancel] at hsum
    have hsum2 := Submodule.add_mem_sup hmem
      (Ideal.mem_span_singleton'.mpr ⟨b1, rfl⟩ : b1 * 3 ∈ Ideal.span {(3 : IntG r)})
    rwa [sub_add_cancel, ← idealK5_def] at hsum2
  · rw [idealK5_def]
    refine sup_le (sup_le ?_ ?_) ?_
    · rw [idealIN_eq_ker]
      intro a ha
      rw [RingHom.mem_ker, toLambda5Mod3_def, RingHom.comp_apply, RingHom.comp_apply,
        RingHom.mem_ker.mp ha, map_zero, map_zero]
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, toLambda5Mod3_def, RingHom.comp_apply,
        RingHom.comp_apply, mapDomainRingHom_toG5Hom_subgroupNorm_m,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, toLambda5Mod3_def, RingHom.comp_apply,
        RingHom.comp_apply, map_ofNat, map_ofNat, lambda5ToMod3_def,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]

/-- Canonical isomorphism `Λ₃ / 5Λ₃ ≃+* ℤ[G_r] ⧸ K₃`. -/
noncomputable def lambda3Mod5Equiv (r : ℕ) :
    Lambda3Mod5 r ≃+* (IntG r ⧸ idealK3 r) :=
  (RingHom.quotientKerEquivOfSurjective (toLambda3Mod5_surjective r)).symm.trans
    (Ideal.quotEquivOfEq (ker_toLambda3Mod5 r))

@[simp, grind =] theorem lambda3Mod5Equiv_toLambda3Mod5 (r : ℕ) (a : IntG r) :
    lambda3Mod5Equiv r (toLambda3Mod5 r a) = Ideal.Quotient.mk (idealK3 r) a := by
  rw [lambda3Mod5Equiv, RingEquiv.trans_apply, RingHom.quotientKerEquivOfSurjective_symm_apply,
    Ideal.quotEquivOfEq_mk]

@[simp, grind =] theorem lambda3Mod5Equiv_symm_mk (r : ℕ) (a : IntG r) :
    (lambda3Mod5Equiv r).symm (Ideal.Quotient.mk (idealK3 r) a) = toLambda3Mod5 r a := by
  rw [← lambda3Mod5Equiv_toLambda3Mod5, RingEquiv.symm_apply_apply]

/-- Canonical isomorphism `Λ₅ / 3Λ₅ ≃+* ℤ[G_r] ⧸ K₅`. -/
noncomputable def lambda5Mod3Equiv (r : ℕ) :
    Lambda5Mod3 r ≃+* (IntG r ⧸ idealK5 r) :=
  (RingHom.quotientKerEquivOfSurjective (toLambda5Mod3_surjective r)).symm.trans
    (Ideal.quotEquivOfEq (ker_toLambda5Mod3 r))

@[simp, grind =] theorem lambda5Mod3Equiv_toLambda5Mod3 (r : ℕ) (a : IntG r) :
    lambda5Mod3Equiv r (toLambda5Mod3 r a) = Ideal.Quotient.mk (idealK5 r) a := by
  rw [lambda5Mod3Equiv, RingEquiv.trans_apply, RingHom.quotientKerEquivOfSurjective_symm_apply,
    Ideal.quotEquivOfEq_mk]

@[simp, grind =] theorem lambda5Mod3Equiv_symm_mk (r : ℕ) (a : IntG r) :
    (lambda5Mod3Equiv r).symm (Ideal.Quotient.mk (idealK5 r) a) = toLambda5Mod3 r a := by
  rw [← lambda5Mod3Equiv_toLambda5Mod3, RingEquiv.symm_apply_apply]

/-! ### 2. Part 4 of `\label{lem:globalpullback}` and Splitting `\eqref{eq:Omega-splitting}` -/

/-- Inclusion `I ⊔ J ≤ K₃` in `ℤ[G_r]`. -/
theorem idealI_sup_idealJ_le_idealK3 (r : ℕ) : idealI r ⊔ idealJ r ≤ idealK3 r := by
  refine sup_le ?_ ?_
  · rw [idealI_def, idealK3_def]
    exact Ideal.mul_le_left.trans (le_sup_left.trans le_sup_left)
  · rw [idealJ_def, Ideal.span_le]
    rintro x (rfl | rfl)
    · rw [← sub_add_cancel (MonoidAlgebra.subgroupNorm ℤ (mSubgroup r)) (5 : IntG r),
        idealK3_def]
      exact Ideal.add_mem _
        (Ideal.mem_sup_left (Ideal.mem_sup_left (subgroupNorm_m_sub_five_mem_idealIM r)))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    · rw [idealK3_def]
      exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))

/-- Inclusion `I ⊔ J ≤ K₅` in `ℤ[G_r]`. -/
theorem idealI_sup_idealJ_le_idealK5 (r : ℕ) : idealI r ⊔ idealJ r ≤ idealK5 r := by
  refine sup_le ?_ ?_
  · rw [idealI_def, idealK5_def]
    exact Ideal.mul_le_right.trans (le_sup_left.trans le_sup_left)
  · rw [idealJ_def, Ideal.span_le]
    rintro x (rfl | rfl)
    · rw [idealK5_def]
      exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    · rw [← sub_add_cancel (MonoidAlgebra.subgroupNorm ℤ (nSubgroup r)) (3 : IntG r),
        idealK5_def]
      exact Ideal.add_mem _
        (Ideal.mem_sup_left (Ideal.mem_sup_left (subgroupNorm_n_sub_three_mem_idealIN r)))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))

/-- Canonical quotient homomorphism `Ω →+* Λ₃ / 5Λ₃`. -/
noncomputable def omegaToLambda3Mod5 (r : ℕ) : OmegaRing r →+* Lambda3Mod5 r :=
  Ideal.Quotient.lift (idealI r ⊔ idealJ r) (toLambda3Mod5 r) fun _ ha ↦
    RingHom.mem_ker.mp (ker_toLambda3Mod5 r ▸ idealI_sup_idealJ_le_idealK3 r ha)

theorem omegaToLambda3Mod5_def (r : ℕ) :
    omegaToLambda3Mod5 r =
      Ideal.Quotient.lift (idealI r ⊔ idealJ r) (toLambda3Mod5 r) (fun _ ha ↦
        RingHom.mem_ker.mp (ker_toLambda3Mod5 r ▸ idealI_sup_idealJ_le_idealK3 r ha)) := by rfl

@[simp, grind =] theorem omegaToLambda3Mod5_mk (r : ℕ) (a : IntG r) :
    omegaToLambda3Mod5 r (Ideal.Quotient.mk (idealI r ⊔ idealJ r) a) = toLambda3Mod5 r a := by
  rfl

/-- Canonical quotient homomorphism `Ω →+* Λ₅ / 3Λ₅`. -/
noncomputable def omegaToLambda5Mod3 (r : ℕ) : OmegaRing r →+* Lambda5Mod3 r :=
  Ideal.Quotient.lift (idealI r ⊔ idealJ r) (toLambda5Mod3 r) fun _ ha ↦
    RingHom.mem_ker.mp (ker_toLambda5Mod3 r ▸ idealI_sup_idealJ_le_idealK5 r ha)

theorem omegaToLambda5Mod3_def (r : ℕ) :
    omegaToLambda5Mod3 r =
      Ideal.Quotient.lift (idealI r ⊔ idealJ r) (toLambda5Mod3 r) (fun _ ha ↦
        RingHom.mem_ker.mp (ker_toLambda5Mod3 r ▸ idealI_sup_idealJ_le_idealK5 r ha)) := by rfl

@[simp, grind =] theorem omegaToLambda5Mod3_mk (r : ℕ) (a : IntG r) :
    omegaToLambda5Mod3 r (Ideal.Quotient.mk (idealI r ⊔ idealJ r) a) = toLambda5Mod3 r a := by
  rfl

private lemma ofNat_mul_comm {R : Type*} [Ring R] (n : ℕ) [n.AtLeastTwo] (x : R) :
    (OfNat.ofNat n : R) * x = x * (OfNat.ofNat n : R) :=
  (Commute.ofNat_left n x).eq

private lemma three_mul_mem_idealI_sup_idealJ_of_mem_idealIM {r : ℕ} {x : IntG r}
    (hx : x ∈ idealIM r) : (3 : IntG r) * x ∈ idealI r ⊔ idealJ r := by
  have h1 : x * (MonoidAlgebra.subgroupNorm ℤ (nSubgroup r) - (3 : IntG r)) ∈ idealI r := by
    rw [idealI_def]
    exact Ideal.mul_mem_mul hx (subgroupNorm_n_sub_three_mem_idealIN r)
  have h2 : x * MonoidAlgebra.subgroupNorm ℤ (nSubgroup r) ∈ idealJ r := by
    rw [idealJ_def]
    exact Ideal.mul_mem_left _ x (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have heq : (3 : IntG r) * x =
      x * MonoidAlgebra.subgroupNorm ℤ (nSubgroup r) -
        x * (MonoidAlgebra.subgroupNorm ℤ (nSubgroup r) - (3 : IntG r)) := by
    rw [mul_sub, sub_sub_cancel, ofNat_mul_comm 3 x]
  rw [heq]
  exact Ideal.sub_mem _ (Ideal.mem_sup_right h2) (Ideal.mem_sup_left h1)

private lemma five_mul_mem_idealI_sup_idealJ_of_mem_idealIN {r : ℕ} {y : IntG r}
    (hy : y ∈ idealIN r) : (5 : IntG r) * y ∈ idealI r ⊔ idealJ r := by
  have h1 : (MonoidAlgebra.subgroupNorm ℤ (mSubgroup r) - (5 : IntG r)) * y ∈ idealI r := by
    rw [idealI_def]
    exact Ideal.mul_mem_mul (subgroupNorm_m_sub_five_mem_idealIM r) hy
  have h2 : MonoidAlgebra.subgroupNorm ℤ (mSubgroup r) * y ∈ idealJ r := by
    have hmem : MonoidAlgebra.subgroupNorm ℤ (mSubgroup r) ∈ idealJ r := by
      rw [idealJ_def]
      exact Ideal.subset_span (Set.mem_insert _ _)
    exact (idealJ r).mul_mem_right y hmem
  have heq : (5 : IntG r) * y =
      MonoidAlgebra.subgroupNorm ℤ (mSubgroup r) * y -
        (MonoidAlgebra.subgroupNorm ℤ (mSubgroup r) - (5 : IntG r)) * y := by
    rw [sub_mul, sub_sub_cancel]
  rw [heq]
  exact Ideal.sub_mem _ (Ideal.mem_sup_right h2) (Ideal.mem_sup_left h1)

/-- In `Ω = ℤ[G_r] ⧸ (I ⊔ J)`, `15 = 0`. -/
@[simp] theorem fifteen_eq_zero_in_omega (r : ℕ) : (15 : OmegaRing r) = 0 := by
  change Ideal.Quotient.mk (idealI r ⊔ idealJ r) (15 : IntG r) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have h1 : (3 : IntG r) * (MonoidAlgebra.subgroupNorm ℤ (mSubgroup r) - 5) ∈
      idealI r ⊔ idealJ r :=
    three_mul_mem_idealI_sup_idealJ_of_mem_idealIM (subgroupNorm_m_sub_five_mem_idealIM r)
  have h2 : (3 : IntG r) * MonoidAlgebra.subgroupNorm ℤ (mSubgroup r) ∈ idealI r ⊔ idealJ r := by
    rw [idealJ_def]
    exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
  have h15 : (15 : IntG r) =
      (3 : IntG r) * MonoidAlgebra.subgroupNorm ℤ (mSubgroup r) -
        (3 : IntG r) * (MonoidAlgebra.subgroupNorm ℤ (mSubgroup r) - 5) := by
    rw [mul_sub, sub_sub_cancel]; norm_num
  rw [h15]
  exact Ideal.sub_mem _ h2 h1

/-- In `Ω`, `6 * K₃ = 0`. -/
theorem six_mul_idealK3_eq_zero (r : ℕ) {k : IntG r} (hk : k ∈ idealK3 r) :
    (6 : OmegaRing r) * Ideal.Quotient.mk (idealI r ⊔ idealJ r) k = 0 := by
  change Ideal.Quotient.mk (idealI r ⊔ idealJ r) ((6 : IntG r) * k) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  rw [idealK3_def] at hk
  rcases Submodule.mem_sup.mp hk with ⟨u, hu, v, hv5, rfl⟩
  rw [mul_add]
  refine Ideal.add_mem _ ?_ ?_
  · rcases Submodule.mem_sup.mp hu with ⟨uM, huM, uN, huN, rfl⟩
    rw [mul_add]
    refine Ideal.add_mem _ ?_ ?_
    · rw [show (6 : IntG r) * uM = (2 : IntG r) * ((3 : IntG r) * uM) by
        rw [← mul_assoc]; norm_num]
      exact Ideal.mul_mem_left _ _ (three_mul_mem_idealI_sup_idealJ_of_mem_idealIM huM)
    · obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp huN
      rw [idealJ_def]
      exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))))
  · obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hv5
    have h15 : (15 : IntG r) ∈ idealI r ⊔ idealJ r :=
      Ideal.Quotient.eq_zero_iff_mem.mp (fifteen_eq_zero_in_omega r)
    rw [show (6 : IntG r) * (b * 5) = ((2 : IntG r) * b) * (15 : IntG r) by
      calc (6 : IntG r) * (b * 5)
        _ = (2 : IntG r) * ((3 : IntG r) * (b * 5)) := by
            rw [← mul_assoc (2 : IntG r)]; norm_num
        _ = (2 : IntG r) * ((b * (3 : IntG r)) * 5) := by
            rw [← mul_assoc (3 : IntG r) b 5, ofNat_mul_comm 3 b]
        _ = ((2 : IntG r) * b) * 15 := by rw [mul_assoc b 3 5, ← mul_assoc]; norm_num]
    exact Ideal.mul_mem_left _ _ h15

/-- In `Ω`, `10 * K₅ = 0`. -/
theorem ten_mul_idealK5_eq_zero (r : ℕ) {k : IntG r} (hk : k ∈ idealK5 r) :
    (10 : OmegaRing r) * Ideal.Quotient.mk (idealI r ⊔ idealJ r) k = 0 := by
  change Ideal.Quotient.mk (idealI r ⊔ idealJ r) ((10 : IntG r) * k) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  rw [idealK5_def] at hk
  rcases Submodule.mem_sup.mp hk with ⟨u, hu, v, hv3, rfl⟩
  rw [mul_add]
  refine Ideal.add_mem _ ?_ ?_
  · rcases Submodule.mem_sup.mp hu with ⟨uN, huN, uM, huM, rfl⟩
    rw [mul_add]
    refine Ideal.add_mem _ ?_ ?_
    · rw [show (10 : IntG r) * uN = (2 : IntG r) * ((5 : IntG r) * uN) by
        rw [← mul_assoc]; norm_num]
      exact Ideal.mul_mem_left _ _ (five_mul_mem_idealI_sup_idealJ_of_mem_idealIN huN)
    · obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp huM
      rw [idealJ_def]
      exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))))
  · obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hv3
    have h15 : (15 : IntG r) ∈ idealI r ⊔ idealJ r :=
      Ideal.Quotient.eq_zero_iff_mem.mp (fifteen_eq_zero_in_omega r)
    rw [show (10 : IntG r) * (b * 3) = ((2 : IntG r) * b) * (15 : IntG r) by
      calc (10 : IntG r) * (b * 3)
        _ = (2 : IntG r) * ((5 : IntG r) * (b * 3)) := by
            rw [← mul_assoc (2 : IntG r)]; norm_num
        _ = (2 : IntG r) * ((b * (5 : IntG r)) * 3) := by
            rw [← mul_assoc (5 : IntG r) b 3, ofNat_mul_comm 5 b]
        _ = ((2 : IntG r) * b) * 15 := by rw [mul_assoc b 5 3, ← mul_assoc]; norm_num]
    exact Ideal.mul_mem_left _ _ h15

private lemma crt_six_mul_six {R : Type*} [Ring R] (h15 : (15 : R) = 0) :
    (6 : R) * 6 = 6 := by
  calc (6 : R) * 6 = 2 * 15 + 6 := by norm_num
    _ = 6 := by rw [h15, mul_zero, zero_add]

private lemma crt_ten_mul_ten {R : Type*} [Ring R] (h15 : (15 : R) = 0) :
    (10 : R) * 10 = 10 := by
  calc (10 : R) * 10 = 6 * 15 + 10 := by norm_num
    _ = 10 := by rw [h15, mul_zero, zero_add]

private lemma crt_six_mul_ten {R : Type*} [Ring R] (h15 : (15 : R) = 0) :
    (6 : R) * 10 = 0 := by
  calc (6 : R) * 10 = 4 * 15 := by norm_num
    _ = 0 := by rw [h15, mul_zero]

private lemma crt_ten_mul_six {R : Type*} [Ring R] (h15 : (15 : R) = 0) :
    (10 : R) * 6 = 0 := by
  calc (10 : R) * 6 = 4 * 15 := by norm_num
    _ = 0 := by rw [h15, mul_zero]

private lemma crt_six_add_ten {R : Type*} [Ring R] (h15 : (15 : R) = 0) :
    (6 : R) + 10 = 1 := by
  calc (6 : R) + 10 = 15 + 1 := by norm_num
    _ = 1 := by rw [h15, zero_add]

private noncomputable def crtQuotientProdHom
    {R : Type*} [Ring R] (I₃ I₅ I : Ideal R)
    [I₃.IsTwoSided] [I₅.IsTwoSided] [I.IsTwoSided]
    (h15 : (15 : R ⧸ I) = 0)
    (h6 : ∀ k ∈ I₃, (6 : R ⧸ I) * Ideal.Quotient.mk I k = 0)
    (h10 : ∀ k ∈ I₅, (10 : R ⧸ I) * Ideal.Quotient.mk I k = 0) :
    (R ⧸ I₃) × (R ⧸ I₅) →+* (R ⧸ I) where
  toFun p := Quotient.liftOn₂ p.1 p.2
    (fun a b ↦ (6 : R ⧸ I) * Ideal.Quotient.mk I a +
      (10 : R ⧸ I) * Ideal.Quotient.mk I b)
    (fun a₁ b₁ a₂ b₂ ha hb ↦ by
      have ha' : a₁ - a₂ ∈ I₃ := Ideal.Quotient.eq.mp (Quotient.sound ha)
      have hb' : b₁ - b₂ ∈ I₅ := Ideal.Quotient.eq.mp (Quotient.sound hb)
      have h6eq : (6 : R ⧸ I) * Ideal.Quotient.mk I a₁ =
          (6 : R ⧸ I) * Ideal.Quotient.mk I a₂ := by
        rw [← sub_eq_zero, ← mul_sub, ← map_sub]
        exact h6 _ ha'
      have h10eq : (10 : R ⧸ I) * Ideal.Quotient.mk I b₁ =
          (10 : R ⧸ I) * Ideal.Quotient.mk I b₂ := by
        rw [← sub_eq_zero, ← mul_sub, ← map_sub]
        exact h10 _ hb'
      rw [h6eq, h10eq])
  map_one' := by
    change (6 : R ⧸ I) * Ideal.Quotient.mk I 1 + (10 : R ⧸ I) * Ideal.Quotient.mk I 1 = 1
    rw [map_one, mul_one, mul_one, crt_six_add_ten h15]
  map_zero' := by
    change (6 : R ⧸ I) * Ideal.Quotient.mk I 0 + (10 : R ⧸ I) * Ideal.Quotient.mk I 0 = 0
    simp
  map_add' p q := by
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective p1
    obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective p2
    obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective q1
    obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective q2
    change (6 : R ⧸ I) * Ideal.Quotient.mk I (a₁ + a₂) +
        10 * Ideal.Quotient.mk I (b₁ + b₂) =
      ((6 : R ⧸ I) * Ideal.Quotient.mk I a₁ + 10 * Ideal.Quotient.mk I b₁) +
        ((6 : R ⧸ I) * Ideal.Quotient.mk I a₂ + 10 * Ideal.Quotient.mk I b₂)
    rw [map_add, map_add, mul_add, mul_add]; abel
  map_mul' p q := by
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective p1
    obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective p2
    obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective q1
    obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective q2
    change (6 : R ⧸ I) * Ideal.Quotient.mk I (a₁ * a₂) +
        10 * Ideal.Quotient.mk I (b₁ * b₂) =
      ((6 : R ⧸ I) * Ideal.Quotient.mk I a₁ + 10 * Ideal.Quotient.mk I b₁) *
        ((6 : R ⧸ I) * Ideal.Quotient.mk I a₂ + 10 * Ideal.Quotient.mk I b₂)
    set x₁ := Ideal.Quotient.mk I a₁
    set y₁ := Ideal.Quotient.mk I b₁
    set x₂ := Ideal.Quotient.mk I a₂
    set y₂ := Ideal.Quotient.mk I b₂
    rw [map_mul, map_mul, add_mul, mul_add, mul_add]
    have t1 : (6 * x₁) * (6 * x₂) = 6 * (x₁ * x₂) := by
      rw [mul_assoc 6 x₁, ← mul_assoc x₁ 6 x₂, ← ofNat_mul_comm 6 x₁, mul_assoc 6 x₁ x₂,
        ← mul_assoc 6 6, crt_six_mul_six h15]
    have t2 : (6 * x₁) * (10 * y₂) = 0 := by
      rw [mul_assoc 6 x₁, ← mul_assoc x₁ 10 y₂, ← ofNat_mul_comm 10 x₁, mul_assoc 10 x₁ y₂,
        ← mul_assoc 6 10, crt_six_mul_ten h15, zero_mul]
    have t3 : (10 * y₁) * (6 * x₂) = 0 := by
      rw [mul_assoc 10 y₁, ← mul_assoc y₁ 6 x₂, ← ofNat_mul_comm 6 y₁, mul_assoc 6 y₁ x₂,
        ← mul_assoc 10 6, crt_ten_mul_six h15, zero_mul]
    have t4 : (10 * y₁) * (10 * y₂) = 10 * (y₁ * y₂) := by
      rw [mul_assoc 10 y₁, ← mul_assoc y₁ 10 y₂, ← ofNat_mul_comm 10 y₁, mul_assoc 10 y₁ y₂,
        ← mul_assoc 10 10, crt_ten_mul_ten h15]
    rw [t1, t2, t3, t4, add_zero, zero_add]

@[simp] private lemma crtQuotientProdHom_mk
    {R : Type*} [Ring R] (I₃ I₅ I : Ideal R)
    [I₃.IsTwoSided] [I₅.IsTwoSided] [I.IsTwoSided]
    (h15 : (15 : R ⧸ I) = 0)
    (h6 : ∀ k ∈ I₃, (6 : R ⧸ I) * Ideal.Quotient.mk I k = 0)
    (h10 : ∀ k ∈ I₅, (10 : R ⧸ I) * Ideal.Quotient.mk I k = 0)
    (a b : R) :
    crtQuotientProdHom I₃ I₅ I h15 h6 h10 (Ideal.Quotient.mk I₃ a, Ideal.Quotient.mk I₅ b) =
      (6 : R ⧸ I) * Ideal.Quotient.mk I a + (10 : R ⧸ I) * Ideal.Quotient.mk I b := by
  rfl

private noncomputable def omegaSplitInvAux (r : ℕ) :
    (IntG r ⧸ idealK3 r) × (IntG r ⧸ idealK5 r) →+* OmegaRing r :=
  crtQuotientProdHom (idealK3 r) (idealK5 r) (idealI r ⊔ idealJ r)
    (fifteen_eq_zero_in_omega r)
    (fun _ hk ↦ six_mul_idealK3_eq_zero r hk)
    (fun _ hk ↦ ten_mul_idealK5_eq_zero r hk)

/-- Chinese-remainder splitting `\eqref{eq:Omega-splitting}`:
`Ω ≃+* (Λ₃ / 5Λ₃) × (Λ₅ / 3Λ₅)`. -/
noncomputable def omegaSplittingEquiv (r : ℕ) :
    OmegaRing r ≃+* Lambda3Mod5 r × Lambda5Mod3 r :=
  let fwd : OmegaRing r →+* Lambda3Mod5 r × Lambda5Mod3 r :=
    (omegaToLambda3Mod5 r).prod (omegaToLambda5Mod3 r)
  let inv : Lambda3Mod5 r × Lambda5Mod3 r →+* OmegaRing r :=
    (omegaSplitInvAux r).comp
      (RingHom.prod ((lambda3Mod5Equiv r).toRingHom.comp (RingHom.fst _ _))
        ((lambda5Mod3Equiv r).toRingHom.comp (RingHom.snd _ _)))
  RingEquiv.ofRingHom fwd inv
    (RingHom.ext fun p ↦ by
      rcases p with ⟨p1, p2⟩
      obtain ⟨a, rfl⟩ := toLambda3Mod5_surjective r p1
      obtain ⟨b, rfl⟩ := toLambda5Mod3_surjective r p2
      have hinv : inv (toLambda3Mod5 r a, toLambda5Mod3 r b) =
          (6 : OmegaRing r) * Ideal.Quotient.mk (idealI r ⊔ idealJ r) a +
            (10 : OmegaRing r) * Ideal.Quotient.mk (idealI r ⊔ idealJ r) b := by
        simp only [inv, RingHom.comp_apply, RingHom.prod_apply, RingHom.coe_fst,
          RingHom.coe_snd, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          lambda3Mod5Equiv_toLambda3Mod5, lambda5Mod3Equiv_toLambda5Mod3, omegaSplitInvAux,
          crtQuotientProdHom_mk]
      change fwd (inv (toLambda3Mod5 r a, toLambda5Mod3 r b)) = _
      rw [hinv]
      ext
      · change omegaToLambda3Mod5 r
            ((6 : OmegaRing r) * Ideal.Quotient.mk _ a + 10 * Ideal.Quotient.mk _ b) =
          toLambda3Mod5 r a
        have h5 : (5 : Lambda3Mod5 r) = 0 := by
          change Ideal.Quotient.mk (Ideal.span {(5 : Lambda3Ring r)}) 5 = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
        rw [map_add, map_mul, map_mul, map_ofNat, map_ofNat, omegaToLambda3Mod5_mk,
          omegaToLambda3Mod5_mk, show (6 : Lambda3Mod5 r) = 5 + 1 by norm_num,
          show (10 : Lambda3Mod5 r) = 2 * 5 by norm_num, h5, zero_add, mul_zero, one_mul,
          zero_mul, add_zero]
      · change omegaToLambda5Mod3 r
            ((6 : OmegaRing r) * Ideal.Quotient.mk _ a + 10 * Ideal.Quotient.mk _ b) =
          toLambda5Mod3 r b
        have h3 : (3 : Lambda5Mod3 r) = 0 := by
          change Ideal.Quotient.mk (Ideal.span {(3 : Lambda5Ring r)}) 3 = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
        rw [map_add, map_mul, map_mul, map_ofNat, map_ofNat, omegaToLambda5Mod3_mk,
          omegaToLambda5Mod3_mk, show (6 : Lambda5Mod3 r) = 2 * 3 by norm_num,
          show (10 : Lambda5Mod3 r) = 3 * 3 + 1 by norm_num, h3, mul_zero, zero_mul, zero_add,
          zero_mul, zero_add, one_mul])
    (RingHom.ext fun x ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hfwd : fwd (Ideal.Quotient.mk (idealI r ⊔ idealJ r) a) =
          (toLambda3Mod5 r a, toLambda5Mod3 r a) := rfl
      change inv (fwd (Ideal.Quotient.mk (idealI r ⊔ idealJ r) a)) =
        Ideal.Quotient.mk (idealI r ⊔ idealJ r) a
      rw [hfwd]
      have hinv : inv (toLambda3Mod5 r a, toLambda5Mod3 r a) =
          (6 : OmegaRing r) * Ideal.Quotient.mk (idealI r ⊔ idealJ r) a +
            (10 : OmegaRing r) * Ideal.Quotient.mk (idealI r ⊔ idealJ r) a := by
        simp only [inv, RingHom.comp_apply, RingHom.prod_apply, RingHom.coe_fst,
          RingHom.coe_snd, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          lambda3Mod5Equiv_toLambda3Mod5, lambda5Mod3Equiv_toLambda5Mod3, omegaSplitInvAux,
          crtQuotientProdHom_mk]
      rw [hinv, ← add_mul, crt_six_add_ten (fifteen_eq_zero_in_omega r), one_mul])

@[simp, grind =] theorem omegaSplittingEquiv_fst (r : ℕ) (x : OmegaRing r) :
    (omegaSplittingEquiv r x).1 = omegaToLambda3Mod5 r x := by rfl

@[simp, grind =] theorem omegaSplittingEquiv_snd (r : ℕ) (x : OmegaRing r) :
    (omegaSplittingEquiv r x).2 = omegaToLambda5Mod3 r x := by rfl

@[simp, grind =] theorem omegaSplittingEquiv_symm_mk (r : ℕ) (a b : IntG r) :
    (omegaSplittingEquiv r).symm (toLambda3Mod5 r a, toLambda5Mod3 r b) =
      (6 : OmegaRing r) * Ideal.Quotient.mk (idealI r ⊔ idealJ r) a +
        (10 : OmegaRing r) * Ideal.Quotient.mk (idealI r ⊔ idealJ r) b := by
  rw [omegaSplittingEquiv, RingEquiv.ofRingHom_symm_apply]
  simp only [RingHom.comp_apply, RingHom.prod_apply, RingHom.coe_fst, RingHom.coe_snd,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, lambda3Mod5Equiv_toLambda3Mod5,
    lambda5Mod3Equiv_toLambda5Mod3, omegaSplitInvAux, crtQuotientProdHom_mk]

end Papers.arxiv_2608_03254
