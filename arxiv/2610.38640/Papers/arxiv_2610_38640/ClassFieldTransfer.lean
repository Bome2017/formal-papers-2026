module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Lemmermeyer, "Transfer kernels and
   the Schur multiplier", arXiv:2610.38640v1, https://arxiv.org/abs/2610.38640. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.RestrictedLayerArtin
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Papers.arxiv_2610_38640.HilbertClassFieldBase
public import Papers.arxiv_2610_38640.MainTheorem
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.HilbertTower

import TauCeti.FieldTheory.IntermediateField.Lift
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.GroupTheory.Transfer.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.IdealExtension

/-!
# Class Field Transfer: Artin–Ver Commutativity and Conjecture 1

Formalization of the class-field-theoretic bridge of Franz Lemmermeyer's
*"Transfer kernels and the Schur multiplier"* (`arXiv:2610.38640v1`):

* **Section 1 Artin–Ver commutative square (`artin_ver_commutative_of_unramified`,
  `artin_ver_commutative`, `natCard_ker_extendedHom_eq_natCard_ker_verHom`,
  `natCard_ker_extendedHom_eq_natCard_ker_verHom_field`)**: relates the ideal class extension map
  $\iota_{k \to K} : \mathrm{Cl}(k) \to \mathrm{Cl}(K)$ to the group-theoretic transfer
  $\mathrm{Ver} : G/G' \to H/H'$ for $G = \Gal(K^1/k)$ and $H = \Gal(K^1/K)$ (as well as any
  everywhere-unramified Galois extension $M/k$ containing $k^1$ and $K^1$), deducing
  $|\kappa_{K/k}| = |\ker \mathrm{Ver}|$.
* **Section 3 Number-Field Conjecture 1 (`numberField_conjecture_1`)**: if the Galois group
  $G = \Gal(k^2/k)$ of the second Hilbert class field of $k$ has trivial Schur multiplier, then
  in every unramified quadratic subextension $K \le k^1$, exactly one nontrivial ideal class
  capitulates ($|\kappa_{K/k}| = 2$).

## Source correspondence (`transfer_final.tex`)

* Section 1 (`lines 88–107`): `artin_ver_commutative`,
  `natCard_ker_extendedHom_eq_natCard_ker_verHom`,
  `natCard_ker_extendedHom_eq_natCard_ker_verHom_field`.
* Section 3, Conjecture 1 (`lines 259–265`): `numberField_conjecture_1`,
  `numberField_capitulation_bound`.
-/

public section

namespace Papers.arxiv_2610_38640

open FractionalIdeal IntermediateField IsDedekindDomain NumberField
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

section ArtinVerSquare

variable {k : Type} [Field k] [NumberField k]

private lemma fixedField_commutator_le_restrict
    (M : IntermediateField k (SeparableClosure k)) [NumberField M] [IsGalois k M]
    (hk1M : hilbertClassField k ≤ M)
    (hMfin : ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    (hMinf : IsUnramifiedAtInfinitePlaces k M) :
    fixedField (commutator Gal(M/k)) ≤ IntermediateField.restrict hk1M := by
  set F := fixedField (commutator Gal(M/k))
  have _ : IsGalois k F := ⟨⟩
  have _ : IsAbelianGalois k F := by
    refine { toIsMulCommutative := ⟨⟨fun a b ↦ ?_⟩⟩ }
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective M a
    obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective M b
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement, ← MonoidHom.mem_ker,
      IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top σ) (Subgroup.mem_top τ)
  rw [← IntermediateField.lift_le_lift_iff, IntermediateField.lift_restrict]
  have _ : FiniteDimensional k ↥(IntermediateField.lift F) :=
    Module.Finite.equiv (IntermediateField.liftAlgEquiv F).toLinearEquiv
  have _ : NumberField ↥(IntermediateField.lift F) := .of_module_finite k _
  have _ : IsAbelianGalois k ↥(IntermediateField.lift F) :=
    IsAbelianGalois.of_algHom (IntermediateField.liftAlgEquiv F).symm.toAlgHom
  let _ : Algebra ↥(IntermediateField.lift F) M :=
    (IntermediateField.inclusion (IntermediateField.lift_le F)).toAlgebra
  have _ : IsScalarTower k ↥(IntermediateField.lift F) M :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      ((IntermediateField.inclusion (IntermediateField.lift_le F)).commutes x).symm
  have _ : Algebra.IsAlgebraic ↥(IntermediateField.lift F) M :=
    Algebra.IsAlgebraic.tower_top (K := k) _
  have hFfin (w : HeightOneSpectrum (𝓞 ↥(IntermediateField.lift F))) :
      Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal := by
    obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 M)))
    have _ : Algebra.IsUnramifiedAt (𝓞 k) Q :=
      hMfin ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
    exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 k) w.asIdeal Q
  have _ : IsUnramifiedAtInfinitePlaces k ↥(IntermediateField.lift F) :=
    IsUnramifiedAtInfinitePlaces.bot k _ M
  have hle := (fieldRange_le_hilbertClassField_iff (IntermediateField.lift F).val).mpr
    ⟨hFfin, inferInstance⟩
  rwa [IntermediateField.fieldRange_val] at hle

private lemma commutator_eq_fixingSubgroup_of_unramified
    (M : IntermediateField k (SeparableClosure k)) [NumberField M] [IsGalois k M]
    (hk1M : hilbertClassField k ≤ M)
    [Algebra (hilbertClassField k) M]
    [IsScalarTower k (hilbertClassField k) M]
    [IsScalarTower (hilbertClassField k) M (SeparableClosure k)]
    (hMfin : ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    (hMinf : IsUnramifiedAtInfinitePlaces k M) :
    commutator Gal(M/k) = (AlgEquiv.restrictNormalHom (hilbertClassField k)).ker := by
  have hker : (AlgEquiv.restrictNormalHom (hilbertClassField k) :
      Gal(M/k) →* Gal(hilbertClassField k / k)).ker =
      (IntermediateField.restrict hk1M).fixingSubgroup := by
    ext σ
    rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff,
      AlgEquiv.restrictNormalHom_apply_eq_restrictNormal,
      AlgEquiv.restrictNormal_eq_one_iff_algebraMap]
    constructor
    · intro h x hx
      have hcoe : ((algebraMap (hilbertClassField k) M
          ⟨x.1, (IntermediateField.mem_restrict hk1M x).mp hx⟩ : M) :
          SeparableClosure k) = x.1 :=
        (IsScalarTower.algebraMap_apply (hilbertClassField k) M (SeparableClosure k) _).symm
      have hx' : x = algebraMap (hilbertClassField k) M
          ⟨x.1, (IntermediateField.mem_restrict hk1M x).mp hx⟩ :=
        Subtype.ext hcoe.symm
      rw [hx']; exact h _
    · intro h y
      have hy : algebraMap (hilbertClassField k) M y ∈ IntermediateField.restrict hk1M := by
        rw [IntermediateField.mem_restrict hk1M]
        have hcoe : ((algebraMap (hilbertClassField k) M y : M) : SeparableClosure k) = y.1 :=
          (IsScalarTower.algebraMap_apply (hilbertClassField k) M (SeparableClosure k) y).symm
        rw [hcoe]; exact y.2
      exact h _ hy
  rw [hker]
  have hfix : fixedField (commutator Gal(M/k)) = IntermediateField.restrict hk1M := by
    refine le_antisymm (fixedField_commutator_le_restrict M hk1M hMfin hMinf) ?_
    rw [le_fixedField_iff_le_fixingSubgroup, ← hker]
    exact Subgroup.commutator_le.mpr fun σ _ τ _ ↦ by
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact (TauCeti.algEquiv_commute_of_isAbelianGalois
        (AlgEquiv.restrictNormalHom (hilbertClassField k) σ)
        (AlgEquiv.restrictNormalHom (hilbertClassField k) τ)).eq
  rw [← hfix, IntermediateField.fixingSubgroup_fixedField]

@[irreducible]
private noncomputable def abelianizationGalEquivOfUnramified
    (M : IntermediateField k (SeparableClosure k)) [NumberField M] [IsGalois k M]
    (hk1M : hilbertClassField k ≤ M)
    (hMfin : ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    (hMinf : IsUnramifiedAtInfinitePlaces k M) :
    Group.Abelianization Gal(M/k) ≃* Gal(hilbertClassField k / k) :=
  let _ : Algebra (hilbertClassField k) M := (IntermediateField.inclusion hk1M).toAlgebra
  have _ : IsScalarTower k (hilbertClassField k) M :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((IntermediateField.inclusion hk1M).commutes x).symm
  have _ : IsScalarTower (hilbertClassField k) M (SeparableClosure k) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let f : Gal(M/k) →* Gal(hilbertClassField k / k) :=
    AlgEquiv.restrictNormalHom (hilbertClassField k)
  MulEquiv.ofBijective (Group.Abelianization.lift f)
    ⟨(MonoidHom.ker_eq_bot_iff _).mp <| by
      ext x
      obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
      change f σ = 1 ↔ Group.Abelianization.of σ = 1
      rw [← MonoidHom.mem_ker (f := f),
        ← commutator_eq_fixingSubgroup_of_unramified M hk1M hMfin hMinf,
        ← Group.Abelianization.ker_of Gal(M/k), MonoidHom.mem_ker],
      fun y ↦ by
        obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective M y
        exact ⟨Group.Abelianization.of σ, Group.Abelianization.lift_apply_of f σ⟩⟩

private lemma abelianizationGalEquivOfUnramified_of
    (M : IntermediateField k (SeparableClosure k)) [NumberField M] [IsGalois k M]
    (hk1M : hilbertClassField k ≤ M)
    (hMfin : ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    (hMinf : IsUnramifiedAtInfinitePlaces k M) (σ : Gal(M/k)) :
    let _ : Algebra (hilbertClassField k) M := (IntermediateField.inclusion hk1M).toAlgebra
    let _ : IsScalarTower k (hilbertClassField k) M :=
      IsScalarTower.of_algebraMap_eq fun x ↦ ((IntermediateField.inclusion hk1M).commutes x).symm
    let _ : IsScalarTower (hilbertClassField k) M (SeparableClosure k) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    abelianizationGalEquivOfUnramified M hk1M hMfin hMinf (Group.Abelianization.of σ) =
      AlgEquiv.restrictNormalHom (hilbertClassField k) σ := by
  intro _ _ _
  unfold abelianizationGalEquivOfUnramified
  exact (MulEquiv.ofBijective_apply _ _ (Group.Abelianization.of σ)).trans
    (Group.Abelianization.lift_apply_of (AlgEquiv.restrictNormalHom (hilbertClassField k)) σ)

private noncomputable def subgroupFixingEquivGal
    {K M : IntermediateField k (SeparableClosure k)} (hKM : K ≤ M)
    [Algebra K M] [IsScalarTower k K M] [IsScalarTower K M (SeparableClosure k)] :
    (IntermediateField.restrict hKM).fixingSubgroup ≃* Gal(M/K) where
  toFun σ := AlgEquiv.ofRingEquiv (f := σ.1.toRingEquiv) fun x ↦ by
    have hcoe : ((algebraMap K M x : M) : SeparableClosure k) = x.1 :=
      (IsScalarTower.algebraMap_apply K M (SeparableClosure k) x).symm
    have hmem : (algebraMap K M x : M) ∈ IntermediateField.restrict hKM :=
      (IntermediateField.mem_restrict hKM _).mpr (hcoe ▸ x.2)
    have hfix : σ.1 (algebraMap K M x) = algebraMap K M x := σ.2 ⟨algebraMap K M x, hmem⟩
    exact hfix
  invFun τ := ⟨τ.restrictScalars k, fun y ↦ by
    have hyK : (y : SeparableClosure k) ∈ K :=
      (IntermediateField.mem_restrict hKM y.1).mp y.2
    have hy : (y : M) = algebraMap K M ⟨y.1, hyK⟩ := by
      apply Subtype.ext
      exact IsScalarTower.algebraMap_apply K M (SeparableClosure k) ⟨y.1, hyK⟩
    rw [hy]
    exact Subtype.ext (congrArg Subtype.val (τ.commutes ⟨y.1, hyK⟩))⟩
  left_inv _ := Subtype.ext (AlgEquiv.ext fun _ ↦ rfl)
  right_inv _ := AlgEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := AlgEquiv.ext fun _ ↦ rfl

private lemma fixedField_commutator_le_hilbertClassField
    {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M]
    (hMfin : ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (hMinf : IsUnramifiedAtInfinitePlaces K M)
    (j : M →ₐ[K] SeparableClosure K)
    {x : M} (hx : x ∈ fixedField (commutator Gal(M/K))) :
    j x ∈ hilbertClassField K := by
  set F := fixedField (commutator Gal(M/K))
  have _ : IsGalois K F := ⟨⟩
  have _ : IsAbelianGalois K F := by
    refine { toIsMulCommutative := ⟨⟨fun a b ↦ ?_⟩⟩ }
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective M a
    obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective M b
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement, ← MonoidHom.mem_ker,
      IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top σ) (Subgroup.mem_top τ)
  have _ : FiniteDimensional K F := Module.Finite.equiv (LinearEquiv.refl K F)
  have _ : NumberField F := .of_module_finite K F
  let _ : Algebra F M := F.val.toRingHom.toAlgebra
  have _ : IsScalarTower K F M := IsScalarTower.of_algebraMap_eq fun r ↦ (F.val.commutes r).symm
  have _ : Algebra.IsAlgebraic F M := Algebra.IsAlgebraic.tower_top (K := K) F
  have hFfin (w : HeightOneSpectrum (𝓞 F)) : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
    obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 M)))
    have _ : Algebra.IsUnramifiedAt (𝓞 K) Q :=
      hMfin ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
    exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 K) w.asIdeal Q
  have _ : IsUnramifiedAtInfinitePlaces K F := IsUnramifiedAtInfinitePlaces.bot K F M
  let fF : F →ₐ[K] SeparableClosure K := j.comp F.val
  have hF_le := (fieldRange_le_hilbertClassField_iff fF).mpr ⟨hFfin, inferInstance⟩
  exact hF_le ⟨⟨x, hx⟩, rfl⟩

private noncomputable def intermediateFieldToSeparableClosure
    {K M : Type} [Field K] [Field M] [Algebra k K] [Algebra k M] [Algebra K M]
    (ιK : K →ₐ[k] SeparableClosure k)
    (ιM : M →ₐ[k] SeparableClosure k) (hcompat : ∀ c : K, ιM (algebraMap K M c) = ιK c) :
    M →ₐ[K] SeparableClosure K :=
  { ((TauCeti.separableClosureRingEquiv k K ιK).symm.toRingHom.comp ιM.toRingHom) with
    commutes' := fun c ↦ by
      change (TauCeti.separableClosureRingEquiv k K ιK).symm (ιM (algebraMap K M c)) =
        algebraMap K (SeparableClosure K) c
      rw [hcompat c]
      exact TauCeti.separableClosureRingEquiv_symm_apply_eq_algebraMap k K ιK c }

omit [NumberField k] in
private lemma commutator_gal_over_K_eq_fixingSubgroup
    {K M : IntermediateField k (SeparableClosure k)} [NumberField K] [NumberField M]
    [Algebra K M] [IsScalarTower k K M] [IsScalarTower K M (SeparableClosure k)]
    [Algebra K (hilbertClassFieldInBase k K)]
    [IsScalarTower K (hilbertClassFieldInBase k K) (SeparableClosure k)]
    [Normal K (hilbertClassFieldInBase k K)]
    [Algebra (hilbertClassFieldInBase k K) M]
    [IsScalarTower K (hilbertClassFieldInBase k K) M]
    [IsScalarTower (hilbertClassFieldInBase k K) M (SeparableClosure k)]
    (hMfin : ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (hMinf : IsUnramifiedAtInfinitePlaces K M) [IsGalois k M] :
    commutator Gal(M/K) =
      (AlgEquiv.restrictNormalHom (hilbertClassFieldInBase k K)).ker := by
  have _ : IsGalois K M := IsGalois.tower_top_of_isGalois k K M
  have _ : IsAbelianGalois K (hilbertClassFieldInBase k K) :=
    isAbelianGalois_hilbertClassFieldInBase_over_K k K
  let K1_in_M : IntermediateField K M :=
    { carrier := { x : M | (x : SeparableClosure k) ∈ hilbertClassFieldInBase k K }
      mul_mem' := fun ha hb ↦ (hilbertClassFieldInBase k K).mul_mem ha hb
      one_mem' := (hilbertClassFieldInBase k K).one_mem
      add_mem' := fun ha hb ↦ (hilbertClassFieldInBase k K).add_mem ha hb
      zero_mem' := (hilbertClassFieldInBase k K).zero_mem
      algebraMap_mem' := fun x ↦ by
        have hx : ((algebraMap K M x : M) : SeparableClosure k) = x.1 :=
          (IsScalarTower.algebraMap_apply K M (SeparableClosure k) x).symm
        change ((algebraMap K M x : M) : SeparableClosure k) ∈ hilbertClassFieldInBase k K
        rw [hx]
        exact le_hilbertClassFieldInBase k K x.2
      inv_mem' := fun x hx ↦ (hilbertClassFieldInBase k K).inv_mem hx }
  have hker : (AlgEquiv.restrictNormalHom (hilbertClassFieldInBase k K) :
      Gal(M/K) →* Gal(hilbertClassFieldInBase k K / K)).ker = K1_in_M.fixingSubgroup := by
    ext σ
    rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff,
      AlgEquiv.restrictNormalHom_apply_eq_restrictNormal,
      AlgEquiv.restrictNormal_eq_one_iff_algebraMap]
    constructor
    · intro h x hx
      have hcoe : ((algebraMap (hilbertClassFieldInBase k K) M ⟨x.1, hx⟩ : M) :
          SeparableClosure k) = x.1 :=
        (IsScalarTower.algebraMap_apply (hilbertClassFieldInBase k K) M
          (SeparableClosure k) ⟨x.1, hx⟩).symm
      have hx' : x = algebraMap (hilbertClassFieldInBase k K) M ⟨x.1, hx⟩ :=
        Subtype.ext hcoe.symm
      rw [hx']; exact h _
    · intro h y
      have hcoe : ((algebraMap (hilbertClassFieldInBase k K) M y : M) : SeparableClosure k) =
          y.1 :=
        (IsScalarTower.algebraMap_apply (hilbertClassFieldInBase k K) M
          (SeparableClosure k) y).symm
      have hy : algebraMap (hilbertClassFieldInBase k K) M y ∈ K1_in_M := by
        change ((algebraMap (hilbertClassFieldInBase k K) M y : M) : SeparableClosure k) ∈
          hilbertClassFieldInBase k K
        rw [hcoe]; exact y.2
      exact h _ hy
  rw [hker]
  let j := intermediateFieldToSeparableClosure K.val M.val fun c ↦
    (IsScalarTower.algebraMap_apply K M (SeparableClosure k) c).symm
  have hfix : fixedField (commutator Gal(M/K)) = K1_in_M := by
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · rw [IntermediateField.mem_mk]
      exact (mem_hilbertClassFieldInBase_iff k K x.1).mpr
        (fixedField_commutator_le_hilbertClassField hMfin hMinf j hx)
    · rw [le_fixedField_iff_le_fixingSubgroup, ← hker]
      exact Subgroup.commutator_le.mpr fun σ _ τ _ ↦ by
        rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact (TauCeti.algEquiv_commute_of_isAbelianGalois
          (AlgEquiv.restrictNormalHom (hilbertClassFieldInBase k K) σ)
          (AlgEquiv.restrictNormalHom (hilbertClassFieldInBase k K) τ)).eq
  rw [← hfix, IntermediateField.fixingSubgroup_fixedField]

@[irreducible]
private noncomputable def abelianizationSubgroupEquivHilbertGal
    {K M : IntermediateField k (SeparableClosure k)} [NumberField K] [NumberField M]
    (hKM : K ≤ M) (_hK1M : hilbertClassFieldInBase k K ≤ M)
    [Algebra K M] [IsScalarTower k K M] [IsScalarTower K M (SeparableClosure k)]
    [Algebra K (hilbertClassFieldInBase k K)]
    [IsScalarTower K (hilbertClassFieldInBase k K) (SeparableClosure k)]
    [Normal K (hilbertClassFieldInBase k K)]
    [Algebra (hilbertClassFieldInBase k K) M]
    [IsScalarTower K (hilbertClassFieldInBase k K) M]
    [IsScalarTower (hilbertClassFieldInBase k K) M (SeparableClosure k)]
    (hMfin : ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (hMinf : IsUnramifiedAtInfinitePlaces K M) [IsGalois k M] :
    Group.Abelianization ↥(IntermediateField.restrict hKM).fixingSubgroup ≃*
      Gal(hilbertClassFieldInBase k K / K) :=
  have _ : IsGalois K M := IsGalois.tower_top_of_isGalois k K M
  have _ : IsAbelianGalois K (hilbertClassFieldInBase k K) :=
    isAbelianGalois_hilbertClassFieldInBase_over_K k K
  let f : Gal(M/K) →* Gal(hilbertClassFieldInBase k K / K) :=
    AlgEquiv.restrictNormalHom (hilbertClassFieldInBase k K)
  let eGalK : Group.Abelianization Gal(M/K) ≃* Gal(hilbertClassFieldInBase k K / K) :=
    MulEquiv.ofBijective (Group.Abelianization.lift f)
      ⟨(MonoidHom.ker_eq_bot_iff _).mp <| by
        ext x
        obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
        change f σ = 1 ↔ Group.Abelianization.of σ = 1
        rw [← MonoidHom.mem_ker (f := f),
          ← commutator_gal_over_K_eq_fixingSubgroup hMfin hMinf,
          ← Group.Abelianization.ker_of Gal(M/K), MonoidHom.mem_ker],
        fun y ↦ by
          obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective M y
          exact ⟨Group.Abelianization.of σ, Group.Abelianization.lift_apply_of f σ⟩⟩
  (subgroupFixingEquivGal hKM).abelianizationCongr.trans eGalK

omit [NumberField k] in
private lemma abelianizationSubgroupEquivHilbertGal_of
    {K M : IntermediateField k (SeparableClosure k)} [NumberField K] [NumberField M]
    (hKM : K ≤ M) (hK1M : hilbertClassFieldInBase k K ≤ M)
    [Algebra K M] [IsScalarTower k K M] [IsScalarTower K M (SeparableClosure k)]
    [Algebra K (hilbertClassFieldInBase k K)]
    [IsScalarTower K (hilbertClassFieldInBase k K) (SeparableClosure k)]
    [Normal K (hilbertClassFieldInBase k K)]
    [Algebra (hilbertClassFieldInBase k K) M]
    [IsScalarTower K (hilbertClassFieldInBase k K) M]
    [IsScalarTower (hilbertClassFieldInBase k K) M (SeparableClosure k)]
    (hMfin : ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (hMinf : IsUnramifiedAtInfinitePlaces K M) [IsGalois k M]
    (σ : ↥(IntermediateField.restrict hKM).fixingSubgroup) :
    abelianizationSubgroupEquivHilbertGal hKM hK1M hMfin hMinf (Group.Abelianization.of σ) =
      AlgEquiv.restrictNormalHom (hilbertClassFieldInBase k K) (subgroupFixingEquivGal hKM σ) := by
  have _ : IsGalois K M := IsGalois.tower_top_of_isGalois k K M
  have _ : IsAbelianGalois K (hilbertClassFieldInBase k K) :=
    isAbelianGalois_hilbertClassFieldInBase_over_K k K
  unfold abelianizationSubgroupEquivHilbertGal
  rw [MulEquiv.trans_apply, Group.abelianizationCongr_of]
  exact (MulEquiv.ofBijective_apply _ _ _).trans
    (Group.Abelianization.lift_apply_of
      (AlgEquiv.restrictNormalHom (hilbertClassFieldInBase k K)) _)

private lemma mulEquiv_map_commutator {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    (commutator G₁).map e.toMonoidHom = commutator G₂ :=
  _root_.map_commutator_of_surjective e.surjective

private lemma restrictNormalHom_hilbertClassField_eq_inclusion
    (M : IntermediateField k (SeparableClosure k)) (hk1M : hilbertClassField k ≤ M)
    [Algebra (hilbertClassField k) M] [IsScalarTower k (hilbertClassField k) M]
    [IsScalarTower (hilbertClassField k) M (SeparableClosure k)] :
    (AlgEquiv.restrictNormalHom (hilbertClassField k) :
        Gal(M/k) →* Gal(hilbertClassField k / k)) =
      (IntermediateField.inclusion hk1M).restrictNormalHom := by
  refine MonoidHom.ext fun σ ↦ AlgEquiv.ext fun x ↦ Subtype.ext ?_
  have heq : algebraMap (hilbertClassField k) M x = (IntermediateField.inclusion hk1M) x :=
    Subtype.ext (IsScalarTower.algebraMap_apply (hilbertClassField k) M (SeparableClosure k) x).symm
  have h1 : ((AlgEquiv.restrictNormalHom (hilbertClassField k) σ x :
      hilbertClassField k) : SeparableClosure k) =
      (σ ((IntermediateField.inclusion hk1M) x) : SeparableClosure k) := by
    have hcomm : algebraMap (hilbertClassField k) M (σ.restrictNormal (hilbertClassField k) x) =
        σ (algebraMap (hilbertClassField k) M x) :=
      AlgEquiv.restrictNormal_commutes σ (hilbertClassField k) x
    have hcoe : ((σ.restrictNormal (hilbertClassField k) x : hilbertClassField k) :
        SeparableClosure k) =
        ((algebraMap (hilbertClassField k) M (σ.restrictNormal (hilbertClassField k) x) : M) :
          SeparableClosure k) :=
      IsScalarTower.algebraMap_apply (hilbertClassField k) M (SeparableClosure k) _
    change ((σ.restrictNormal (hilbertClassField k) x : hilbertClassField k) :
      SeparableClosure k) = _
    rw [hcoe, hcomm, heq]
  have h2 : (((IntermediateField.inclusion hk1M).restrictNormalHom σ x :
      hilbertClassField k) : SeparableClosure k) =
      (σ ((IntermediateField.inclusion hk1M) x) : SeparableClosure k) :=
    congrArg (fun z : M ↦ (z : SeparableClosure k))
      ((IntermediateField.inclusion hk1M).restrictNormalHom_commutes σ x)
  exact h1.trans h2.symm

private lemma fixedField_subgroupGround_eq
    {K M : IntermediateField k (SeparableClosure k)} [NumberField M] (hKM : K ≤ M)
    [IsGalois k M] :
    let V := TauCeti.fixingOpenNormalSubgroup k M
    let big := NormalLayer.ofOpenNormal V
    let H : Subgroup Gal(M/k) := (IntermediateField.restrict hKM).fixingSubgroup
    let H_small : Subgroup big.Gal := H.comap (layerGalEquiv M.val).toMonoidHom
    fixedField (big.subgroupLayer H_small).ground.toSubgroup = K := by
  intro V big H H_small
  have hsub : (big.subgroupLayer H_small).ground.toSubgroup = K.fixingSubgroup := by
    ext g
    rw [NormalLayer.ground_subgroupLayer, NormalLayer.mem_subgroupGround,
      IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · rintro ⟨hg, hmem⟩ x hx
      rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, layerGalEquiv_mk] at hmem
      have hfix := hmem ⟨⟨x, hKM hx⟩, (IntermediateField.mem_restrict hKM ⟨x, hKM hx⟩).mpr hx⟩
      have hc := M.val.restrictNormalHom_commutes g ⟨x, hKM hx⟩
      exact hc.symm.trans (congrArg (fun z : M ↦ (z : SeparableClosure k)) hfix)
    · intro hg
      have hg_big : g ∈ big.ground := by simp [big]
      refine ⟨hg_big, ?_⟩
      rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, layerGalEquiv_mk]
      intro ⟨z, hz⟩
      apply Subtype.ext
      have h1 : ((M.val.restrictNormalHom g z : M) : SeparableClosure k) =
          g (z : SeparableClosure k) :=
        M.val.restrictNormalHom_commutes g z
      exact h1.trans (hg z.1 ((IntermediateField.mem_restrict hKM z).mp hz))
  rw [hsub, InfiniteGalois.fixedField_fixingSubgroup]

private lemma abelianization_map_inclusion_ideleClassArtinMap
    (M : IntermediateField k (SeparableClosure k)) [NumberField M] [IsGalois k M]
    (hk1M : hilbertClassField k ≤ M) (c : IdeleClassGroup (𝓞 k) k)
    (σ : Group.Abelianization Gal(M/k))
    (hσ : Additive.ofMul σ = globalArtinMap k M M.val (.ofMul c)) :
    Group.Abelianization.map (IntermediateField.inclusion hk1M).restrictNormalHom σ =
      Group.Abelianization.of (ideleClassArtinMap k (hilbertClassField k) c) := by
  have hcomp := congrArg (fun z : Additive (Group.Abelianization Gal(M/k)) ↦
      (Group.Abelianization.map (IntermediateField.inclusion hk1M).restrictNormalHom).toAdditive z)
    hσ
  rw [← AddMonoidHom.comp_apply,
    globalArtinMap_comp k (↥M) (IntermediateField.inclusion hk1M) M.val] at hcomp
  have hcomp_mul := congrArg Additive.toMul hcomp
  rw [MonoidHom.toAdditive_apply_apply, toMul_ofMul] at hcomp_mul
  have hval : M.val.comp (IntermediateField.inclusion hk1M) = (hilbertClassField k).val := rfl
  rw [hval] at hcomp_mul
  exact hcomp_mul.trans (of_ideleClassArtinMap k (hilbertClassField k)
    (hilbertClassField k).val c).symm

private lemma artin_top_eq_of_unramified
    (M : IntermediateField k (SeparableClosure k)) [NumberField M] [IsGalois k M]
    (hk1M : hilbertClassField k ≤ M)
    (hMfin : ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    (hMinf : IsUnramifiedAtInfinitePlaces k M) (c : IdeleClassGroup (𝓞 k) k) :
    let V := TauCeti.fixingOpenNormalSubgroup k M
    let big := NormalLayer.ofOpenNormal V
    let eBig : big.Gal ≃* Gal(M/k) := layerGalEquiv M.val
    let eGalTop := abelianizationGalEquivOfUnramified M hk1M hMfin hMinf
    let a_big := NormalLayer.groundEquivOfOpenNormal (globalFormation k) V
      (globalGroundEquiv k (.ofMul c))
    eGalTop.symm (hilbertClassArtinEquiv k
        (oneEquivClassGroup (rayClassQuotient (Modulus.one k) c))) =
      eBig.abelianizationCongr ((globalClassFormation k).artinMap big a_big).toMul := by
  intro V big eBig eGalTop a_big
  have htop1 : Additive.ofMul
      (eBig.abelianizationCongr ((globalClassFormation k).artinMap big a_big).toMul) =
      globalArtinMap k M M.val (.ofMul c) := by
    rw [globalArtinMap_apply, globalArtinEquiv_mk]
    rfl
  have hinc := abelianization_map_inclusion_ideleClassArtinMap M hk1M c
    (eBig.abelianizationCongr ((globalClassFormation k).artinMap big a_big).toMul) htop1
  let _ : Algebra (hilbertClassField k) M := (IntermediateField.inclusion hk1M).toAlgebra
  have _ : IsScalarTower k (hilbertClassField k) M :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((IntermediateField.inclusion hk1M).commutes x).symm
  have _ : IsScalarTower (hilbertClassField k) M (SeparableClosure k) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [MulEquiv.symm_apply_eq]
  apply Group.Abelianization.of_injective
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective
    (eBig.abelianizationCongr ((globalClassFormation k).artinMap big a_big).toMul)
  have hσ' : Group.Abelianization.of σ =
      eBig.abelianizationCongr ((globalClassFormation k).artinMap big a_big).toMul := hσ
  have hlift : Group.Abelianization.of (eGalTop (eBig.abelianizationCongr
      ((globalClassFormation k).artinMap big a_big).toMul)) =
      Group.Abelianization.map (AlgEquiv.restrictNormalHom (hilbertClassField k))
        (eBig.abelianizationCongr ((globalClassFormation k).artinMap big a_big).toMul) := by
    rw [← hσ', abelianizationGalEquivOfUnramified_of, Group.Abelianization.map_of]
  rw [hlift, restrictNormalHom_hilbertClassField_eq_inclusion M hk1M, hinc,
    hilbertClassArtinEquiv_oneEquivClassGroup, rayClassArtinEquiv_apply,
    rayClassArtinMap_rayClassQuotient]

private lemma globalGroundEquiv_eq_ideleClassLevelEquiv_bot
    {big : NormalLayer (AbsoluteGaloisGroup k)}
    (hB : fixedField big.ground.toSubgroup =
      ((⊥ : FiniteGaloisIntermediateField k (SeparableClosure k)) :
        IntermediateField k (SeparableClosure k)))
    (c : IdeleClassGroup (𝓞 k) k)
    (a_big : (globalFormation k).level big.ground)
    (ha_big : (a_big : (globalFormation k).toRep.V) =
      (globalGroundEquiv k (.ofMul c) : (globalFormation k).toRep.V)) :
    a_big = ideleClassLevelEquiv hB (.ofMul (ideleClassExtension k
      ((⊥ : FiniteGaloisIntermediateField k (SeparableClosure k)) :
        IntermediateField k (SeparableClosure k)) c)) := by
  apply Subtype.ext
  rw [ha_big]
  induction c using QuotientGroup.induction_on with | H a =>
  rw [globalGroundEquiv_mk, GlobalNumberFields.ideleClassExtension_mk, ideleClassLevelEquiv_mk,
    ideleCoeffOfIntermediateField_coe (⊥ : FiniteGaloisIntermediateField k (SeparableClosure k))]

private lemma groundInclusion_globalGroundEquiv_eq
    {K : IntermediateField k (SeparableClosure k)} [NumberField K]
    {big small : NormalLayer (AbsoluteGaloisGroup k)} (T : LayerRestriction small big)
    (hB : fixedField big.ground.toSubgroup =
      ((⊥ : FiniteGaloisIntermediateField k (SeparableClosure k)) :
        IntermediateField k (SeparableClosure k)))
    (hK_small : fixedField small.ground.toSubgroup = K)
    (c : IdeleClassGroup (𝓞 k) k)
    (a_big : (globalFormation k).level big.ground)
    (ha_big : (a_big : (globalFormation k).toRep.V) =
      (globalGroundEquiv k (.ofMul c) : (globalFormation k).toRep.V)) :
    T.groundInclusion (globalFormation k) a_big =
      ideleClassLevelEquiv hK_small (.ofMul (ideleClassExtension k K c)) := by
  let B : IntermediateField k (SeparableClosure k) :=
    ((⊥ : FiniteGaloisIntermediateField k (SeparableClosure k)) :
      IntermediateField k (SeparableClosure k))
  have _ : NumberField B := inferInstance
  have hBK : B ≤ K := bot_le
  let _ : Algebra B K := (IntermediateField.inclusion hBK).toAlgebra
  have _ : IsScalarTower k B K :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((IntermediateField.inclusion hBK).commutes x).symm
  have _ : IsScalarTower B K (SeparableClosure k) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have h_ground_lvl := globalGroundEquiv_eq_ideleClassLevelEquiv_bot hB c a_big ha_big
  rw [h_ground_lvl, T.groundInclusion_ideleClassLevelEquiv hB hK_small,
    ← MonoidHom.comp_apply, ideleClassExtension_comp]

private lemma verHom_abelianizationCongr_eq_transfer
    {G_M : Type*} [Group G_M] (H : Subgroup G_M) [H.FiniteIndex]
    {big small : NormalLayer (AbsoluteGaloisGroup k)} (T : LayerRestriction small big)
    (eBig : big.Gal ≃* G_M) (eH : small.Gal ≃* H)
    (hrange : T.galHom.range.map eBig.toMonoidHom = H)
    (heH_coe : ∀ γ, H.subtype (eH γ) = eBig (T.galHom γ))
    (z : Additive (Group.Abelianization big.Gal)) :
    verHom H (eBig.abelianizationCongr z.toMul) =
      eH.abelianizationCongr (T.transferHom z).toMul := by
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective z.toMul
  have hz : z = Additive.ofMul (Group.Abelianization.of x) := Additive.toMul.injective hx.symm
  rw [hz, LayerRestriction.transferHom_of, toMul_ofMul, toMul_ofMul, Group.abelianizationCongr_of,
    verHom_of]
  let eSmallRange : T.galHom.range ≃* small.Gal :=
    (MonoidHom.ofInjective T.galHom_injective).symm
  let ϕ : T.galHom.range →* Group.Abelianization H :=
    eH.abelianizationCongr.toMonoidHom.comp
      (Group.Abelianization.of.comp eSmallRange.toMonoidHom)
  have hcomp_lhs :
      eH.abelianizationCongr ((Group.Abelianization.of.comp eSmallRange.toMonoidHom).transfer x) =
        ϕ.transfer x := by
    rw [MonoidHom.transfer_comp (Group.Abelianization.of.comp eSmallRange.toMonoidHom)
      eH.abelianizationCongr.toMonoidHom]
    rfl
  have hcompat : ∀ h : T.galHom.range,
      (Group.Abelianization.of : H →* Group.Abelianization H)
        ⟨eBig h, hrange ▸ Subgroup.mem_map_of_mem _ h.2⟩ = ϕ h := fun h ↦ by
    change Group.Abelianization.of ⟨eBig h.1, _⟩ =
      eH.abelianizationCongr (Group.Abelianization.of (eSmallRange h))
    rw [Group.abelianizationCongr_of]
    congr 1
    apply Subtype.ext
    change eBig h.1 = H.subtype (eH (eSmallRange h))
    rw [heH_coe, MonoidHom.apply_ofInjective_symm]
  rw [hcomp_lhs]
  exact MonoidHom.transfer_apply_of_mulEquiv ϕ eBig hrange
    (Group.Abelianization.of : H →* Group.Abelianization H) hcompat x

private lemma ver_transfer_eq_of_unramified
    {K : IntermediateField k (SeparableClosure k)} [NumberField K]
    {G_M : Type*} [Group G_M] (H : Subgroup G_M) [H.FiniteIndex]
    {big small : NormalLayer (AbsoluteGaloisGroup k)} (T : LayerRestriction small big)
    (eBig : big.Gal ≃* G_M)
    (eH : small.Gal ≃* H)
    (hB : fixedField big.ground.toSubgroup =
      ((⊥ : FiniteGaloisIntermediateField k (SeparableClosure k)) :
        IntermediateField k (SeparableClosure k)))
    (hK_small : fixedField small.ground.toSubgroup = K)
    (hrange : T.galHom.range.map eBig.toMonoidHom = H)
    (heH_coe : ∀ γ, H.subtype (eH γ) = eBig (T.galHom γ))
    (c : IdeleClassGroup (𝓞 k) k)
    (a_big : (globalFormation k).level big.ground)
    (ha_big : (a_big : (globalFormation k).toRep.V) =
      (globalGroundEquiv k (.ofMul c) : (globalFormation k).toRep.V)) :
    verHom H (eBig.abelianizationCongr ((globalClassFormation k).artinMap big a_big).toMul) =
      eH.abelianizationCongr ((globalClassFormation k).artinMap small
        (ideleClassLevelEquiv hK_small (.ofMul (ideleClassExtension k K c)))).toMul := by
  rw [← groundInclusion_globalGroundEquiv_eq T hB hK_small c a_big ha_big,
    (globalClassFormation k).artinMap_groundInclusion T a_big]
  exact verHom_abelianizationCongr_eq_transfer H T eBig eH hrange heH_coe _

private lemma coe_restrictNormalHom_subgroupFixingEquivGal
    {K M : IntermediateField k (SeparableClosure k)} [NumberField K]
    (hKM : K ≤ M) (hK1M : hilbertClassFieldInBase k K ≤ M)
    [Algebra K M] [IsScalarTower k K M] [IsScalarTower K M (SeparableClosure k)]
    [Algebra K (hilbertClassFieldInBase k K)]
    [Normal K (hilbertClassFieldInBase k K)]
    [Algebra (hilbertClassFieldInBase k K) M]
    [IsScalarTower K (hilbertClassFieldInBase k K) M]
    [IsScalarTower (hilbertClassFieldInBase k K) M (SeparableClosure k)]
    [IsGalois k M]
    {big small : NormalLayer (AbsoluteGaloisGroup k)} (T : LayerRestriction small big)
    (eBig : big.Gal ≃* Gal(M/k))
    (eH : small.Gal ≃* ↥(IntermediateField.restrict hKM).fixingSubgroup)
    (heBig_mk : ∀ g (hg : g ∈ big.ground),
      eBig (QuotientGroup.mk ⟨g, hg⟩) = M.val.restrictNormalHom g)
    (heH_coe : ∀ γ, (IntermediateField.restrict hKM).fixingSubgroup.subtype (eH γ) =
      eBig (T.galHom γ))
    {g : AbsoluteGaloisGroup k} (hg : g ∈ small.ground)
    {y : SeparableClosure k} (hy : y ∈ hilbertClassFieldInBase k K) :
    ((AlgEquiv.restrictNormalHom (hilbertClassFieldInBase k K)
      (subgroupFixingEquivGal hKM (eH (QuotientGroup.mk ⟨g, hg⟩))) ⟨y, hy⟩ :
      hilbertClassFieldInBase k K) : SeparableClosure k) = g y := by
  have h1 := congrArg (fun z : M ↦ (z : SeparableClosure k))
    (AlgEquiv.restrictNormal_commutes
      (subgroupFixingEquivGal hKM (eH (QuotientGroup.mk ⟨g, hg⟩)))
      (hilbertClassFieldInBase k K) ⟨y, hy⟩)
  have hcoe1 : ((algebraMap (hilbertClassFieldInBase k K) M
      (AlgEquiv.restrictNormalHom (hilbertClassFieldInBase k K)
        (subgroupFixingEquivGal hKM (eH (QuotientGroup.mk ⟨g, hg⟩))) ⟨y, hy⟩) : M) :
      SeparableClosure k) =
      ((AlgEquiv.restrictNormalHom (hilbertClassFieldInBase k K)
        (subgroupFixingEquivGal hKM (eH (QuotientGroup.mk ⟨g, hg⟩))) ⟨y, hy⟩ :
        hilbertClassFieldInBase k K) : SeparableClosure k) :=
    (IsScalarTower.algebraMap_apply (hilbertClassFieldInBase k K) M
      (SeparableClosure k) _).symm
  have hcoe2 : ((algebraMap (hilbertClassFieldInBase k K) M ⟨y, hy⟩ : M) :
      SeparableClosure k) = y :=
    (IsScalarTower.algebraMap_apply (hilbertClassFieldInBase k K) M
      (SeparableClosure k) ⟨y, hy⟩).symm
  have hsub : (⟨y, hK1M hy⟩ : M) = algebraMap (hilbertClassFieldInBase k K) M ⟨y, hy⟩ :=
    Subtype.ext hcoe2.symm
  have hg_big : g ∈ big.ground := T.ground_toSubgroup_le hg
  have heH_mk : (IntermediateField.restrict hKM).fixingSubgroup.subtype
      (eH (QuotientGroup.mk ⟨g, hg⟩)) = eBig (QuotientGroup.mk ⟨g, hg_big⟩) := by
    rw [heH_coe, T.galHom_mk ⟨g, hg⟩]
    rfl
  have hact : ((subgroupFixingEquivGal hKM (eH (QuotientGroup.mk ⟨g, hg⟩))
      (algebraMap (hilbertClassFieldInBase k K) M ⟨y, hy⟩) : M) : SeparableClosure k) = g y := by
    change (((IntermediateField.restrict hKM).fixingSubgroup.subtype
      (eH (QuotientGroup.mk ⟨g, hg⟩)))
      (algebraMap (hilbertClassFieldInBase k K) M ⟨y, hy⟩) : M).1 = g y
    rw [heH_mk, heBig_mk g hg_big, ← hsub]
    exact M.val.restrictNormalHom_commutes g ⟨y, hK1M hy⟩
  exact hcoe1.symm.trans (h1.trans hact)

private lemma fixedField_abBot_top_eq
    {K M : IntermediateField k (SeparableClosure k)} [NumberField K] [NumberField M]
    (hKM : K ≤ M) (hK1M : hilbertClassFieldInBase k K ≤ M)
    [Algebra K M] [IsScalarTower k K M] [IsScalarTower K M (SeparableClosure k)] [IsGalois k M]
    [Algebra K (hilbertClassFieldInBase k K)]
    [IsScalarTower K (hilbertClassFieldInBase k K) (SeparableClosure k)]
    [Normal K (hilbertClassFieldInBase k K)]
    [Algebra (hilbertClassFieldInBase k K) M]
    [IsScalarTower K (hilbertClassFieldInBase k K) M]
    [IsScalarTower (hilbertClassFieldInBase k K) M (SeparableClosure k)]
    (hMfinK : ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (hMinfK : IsUnramifiedAtInfinitePlaces K M)
    {big small : NormalLayer (AbsoluteGaloisGroup k)} (T : LayerRestriction small big)
    (eBig : big.Gal ≃* Gal(M/k))
    (eH : small.Gal ≃* ↥(IntermediateField.restrict hKM).fixingSubgroup)
    (hK_small : fixedField small.ground.toSubgroup = K)
    (heBig_mk : ∀ g (hg : g ∈ big.ground),
      eBig (QuotientGroup.mk ⟨g, hg⟩) = M.val.restrictNormalHom g)
    (heH_coe : ∀ γ, (IntermediateField.restrict hKM).fixingSubgroup.subtype (eH γ) =
      eBig (T.galHom γ)) :
    fixedField (small.quotientLayer (commutator small.Gal)).top.toSubgroup =
      hilbertClassFieldInBase k K := by
  let H : Subgroup Gal(M/k) := (IntermediateField.restrict hKM).fixingSubgroup
  let abBot := small.quotientLayer (commutator small.Gal)
  let ψ_equiv : small.Gal ≃* Gal(M/K) := eH.trans (subgroupFixingEquivGal hKM)
  have h_comm : commutator Gal(M/K) =
      (AlgEquiv.restrictNormalHom (hilbertClassFieldInBase k K)).ker :=
    commutator_gal_over_K_eq_fixingSubgroup hMfinK hMinfK
  have htop_eq : abBot.top.toSubgroup = (hilbertClassFieldInBase k K).fixingSubgroup := by
    ext g
    rw [NormalLayer.top_quotientLayer, NormalLayer.mem_subgroupGround,
      IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · rintro ⟨hg, hmem⟩ y hy
      have hmem_G : ψ_equiv (QuotientGroup.mk ⟨g, hg⟩) ∈ commutator Gal(M/K) := by
        rw [← mulEquiv_map_commutator ψ_equiv]
        exact Subgroup.mem_map_of_mem _ hmem
      rw [h_comm, MonoidHom.mem_ker] at hmem_G
      have hact := coe_restrictNormalHom_subgroupFixingEquivGal hKM hK1M T eBig eH
        heBig_mk heH_coe hg hy
      have hfix : AlgEquiv.restrictNormalHom (hilbertClassFieldInBase k K)
          (ψ_equiv (QuotientGroup.mk ⟨g, hg⟩)) ⟨y, hy⟩ = ⟨y, hy⟩ := by
        rw [hmem_G]; rfl
      dsimp only [ψ_equiv, MulEquiv.trans_apply] at hfix
      exact hact.symm.trans (congrArg Subtype.val hfix)
    · intro hg
      have hg_small : g ∈ small.ground := by
        change g ∈ small.ground.toSubgroup
        rw [toSubgroup_eq_fixingSubgroup_of_fixedField_eq hK_small,
          IntermediateField.mem_fixingSubgroup_iff]
        exact fun x hx ↦ hg x (le_hilbertClassFieldInBase k K hx)
      refine ⟨hg_small, ?_⟩
      have hmem_G : ψ_equiv (QuotientGroup.mk ⟨g, hg_small⟩) ∈ commutator Gal(M/K) := by
        rw [h_comm, MonoidHom.mem_ker]
        refine AlgEquiv.ext fun ⟨y, hy⟩ ↦ Subtype.ext ?_
        dsimp only [ψ_equiv, MulEquiv.trans_apply]
        exact (coe_restrictNormalHom_subgroupFixingEquivGal hKM hK1M T eBig eH
          heBig_mk heH_coe hg_small hy).trans (hg y hy)
      rw [← mulEquiv_map_commutator ψ_equiv, Subgroup.mem_map] at hmem_G
      obtain ⟨γ, hγ, hγ_eq⟩ := hmem_G
      rwa [← ψ_equiv.injective hγ_eq]
  rw [htop_eq, InfiniteGalois.fixedField_fixingSubgroup]

omit [NumberField k] in
private lemma finrank_hilbertClassFieldInBase_over_K
    (K : IntermediateField k (SeparableClosure k)) [NumberField K]
    [Algebra K (hilbertClassFieldInBase k K)]
    [IsScalarTower K (hilbertClassFieldInBase k K) (SeparableClosure k)] :
    Module.finrank K (hilbertClassFieldInBase k K) = classNumber K := by
  let _ : Algebra K (hilbertClassField K) := hilbertClassFieldAlgebra k K
  let _ : Module K (hilbertClassField K) :=
    @Algebra.toModule K (hilbertClassField K) _ _ (hilbertClassFieldAlgebra k K)
  let _ : Module K (hilbertClassFieldInBase k K) := Algebra.toModule
  rw [← (hilbertClassFieldInBaseEquiv k K).toLinearEquiv.finrank_eq]
  exact finrank_hilbertClassField K

@[irreducible]
private noncomputable def hilbertArtinEquivOfData
    {K₀ L : Type} [Field K₀] [NumberField K₀] [Field L] [NumberField L]
    [Algebra K₀ L] [IsAbelianGalois K₀ L]
    (hfin : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K₀) w.asIdeal)
    (hinf : IsUnramifiedAtInfinitePlaces K₀ L)
    (hdeg : Module.finrank K₀ L = classNumber K₀) :
    ClassGroup (𝓞 K₀) ≃* Gal(L/K₀) :=
  have hadm : IsAdmissibleModulus K₀ L (Modulus.one K₀) :=
    isAdmissibleModulus_one_iff.mpr ⟨hfin, hinf⟩
  let _ := Fintype.ofFinite (RayClassGroup (Modulus.one K₀))
  let _ := Fintype.ofFinite Gal(L/K₀)
  have hcard : Fintype.card (RayClassGroup (Modulus.one K₀)) = Fintype.card Gal(L/K₀) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_congr (oneEquivClassGroup (K := K₀)).toEquiv,
      IsGalois.card_aut_eq_finrank, hdeg, classNumber, Nat.card_eq_fintype_card]
  let φ : RayClassGroup (Modulus.one K₀) ≃* Gal(L/K₀) :=
    MulEquiv.ofBijective (rayClassArtinMap (Modulus.one K₀) hadm)
      ((Fintype.bijective_iff_surjective_and_card
        (rayClassArtinMap (Modulus.one K₀) hadm)).mpr ⟨rayClassArtinMap_surjective hadm, hcard⟩)
  oneEquivClassGroup.symm.trans φ

private lemma hilbertArtinEquivOfData_extendedHom
    {K₀ L : Type} [Field K₀] [NumberField K₀] [Field L] [NumberField L]
    [Algebra K₀ L] [Algebra k K₀] [IsAbelianGalois K₀ L]
    (hfin : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K₀) w.asIdeal)
    (hinf : IsUnramifiedAtInfinitePlaces K₀ L)
    (hdeg : Module.finrank K₀ L = classNumber K₀)
    (c : IdeleClassGroup (𝓞 k) k) :
    hilbertArtinEquivOfData hfin hinf hdeg (ClassGroup.extendedHom (𝓞 k) (𝓞 K₀)
        (oneEquivClassGroup (rayClassQuotient (Modulus.one k) c))) =
      ideleClassArtinMap K₀ L (ideleClassExtension k K₀ c) := by
  rw [← oneEquivClassGroup_rayClassQuotient_ideleClassExtension (K := k) (L := K₀) c]
  unfold hilbertArtinEquivOfData
  rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    MulEquiv.ofBijective_apply, rayClassArtinMap_rayClassQuotient]

private lemma groundEquiv_ideleClassLevelEquiv
    {K : IntermediateField k (SeparableClosure k)} [NumberField K]
    {abBot small : NormalLayer (AbsoluteGaloisGroup k)}
    (R : LayerRefinement abBot small)
    (hK_abBot : fixedField abBot.ground.toSubgroup = K)
    (hK_small : fixedField small.ground.toSubgroup = K)
    (d : IdeleClassGroup (𝓞 K) K) :
    R.groundEquiv (globalFormation k) (ideleClassLevelEquiv hK_abBot (.ofMul d)) =
      ideleClassLevelEquiv hK_small (.ofMul d) := by
  apply Subtype.ext
  rw [R.groundEquiv_apply_coe]
  induction d using QuotientGroup.induction_on with | H a =>
  rw [ideleClassLevelEquiv_mk, ideleClassLevelEquiv_mk]

private lemma galEquivOfFixedField_quotientRefinement_eq
    {K M : IntermediateField k (SeparableClosure k)} [NumberField K]
    (hKM : K ≤ M) (hK1M : hilbertClassFieldInBase k K ≤ M)
    [Algebra K M] [IsScalarTower k K M] [IsScalarTower K M (SeparableClosure k)] [IsGalois k M]
    [Algebra K (hilbertClassFieldInBase k K)]
    [IsScalarTower K (hilbertClassFieldInBase k K) (SeparableClosure k)]
    [IsAbelianGalois K (hilbertClassFieldInBase k K)]
    [Algebra (hilbertClassFieldInBase k K) M]
    [IsScalarTower K (hilbertClassFieldInBase k K) M]
    [IsScalarTower (hilbertClassFieldInBase k K) M (SeparableClosure k)]
    {big small abBot : NormalLayer (AbsoluteGaloisGroup k)}
    (T : LayerRestriction small big) (R_bot : LayerRefinement abBot small)
    (eBig : big.Gal ≃* Gal(M/k))
    (eH : small.Gal ≃* ↥(IntermediateField.restrict hKM).fixingSubgroup)
    (hK_abBot : fixedField abBot.ground.toSubgroup = K)
    (hK1_abBot : fixedField abBot.top.toSubgroup = hilbertClassFieldInBase k K)
    (heBig_mk : ∀ g (hg : g ∈ big.ground),
      eBig (QuotientGroup.mk ⟨g, hg⟩) = M.val.restrictNormalHom g)
    (heH_coe : ∀ γ, (IntermediateField.restrict hKM).fixingSubgroup.subtype (eH γ) =
      eBig (T.galHom γ))
    (γ : small.Gal) :
    abBot.galEquivOfFixedField hK_abBot hK1_abBot (R_bot.galHom γ) =
      (AlgEquiv.restrictNormalHom (hilbertClassFieldInBase k K))
        (subgroupFixingEquivGal hKM (eH γ)) := by
  induction γ using QuotientGroup.induction_on with | H g =>
  refine AlgEquiv.ext fun ⟨y, hy⟩ ↦ Subtype.ext ?_
  have h1 : ((abBot.galEquivOfFixedField hK_abBot hK1_abBot (R_bot.galHom (QuotientGroup.mk g))
      ⟨y, hy⟩ : hilbertClassFieldInBase k K) : SeparableClosure k) =
      (g : AbsoluteGaloisGroup k) y := by
    rw [R_bot.galHom_mk]
    exact abBot.coe_galEquivOfFixedField_mk_apply hK_abBot hK1_abBot
      (Subgroup.inclusion R_bot.same_ground_toSubgroup.ge g) ⟨y, hy⟩
  have h2 : (((AlgEquiv.restrictNormalHom (hilbertClassFieldInBase k K))
      (subgroupFixingEquivGal hKM (eH (QuotientGroup.mk g))) ⟨y, hy⟩ :
        hilbertClassFieldInBase k K) : SeparableClosure k) = (g : AbsoluteGaloisGroup k) y :=
    coe_restrictNormalHom_subgroupFixingEquivGal hKM hK1M T eBig eH heBig_mk heH_coe g.2 hy
  exact h1.trans h2.symm

private lemma artin_bot_abelianization_step
    {K M : IntermediateField k (SeparableClosure k)} [NumberField K]
    (hKM : K ≤ M) (hK1M : hilbertClassFieldInBase k K ≤ M)
    [Algebra K M] [IsScalarTower k K M] [IsScalarTower K M (SeparableClosure k)] [IsGalois k M]
    [Algebra K (hilbertClassFieldInBase k K)]
    [IsScalarTower K (hilbertClassFieldInBase k K) (SeparableClosure k)]
    [IsAbelianGalois K (hilbertClassFieldInBase k K)]
    [Algebra (hilbertClassFieldInBase k K) M]
    [IsScalarTower K (hilbertClassFieldInBase k K) M]
    [IsScalarTower (hilbertClassFieldInBase k K) M (SeparableClosure k)]
    {big small abBot : NormalLayer (AbsoluteGaloisGroup k)}
    (T : LayerRestriction small big) (R_bot : LayerRefinement abBot small)
    (eBig : big.Gal ≃* Gal(M/k))
    (eH : small.Gal ≃* ↥(IntermediateField.restrict hKM).fixingSubgroup)
    (hK_small : fixedField small.ground.toSubgroup = K)
    (hK_abBot : fixedField abBot.ground.toSubgroup = K)
    (hK1_abBot : fixedField abBot.top.toSubgroup = hilbertClassFieldInBase k K)
    (heBig_mk : ∀ g (hg : g ∈ big.ground),
      eBig (QuotientGroup.mk ⟨g, hg⟩) = M.val.restrictNormalHom g)
    (heH_coe : ∀ γ, (IntermediateField.restrict hKM).fixingSubgroup.subtype (eH γ) =
      eBig (T.galHom γ))
    (c : IdeleClassGroup (𝓞 k) k) (γ : small.Gal)
    (hγ : Group.Abelianization.of γ = ((globalClassFormation k).artinMap small
      (ideleClassLevelEquiv hK_small (.ofMul (ideleClassExtension k K c)))).toMul) :
    Group.Abelianization.of ((AlgEquiv.restrictNormalHom (hilbertClassFieldInBase k K))
        (subgroupFixingEquivGal hKM (eH γ))) =
      Group.Abelianization.of
        (ideleClassArtinMap K (hilbertClassFieldInBase k K) (ideleClassExtension k K c)) := by
  have _ : IsGalois K M := IsGalois.tower_top_of_isGalois k K M
  have hγ' : (globalClassFormation k).artinMap small
      (ideleClassLevelEquiv hK_small (.ofMul (ideleClassExtension k K c))) =
      Additive.ofMul (Group.Abelianization.of γ) := Additive.toMul.injective hγ.symm
  have hpsi := galEquivOfFixedField_quotientRefinement_eq hKM hK1M T R_bot eBig eH
    hK_abBot hK1_abBot heBig_mk heH_coe γ
  have hArtin_abBot :=
    TauCeti.Algebra.SchacherSonnProof.artinMap_restrictedLayer_eq_ideleClassArtinMap
      abBot hK_abBot hK1_abBot (ideleClassExtension k K c)
  have hQuot : (globalClassFormation k).artinMap abBot
        (ideleClassLevelEquiv hK_abBot (.ofMul (ideleClassExtension k K c))) =
      Additive.ofMul (Group.Abelianization.of (R_bot.galHom γ)) := by
    rw [(globalClassFormation k).artinMap_quotient R_bot
        (ideleClassLevelEquiv hK_abBot (.ofMul (ideleClassExtension k K c))),
      groundEquiv_ideleClassLevelEquiv R_bot hK_abBot hK_small (ideleClassExtension k K c),
      hγ', LayerRefinement.quotientHom_of]
  calc
    Group.Abelianization.of ((AlgEquiv.restrictNormalHom (hilbertClassFieldInBase k K))
        (subgroupFixingEquivGal hKM (eH γ)))
      = Group.Abelianization.of (abBot.galEquivOfFixedField hK_abBot hK1_abBot (R_bot.galHom γ))
        := by
        rw [hpsi]
    _ = (abBot.galEquivOfFixedField hK_abBot hK1_abBot).abelianizationCongr
          (Group.Abelianization.of (R_bot.galHom γ)) :=
        (Group.abelianizationCongr_of _ _).symm
    _ = (abBot.galEquivOfFixedField hK_abBot hK1_abBot).abelianizationCongr
          (((globalClassFormation k).artinMap abBot
            (ideleClassLevelEquiv hK_abBot (.ofMul (ideleClassExtension k K c)))).toMul) := by
        rw [hQuot, toMul_ofMul]
    _ = Group.Abelianization.of
          (ideleClassArtinMap K (hilbertClassFieldInBase k K) (ideleClassExtension k K c)) :=
        hArtin_abBot

private lemma artin_bot_step
    {K M : IntermediateField k (SeparableClosure k)} [NumberField K] [NumberField M]
    (hKM : K ≤ M) (hK1M : hilbertClassFieldInBase k K ≤ M)
    [Algebra K M] [IsScalarTower k K M] [IsScalarTower K M (SeparableClosure k)] [IsGalois k M]
    [Algebra K (hilbertClassFieldInBase k K)]
    [IsScalarTower K (hilbertClassFieldInBase k K) (SeparableClosure k)]
    [IsAbelianGalois K (hilbertClassFieldInBase k K)]
    [Algebra (hilbertClassFieldInBase k K) M]
    [IsScalarTower K (hilbertClassFieldInBase k K) M]
    [IsScalarTower (hilbertClassFieldInBase k K) M (SeparableClosure k)]
    (hMfinK : ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (hMinfK : IsUnramifiedAtInfinitePlaces K M)
    {big small abBot : NormalLayer (AbsoluteGaloisGroup k)}
    (T : LayerRestriction small big) (R_bot : LayerRefinement abBot small)
    (eBig : big.Gal ≃* Gal(M/k))
    (eH : small.Gal ≃* ↥(IntermediateField.restrict hKM).fixingSubgroup)
    (hK_small : fixedField small.ground.toSubgroup = K)
    (hK_abBot : fixedField abBot.ground.toSubgroup = K)
    (hK1_abBot : fixedField abBot.top.toSubgroup = hilbertClassFieldInBase k K)
    (heBig_mk : ∀ g (hg : g ∈ big.ground),
      eBig (QuotientGroup.mk ⟨g, hg⟩) = M.val.restrictNormalHom g)
    (heH_coe : ∀ γ, (IntermediateField.restrict hKM).fixingSubgroup.subtype (eH γ) =
      eBig (T.galHom γ))
    (c : IdeleClassGroup (𝓞 k) k) :
    (abelianizationSubgroupEquivHilbertGal hKM hK1M hMfinK hMinfK).symm
      (hilbertArtinEquivOfData
        (isUnramifiedAt_hilbertClassFieldInBase_over_K k K)
        (isUnramifiedAtInfinitePlaces_hilbertClassFieldInBase_over_K k K)
        (finrank_hilbertClassFieldInBase_over_K K)
        (ClassGroup.extendedHom (𝓞 k) (𝓞 K)
          (oneEquivClassGroup (rayClassQuotient (Modulus.one k) c)))) =
      eH.abelianizationCongr ((globalClassFormation k).artinMap small
        (ideleClassLevelEquiv hK_small (.ofMul (ideleClassExtension k K c)))).toMul := by
  have _ : IsGalois K M := IsGalois.tower_top_of_isGalois k K M
  have _ : Normal K (hilbertClassFieldInBase k K) := inferInstance
  let x_K : IdeleClassGroup (𝓞 K) K := ideleClassExtension k K c
  let y_small := ((globalClassFormation k).artinMap small
    (ideleClassLevelEquiv hK_small (.ofMul x_K))).toMul
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective y_small
  have hγ_ab : Group.Abelianization.of γ = y_small := hγ
  have hgal_eq : abelianizationSubgroupEquivHilbertGal hKM hK1M hMfinK hMinfK
      (eH.abelianizationCongr y_small) =
      AlgEquiv.restrictNormalHom (hilbertClassFieldInBase k K)
        (subgroupFixingEquivGal hKM (eH γ)) := by
    rw [← hγ_ab, Group.abelianizationCongr_of]
    exact abelianizationSubgroupEquivHilbertGal_of hKM hK1M hMfinK hMinfK (eH γ)
  have hgal : abelianizationSubgroupEquivHilbertGal hKM hK1M hMfinK hMinfK
      (eH.abelianizationCongr y_small) =
      ideleClassArtinMap K (hilbertClassFieldInBase k K) x_K :=
    hgal_eq.trans <| Group.Abelianization.of_injective <|
      artin_bot_abelianization_step hKM hK1M T R_bot eBig eH hK_small hK_abBot hK1_abBot
        heBig_mk heH_coe c γ hγ_ab
  have hHCF := hilbertArtinEquivOfData_extendedHom
    (isUnramifiedAt_hilbertClassFieldInBase_over_K k K)
    (isUnramifiedAtInfinitePlaces_hilbertClassFieldInBase_over_K k K)
    (finrank_hilbertClassFieldInBase_over_K K) c
  exact (MulEquiv.symm_apply_eq _).mpr (hHCF.trans hgal.symm)

private lemma artin_bot_eq_of_unramified
    {K M : IntermediateField k (SeparableClosure k)} [NumberField K] [NumberField M]
    (hKM : K ≤ M) (hK1M : hilbertClassFieldInBase k K ≤ M)
    [Algebra K M] [IsScalarTower k K M] [IsScalarTower K M (SeparableClosure k)] [IsGalois k M]
    [Algebra K (hilbertClassFieldInBase k K)]
    [IsScalarTower K (hilbertClassFieldInBase k K) (SeparableClosure k)]
    [IsAbelianGalois K (hilbertClassFieldInBase k K)]
    [Algebra (hilbertClassFieldInBase k K) M]
    [IsScalarTower K (hilbertClassFieldInBase k K) M]
    [IsScalarTower (hilbertClassFieldInBase k K) M (SeparableClosure k)]
    (hMfinK : ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (hMinfK : IsUnramifiedAtInfinitePlaces K M)
    {big small : NormalLayer (AbsoluteGaloisGroup k)} (T : LayerRestriction small big)
    (eBig : big.Gal ≃* Gal(M/k))
    (eH : small.Gal ≃* ↥(IntermediateField.restrict hKM).fixingSubgroup)
    (hK_small : fixedField small.ground.toSubgroup = K)
    (heBig_mk : ∀ g (hg : g ∈ big.ground),
      eBig (QuotientGroup.mk ⟨g, hg⟩) = M.val.restrictNormalHom g)
    (heH_coe : ∀ γ, (IntermediateField.restrict hKM).fixingSubgroup.subtype (eH γ) =
      eBig (T.galHom γ))
    (c : IdeleClassGroup (𝓞 k) k) :
    (abelianizationSubgroupEquivHilbertGal hKM hK1M hMfinK hMinfK).symm
      (hilbertArtinEquivOfData
        (isUnramifiedAt_hilbertClassFieldInBase_over_K k K)
        (isUnramifiedAtInfinitePlaces_hilbertClassFieldInBase_over_K k K)
        (finrank_hilbertClassFieldInBase_over_K K)
        (ClassGroup.extendedHom (𝓞 k) (𝓞 K)
          (oneEquivClassGroup (rayClassQuotient (Modulus.one k) c)))) =
      eH.abelianizationCongr ((globalClassFormation k).artinMap small
        (ideleClassLevelEquiv hK_small (.ofMul (ideleClassExtension k K c)))).toMul := by
  have _ : IsGalois K M := IsGalois.tower_top_of_isGalois k K M
  have hK_abBot :
      fixedField (small.quotientLayer (commutator small.Gal)).ground.toSubgroup = K := by
    rw [NormalLayer.ground_quotientLayer]; exact hK_small
  have hK1_abBot : fixedField (small.quotientLayer (commutator small.Gal)).top.toSubgroup =
      hilbertClassFieldInBase k K :=
    fixedField_abBot_top_eq hKM hK1M hMfinK hMinfK T eBig eH hK_small heBig_mk heH_coe
  exact artin_bot_step hKM hK1M hMfinK hMinfK T
    (small.quotientRefinement (commutator small.Gal)) eBig eH hK_small hK_abBot hK1_abBot
    heBig_mk heH_coe c

private lemma artin_ver_step
    {K M : IntermediateField k (SeparableClosure k)} [NumberField K] [NumberField M]
    (hKM : K ≤ M) (hk1M : hilbertClassField k ≤ M) (hK1M : hilbertClassFieldInBase k K ≤ M)
    [Algebra K M] [IsScalarTower k K M] [IsScalarTower K M (SeparableClosure k)] [IsGalois k M]
    [Algebra K (hilbertClassFieldInBase k K)]
    [IsScalarTower K (hilbertClassFieldInBase k K) (SeparableClosure k)]
    [IsAbelianGalois K (hilbertClassFieldInBase k K)]
    [Algebra (hilbertClassFieldInBase k K) M]
    [IsScalarTower K (hilbertClassFieldInBase k K) M]
    [IsScalarTower (hilbertClassFieldInBase k K) M (SeparableClosure k)]
    (hMfin : ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    [hMinf : IsUnramifiedAtInfinitePlaces k M]
    (hMfinK : ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (hMinfK : IsUnramifiedAtInfinitePlaces K M)
    (c : IdeleClassGroup (𝓞 k) k) :
    (abelianizationSubgroupEquivHilbertGal hKM hK1M hMfinK hMinfK).symm
        (hilbertArtinEquivOfData
          (isUnramifiedAt_hilbertClassFieldInBase_over_K k K)
          (isUnramifiedAtInfinitePlaces_hilbertClassFieldInBase_over_K k K)
          (finrank_hilbertClassFieldInBase_over_K K)
          (ClassGroup.extendedHom (𝓞 k) (𝓞 K)
            (oneEquivClassGroup (rayClassQuotient (Modulus.one k) c)))) =
      verHom (IntermediateField.restrict hKM).fixingSubgroup
        ((abelianizationGalEquivOfUnramified M hk1M hMfin hMinf).symm
          (hilbertClassArtinEquiv k
            (oneEquivClassGroup (rayClassQuotient (Modulus.one k) c)))) := by
  let H : Subgroup Gal(M/k) := (IntermediateField.restrict hKM).fixingSubgroup
  let V := TauCeti.fixingOpenNormalSubgroup k M
  let big := NormalLayer.ofOpenNormal V
  let eBig : big.Gal ≃* Gal(M/k) := layerGalEquiv M.val
  let H_small : Subgroup big.Gal := H.comap eBig.toMonoidHom
  let small := big.subgroupLayer H_small
  let T : LayerRestriction small big := big.subgroupRestriction H_small
  have hK_small : fixedField small.ground.toSubgroup = K := fixedField_subgroupGround_eq hKM
  have hmap_H : H_small.map eBig.toMonoidHom = H :=
    Subgroup.map_comap_eq_self_of_surjective eBig.surjective H
  have hrange : T.galHom.range.map eBig.toMonoidHom = H := by
    rw [big.range_galHom_subgroupRestriction H_small, hmap_H]
  let eH : small.Gal ≃* H :=
    (big.subgroupGalEquiv H_small).trans
      ((eBig.subgroupMap H_small).trans (MulEquiv.subgroupCongr hmap_H))
  have heBig_mk (g : AbsoluteGaloisGroup k) (hg : g ∈ big.ground) :
      eBig (QuotientGroup.mk ⟨g, hg⟩) = M.val.restrictNormalHom g :=
    layerGalEquiv_mk M.val ⟨g, hg⟩
  have heH_coe (γ : small.Gal) : H.subtype (eH γ) = eBig (T.galHom γ) := by
    change eBig (H_small.subtype (big.subgroupGalEquiv H_small γ)) = eBig (T.galHom γ)
    exact congrArg eBig (big.subgroupGalEquiv_apply_coe H_small γ)
  have hB : fixedField big.ground.toSubgroup =
      ((⊥ : FiniteGaloisIntermediateField k (SeparableClosure k)) :
        IntermediateField k (SeparableClosure k)) := by
    rw [NormalLayer.ground_ofOpenNormal]
    exact TauCeti.fixedField_toSubgroup_top k
  let a_big := NormalLayer.groundEquivOfOpenNormal (globalFormation k) V
    (globalGroundEquiv k (.ofMul c))
  have ha_big : (a_big : (globalFormation k).toRep.V) =
      (globalGroundEquiv k (.ofMul c) : (globalFormation k).toRep.V) :=
    NormalLayer.groundEquivOfOpenNormal_apply_coe _ _ _
  have htop := artin_top_eq_of_unramified M hk1M hMfin hMinf c
  have hmid := ver_transfer_eq_of_unramified H T eBig eH hB hK_small hrange heH_coe c a_big ha_big
  have hbot := artin_bot_eq_of_unramified hKM hK1M hMfinK hMinfK T eBig eH hK_small
    heBig_mk heH_coe c
  exact hbot.trans (hmid.symm.trans (congrArg (verHom H) htop.symm))

private lemma artin_ver_commutative_aux
    {K M : IntermediateField k (SeparableClosure k)} [NumberField K] [NumberField M]
    (hKM : K ≤ M) (hk1M : hilbertClassField k ≤ M) (hK1M : hilbertClassFieldInBase k K ≤ M)
    [Algebra K M] [IsScalarTower k K M] [IsScalarTower K M (SeparableClosure k)] [IsGalois k M]
    [Algebra K (hilbertClassFieldInBase k K)]
    [IsScalarTower K (hilbertClassFieldInBase k K) (SeparableClosure k)]
    [IsAbelianGalois K (hilbertClassFieldInBase k K)]
    [Algebra (hilbertClassFieldInBase k K) M]
    [IsScalarTower K (hilbertClassFieldInBase k K) M]
    [IsScalarTower (hilbertClassFieldInBase k K) M (SeparableClosure k)]
    (hMfin : ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    [hMinf : IsUnramifiedAtInfinitePlaces k M]
    (hMfinK : ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    (hMinfK : IsUnramifiedAtInfinitePlaces K M) :
    ∃ (eTop : ClassGroup (𝓞 k) ≃* Group.Abelianization Gal(M/k))
      (eBot : ClassGroup (𝓞 K) ≃*
        Group.Abelianization ↥(IntermediateField.restrict hKM).fixingSubgroup),
      ∀ c : ClassGroup (𝓞 k),
        eBot (ClassGroup.extendedHom (𝓞 k) (𝓞 K) c) =
          verHom (IntermediateField.restrict hKM).fixingSubgroup (eTop c) := by
  refine ⟨(hilbertClassArtinEquiv k).trans
      (abelianizationGalEquivOfUnramified M hk1M hMfin hMinf).symm,
    (hilbertArtinEquivOfData
      (isUnramifiedAt_hilbertClassFieldInBase_over_K k K)
      (isUnramifiedAtInfinitePlaces_hilbertClassFieldInBase_over_K k K)
      (finrank_hilbertClassFieldInBase_over_K K)).trans
      (abelianizationSubgroupEquivHilbertGal hKM hK1M hMfinK hMinfK).symm,
    fun a ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (oneEquivClassGroup (K := k)).surjective a
  obtain ⟨c, rfl⟩ := rayClassQuotient_surjective (Modulus.one k) y
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply]
  exact artin_ver_step hKM hk1M hK1M hMfin hMfinK hMinfK c

/-- **Master Artin–Ver commutative square** inside any everywhere-unramified finite Galois
extension $M/k$ containing both $k^1$ and $K^1$ (in particular $M = K^1$ in Section 1 and
$M = k^2$ in Section 3 Conjecture 1): under Artin reciprocity
$\mathrm{Cl}(k) \simeq G/G'$ and $\mathrm{Cl}(K) \simeq H/H'$ for $G = \Gal(M/k)$ and
$H = \Gal(M/K)$, ideal-class extension $\iota_{k \to K} : \mathrm{Cl}(k) \to \mathrm{Cl}(K)$
corresponds to the group-theoretic transfer $\mathrm{Ver} : G/G' \to H/H'$. -/
theorem artin_ver_commutative_of_unramified
    {K M : IntermediateField k (SeparableClosure k)} [NumberField K] [NumberField M]
    (hKM : K ≤ M) (hk1M : hilbertClassField k ≤ M) (hK1M : hilbertClassFieldInBase k K ≤ M)
    [Algebra K M] [IsScalarTower k K M] [IsScalarTower K M (SeparableClosure k)] [IsGalois k M]
    (hMfin : ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    [hMinf : IsUnramifiedAtInfinitePlaces k M] :
    ∃ (eTop : ClassGroup (𝓞 k) ≃* Group.Abelianization Gal(M/k))
      (eBot : ClassGroup (𝓞 K) ≃*
        Group.Abelianization ↥(IntermediateField.restrict hKM).fixingSubgroup),
      ∀ c : ClassGroup (𝓞 k),
        eBot (ClassGroup.extendedHom (𝓞 k) (𝓞 K) c) =
          verHom (IntermediateField.restrict hKM).fixingSubgroup (eTop c) := by
  let _ : Algebra K (hilbertClassFieldInBase k K) :=
    (IntermediateField.inclusion (le_hilbertClassFieldInBase k K)).toAlgebra
  have _ : IsScalarTower K (hilbertClassFieldInBase k K) (SeparableClosure k) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra (hilbertClassFieldInBase k K) M := (IntermediateField.inclusion hK1M).toAlgebra
  have _ : IsScalarTower K (hilbertClassFieldInBase k K) M :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      apply Subtype.ext
      have h1 : ((algebraMap K (hilbertClassFieldInBase k K) x :
          hilbertClassFieldInBase k K) : SeparableClosure k) = x.1 := rfl
      have h2 : ((algebraMap K M x : M) : SeparableClosure k) = x.1 :=
        (IsScalarTower.algebraMap_apply K M (SeparableClosure k) x).symm
      exact h2.trans h1.symm
  have _ : IsScalarTower (hilbertClassFieldInBase k K) M (SeparableClosure k) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsAbelianGalois K (hilbertClassFieldInBase k K) :=
    isAbelianGalois_hilbertClassFieldInBase_over_K k K
  have hMfinK (w : HeightOneSpectrum (𝓞 M)) : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
    Algebra.IsUnramifiedAt.of_restrictScalars (𝓞 k) w.asIdeal
  have hMinfK : IsUnramifiedAtInfinitePlaces K M := IsUnramifiedAtInfinitePlaces.top k K M
  exact artin_ver_commutative_aux hKM hk1M hK1M hMfin hMfinK hMinfK

/-- **Section 1 Artin–Ver commutative square for $M = K^1$**: if $K/k$ is an everywhere-unramified
abelian extension, then $k^1 \le K^1$ and under Artin reciprocity
$\mathrm{Cl}(k) \simeq G/G'$ and $\mathrm{Cl}(K) \simeq H/H'$ for $G = \Gal(K^1/k)$ and
$H = \Gal(K^1/K)$, ideal-class extension corresponds to $\mathrm{Ver} : G/G' \to H/H'$. -/
theorem artin_ver_commutative
    (K : IntermediateField k (SeparableClosure k)) [NumberField K]
    [IsAbelianGalois k K]
    (hfin : ∀ w : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    [IsUnramifiedAtInfinitePlaces k K] :
    ∃ (eTop : ClassGroup (𝓞 k) ≃* Group.Abelianization Gal(hilbertClassFieldInBase k K / k))
      (eBot : ClassGroup (𝓞 K) ≃*
        Group.Abelianization ↥(IntermediateField.restrict
          (le_hilbertClassFieldInBase k K)).fixingSubgroup),
      ∀ c : ClassGroup (𝓞 k),
        eBot (ClassGroup.extendedHom (𝓞 k) (𝓞 K) c) =
          verHom (IntermediateField.restrict (le_hilbertClassFieldInBase k K)).fixingSubgroup
            (eTop c) := by
  let _ : Algebra K (hilbertClassFieldInBase k K) :=
    (IntermediateField.inclusion (le_hilbertClassFieldInBase k K)).toAlgebra
  have _ : IsScalarTower k K (hilbertClassFieldInBase k K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      ((IntermediateField.inclusion (le_hilbertClassFieldInBase k K)).commutes x).symm
  have _ : IsScalarTower K (hilbertClassFieldInBase k K) (SeparableClosure k) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsGalois k (hilbertClassFieldInBase k K) := isGalois_hilbertClassFieldInBase k K
  have hK1fin : ∀ w : HeightOneSpectrum (𝓞 (hilbertClassFieldInBase k K)),
      Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal :=
    isUnramifiedAt_hilbertClassFieldInBase k K hfin
  have _ : IsUnramifiedAtInfinitePlaces k (hilbertClassFieldInBase k K) :=
    isUnramifiedAtInfinitePlaces_hilbertClassFieldInBase k K
  exact artin_ver_commutative_of_unramified (le_hilbertClassFieldInBase k K)
    (hilbertClassField_le_hilbertClassFieldInBase k K hfin) le_rfl hK1fin

/-- Equality of kernel cardinalities $|\kappa_{K/k}| = |\ker \mathrm{Ver}|$ in any
everywhere-unramified Galois extension $M/k$ containing $k^1$ and $K^1$. -/
theorem natCard_ker_extendedHom_eq_natCard_ker_verHom_of_unramified
    {K M : IntermediateField k (SeparableClosure k)} [NumberField K] [NumberField M]
    (hKM : K ≤ M) (hk1M : hilbertClassField k ≤ M) (hK1M : hilbertClassFieldInBase k K ≤ M)
    [Algebra K M] [IsScalarTower k K M] [IsScalarTower K M (SeparableClosure k)] [IsGalois k M]
    (hMfin : ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    [hMinf : IsUnramifiedAtInfinitePlaces k M] :
    Nat.card ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker =
      Nat.card ↥(verHom (IntermediateField.restrict hKM).fixingSubgroup).ker := by
  obtain ⟨eTop, eBot, hcomm⟩ :=
    artin_ver_commutative_of_unramified hKM hk1M hK1M hMfin
  refine Nat.card_congr
    ⟨fun x ↦ ⟨eTop x.1, MonoidHom.mem_ker.mpr <| by
        rw [← hcomm x.1, MonoidHom.mem_ker.mp x.2, map_one]⟩,
      fun y ↦ ⟨eTop.symm y.1, MonoidHom.mem_ker.mpr <| eBot.injective <| by
        rw [hcomm (eTop.symm y.1), eTop.apply_symm_apply, MonoidHom.mem_ker.mp y.2, map_one]⟩,
      fun x ↦ Subtype.ext (eTop.symm_apply_apply x.1),
      fun y ↦ Subtype.ext (eTop.apply_symm_apply y.1)⟩

/-- **Section 1 kernel equality**: for an everywhere-unramified abelian extension $K/k$,
$|\kappa_{K/k}| = |\ker \mathrm{Ver}|$ for $G = \Gal(K^1/k)$ and $H = \Gal(K^1/K)$. -/
theorem natCard_ker_extendedHom_eq_natCard_ker_verHom
    (K : IntermediateField k (SeparableClosure k)) [NumberField K]
    [IsAbelianGalois k K]
    (hfin : ∀ w : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    [IsUnramifiedAtInfinitePlaces k K] :
    Nat.card ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker =
      Nat.card ↥(verHom (IntermediateField.restrict
        (le_hilbertClassFieldInBase k K)).fixingSubgroup).ker := by
  let _ : Algebra K (hilbertClassFieldInBase k K) :=
    (IntermediateField.inclusion (le_hilbertClassFieldInBase k K)).toAlgebra
  have _ : IsScalarTower k K (hilbertClassFieldInBase k K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      ((IntermediateField.inclusion (le_hilbertClassFieldInBase k K)).commutes x).symm
  have _ : IsScalarTower K (hilbertClassFieldInBase k K) (SeparableClosure k) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsGalois k (hilbertClassFieldInBase k K) := isGalois_hilbertClassFieldInBase k K
  have hK1fin : ∀ w : HeightOneSpectrum (𝓞 (hilbertClassFieldInBase k K)),
      Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal :=
    isUnramifiedAt_hilbertClassFieldInBase k K hfin
  have _ : IsUnramifiedAtInfinitePlaces k (hilbertClassFieldInBase k K) :=
    isUnramifiedAtInfinitePlaces_hilbertClassFieldInBase k K
  exact natCard_ker_extendedHom_eq_natCard_ker_verHom_of_unramified
    (le_hilbertClassFieldInBase k K) (hilbertClassField_le_hilbertClassFieldInBase k K hfin)
    le_rfl hK1fin

/-- **Section 1 kernel equality for an abstract number field extension $K/k$**: given an
everywhere-unramified abelian extension $K/k$, embedding $K$ into `SeparableClosure k` gives
$|\kappa_{K/k}| = |\ker \mathrm{Ver}|$ for the Galois group of its Hilbert class field over $k$. -/
theorem natCard_ker_extendedHom_eq_natCard_ker_verHom_field
    (K : Type) [Field K] [NumberField K] [Algebra k K] [IsAbelianGalois k K]
    (hfin : ∀ w : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    [IsUnramifiedAtInfinitePlaces k K] :
    let ι : K →ₐ[k] SeparableClosure k := IsSepClosed.lift
    have _ : NumberField ι.fieldRange :=
      let _ : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq fun q ↦ by simp
      let _ : FiniteDimensional k K := Module.Finite.of_restrictScalars_finite ℚ k K
      let _ : FiniteDimensional k ι.fieldRange := ι.toLinearMap.finiteDimensional_range
      NumberField.of_module_finite k _
    Nat.card ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker =
      Nat.card ↥(verHom (IntermediateField.restrict
        (le_hilbertClassFieldInBase k ι.fieldRange)).fixingSubgroup).ker := by
  let ι : K →ₐ[k] SeparableClosure k := IsSepClosed.lift
  have _ : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq fun q ↦ by simp
  have _ : FiniteDimensional k K := Module.Finite.of_restrictScalars_finite ℚ k K
  have _ : FiniteDimensional k ι.fieldRange := ι.toLinearMap.finiteDimensional_range
  have _ : NumberField ι.fieldRange := NumberField.of_module_finite k _
  have _ : IsAbelianGalois k ι.fieldRange :=
    IsAbelianGalois.of_algHom ι.equivFieldRange.symm.toAlgHom
  have hfin_range : ∀ w : HeightOneSpectrum (𝓞 ι.fieldRange),
      Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal :=
    isUnramifiedAt_pullback_algEquiv ι.equivFieldRange hfin
  have _ : IsUnramifiedAtInfinitePlaces k ι.fieldRange :=
    isUnramifiedAtInfinitePlaces_of_ringEquiv (RingEquiv.refl k) ι.equivFieldRange.toRingEquiv
      (RingHom.ext fun x ↦ (ι.equivFieldRange.commutes x).symm)
  let ψO : 𝓞 K ≃+* 𝓞 ι.fieldRange :=
    (NumberField.RingOfIntegers.mapAlgEquiv ι.equivFieldRange).toRingEquiv
  let eCl : ClassGroup (𝓞 K) ≃* ClassGroup (𝓞 ι.fieldRange) := ClassGroup.mulEquiv ψO
  have hcomm (c : ClassGroup (𝓞 k)) :
      eCl (ClassGroup.extendedHom (𝓞 k) (𝓞 K) c) =
        ClassGroup.extendedHom (𝓞 k) (𝓞 ι.fieldRange) c := by
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
    rw [ClassGroup.extendedHom_mk0, ClassGroup.mulEquiv_mk0, ClassGroup.extendedHom_mk0]
    congr 1
    apply Subtype.ext
    change Ideal.map (ψO : 𝓞 K →+* 𝓞 ι.fieldRange) (Ideal.map (algebraMap (𝓞 k) (𝓞 K)) I.1) =
      Ideal.map (algebraMap (𝓞 k) (𝓞 ι.fieldRange)) I.1
    rw [Ideal.map_map]
    congr 1
    refine RingHom.ext fun r ↦ RingOfIntegers.ext ?_
    change ι.equivFieldRange (algebraMap k K (r : k)) = algebraMap k ι.fieldRange (r : k)
    exact ι.equivFieldRange.commutes (r : k)
  have hker_card : Nat.card ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker =
      Nat.card ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 ι.fieldRange)).ker :=
    Nat.card_congr
      ⟨fun x ↦ ⟨x.1, MonoidHom.mem_ker.mpr <| by
          rw [← hcomm, MonoidHom.mem_ker.mp x.2, map_one]⟩,
        fun y ↦ ⟨y.1, MonoidHom.mem_ker.mpr <| eCl.injective <| by
          rw [hcomm, MonoidHom.mem_ker.mp y.2, map_one]⟩,
        fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  rw [hker_card]
  exact natCard_ker_extendedHom_eq_natCard_ker_verHom ι.fieldRange hfin_range

end ArtinVerSquare

/-! ## 3. Section 3: Number-Field Conjecture 1 and Capitulation Bounds -/

section Conjecture1

variable {k : Type} [Field k] [NumberField k]

/-- **Section 3, Conjecture 1 (for number fields)**: if the Galois group $G = \Gal(k^2/k)$ of the
second Hilbert class field of $k$ has trivial Schur multiplier, then in every unramified quadratic
subextension $K/k$ of $k^1/k$, exactly one nontrivial ideal class capitulates
($|\kappa_{K/k}| = 2$). -/
theorem numberField_conjecture_1
    (hM : Subsingleton
      (Group.SchurMultiplier Gal(hilbertClassFieldInBase k (hilbertClassField k)/k)))
    (K : IntermediateField k (SeparableClosure k)) (hKk1 : K ≤ hilbertClassField k)
    (hdeg : Module.finrank k K = 2) :
    Nat.card ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker = 2 := by
  let k1 := hilbertClassField k
  let k2 := hilbertClassFieldInBase k k1
  have _ : FiniteDimensional k K :=
    Module.Finite.of_injective (IntermediateField.inclusion hKk1).toLinearMap
      (IntermediateField.inclusion hKk1).injective
  have _ : NumberField K := .of_module_finite k K
  have hK1_le_k2 : hilbertClassFieldInBase k K ≤ k2 :=
    hilbertClassFieldInBase_le_secondHilbertClassField k K hKk1
  have hk1_le_k2 : k1 ≤ k2 := le_hilbertClassFieldInBase k k1
  have hK_le_k2 : K ≤ k2 := hKk1.trans hk1_le_k2
  let _ : Algebra K k2 := (IntermediateField.inclusion hK_le_k2).toAlgebra
  have _ : IsScalarTower k K k2 := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower K k2 (SeparableClosure k) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra k1 k2 := (IntermediateField.inclusion hk1_le_k2).toAlgebra
  have _ : IsScalarTower k k1 k2 :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((IntermediateField.inclusion hk1_le_k2).commutes x).symm
  have _ : IsScalarTower k1 k2 (SeparableClosure k) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsGalois k k2 := isGalois_hilbertClassFieldInBase k k1
  have hk1fin : ∀ w : HeightOneSpectrum (𝓞 k1), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal :=
    isUnramifiedAt_hilbertClassField k
  have hk2fin : ∀ w : HeightOneSpectrum (𝓞 k2), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal :=
    isUnramifiedAt_hilbertClassFieldInBase k k1 hk1fin
  have _ : IsUnramifiedAtInfinitePlaces k k2 :=
    isUnramifiedAtInfinitePlaces_hilbertClassFieldInBase k k1
  rw [natCard_ker_extendedHom_eq_natCard_ker_verHom_of_unramified
    hK_le_k2 hk1_le_k2 hK1_le_k2 hk2fin]
  let H : Subgroup Gal(k2/k) := (IntermediateField.restrict hK_le_k2).fixingSubgroup
  let eRK : ↥(IntermediateField.restrict hK_le_k2) ≃ₐ[k] K :=
    (IntermediateField.liftAlgEquiv _).trans
      (IntermediateField.equivOfEq (IntermediateField.lift_restrict hK_le_k2))
  have _ : FiniteDimensional k ↥(IntermediateField.restrict hK_le_k2) :=
    Module.Finite.equiv eRK.symm.toLinearEquiv
  have hK_finrank : Module.finrank k ↥(IntermediateField.restrict hK_le_k2) = 2 := by
    rw [← hdeg]
    exact eRK.toLinearEquiv.finrank_eq
  have hH_index : H.index = 2 := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index, hK_finrank]
  have _ : H.Normal := Subgroup.normal_of_index_eq_two hH_index
  have hcard : Nat.card (Gal(k2/k) ⧸ H) = 2 := by rw [← Subgroup.index_eq_card, hH_index]
  have _ : IsCyclic (Gal(k2/k) ⧸ H) := isCyclic_of_prime_card hcard
  exact corollary_main_c_trivial H hcard hM

/-- **General cyclic unramified capitulation bound**: inside any everywhere-unramified Galois
extension $M/k$ containing $k^1$ and $K^1$, if $K/k$ is cyclic of degree $p \ge 1$, then
$p \mid |\kappa_{K/k}|$ and $p \le |\kappa_{K/k}| \le p \cdot |M(\Gal(M/k))|$. -/
theorem numberField_capitulation_bound
    {K M : IntermediateField k (SeparableClosure k)} [NumberField K] [NumberField M]
    (hKM : K ≤ M) (hk1M : hilbertClassField k ≤ M) (hK1M : hilbertClassFieldInBase k K ≤ M)
    [Algebra K M] [IsScalarTower k K M] [IsScalarTower K M (SeparableClosure k)] [IsGalois k M]
    [IsAbelianGalois k K] [IsCyclic Gal(K/k)]
    (hMfin : ∀ w : HeightOneSpectrum (𝓞 M), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    [hMinf : IsUnramifiedAtInfinitePlaces k M] :
    Module.finrank k K ∣ Nat.card ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker ∧
      Module.finrank k K ≤ Nat.card ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker ∧
      Nat.card ↥(ClassGroup.extendedHom (𝓞 k) (𝓞 K)).ker ≤
        Module.finrank k K * Nat.card (Group.SchurMultiplier Gal(M/k)) := by
  let H : Subgroup Gal(M/k) := (IntermediateField.restrict hKM).fixingSubgroup
  let eRK : ↥(IntermediateField.restrict hKM) ≃ₐ[k] K :=
    (IntermediateField.liftAlgEquiv _).trans
      (IntermediateField.equivOfEq (IntermediateField.lift_restrict hKM))
  have _ : Normal k ↥(IntermediateField.restrict hKM) := Normal.of_algEquiv eRK.symm
  have _ : H.Normal := (IntermediateField.restrict hKM).fixingSubgroup_normal
  let f : Gal(M/k) →* Gal(K/k) :=
    (AlgEquiv.autCongr eRK).toMonoidHom.comp
      (AlgEquiv.restrictNormalHom (IntermediateField.restrict hKM))
  have hf_surj : Function.Surjective f :=
    (AlgEquiv.autCongr eRK).surjective.comp (AlgEquiv.restrictNormalHom_surjective _)
  have hf_ker : f.ker = H := by
    ext σ
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      EmbeddingLike.map_eq_one_iff, ← MonoidHom.mem_ker,
      IntermediateField.restrictNormalHom_ker]
  let qEquiv : (Gal(M/k) ⧸ H) ≃* Gal(K/k) :=
    (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
  have _ : IsCyclic (Gal(M/k) ⧸ H) :=
    isCyclic_of_surjective qEquiv.symm.toMonoidHom qEquiv.symm.surjective
  have hcard : Nat.card (Gal(M/k) ⧸ H) = Module.finrank k K := by
    rw [Nat.card_congr qEquiv.toEquiv, IsGalois.card_aut_eq_finrank]
  rw [natCard_ker_extendedHom_eq_natCard_ker_verHom_of_unramified hKM hk1M hK1M hMfin]
  have ha := corollary_main_a H hcard
  exact ⟨ha.1, ha.2, corollary_main_b H hcard⟩

end Conjecture1

end Papers.arxiv_2610_38640
