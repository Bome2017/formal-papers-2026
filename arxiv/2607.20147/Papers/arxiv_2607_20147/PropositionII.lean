module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Math Dicker, "The Significance of
   Proposition II in Galois' Mémoire, The Origin of Galois Automorphisms", arXiv:2607.20147
   (v1), https://arxiv.org/abs/2607.20147v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.Coset.Defs
public import Papers.arxiv_2607_20147.PermutationsAndSubstitutions
public import Papers.arxiv_2607_20147.PrimitiveElementAndTheta

import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.RingTheory.PowerBasis
import TauCeti.FieldTheory.Galois.Minpoly
import TauCeti.GroupTheory.Coset.Basic

/-!
# Proposition II of Galois' Mémoire and Coset Factorizations

Formalizes Sections 6, 7, and 9 of Math Dicker's paper (`arXiv:2607.20147v1`, `L512–828`,
`L1069–1142`) under standard Lean axioms:
1. Galois permutation representation (`galPermHom`, `galPermSubgroup`, `galPermGroup`,
   `galPermEquiv`) and minimal-polynomial factorizations
   (`minpoly_intermediateField_map_eq_prod`).
2. Section 6: `adjoinEquivOfConjugate`,
   `exists_bivariate_kern_and_conj`, `root_invariance_of_conjugate`,
   `minpoly_adjoin_conjugate_eq`, `phiNumPoly_comp_cleared_eq`, `phiNumPoly_comp_div_eq`,
   `subst_eq_of_mul_eq`.
3. Section 7 (`\label{eq:ge10}`,
   Section 7.2): `image_permReprPoly_root_eq`, `image_permReprPoly_at_root_eq_leftCoset`,
   `minpoly_fixedField_map_eq_prod_of_isGroupeDePermutations`, `mvPolynomial_aeval_comp_perm_eq`,
   `minpoly_fixedField_primitive_map_eq_prod`, `prod_rightCoset_minpoly_eq`,
   `prod_leftCoset_minpoly_eq`, `leftCoset_eq_rightCoset_of_normal`.
4. Section 9: `galRootsPermFinset`, `gel_two_sided_eq`, `galRootsPermSubgroup`,
   `galRootsPermFinset_mul_mem_via_propII`, `galRootsPermFinset_eq_galPermSubgroup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_20147

open Polynomial
open scoped IntermediateField Pointwise

section GaloisRepresentation
variable {n : ℕ} {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem leadingCoeff_map_ne_zero {f : K[X]} (hf : f ≠ 0) :
    algebraMap K L f.leadingCoeff ≠ 0 :=
  (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr (leadingCoeff_ne_zero.mpr hf)

private theorem splits_of_split {f : K[X]} {x : Fin n → L}
    (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i))) :
    (f.map (algebraMap K L)).Splits :=
  hsplit ▸ (Splits.C _).mul (Splits.prod fun _ _ ↦ Splits.X_sub_C _)

private theorem rootSet_eq_range_of_split {f : K[X]} (hf : f ≠ 0) {x : Fin n → L}
    (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i))) :
    f.rootSet L = Set.range x := by
  ext y
  rw [mem_rootSet_of_ne hf, aeval_def, eval₂_eq_eval_map, hsplit, eval_mul, eval_C, eval_prod]
  simp only [mul_eq_zero, leadingCoeff_map_ne_zero hf, false_or, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero, Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

/-- If `f : K[X]` is nonzero and splits over `L` with pairwise distinct indexed roots `x`, then
`f` is separable. -/
theorem separable_of_split_injective (f : K[X]) (hf : f ≠ 0) (x : Fin n → L)
    (hx : Function.Injective x)
    (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i))) :
    f.Separable := by
  rw [← separable_map (algebraMap K L), hsplit]
  exact Separable.unit_mul (isUnit_C.mpr (IsUnit.mk0 _ (leadingCoeff_map_ne_zero hf)))
    (separable_prod_X_sub_C_iff.mpr hx)

/-- If `f : K[X]` splits over `L` as `∏ i, (X - C (x i))` and `K(x_1, ..., x_n) = L`, then
`L` is a splitting field of `f` over `K`. -/
theorem isSplittingField_of_split_adjoin (f : K[X]) (hf : f ≠ 0) (x : Fin n → L)
    (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤) : IsSplittingField K L f :=
  (isSplittingField_iff_intermediateField).mpr
    ⟨splits_of_split hsplit, by rw [rootSet_eq_range_of_split hf hsplit, hgen]⟩

/-- Finite dimensionality of `L / K` from a splitting root family generating `L`. -/
theorem finiteDimensional_of_split_adjoin (f : K[X]) (hf : f ≠ 0) (x : Fin n → L)
    (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤) : FiniteDimensional K L :=
  let _ := isSplittingField_of_split_adjoin f hf x hsplit hgen
  IsSplittingField.finiteDimensional L f

/-- `L / K` is Galois whenever `f : K[X]` splits over `L` with distinct generating roots `x`. -/
theorem isGalois_of_split_adjoin (f : K[X]) (hf : f ≠ 0) (x : Fin n → L)
    (hx : Function.Injective x)
    (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤) : IsGalois K L :=
  let _ := isSplittingField_of_split_adjoin f hf x hsplit hgen
  IsGalois.of_separable_splitting_field (separable_of_split_injective f hf x hx hsplit)

/-- If `L` is a splitting field of `f` with root family `x`, then `K(Set.range x) = ⊤`. -/
theorem adjoin_range_eq_top_of_isSplittingField (f : K[X]) (hf : f ≠ 0) (x : Fin n → L)
    (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
    [IsSplittingField K L f] : IntermediateField.adjoin K (Set.range x) = ⊤ := by
  rw [← rootSet_eq_range_of_split hf hsplit]
  exact (isSplittingField_iff_intermediateField.mp inferInstance).2

private noncomputable def rootIndexEquiv (f : K[X]) (hf : f ≠ 0) (x : Fin n → L)
    (hx : Function.Injective x)
    (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i))) :
    Fin n ≃ f.rootSet L :=
  Equiv.ofBijective (fun i ↦ ⟨x i, (rootSet_eq_range_of_split hf hsplit).symm ▸ ⟨i, rfl⟩⟩)
    ⟨fun _ _ h ↦ hx (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦ by
      rw [rootSet_eq_range_of_split hf hsplit, Set.mem_range] at hy
      rcases hy with ⟨i, rfl⟩; exact ⟨i, rfl⟩⟩

section ExplicitPermRep
variable (f : K[X]) (hf : f ≠ 0) (x : Fin n → L) (hx : Function.Injective x)
  (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
/-- The permutation representation `Gal(L/K) →* Equiv.Perm (Fin n)` induced by the Galois
action on the root family `x : Fin n → L`. -/
noncomputable def galPermHom : Gal(L/K) →* Equiv.Perm (Fin n) :=
  let _ : Fact ((f.map (algebraMap K L)).Splits) := ⟨splits_of_split hsplit⟩
  let e := rootIndexEquiv f hf x hx hsplit
  { toFun := fun γ ↦ e.symm.permCongr (Gal.galActionHom f L (Gal.restrict f L γ))
    map_one' := by ext i; simp [Equiv.permCongr_apply]
    map_mul' := fun _ _ ↦ by ext i; simp [Equiv.permCongr_apply] }
/-- Image of a subgroup `H ≤ Gal(L/K)` in `Equiv.Perm (Fin n)` via `galPermHom`. -/
noncomputable def galPermSubgroup (H : Subgroup Gal(L/K)) : Subgroup (Equiv.Perm (Fin n)) :=
  H.map (galPermHom f hf x hx hsplit)
theorem galPermSubgroup_def (H : Subgroup Gal(L/K)) :
    galPermSubgroup f hf x hx hsplit H = H.map (galPermHom f hf x hx hsplit) := by rfl
/-- The full Galois group `Gal(L/K)` embedded as a subgroup of `Equiv.Perm (Fin n)`. -/
noncomputable def galPermGroup : Subgroup (Equiv.Perm (Fin n)) :=
  (galPermHom f hf x hx hsplit).range
theorem galPermGroup_def :
    galPermGroup f hf x hx hsplit = (galPermHom f hf x hx hsplit).range := by rfl
@[simp] theorem galPermSubgroup_top :
    galPermSubgroup f hf x hx hsplit ⊤ = galPermGroup f hf x hx hsplit :=
  Subgroup.map_top (galPermHom f hf x hx hsplit)
/-- Every subgroup image `galPermSubgroup ... H` is contained in `galPermGroup`. -/
theorem galPermSubgroup_le_galPermGroup (H : Subgroup Gal(L/K)) :
    galPermSubgroup f hf x hx hsplit H ≤ galPermGroup f hf x hx hsplit :=
  Subgroup.map_le_range _ _
end ExplicitPermRep

section ImplicitPermRep
variable {f : K[X]} {hf : f ≠ 0} {x : Fin n → L} {hx : Function.Injective x}
  {hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i))}
/-- Action compatibility: `x (galPermHom f hf x hx hsplit γ i) = γ (x i)`. -/
theorem x_galPermHom_apply (γ : Gal(L/K)) (i : Fin n) :
    x (galPermHom f hf x hx hsplit γ i) = γ (x i) := by
  let _ : Fact ((f.map (algebraMap K L)).Splits) := ⟨splits_of_split hsplit⟩
  let e := rootIndexEquiv f hf x hx hsplit
  change (e (e.symm ((Gal.galActionHom f L (Gal.restrict f L γ)) (e i))) : L) = γ (x i)
  rw [Equiv.apply_symm_apply]; exact Gal.galActionHom_restrict f L γ (e i)
/-- Uniqueness of the permutation associated to `γ : Gal(L/K)` via `x`. -/
theorem galPermHom_eq_of_forall {γ : Gal(L/K)} {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i, x (σ i) = γ (x i)) : σ = galPermHom f hf x hx hsplit γ :=
  Equiv.ext fun i ↦ hx ((hσ i).trans (x_galPermHom_apply γ i).symm)
@[simp] theorem mem_galPermSubgroup_iff {H : Subgroup Gal(L/K)} {σ : Equiv.Perm (Fin n)} :
    σ ∈ galPermSubgroup f hf x hx hsplit H ↔ ∃ γ ∈ H, galPermHom f hf x hx hsplit γ = σ := Iff.rfl
@[simp] theorem mem_galPermGroup_iff {σ : Equiv.Perm (Fin n)} :
    σ ∈ galPermGroup f hf x hx hsplit ↔ ∃ γ : Gal(L/K), galPermHom f hf x hx hsplit γ = σ :=
  Iff.rfl
end ImplicitPermRep

section ExplicitPermRep2
variable (f : K[X]) (hf : f ≠ 0) (x : Fin n → L) (hx : Function.Injective x)
  (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
/-- Action of `γ : Gal(L/K)` on a permuted linear form `V_p = linearFormVal c x p`. -/
theorem gal_smul_linearFormVal (c : Fin n → K) (γ : Gal(L/K)) (p : Equiv.Perm (Fin n)) :
    γ (linearFormVal c x p) = linearFormVal c x (galPermHom f hf x hx hsplit γ * p) := by
  simp only [linearFormVal_apply, map_sum, map_mul, AlgEquiv.commutes, Equiv.Perm.mul_apply,
    x_galPermHom_apply]
/-- Action of `γ : Gal(L/K)` on the base linear form `V₁ = baseLinearForm c x`. -/
theorem gal_smul_baseLinearForm (c : Fin n → K) (γ : Gal(L/K)) :
    γ (baseLinearForm c x) = linearFormVal c x (galPermHom f hf x hx hsplit γ) := by
  rw [baseLinearForm_eq, gal_smul_linearFormVal, mul_one]
/-- When the roots `x` generate `L` over `K`, `galPermHom` is injective. -/
theorem galPermHom_injective (hgen : IntermediateField.adjoin K (Set.range x) = ⊤) :
    Function.Injective (galPermHom f hf x hx hsplit) := by
  have := finiteDimensional_of_split_adjoin f hf x hsplit hgen
  rw [injective_iff_map_eq_one]; intro γ hγ; ext z
  have hmem : z ∈ Algebra.adjoin K (Set.range x) := by
    rw [← IntermediateField.adjoin_toSubalgebra, IntermediateField.mem_toSubalgebra, hgen]
    trivial
  induction hmem using Algebra.adjoin_induction with
  | mem _ hy =>
    rcases hy with ⟨i, rfl⟩
    rw [← x_galPermHom_apply (hf := hf) (hx := hx) (hsplit := hsplit) γ i, hγ]; rfl
  | algebraMap _ => simp
  | add _ _ _ _ hu hv => simp [hu, hv]
  | mul _ _ _ _ hu hv => simp [hu, hv]
/-- Group isomorphism `Gal(L/K) ≃* galPermGroup f hf x hx hsplit`. -/
noncomputable def galPermEquiv (hgen : IntermediateField.adjoin K (Set.range x) = ⊤) :
    Gal(L/K) ≃* galPermGroup f hf x hx hsplit :=
  MulEquiv.ofBijective (galPermHom f hf x hx hsplit).rangeRestrict
    ⟨fun _ _ h ↦ galPermHom_injective f hf x hx hsplit hgen (congrArg Subtype.val h),
      fun ⟨_, γ, rfl⟩ ↦ ⟨γ, rfl⟩⟩
/-- Recovering `M.fixingSubgroup` from `galPermSubgroup ... M.fixingSubgroup` via `comap`. -/
theorem galPermSubgroup_fixingSubgroup (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (M : IntermediateField K L) :
    (galPermSubgroup f hf x hx hsplit M.fixingSubgroup).comap (galPermHom f hf x hx hsplit) =
      M.fixingSubgroup :=
  Subgroup.comap_map_eq_self_of_injective (galPermHom_injective f hf x hx hsplit hgen) _
/-- Recovering any `S ≤ galPermGroup` from `S.comap galPermHom`. -/
theorem galPermSubgroup_comap_eq_self {S : Subgroup (Equiv.Perm (Fin n))}
    (hS : S ≤ galPermGroup f hf x hx hsplit) :
    galPermSubgroup f hf x hx hsplit (S.comap (galPermHom f hf x hx hsplit)) = S :=
  Subgroup.map_comap_eq_self hS
end ExplicitPermRep2

section ImplicitPermRep2
variable {f : K[X]} {hf : f ≠ 0} {x : Fin n → L} {hx : Function.Injective x}
  {hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i))}
@[simp] theorem galPermEquiv_apply {hgen : IntermediateField.adjoin K (Set.range x) = ⊤}
    (γ : Gal(L/K)) :
    (galPermEquiv f hf x hx hsplit hgen γ : Equiv.Perm (Fin n)) =
      galPermHom f hf x hx hsplit γ := by rfl
@[simp] theorem galPermHom_galPermEquiv_symm {hgen : IntermediateField.adjoin K (Set.range x) = ⊤}
    (σ : galPermGroup f hf x hx hsplit) :
    galPermHom f hf x hx hsplit ((galPermEquiv f hf x hx hsplit hgen).symm σ) = σ :=
  congrArg Subtype.val ((galPermEquiv f hf x hx hsplit hgen).apply_symm_apply σ)
/-- The Galois automorphism corresponding to `σ ∈ galPermGroup`. -/
noncomputable def galAutOfPerm (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ galPermGroup f hf x hx hsplit) : Gal(L/K) :=
  (galPermEquiv f hf x hx hsplit hgen).symm ⟨σ, hσ⟩
@[simp] theorem galPermHom_galAutOfPerm (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ galPermGroup f hf x hx hsplit) :
    galPermHom f hf x hx hsplit (galAutOfPerm hgen hσ) = σ :=
  galPermHom_galPermEquiv_symm ⟨σ, hσ⟩
end ImplicitPermRep2

private theorem minpoly_intermediateField_map_eq_prod_mul (f : K[X]) (hf : f ≠ 0) (x : Fin n → L)
    (hx : Function.Injective x)
    (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤) (M' : IntermediateField K L)
    {z : L} (hz : K⟮z⟯ = ⊤) (S : Finset (Equiv.Perm (Fin n))) (τ : Equiv.Perm (Fin n))
    (val : Equiv.Perm (Fin n) → L)
    (hmem : ∀ γ ∈ M'.fixingSubgroup, galPermHom f hf x hx hsplit γ * τ ∈ S)
    (hsurj : ∀ σ ∈ S, ∃ γ ∈ M'.fixingSubgroup, galPermHom f hf x hx hsplit γ * τ = σ)
    (hact : ∀ η : Gal(L/M'),
      η z = val (galPermHom f hf x hx hsplit (M'.fixingSubgroupEquiv.symm η).1 * τ)) :
    (minpoly M' z).map (algebraMap M' L) = ∏ σ ∈ S, (X - C (val σ)) := by
  have _ := finiteDimensional_of_split_adjoin f hf x hsplit hgen
  have _ := isGalois_of_split_adjoin f hf x hx hsplit hgen
  classical
  rw [TauCeti.minpoly_map_eq_prod_X_sub_C_of_adjoin_eq_top (K := M') (L := L)
    (IntermediateField.adjoin_eq_top_of_adjoin_eq_top K hz)]
  exact Finset.prod_bij
    (fun η _ ↦ galPermHom f hf x hx hsplit (M'.fixingSubgroupEquiv.symm η).1 * τ)
    (fun η _ ↦ hmem _ (M'.fixingSubgroupEquiv.symm η).2)
    (fun _ _ _ _ h ↦ M'.fixingSubgroupEquiv.symm.injective
      (Subtype.ext (galPermHom_injective f hf x hx hsplit hgen (mul_right_cancel h))))
    (fun σ hσ ↦ let ⟨γ, hγ, hγeq⟩ := hsurj σ hσ
      ⟨M'.fixingSubgroupEquiv ⟨γ, hγ⟩, Finset.mem_univ _, by simp [hγeq]⟩)
    (fun η _ ↦ by rw [hact])

/-- Finite-set view of a subgroup of `Equiv.Perm (Fin n)`. -/
noncomputable def permSubgroupFinset (S : Subgroup (Equiv.Perm (Fin n))) :
    Finset (Equiv.Perm (Fin n)) := by classical exact Finset.univ.filter (· ∈ S)
@[simp] theorem mem_permSubgroupFinset_iff {S : Subgroup (Equiv.Perm (Fin n))}
    {σ : Equiv.Perm (Fin n)} : σ ∈ permSubgroupFinset S ↔ σ ∈ S := by
  classical simp [permSubgroupFinset]
@[simp] theorem coe_permSubgroupFinset (S : Subgroup (Equiv.Perm (Fin n))) :
    (permSubgroupFinset S : Set (Equiv.Perm (Fin n))) = (S : Set (Equiv.Perm (Fin n))) := by
  ext σ; simp

/-- Every permuted linear form `V_σ = linearFormVal c x σ` is a primitive element of `L / K`. -/
theorem adjoin_linearFormVal_eq_top (c : Fin n → K) (f : K[X]) (hf : f ≠ 0) (x : Fin n → L)
    (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hinj : Function.Injective (linearFormVal c x)) (σ : Equiv.Perm (Fin n)) :
    IntermediateField.adjoin K {linearFormVal c x σ} = ⊤ := by
  refine le_antisymm le_top ?_; rw [← hgen, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  have hθ := aeval_thetaNumBase_div_eq c f hf x hsplit hinj (σ⁻¹ i) σ
  rw [show σ (σ⁻¹ i) = i by simp] at hθ; rw [← hθ]
  exact div_mem
    (IntermediateField.algebra_adjoin_le_adjoin K _ (aeval_mem_adjoin_singleton K _))
    (IntermediateField.algebra_adjoin_le_adjoin K _ (aeval_mem_adjoin_singleton K _))

section MinpolyProd
variable (c : Fin n → K) (f : K[X]) (hf : f ≠ 0) (x : Fin n → L) (hx : Function.Injective x)
  (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
  (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
  (hinj : Function.Injective (linearFormVal c x))
include hf hx hsplit hgen hinj

/-- Factorization of `(minpoly M V₁).map (algebraMap M L)` over `galPermSubgroup`. -/
theorem minpoly_intermediateField_map_eq_prod (M : IntermediateField K L) :
    (minpoly M (baseLinearForm c x)).map (algebraMap M L) =
      ∏ σ ∈ permSubgroupFinset (galPermSubgroup f hf x hx hsplit M.fixingSubgroup),
        (X - C (linearFormVal c x σ)) := by
  refine minpoly_intermediateField_map_eq_prod_mul f hf x hx hsplit hgen M
    (adjoin_baseLinearForm_eq_top c f hf x hsplit hgen hinj) _ 1 (linearFormVal c x)
    (fun γ hγ ↦ mem_permSubgroupFinset_iff.mpr ⟨γ, hγ, (mul_one _).symm⟩)
    (fun σ hσ ↦ by
      rcases mem_galPermSubgroup_iff.mp (mem_permSubgroupFinset_iff.mp hσ) with ⟨γ, hγ, rfl⟩
      exact ⟨γ, hγ, mul_one _⟩)
    fun η ↦ by
      have hgal : η (baseLinearForm c x) =
          (M.fixingSubgroupEquiv.symm η).1 (baseLinearForm c x) := rfl
      rw [hgal, gal_smul_baseLinearForm f hf x hx hsplit, mul_one]

/-- Characterization of the roots of `minpoly M V₁` in `L` as `{V_σ | σ ∈ galPermSubgroup}`. -/
theorem aeval_minpoly_intermediateField_eq_zero_iff (M : IntermediateField K L) (v : L) :
    aeval v (minpoly M (baseLinearForm c x)) = 0 ↔
      ∃ σ ∈ galPermSubgroup f hf x hx hsplit M.fixingSubgroup, v = linearFormVal c x σ := by
  rw [aeval_def, eval₂_eq_eval_map, minpoly_intermediateField_map_eq_prod c f hf x hx hsplit hgen
    hinj M, eval_prod]
  simp only [Finset.prod_eq_zero_iff, mem_permSubgroupFinset_iff, eval_sub, eval_X, eval_C,
    sub_eq_zero]

/-- Specialized root membership for `V_σ` over an intermediate field `M`. -/
theorem aeval_linearForm_minpoly_intermediateField_eq_zero_iff (M : IntermediateField K L)
    (σ : Equiv.Perm (Fin n)) :
    aeval (linearFormVal c x σ) (minpoly M (baseLinearForm c x)) = 0 ↔
      σ ∈ galPermSubgroup f hf x hx hsplit M.fixingSubgroup := by
  rw [aeval_minpoly_intermediateField_eq_zero_iff c f hf x hx hsplit hgen hinj M]
  exact ⟨fun ⟨τ, hτ, h⟩ ↦ (hinj h).symm ▸ hτ, fun hσ ↦ ⟨σ, hσ, rfl⟩⟩

/-- Factorization of `(minpoly K V₁).map (algebraMap K L)` over `galPermGroup`. -/
theorem minpoly_map_eq_prod_galPermGroup :
    (minpoly K (baseLinearForm c x)).map (algebraMap K L) =
      ∏ σ ∈ permSubgroupFinset (galPermGroup f hf x hx hsplit),
        (X - C (linearFormVal c x σ)) := by
  classical
  have _ := finiteDimensional_of_split_adjoin f hf x hsplit hgen
  have _ := isGalois_of_split_adjoin f hf x hx hsplit hgen
  rw [TauCeti.minpoly_map_eq_prod_X_sub_C_of_adjoin_eq_top (K := K) (L := L)
    (adjoin_baseLinearForm_eq_top c f hf x hsplit hgen hinj)]
  exact Finset.prod_bij (fun γ _ ↦ galPermHom f hf x hx hsplit γ)
    (fun γ _ ↦ mem_permSubgroupFinset_iff.mpr ⟨γ, rfl⟩)
    (fun _ _ _ _ h ↦ galPermHom_injective f hf x hx hsplit hgen h)
    (fun σ hσ ↦ let ⟨γ, hγ⟩ := mem_permSubgroupFinset_iff.mp hσ; ⟨γ, Finset.mem_univ _, hγ⟩)
    (fun γ _ ↦ by rw [gal_smul_baseLinearForm f hf x hx hsplit])

/-- Membership in `galPermGroup` characterizes when `V_σ` is a root of `minpoly K V₁`. -/
theorem aeval_linearForm_minpoly_eq_zero_iff (σ : Equiv.Perm (Fin n)) :
    aeval (linearFormVal c x σ) (minpoly K (baseLinearForm c x)) = 0 ↔
      σ ∈ galPermGroup f hf x hx hsplit := by
  rw [aeval_def, eval₂_eq_eval_map, minpoly_map_eq_prod_galPermGroup c f hf x hx hsplit hgen hinj,
    eval_prod]
  simp only [Finset.prod_eq_zero_iff, mem_permSubgroupFinset_iff, eval_sub, eval_X, eval_C,
    sub_eq_zero]
  exact ⟨fun ⟨τ, hτ, h⟩ ↦ (hinj h).symm ▸ hτ, fun hσ ↦ ⟨σ, hσ, rfl⟩⟩
end MinpolyProd
end GaloisRepresentation

section SectionFive
variable {n : ℕ} {K L : Type*} [Field K] [Field L] [Algebra K L]

private noncomputable def bivariateLiftOverAdjoin {M : IntermediateField K L} {r : L}
    (hr : IsIntegral M r) (P : M⟮r⟯[X]) : (M[X])[X] := by
  classical
  let pb := IntermediateField.adjoin.powerBasis hr
  exact ∑ k ∈ P.support, C (Classical.choose (pb.exists_eq_aeval' (P.coeff k))) * X ^ k

private theorem bivariateLiftOverAdjoin_map_gen {M : IntermediateField K L} {r : L}
    (hr : IsIntegral M r) (P : M⟮r⟯[X]) :
    (bivariateLiftOverAdjoin hr P).map
      (aeval (IntermediateField.AdjoinSimple.gen M r) : M[X] →ₐ[M] M⟮r⟯).toRingHom = P := by
  classical
  let pb := IntermediateField.adjoin.powerBasis hr
  rw [bivariateLiftOverAdjoin, Polynomial.map_sum]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans P.as_sum_support_C_mul_X_pow.symm
  have hspec := Classical.choose_spec (pb.exists_eq_aeval' (P.coeff k))
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, show (aeval (IntermediateField.AdjoinSimple.gen M r) : M[X] →ₐ[M] M⟮r⟯) _ =
      P.coeff k from hspec.symm]

private theorem algebraMap_aeval_gen_eq {M : IntermediateField K L} {r : L} (q : M[X]) :
    algebraMap M⟮r⟯ L (aeval (IntermediateField.AdjoinSimple.gen M r) q) = aeval r q :=
  RingHom.congr_fun (show (algebraMap M⟮r⟯ L).comp
      (aeval (IntermediateField.AdjoinSimple.gen M r) : M[X] →ₐ[M] M⟮r⟯).toRingHom =
      (aeval r : M[X] →ₐ[M] L).toRingHom by ext <;> simp) q

private theorem bivariateLiftOverAdjoin_map_eval {M : IntermediateField K L} {r : L}
    (hr : IsIntegral M r) (P : M⟮r⟯[X]) :
    (bivariateLiftOverAdjoin hr P).map (aeval r : M[X] →ₐ[M] L).toRingHom =
      P.map (algebraMap M⟮r⟯ L) := by
  have hring : (aeval r : M[X] →ₐ[M] L).toRingHom = (algebraMap M⟮r⟯ L).comp
      (aeval (IntermediateField.AdjoinSimple.gen M r) : M[X] →ₐ[M] M⟮r⟯).toRingHom := by
    ext <;> simp
  rw [hring, ← Polynomial.map_map, bivariateLiftOverAdjoin_map_gen hr P]

/-- Canonical `M`-algebra equivalence `M⟮r⟯ ≃ₐ[M] M⟮r'⟯` sending `r ↦ r'` when `r'` is a root of
`minpoly M r`. -/
noncomputable def adjoinEquivOfConjugate (M : IntermediateField K L) {r r' : L}
    (hr : IsIntegral M r) (hr' : aeval r' (minpoly M r) = 0) : M⟮r⟯ ≃ₐ[M] M⟮r'⟯ :=
  minpoly.algEquiv hr.isAlgebraic (minpoly.eq_of_root hr.isAlgebraic hr').symm
@[simp] theorem adjoinEquivOfConjugate_gen (M : IntermediateField K L) {r r' : L}
    (hr : IsIntegral M r) (hr' : aeval r' (minpoly M r) = 0) :
    adjoinEquivOfConjugate M hr hr' (IntermediateField.AdjoinSimple.gen M r) =
      IntermediateField.AdjoinSimple.gen M r' :=
  minpoly.algEquiv_apply hr.isAlgebraic (minpoly.eq_of_root hr.isAlgebraic hr').symm

/-- Algebraic lifting core of Galois' Proposition II: lifting `minpoly M⟮r⟯ V` and its quotient
factor to `(M[X])[X]` and applying `lemma_one_aeval_eq` yields the same factorized polynomial
relation at every conjugate root `r'` of `minpoly M r`. -/
theorem exists_bivariate_kern_and_conj (M : IntermediateField K L) {r r' V : L}
    (hr : IsIntegral M r) (hr' : aeval r' (minpoly M r) = 0) {F : M[X]}
    (hFV : aeval (aeval V F) (minpoly M⟮r⟯ V) = 0) :
    ∃ B S : (M[X])[X],
      B.map (aeval (IntermediateField.AdjoinSimple.gen M r) : M[X] →ₐ[M] M⟮r⟯).toRingHom =
        minpoly M⟮r⟯ V ∧
      B.map (aeval (IntermediateField.AdjoinSimple.gen M r') : M[X] →ₐ[M] M⟮r'⟯).toRingHom =
        (minpoly M⟮r⟯ V).map (adjoinEquivOfConjugate M hr hr').toRingHom ∧
      (B.map (aeval r : M[X] →ₐ[M] L).toRingHom).comp (F.map (algebraMap M L)) =
        B.map (aeval r : M[X] →ₐ[M] L).toRingHom *
          S.map (aeval r : M[X] →ₐ[M] L).toRingHom ∧
      (B.map (aeval r' : M[X] →ₐ[M] L).toRingHom).comp (F.map (algebraMap M L)) =
        B.map (aeval r' : M[X] →ₐ[M] L).toRingHom *
          S.map (aeval r' : M[X] →ₐ[M] L).toRingHom := by
  have hcomp_zero : aeval V ((minpoly M⟮r⟯ V).comp (F.map (algebraMap M M⟮r⟯))) = 0 := by
    rw [aeval_comp, aeval_map_algebraMap]; exact hFV
  obtain ⟨sr, hsr⟩ := minpoly.dvd M⟮r⟯ V hcomp_zero
  let B := bivariateLiftOverAdjoin hr (minpoly M⟮r⟯ V)
  let S := bivariateLiftOverAdjoin hr sr
  have hcomp_map : ∀ ψ : M[X] →ₐ[M] L,
      (B.comp (F.map C)).map ψ.toRingHom = (B.map ψ.toRingHom).comp (F.map (algebraMap M L)) :=
    fun ψ ↦ by
      rw [Polynomial.map_comp, Polynomial.map_map]; congr 1; ext a
      simp [← Polynomial.algebraMap_eq]
  have hsrL : (B.map (aeval r : M[X] →ₐ[M] L).toRingHom).comp (F.map (algebraMap M L)) =
      B.map (aeval r : M[X] →ₐ[M] L).toRingHom * S.map (aeval r : M[X] →ₐ[M] L).toRingHom := by
    have h := congrArg (Polynomial.map (algebraMap M⟮r⟯ L)) hsr
    rwa [Polynomial.map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq M M⟮r⟯ L,
      Polynomial.map_mul, ← bivariateLiftOverAdjoin_map_eval hr (minpoly M⟮r⟯ V),
      ← bivariateLiftOverAdjoin_map_eval hr sr] at h
  refine ⟨B, S, bivariateLiftOverAdjoin_map_gen hr _, ?_, hsrL, ?_⟩
  · have hring : (aeval (IntermediateField.AdjoinSimple.gen M r') : M[X] →ₐ[M] M⟮r'⟯).toRingHom =
        (adjoinEquivOfConjugate M hr hr').toRingHom.comp
          (aeval (IntermediateField.AdjoinSimple.gen M r) : M[X] →ₐ[M] M⟮r⟯).toRingHom := by
      ext <;> simp
    rw [hring, ← Polynomial.map_map, bivariateLiftOverAdjoin_map_gen hr _]
  · have hL : (B.comp (F.map C)).map (aeval r : M[X] →ₐ[M] L).toRingHom =
        (B * S).map (aeval r : M[X] →ₐ[M] L).toRingHom := by
      rw [hcomp_map, Polynomial.map_mul]; exact hsrL
    have hR : (B.comp (F.map C)).map (aeval r' : M[X] →ₐ[M] L).toRingHom =
        (B * S).map (aeval r' : M[X] →ₐ[M] L).toRingHom := by
      ext k; have hk := congrArg (fun P : L[X] ↦ P.coeff k) hL
      simp only [coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hk ⊢
      exact lemma_one_aeval_eq hk hr'
    rwa [hcomp_map, Polynomial.map_mul] at hR

/-- Root invariance under conjugation: if `B, S : (M[X])[X]` satisfy the lifted factorization
`(B.map (aeval r')).comp (F.map _) = B.map (aeval r') * S.map (aeval r')` at `r'` and `V'` is a
root of `B.map (aeval r')`, then `F(V')` is also a root. -/
theorem root_invariance_of_conjugate (M : IntermediateField K L) {r' V' : L} {F : M[X]}
    {B S : (M[X])[X]}
    (hkern2 : (B.map (aeval r' : M[X] →ₐ[M] L).toRingHom).comp (F.map (algebraMap M L)) =
      B.map (aeval r' : M[X] →ₐ[M] L).toRingHom * S.map (aeval r' : M[X] →ₐ[M] L).toRingHom)
    (hV' : (B.map (aeval r' : M[X] →ₐ[M] L).toRingHom).eval V' = 0) :
    (B.map (aeval r' : M[X] →ₐ[M] L).toRingHom).eval (aeval V' F) = 0 := by
  have hev : aeval V' F = (F.map (algebraMap M L)).eval V' := by rw [aeval_def, eval₂_eq_eval_map]
  rw [hev, ← eval_comp, hkern2, eval_mul, hV', zero_mul]

/-- Under a Galois automorphism `γ : Gal(L/M)` sending `r ↦ r'`, the conjugated polynomial
`B.map (aeval r')` equals `(minpoly M⟮r'⟯ (γ V)).map (algebraMap M⟮r'⟯ L)`. -/
theorem minpoly_adjoin_conjugate_eq (M : IntermediateField K L) {r r' V : L}
    (hr : IsIntegral M r) (hV : IsIntegral M⟮r⟯ V) (hr' : aeval r' (minpoly M r) = 0)
    (γ : Gal(L/M)) (hγ : γ r = r') :
    ((minpoly M⟮r⟯ V).map (adjoinEquivOfConjugate M hr hr').toRingHom).map
        (algebraMap M⟮r'⟯ L) =
      (minpoly M⟮r'⟯ (γ V)).map (algebraMap M⟮r'⟯ L) := by
  congr 1; let φ := adjoinEquivOfConjugate M hr hr'
  have hφ_eq : ∀ z : M⟮r⟯, algebraMap M⟮r'⟯ L (φ z) = γ (algebraMap M⟮r⟯ L z) := fun z ↦ by
    obtain ⟨q, rfl⟩ := (IntermediateField.adjoin.powerBasis hr).exists_eq_aeval' z
    rw [IntermediateField.adjoin.powerBasis_gen, ← Polynomial.aeval_algHom_apply,
      adjoinEquivOfConjugate_gen, algebraMap_aeval_gen_eq, algebraMap_aeval_gen_eq,
      ← Polynomial.aeval_algHom_apply, hγ]
  have haeval_map : ∀ P : M⟮r⟯[X], aeval (γ V) (P.map φ.toRingHom) = γ (aeval V P) := fun P ↦ by
    have hcomp :
        (algebraMap M⟮r'⟯ L).comp φ.toRingHom = γ.toRingHom.comp (algebraMap M⟮r⟯ L) := by
      ext z; exact hφ_eq z
    change eval₂ (algebraMap M⟮r'⟯ L) (γ.toRingHom V) (P.map φ.toRingHom) =
      γ.toRingHom (aeval V P)
    rw [eval₂_map, hcomp, ← Polynomial.hom_eval₂, ← aeval_def]
  refine minpoly.unique M⟮r'⟯ (γ V) ((minpoly.monic hV).map φ.toRingHom)
    (by rw [haeval_map, minpoly.aeval, map_zero]) fun Q hQ hQ0 ↦ ?_
  have hid : φ.toRingHom.comp φ.symm.toRingHom = RingHom.id _ := by ext z; simp
  have hQ' : aeval V (Q.map φ.symm.toRingHom) = 0 := γ.injective (by
    rw [map_zero, ← haeval_map, Polynomial.map_map, hid, Polynomial.map_id, hQ0])
  have hdvd := map_dvd φ.toRingHom (minpoly.dvd M⟮r⟯ V hQ')
  rw [Polynomial.map_map, hid, Polynomial.map_id] at hdvd
  exact degree_le_of_dvd hdvd hQ.ne_zero

section PhiAndSubst
variable (c : Fin n → K) (f : K[X]) (hf : f ≠ 0) (x : Fin n → L)
  (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
include hf hsplit

/-- For ANY `F : K[X]` satisfying `F(V₁) = V_p`, evaluating `F` at any root `V_q` of
`minpoly K V₁` gives `V_{q * p}`. -/
theorem aeval_root_minpoly_eq_of_aeval_base (hinj : Function.Injective (linearFormVal c x))
    {p q : Equiv.Perm (Fin n)} {F : K[X]}
    (hFV : aeval (baseLinearForm c x) F = linearFormVal c x p)
    (hq : aeval (linearFormVal c x q) (minpoly K (baseLinearForm c x)) = 0) :
    aeval (linearFormVal c x q) F = linearFormVal c x (q * p) := by
  have h1 := aeval_phiNumPoly_eq c f hf x hsplit p 1
  rw [← baseLinearForm_eq, one_mul, ← hFV] at h1
  have hlem := lemma_one_aeval_eq (P := phiNumPoly c (thetaNumBase c f) p)
    (Q := F * thetaDenomBase c f) (by simpa [map_mul] using h1) hq
  rw [map_mul, aeval_phiNumPoly_eq c f hf x hsplit p q] at hlem
  exact mul_right_cancel₀ (aeval_thetaDenomBase_ne_zero c f hf x hsplit hinj q) hlem.symm

/-- Cleared-denominator composition identity `φ_μ(F(v')) = φ_{p * μ}(v')` via
`lemma_one_aeval_eq` for every `F` with `F(V₁) = V_p` and every root `v'` of `minpoly K V₁`. -/
theorem phiNumPoly_comp_cleared_eq {p : Equiv.Perm (Fin n)} {F : K[X]}
    (hFV : aeval (baseLinearForm c x) F = linearFormVal c x p) (μ : Equiv.Perm (Fin n)) {v' : L}
    (hv' : aeval v' (minpoly K (baseLinearForm c x)) = 0) :
    aeval (aeval v' F) (phiNumPoly c (thetaNumBase c f) μ) * aeval v' (thetaDenomBase c f) =
      aeval v' (phiNumPoly c (thetaNumBase c f) (p * μ)) *
        aeval (aeval v' F) (thetaDenomBase c f) := by
  let P := (phiNumPoly c (thetaNumBase c f) μ).comp F * thetaDenomBase c f
  let Q := phiNumPoly c (thetaNumBase c f) (p * μ) * (thetaDenomBase c f).comp F
  have hbase : aeval (baseLinearForm c x) P = aeval (baseLinearForm c x) Q := by
    simp only [P, Q, map_mul, aeval_comp, hFV]
    rw [aeval_phiNumPoly_eq c f hf x hsplit μ p, baseLinearForm_eq,
      aeval_phiNumPoly_eq c f hf x hsplit (p * μ) 1, one_mul]; ring
  simpa only [P, Q, map_mul, aeval_comp] using lemma_one_aeval_eq hbase hv'

/-- Rational composition identity `φ_μ(F(V_q)) = φ_{p * μ}(V_q)` whenever `F(V₁) = V_p`,
`linearFormVal c x` is injective, and `V_q` is a root of `minpoly K V₁`. -/
theorem phiNumPoly_comp_div_eq (hinj : Function.Injective (linearFormVal c x))
    {p q : Equiv.Perm (Fin n)} {F : K[X]}
    (hFV : aeval (baseLinearForm c x) F = linearFormVal c x p) (μ : Equiv.Perm (Fin n))
    (hq : aeval (linearFormVal c x q) (minpoly K (baseLinearForm c x)) = 0) :
    aeval (aeval (linearFormVal c x q) F) (phiNumPoly c (thetaNumBase c f) μ) /
        aeval (aeval (linearFormVal c x q) F) (thetaDenomBase c f) =
      aeval (linearFormVal c x q) (phiNumPoly c (thetaNumBase c f) (p * μ)) /
        aeval (linearFormVal c x q) (thetaDenomBase c f) := by
  have hd2 : aeval (aeval (linearFormVal c x q) F) (thetaDenomBase c f) ≠ 0 := by
    rw [aeval_root_minpoly_eq_of_aeval_base c f hf x hsplit hinj hFV hq]
    exact aeval_thetaDenomBase_ne_zero c f hf x hsplit hinj (q * p)
  exact (div_eq_div_iff hd2 (aeval_thetaDenomBase_ne_zero c f hf x hsplit hinj q)).mpr
    (phiNumPoly_comp_cleared_eq c f hf x hsplit hFV μ hq)
end PhiAndSubst

/-- Substitution equality from common right multipliers: if `p₃ * μ = p₁ * ν` and
`p₄ * μ = p₂ * ν` in a group `G`, then `subst p₃ p₄ = subst p₁ p₂`. -/
theorem subst_eq_of_mul_eq {G : Type*} [Group G] {p₁ p₂ p₃ p₄ μ ν : G}
    (h13 : p₃ * μ = p₁ * ν) (h24 : p₄ * μ = p₂ * ν) : subst p₃ p₄ = subst p₁ p₂ := by
  rw [← subst_mul_right p₃ p₄ μ, h13, h24, subst_mul_right]
/-- Right-cancellation specialization of `subst_eq_of_mul_eq`: `subst p (q * p) = subst 1 q`
for any `p, q : G`. -/
theorem subst_perm_mul_left_eq {G : Type*} [Group G] (p q : G) :
    subst p (q * p) = subst 1 q :=
  subst_eq_of_mul_eq (μ := 1) (ν := p) ((mul_one p).trans (one_mul p).symm) (mul_one (q * p))
/-- Left-action linear-form version: the substitution sending `F(V₁) = V_p` to
`F(V_q) = V_{q * p}` acts identically to the substitution sending `V₁` to `V_q`. -/
theorem substLinearForm_perm_mul_left_eq (p q : Equiv.Perm (Fin n)) (c : Fin n → K)
    (x : Fin n → L) (r : Equiv.Perm (Fin n)) :
    substLinearForm p (q * p) c x r = substLinearForm 1 q c x r :=
  substLinearForm_mul_right 1 q p c x r
end SectionFive

section SectionSix
variable {n : ℕ} {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem mem_conj_subgroup_iff {G : Type*} [Group G] (a : G) (H : Subgroup G) (x : G) :
    x ∈ MulAut.conj a • H ↔ a⁻¹ * x * a ∈ H := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, ← map_inv,
    MulAut.conj_apply, inv_inv]

private theorem adjoin_galAut_eq_top {α : L} (hα : IntermediateField.adjoin K {α} = ⊤)
    (γ : Gal(L/K)) : IntermediateField.adjoin K {γ α} = ⊤ := by
  have hmap := IntermediateField.adjoin_map (E := L) K {α} γ.toAlgHom
  rw [Set.image_singleton, AlgEquiv.coe_toAlgHom] at hmap; rw [← hmap, hα]
  ext z; simp only [IntermediateField.mem_map, IntermediateField.mem_top, true_and, iff_true]
  exact ⟨γ.symm z, γ.apply_symm_apply z⟩

/-- Left-coset finite set `a • H` inside `Equiv.Perm (Fin n)`. -/
noncomputable def permLeftCosetFinset (H : Subgroup (Equiv.Perm (Fin n)))
    (a : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) := by
  classical exact Finset.univ.filter (· ∈ a • (H : Set (Equiv.Perm (Fin n))))
/-- Right-coset finite set `H * a` inside `Equiv.Perm (Fin n)`. -/
noncomputable def permRightCosetFinset (H : Subgroup (Equiv.Perm (Fin n)))
    (a : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) := by
  classical exact Finset.univ.filter (· ∈ MulOpposite.op a • (H : Set (Equiv.Perm (Fin n))))
@[simp] theorem mem_permLeftCosetFinset_iff {H : Subgroup (Equiv.Perm (Fin n))}
    {a σ : Equiv.Perm (Fin n)} :
    σ ∈ permLeftCosetFinset H a ↔ σ ∈ a • (H : Set (Equiv.Perm (Fin n))) := by
  classical simp [permLeftCosetFinset]
@[simp] theorem mem_permRightCosetFinset_iff {H : Subgroup (Equiv.Perm (Fin n))}
    {a σ : Equiv.Perm (Fin n)} :
    σ ∈ permRightCosetFinset H a ↔ σ ∈ MulOpposite.op a • (H : Set (Equiv.Perm (Fin n))) := by
  classical simp [permRightCosetFinset]
@[simp] theorem coe_permLeftCosetFinset (H : Subgroup (Equiv.Perm (Fin n)))
    (a : Equiv.Perm (Fin n)) :
    (permLeftCosetFinset H a : Set (Equiv.Perm (Fin n))) =
      a • (H : Set (Equiv.Perm (Fin n))) := by
  ext σ; simp
@[simp] theorem coe_permRightCosetFinset (H : Subgroup (Equiv.Perm (Fin n)))
    (a : Equiv.Perm (Fin n)) :
    (permRightCosetFinset H a : Set (Equiv.Perm (Fin n))) =
      MulOpposite.op a • (H : Set (Equiv.Perm (Fin n))) := by
  ext σ; simp

private theorem galPermSubgroup_conj (f : K[X]) (hf : f ≠ 0) (x : Fin n → L)
    (hx : Function.Injective x)
    (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
    (γ : Gal(L/K)) (H : Subgroup Gal(L/K)) :
    galPermSubgroup f hf x hx hsplit (MulAut.conj γ • H) =
      MulAut.conj (galPermHom f hf x hx hsplit γ) • galPermSubgroup f hf x hx hsplit H := by
  ext σ; rw [mem_galPermSubgroup_iff, mem_conj_subgroup_iff, mem_galPermSubgroup_iff]
  refine ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨γ⁻¹ * δ * γ, (mem_conj_subgroup_iff _ _ _).mp hδ, by
      simp [← h, mul_assoc]⟩,
    fun ⟨η, hη, hσ⟩ ↦ ⟨γ * η * γ⁻¹, (mem_conj_subgroup_iff _ _ _).mpr (by
      simpa [mul_assoc] using hη), by simp [mul_assoc, hσ]⟩⟩

/-- If `W ⊆ galPermGroup`, then its *groupe de substitutions* is a subgroup of `galPermGroup`. -/
theorem substitutionSubgroup_le_galPermGroup_of_subset (f : K[X]) (hf : f ≠ 0) (x : Fin n → L)
    (hx : Function.Injective x)
    (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
    {W : Set (Equiv.Perm (Fin n))} (hW : IsGroupeDePermutations W)
    (hWsub : W ⊆ (galPermGroup f hf x hx hsplit : Set _)) :
    substitutionSubgroup W hW ≤ galPermGroup f hf x hx hsplit := by
  intro s hs; rw [mem_substitutionSubgroup_iff, mem_groupeDeSubstitutions_iff] at hs
  rcases hs with ⟨p, hp, q, hq, rfl⟩; rw [subst_def]
  exact (galPermGroup f hf x hx hsplit).mul_mem (hWsub hq)
    ((galPermGroup f hf x hx hsplit).inv_mem (hWsub hp))

section CosetImagesAndProp
variable (c : Fin n → K) (f : K[X]) (hf : f ≠ 0) (x : Fin n → L) (hx : Function.Injective x)
  (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
  (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
  (hinj : Function.Injective (linearFormVal c x))
include hf hx hsplit hgen hinj

/-- Over an intermediate field `M`, the roots of `minpoly M V₁` in `L` equal
`{F_σ(V₁) | σ ∈ H}` where `H = galPermSubgroup M.fixingSubgroup`. -/
theorem image_permReprPoly_root_eq (M : IntermediateField K L) :
    let _ : FiniteDimensional K L := finiteDimensional_of_split_adjoin f hf x hsplit hgen
    let hv := adjoin_baseLinearForm_eq_top c f hf x hsplit hgen hinj
    (fun σ ↦ aeval (baseLinearForm c x) (permReprPoly c x hv σ)) ''
        (galPermSubgroup f hf x hx hsplit M.fixingSubgroup : Set _) =
      {v : L | aeval v (minpoly M (baseLinearForm c x)) = 0} := by
  let _ := finiteDimensional_of_split_adjoin f hf x hsplit hgen
  let hv := adjoin_baseLinearForm_eq_top c f hf x hsplit hgen hinj
  ext v; simp only [Set.mem_image, SetLike.mem_coe, Set.mem_ofPred_eq]
  rw [aeval_minpoly_intermediateField_eq_zero_iff c f hf x hx hsplit hgen hinj M]
  exact ⟨fun ⟨σ, hσ, h⟩ ↦ ⟨σ, hσ, h.symm.trans (permReprPoly_aeval c x hv σ)⟩,
    fun ⟨σ, hσ, h⟩ ↦ ⟨σ, hσ, (permReprPoly_aeval c x hv σ).trans h.symm⟩⟩

/-- For `πj ∈ galPermGroup`, evaluating `{F_σ | σ ∈ H}` at `V_{πj}` yields the left-coset
image `{V_τ | τ ∈ πj • H}` where `H = galPermSubgroup M.fixingSubgroup`. -/
theorem image_permReprPoly_at_root_eq_leftCoset (M : IntermediateField K L)
    {πj : Equiv.Perm (Fin n)} (hπj : πj ∈ galPermGroup f hf x hx hsplit) :
    let _ : FiniteDimensional K L := finiteDimensional_of_split_adjoin f hf x hsplit hgen
    let hv := adjoin_baseLinearForm_eq_top c f hf x hsplit hgen hinj
    (fun σ ↦ aeval (linearFormVal c x πj) (permReprPoly c x hv σ)) ''
        (galPermSubgroup f hf x hx hsplit M.fixingSubgroup : Set _) =
      (linearFormVal c x) ''
        (πj • (galPermSubgroup f hf x hx hsplit M.fixingSubgroup : Set _)) := by
  let _ := finiteDimensional_of_split_adjoin f hf x hsplit hgen
  let hv := adjoin_baseLinearForm_eq_top c f hf x hsplit hgen hinj
  have hroot := (aeval_linearForm_minpoly_eq_zero_iff c f hf x hx hsplit hgen hinj πj).mpr hπj
  ext v; simp only [Set.mem_image, SetLike.mem_coe, mem_leftCoset_iff]
  refine ⟨fun ⟨σ, hσ, h⟩ ↦ ⟨πj * σ, by simpa using hσ,
      (permReprPoly_aeval_root_minpoly c f hf x hsplit hinj hv σ πj hroot).symm.trans h⟩,
    fun ⟨τ, hτ, h⟩ ↦ ⟨πj⁻¹ * τ, hτ, ?_⟩⟩
  rw [permReprPoly_aeval_root_minpoly c f hf x hsplit hinj hv (πj⁻¹ * τ) πj hroot,
    mul_inv_cancel_left, h]

omit hinj in
/-- The left coset `πj • H` is a *groupe de permutations* whose *groupe de substitutions* is
`MulAut.conj πj • H = galPermSubgroup (M.map γj.toAlgHom).fixingSubgroup`. -/
theorem substitutionSubgroup_leftCoset_galPermSubgroup (M : IntermediateField K L)
    (γj : Gal(L/K)) :
    let H := galPermSubgroup f hf x hx hsplit M.fixingSubgroup
    let πj := galPermHom f hf x hx hsplit γj
    IsGroupeDePermutations (πj • (H : Set (Equiv.Perm (Fin n)))) ∧
      substitutionSubgroup (πj • (H : Set (Equiv.Perm (Fin n))))
          (isGroupeDePermutations_leftCoset H πj) =
        galPermSubgroup f hf x hx hsplit (M.map γj.toAlgHom).fixingSubgroup := by
  have _ : IsGalois K L := isGalois_of_split_adjoin f hf x hx hsplit hgen
  refine ⟨isGroupeDePermutations_leftCoset _ _, ?_⟩
  rw [substitutionSubgroup_leftCoset, IsGalois.map_fixingSubgroup M γj,
    galPermSubgroup_conj f hf x hx hsplit]

/-- Factorization over the conjugate field `M.map γj.toAlgHom` corresponding to `πj • H`. -/
theorem minpoly_map_conjField_eq_prod_leftCoset (M : IntermediateField K L) (γj : Gal(L/K)) :
    (minpoly (M.map γj.toAlgHom)
      (linearFormVal c x (galPermHom f hf x hx hsplit γj))).map
        (algebraMap (M.map γj.toAlgHom) L) =
      ∏ τ ∈ permLeftCosetFinset (galPermSubgroup f hf x hx hsplit M.fixingSubgroup)
        (galPermHom f hf x hx hsplit γj), (X - C (linearFormVal c x τ)) := by
  have _ := isGalois_of_split_adjoin f hf x hx hsplit hgen
  let πj := galPermHom f hf x hx hsplit γj; let M' := M.map γj.toAlgHom
  have hfix : M'.fixingSubgroup = MulAut.conj γj • M.fixingSubgroup :=
    IsGalois.map_fixingSubgroup M γj
  refine minpoly_intermediateField_map_eq_prod_mul f hf x hx hsplit hgen M'
    (adjoin_linearFormVal_eq_top c f hf x hsplit hgen hinj πj) _ πj (linearFormVal c x)
    (fun γ hγ ↦ by
      rw [hfix, mem_conj_subgroup_iff] at hγ
      simp only [mem_permLeftCosetFinset_iff, mem_leftCoset_iff, SetLike.mem_coe,
        mem_galPermSubgroup_iff]
      exact ⟨γj⁻¹ * γ * γj, hγ, by simp [πj, mul_assoc]⟩)
    (fun τ hτ ↦ by
      rw [mem_permLeftCosetFinset_iff, mem_leftCoset_iff, SetLike.mem_coe,
        mem_galPermSubgroup_iff] at hτ
      rcases hτ with ⟨δ, hδ, hδ_eq⟩
      exact ⟨γj * δ * γj⁻¹,
        hfix ▸ (mem_conj_subgroup_iff _ _ _).mpr (by simpa [mul_assoc] using hδ),
        by simp [πj, hδ_eq, mul_assoc]⟩)
    fun η ↦ by
      have hgal : η (linearFormVal c x πj) =
          (M'.fixingSubgroupEquiv.symm η).1 (linearFormVal c x πj) := rfl
      rw [hgal, gal_smul_linearFormVal f hf x hx hsplit]

omit hinj in
private theorem minpoly_fixedField_rightCoset_aux (W : Finset (Equiv.Perm (Fin n)))
    (hW : IsGroupeDePermutations (W : Set (Equiv.Perm (Fin n))))
    (hS : substitutionSubgroup (W : Set (Equiv.Perm (Fin n))) hW ≤ galPermGroup f hf x hx hsplit)
    {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ W) {z : L} (hz : K⟮z⟯ = ⊤) (val : Equiv.Perm (Fin n) → L)
    (hact : ∀ η : Gal(L/IntermediateField.fixedField
        ((substitutionSubgroup (W : Set (Equiv.Perm (Fin n))) hW).comap
          (galPermHom f hf x hx hsplit))),
      η z = val (galPermHom f hf x hx hsplit
        ((IntermediateField.fixedField _).fixingSubgroupEquiv.symm η).1 * τ)) :
    let S := substitutionSubgroup (W : Set (Equiv.Perm (Fin n))) hW
    let M := IntermediateField.fixedField (S.comap (galPermHom f hf x hx hsplit))
    (minpoly M z).map (algebraMap M L) = ∏ σ ∈ W, (X - C (val σ)) := by
  have _ := finiteDimensional_of_split_adjoin f hf x hsplit hgen
  have _ := isGalois_of_split_adjoin f hf x hx hsplit hgen
  let S := substitutionSubgroup (W : Set (Equiv.Perm (Fin n))) hW
  let M := IntermediateField.fixedField (S.comap (galPermHom f hf x hx hsplit))
  have hfix : M.fixingSubgroup = S.comap (galPermHom f hf x hx hsplit) :=
    IntermediateField.fixingSubgroup_fixedField _
  have hcos : (W : Set (Equiv.Perm (Fin n))) =
      MulOpposite.op τ • (S : Set (Equiv.Perm (Fin n))) :=
    eq_rightCoset_substitutionSubgroup hW hτ
  refine minpoly_intermediateField_map_eq_prod_mul f hf x hx hsplit hgen M hz W τ val
    (fun γ hγ ↦ by
      rw [hfix, Subgroup.mem_comap] at hγ
      rw [← Finset.mem_coe, hcos, mem_rightCoset_iff]; simpa using hγ)
    (fun σ hσ ↦ by
      rw [← Finset.mem_coe, hcos, mem_rightCoset_iff, SetLike.mem_coe] at hσ
      obtain ⟨γ, hγ⟩ := hS hσ
      exact ⟨γ, by rw [hfix, Subgroup.mem_comap, hγ]; exact hσ, by simp [hγ]⟩) hact

/-- Minimal-polynomial descent for a *groupe de permutations*: for any finite `W` satisfying
`IsGroupeDePermutations` whose *groupe de substitutions* `S` lies in `galPermGroup`, with `M`
the fixed field corresponding to `S`, every `τ ∈ W` satisfies
`(minpoly M V_τ).map (algebraMap M L) = ∏ σ ∈ W, (X - C (V_σ))`. -/
theorem minpoly_fixedField_map_eq_prod_of_isGroupeDePermutations (W : Finset (Equiv.Perm (Fin n)))
    (hW : IsGroupeDePermutations (W : Set (Equiv.Perm (Fin n))))
    (hS : substitutionSubgroup (W : Set (Equiv.Perm (Fin n))) hW ≤ galPermGroup f hf x hx hsplit)
    {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ W) :
    let M := IntermediateField.fixedField
      ((substitutionSubgroup (W : Set (Equiv.Perm (Fin n))) hW).comap
        (galPermHom f hf x hx hsplit))
    (minpoly M (linearFormVal c x τ)).map (algebraMap M L) =
      ∏ σ ∈ W, (X - C (linearFormVal c x σ)) :=
  minpoly_fixedField_rightCoset_aux f hf x hx hsplit hgen W hW hS hτ
    (adjoin_linearFormVal_eq_top c f hf x hsplit hgen hinj τ) (linearFormVal c x) fun η ↦ by
      have hgal : η (linearFormVal c x τ) =
          ((IntermediateField.fixedField _).fixingSubgroupEquiv.symm η).1
            (linearFormVal c x τ) := rfl
      rw [hgal, gal_smul_linearFormVal f hf x hx hsplit]

/-- Existence of a common minimal polynomial `g_M : M[X]` descending `∏ σ ∈ W, (X - C (V_σ))`. -/
theorem exists_poly_mem_fixedField_of_isGroupeDePermutations (W : Finset (Equiv.Perm (Fin n)))
    (hW : IsGroupeDePermutations (W : Set (Equiv.Perm (Fin n))))
    (hS :
      substitutionSubgroup (W : Set (Equiv.Perm (Fin n))) hW ≤ galPermGroup f hf x hx hsplit) :
    let M := IntermediateField.fixedField
      ((substitutionSubgroup (W : Set (Equiv.Perm (Fin n))) hW).comap
        (galPermHom f hf x hx hsplit))
    ∃ gM : M[X],
      gM.map (algebraMap M L) = ∏ σ ∈ W, (X - C (linearFormVal c x σ)) ∧
        ∀ τ ∈ W, minpoly M (linearFormVal c x τ) = gM := by
  rcases hW.nonempty with ⟨τ₀, hτ₀⟩
  let M := IntermediateField.fixedField
    ((substitutionSubgroup (W : Set (Equiv.Perm (Fin n))) hW).comap
      (galPermHom f hf x hx hsplit))
  refine ⟨minpoly M (linearFormVal c x τ₀),
    minpoly_fixedField_map_eq_prod_of_isGroupeDePermutations c f hf x hx hsplit hgen hinj W hW hS
      hτ₀, fun τ hτ ↦ Polynomial.map_injective (algebraMap M L) (algebraMap M L).injective ?_⟩
  rw [minpoly_fixedField_map_eq_prod_of_isGroupeDePermutations c f hf x hx hsplit hgen hinj W hW
      hS hτ,
    minpoly_fixedField_map_eq_prod_of_isGroupeDePermutations c f hf x hx hsplit hgen hinj W hW
      hS hτ₀]

private noncomputable def clearedMvPoly (c : Fin n → K) (f : K[X])
    (δ : MvPolynomial (Fin n) K) (d : ℕ) : K[X] :=
  ∑ m ∈ δ.support, C (δ.coeff m) *
    (∏ s : Fin n, thetaNumBase c f s ^ m s) * thetaDenomBase c f ^ (d - ∑ s : Fin n, m s)

omit hx hgen in
private theorem aeval_clearedMvPoly_eq (δ : MvPolynomial (Fin n) K) (d : ℕ)
    (hd : ∀ m ∈ δ.support, ∑ s : Fin n, m s ≤ d) (q : Equiv.Perm (Fin n)) :
    aeval (linearFormVal c x q) (clearedMvPoly c f δ d) =
      (aeval (linearFormVal c x q) (thetaDenomBase c f)) ^ d * MvPolynomial.aeval (x ∘ q) δ := by
  have hnum : ∀ s : Fin n, aeval (linearFormVal c x q) (thetaNumBase c f s) =
      x (q s) * aeval (linearFormVal c x q) (thetaDenomBase c f) := fun s ↦
    (div_eq_iff (aeval_thetaDenomBase_ne_zero c f hf x hsplit hinj q)).mp
      (aeval_thetaNumBase_div_eq c f hf x hsplit hinj s q)
  rw [clearedMvPoly, map_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hsupp : (∏ i ∈ m.support, x (q i) ^ m i) = ∏ s : Fin n, x (q s) ^ m s :=
    Finset.prod_subset (Finset.subset_univ _) fun s _ hs ↦ by
      rw [Finsupp.notMem_support_iff.mp hs, pow_zero]
  simp only [map_mul, aeval_C, map_prod, map_pow, hnum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Function.comp_apply, hsupp]
  rw [mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_of_le (hd m hm)]; ring

/-- Galois evaluation compatibility for multivariate and univariate representations: if
`δ(x) = α = F(V₁)`, then for every `σ ∈ galPermGroup`, `δ(x ∘ σ) = F(V_σ) = γ_σ(α)`. -/
theorem mvPolynomial_aeval_comp_perm_eq {α : L} (δ : MvPolynomial (Fin n) K)
    (hδ : MvPolynomial.aeval x δ = α) {F : K[X]} (hF : aeval (baseLinearForm c x) F = α)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ galPermGroup f hf x hx hsplit) :
    MvPolynomial.aeval (x ∘ σ) δ = aeval (linearFormVal c x σ) F ∧
      aeval (linearFormVal c x σ) F = galAutOfPerm hgen hσ α := by
  let d := δ.support.sup (fun m : Fin n →₀ ℕ ↦ ∑ s : Fin n, m s)
  have hd : ∀ m ∈ δ.support, ∑ s : Fin n, m s ≤ d :=
    fun _ hm ↦ Finset.le_sup (f := fun m : Fin n →₀ ℕ ↦ ∑ s : Fin n, m s) hm
  have hbase : aeval (baseLinearForm c x) (clearedMvPoly c f δ d) =
      aeval (baseLinearForm c x) (thetaDenomBase c f ^ d * F) := by
    rw [baseLinearForm_eq, aeval_clearedMvPoly_eq c f hf x hsplit hinj δ d hd 1,
      show x ∘ (1 : Equiv.Perm (Fin n)) = x from rfl, hδ, map_mul, map_pow, hF]
  have hlem := lemma_one_aeval_eq hbase
    ((aeval_linearForm_minpoly_eq_zero_iff c f hf x hx hsplit hgen hinj σ).mpr hσ)
  rw [aeval_clearedMvPoly_eq c f hf x hsplit hinj δ d hd σ, map_mul, map_pow] at hlem
  refine ⟨mul_left_cancel₀ (pow_ne_zero d
    (aeval_thetaDenomBase_ne_zero c f hf x hsplit hinj σ)) hlem, ?_⟩
  rw [← hF, ← Polynomial.aeval_algHom_apply, gal_smul_baseLinearForm f hf x hx hsplit,
    galPermHom_galAutOfPerm]

/-- Independence of multivariate and univariate polynomial representations of `α` under the
action of every `σ ∈ galPermGroup`. -/
theorem repr_independence_of_mvPolynomial {α : L} (δ ε : MvPolynomial (Fin n) K)
    (hδ : MvPolynomial.aeval x δ = α) (hε : MvPolynomial.aeval x ε = α)
    {F G : K[X]} (hF : aeval (baseLinearForm c x) F = α) (hG : aeval (baseLinearForm c x) G = α)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ galPermGroup f hf x hx hsplit) :
    MvPolynomial.aeval (x ∘ σ) δ = MvPolynomial.aeval (x ∘ σ) ε ∧
      aeval (linearFormVal c x σ) F = aeval (linearFormVal c x σ) G := by
  obtain ⟨h1, h2⟩ := mvPolynomial_aeval_comp_perm_eq c f hf x hx hsplit hgen hinj δ hδ hF hσ
  obtain ⟨h3, h4⟩ := mvPolynomial_aeval_comp_perm_eq c f hf x hx hsplit hgen hinj ε hε hG hσ
  exact ⟨h1.trans (h2.trans (h3.trans h4).symm), h2.trans h4.symm⟩

/-- Primitive-element descent for a *groupe de permutations* `W ⊆ galPermGroup`: for any
primitive element `α : L` and fixed field `M` of the substitution subgroup of `W`,
`∏ σ ∈ W, (X - C (F_α(V_σ)))` descends to `M[X]` and equals
`(minpoly M (γ_τ α)).map (algebraMap M L)` for every `τ ∈ W`. -/
theorem minpoly_fixedField_primitive_map_eq_prod (W : Finset (Equiv.Perm (Fin n)))
    (hW : IsGroupeDePermutations (W : Set (Equiv.Perm (Fin n))))
    (hWsub : (W : Set (Equiv.Perm (Fin n))) ⊆ (galPermGroup f hf x hx hsplit : Set _))
    {α : L} (hα : IntermediateField.adjoin K {α} = ⊤) {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ W) :
    let _ : FiniteDimensional K L := finiteDimensional_of_split_adjoin f hf x hsplit hgen
    let hv := adjoin_baseLinearForm_eq_top c f hf x hsplit hgen hinj
    let Fα := reprPoly (baseLinearForm c x) hv α
    let S := substitutionSubgroup (W : Set (Equiv.Perm (Fin n))) hW
    let M := IntermediateField.fixedField (S.comap (galPermHom f hf x hx hsplit))
    let γτ := galAutOfPerm hgen (hWsub hτ)
    (minpoly M (γτ α)).map (algebraMap M L) =
      ∏ σ ∈ W, (X - C (aeval (linearFormVal c x σ) Fα)) ∧
      ∏ σ ∈ W.attach,
          (X - C (galAutOfPerm (f := f) (hx := hx) (hsplit := hsplit) hgen (hWsub σ.2) α)) =
        ∏ σ ∈ W, (X - C (aeval (linearFormVal c x σ) Fα)) := by
  classical
  have _ := finiteDimensional_of_split_adjoin f hf x hsplit hgen
  let hv := adjoin_baseLinearForm_eq_top c f hf x hsplit hgen hinj
  let Fα := reprPoly (baseLinearForm c x) hv α
  let S := substitutionSubgroup (W : Set (Equiv.Perm (Fin n))) hW
  let M := IntermediateField.fixedField (S.comap (galPermHom f hf x hx hsplit))
  let γτ := galAutOfPerm hgen (hWsub hτ)
  have hS := substitutionSubgroup_le_galPermGroup_of_subset f hf x hx hsplit hW hWsub
  have hfix : M.fixingSubgroup = S.comap (galPermHom f hf x hx hsplit) :=
    IntermediateField.fixingSubgroup_fixedField _
  have hcos : (W : Set (Equiv.Perm (Fin n))) =
      MulOpposite.op τ • (S : Set (Equiv.Perm (Fin n))) :=
    eq_rightCoset_substitutionSubgroup hW hτ
  have hgal_eq : ∀ {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ galPermGroup f hf x hx hsplit),
      galAutOfPerm hgen hσ α = aeval (linearFormVal c x σ) Fα := fun hσ ↦ by
    rw [← reprPoly_aeval (baseLinearForm c x) hv α, ← Polynomial.aeval_algHom_apply,
      gal_smul_baseLinearForm f hf x hx hsplit, galPermHom_galAutOfPerm]
  refine ⟨minpoly_fixedField_rightCoset_aux f hf x hx hsplit hgen W hW hS hτ
      (adjoin_galAut_eq_top hα γτ) (fun σ ↦ aeval (linearFormVal c x σ) Fα) fun η ↦ ?_, ?_⟩
  · have hm : (M.fixingSubgroupEquiv.symm η).1 ∈ S.comap (galPermHom f hf x hx hsplit) := by
      rw [← hfix]; exact (M.fixingSubgroupEquiv.symm η).2
    have hmem : galPermHom f hf x hx hsplit (M.fixingSubgroupEquiv.symm η).1 * τ ∈
        galPermGroup f hf x hx hsplit :=
      hWsub (by rw [hcos, mem_rightCoset_iff]; simpa using Subgroup.mem_comap.mp hm)
    have haut : (M.fixingSubgroupEquiv.symm η).1 * γτ = galAutOfPerm hgen hmem :=
      galPermHom_injective f hf x hx hsplit hgen (by simp [γτ])
    have hact : η (γτ α) = ((M.fixingSubgroupEquiv.symm η).1 * γτ) α := rfl
    rw [hact, haut, hgal_eq hmem]
  · rw [← Finset.prod_attach (s := W) (f := fun σ ↦ X - C (aeval (linearFormVal c x σ) Fα))]
    exact Finset.prod_congr rfl fun σ _ ↦ by rw [hgal_eq]
end CosetImagesAndProp

section CosetFactorizations

private noncomputable def rightCosetProdEquiv {G : Type*} [Group G] (H : Subgroup G) :
    Quotient (QuotientGroup.rightRel H) × H ≃ G where
  toFun p := p.2.1 * Quotient.out p.1
  invFun g := (Quotient.mk'' g,
    ⟨g * (Quotient.out (Quotient.mk'' g : Quotient (QuotientGroup.rightRel H)))⁻¹,
      QuotientGroup.rightRel_apply.mp (@Quotient.exact' _ (QuotientGroup.rightRel H) _ _
        (Quotient.out_eq' (Quotient.mk'' g : Quotient (QuotientGroup.rightRel H))))⟩)
  left_inv p := by
    rcases p with ⟨q, ⟨h, hh⟩⟩
    have hmk :
        (Quotient.mk'' (h * Quotient.out q) : Quotient (QuotientGroup.rightRel H)) = q := by
      conv_rhs => rw [← Quotient.out_eq' q]
      exact Quotient.sound' (by
        simpa [QuotientGroup.rightRel_apply, mul_assoc] using H.inv_mem hh)
    exact Prod.ext hmk (Subtype.ext (by dsimp only; rw [hmk, mul_inv_cancel_right]))
  right_inv g := by simp

variable (c : Fin n → K) (f : K[X]) (hf : f ≠ 0) (x : Fin n → L) (hx : Function.Injective x)
  (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
  (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
  (hinj : Function.Injective (linearFormVal c x))
include hf hx hsplit hgen hinj

private theorem prod_galPermGroup_eq_minpoly_map [Fintype (galPermGroup f hf x hx hsplit)] :
    ∏ σ : galPermGroup f hf x hx hsplit, (X - C (linearFormVal c x σ.1)) =
      (minpoly K (baseLinearForm c x)).map (algebraMap K L) := by
  classical
  rw [minpoly_map_eq_prod_galPermGroup c f hf x hx hsplit hgen hinj]
  exact (Finset.prod_subtype (permSubgroupFinset _) (fun _ ↦ mem_permSubgroupFinset_iff)
    (fun σ ↦ (X - C (linearFormVal c x σ)))).symm

/-- Right-coset factorization of `minpoly K V₁` over the fixed field `M` of `H ≤ galPermGroup`:
every coset factor has coefficients in `M`, and their product equals
`(minpoly K V₁).map (algebraMap K M)`. -/
theorem prod_rightCoset_minpoly_eq (H : Subgroup (Equiv.Perm (Fin n)))
    (hH : H ≤ galPermGroup f hf x hx hsplit) :
    let Gp := galPermGroup f hf x hx hsplit
    let Hs : Subgroup Gp := H.subgroupOf Gp
    let M := IntermediateField.fixedField (H.comap (galPermHom f hf x hx hsplit))
    ∏ q ∈ (Set.finite_univ :
        (Set.univ : Set (Quotient (QuotientGroup.rightRel Hs))).Finite).toFinset,
        minpoly M (linearFormVal c x q.out.1) =
      (minpoly K (baseLinearForm c x)).map (algebraMap K M) := by
  classical
  let Gp := galPermGroup f hf x hx hsplit; let Hs : Subgroup Gp := H.subgroupOf Gp
  let M := IntermediateField.fixedField (H.comap (galPermHom f hf x hx hsplit))
  apply Polynomial.map_injective (algebraMap M L) (algebraMap M L).injective
  rw [Polynomial.map_prod, Polynomial.map_map, ← IsScalarTower.algebraMap_eq K M L]
  have hfactor : ∀ q : Quotient (QuotientGroup.rightRel Hs),
      (minpoly M (linearFormVal c x q.out.1)).map (algebraMap M L) =
        ∏ h : Hs, (X - C (linearFormVal c x (h.1.1 * q.out.1))) := fun q ↦ by
    let W := permRightCosetFinset H q.out.1
    have hW : IsGroupeDePermutations (W : Set (Equiv.Perm (Fin n))) := by
      rw [coe_permRightCosetFinset]; exact isGroupeDePermutations_rightCoset H q.out.1
    have hsub : substitutionSubgroup (W : Set (Equiv.Perm (Fin n))) hW = H := by
      ext s; rw [mem_substitutionSubgroup_iff, coe_permRightCosetFinset,
        groupeDeSubstitutions_rightCoset, SetLike.mem_coe]
    have hmin := minpoly_fixedField_map_eq_prod_of_isGroupeDePermutations c f hf x hx hsplit hgen
      hinj W hW (hsub.symm ▸ hH) (τ := q.out.1)
      (by rw [mem_permRightCosetFinset_iff, mem_rightCoset_iff, mul_inv_cancel]; exact H.one_mem)
    rw [show IntermediateField.fixedField
        ((substitutionSubgroup (W : Set (Equiv.Perm (Fin n))) hW).comap
          (galPermHom f hf x hx hsplit)) = M by rw [hsub]] at hmin
    rw [hmin]
    exact (Finset.prod_bij (fun (h : Hs) _ ↦ h.1.1 * q.out.1)
      (fun h _ ↦ by
        rw [mem_permRightCosetFinset_iff, mem_rightCoset_iff, mul_inv_cancel_right]; exact h.2)
      (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.ext (mul_right_cancel heq)))
      (fun σ hσ ↦ by
        rw [mem_permRightCosetFinset_iff, mem_rightCoset_iff, SetLike.mem_coe] at hσ
        exact ⟨⟨⟨σ * q.out.1⁻¹, hH hσ⟩, hσ⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ ↦ rfl)).symm
  refine (Finset.prod_congr rfl fun q _ ↦ hfactor q).trans ?_
  rw [show (Set.finite_univ :
      (Set.univ : Set (Quotient (QuotientGroup.rightRel Hs))).Finite).toFinset = Finset.univ by
      ext; simp,
    ← Fintype.prod_prod_type']
  exact (Fintype.prod_equiv (rightCosetProdEquiv Hs)
    (fun p ↦ X - C (linearFormVal c x (p.2.1.1 * p.1.out.1)))
    (fun σ : Gp ↦ X - C (linearFormVal c x σ.1)) fun _ ↦ rfl).trans
    (prod_galPermGroup_eq_minpoly_map c f hf x hx hsplit hgen hinj)

/-- Left-coset factorization of `(minpoly K V₁).map (algebraMap K L)` for `H ≤ galPermGroup`:
each factor `minpoly (M.map γ_q) (V_{q.out})` has coefficients in the conjugate intermediate
field `M.map γ_q`. -/
theorem prod_leftCoset_minpoly_eq (H : Subgroup (Equiv.Perm (Fin n)))
    (hH : H ≤ galPermGroup f hf x hx hsplit) :
    let Gp := galPermGroup f hf x hx hsplit
    let Hs : Subgroup Gp := H.subgroupOf Gp
    let M := IntermediateField.fixedField (H.comap (galPermHom f hf x hx hsplit))
    ∏ q ∈ (Set.finite_univ : (Set.univ : Set (Gp ⧸ Hs)).Finite).toFinset,
        (minpoly (M.map (galAutOfPerm hgen q.out.2).toAlgHom)
          (linearFormVal c x q.out.1)).map
            (algebraMap (M.map (galAutOfPerm hgen q.out.2).toAlgHom) L) =
      (minpoly K (baseLinearForm c x)).map (algebraMap K L) := by
  classical
  have _ := finiteDimensional_of_split_adjoin f hf x hsplit hgen
  let Gp := galPermGroup f hf x hx hsplit; let Hs : Subgroup Gp := H.subgroupOf Gp
  let M := IntermediateField.fixedField (H.comap (galPermHom f hf x hx hsplit))
  have hM_sub : galPermSubgroup f hf x hx hsplit M.fixingSubgroup = H := by
    dsimp only [M]; rw [IntermediateField.fixingSubgroup_fixedField]
    exact galPermSubgroup_comap_eq_self f hf x hx hsplit hH
  have hfactor : ∀ q : Gp ⧸ Hs,
      (minpoly (M.map (galAutOfPerm hgen q.out.2).toAlgHom) (linearFormVal c x q.out.1)).map
          (algebraMap (M.map (galAutOfPerm hgen q.out.2).toAlgHom) L) =
        ∏ h : Hs, (X - C (linearFormVal c x (q.out.1 * h.1.1))) := fun q ↦ by
    have hconj := minpoly_map_conjField_eq_prod_leftCoset c f hf x hx hsplit hgen hinj M
      (galAutOfPerm hgen q.out.2)
    rw [galPermHom_galAutOfPerm, hM_sub] at hconj; rw [hconj]
    exact (Finset.prod_bij (fun (h : Hs) _ ↦ q.out.1 * h.1.1)
      (fun h _ ↦ by
        rw [mem_permLeftCosetFinset_iff, mem_leftCoset_iff, inv_mul_cancel_left]; exact h.2)
      (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.ext (mul_left_cancel heq)))
      (fun σ hσ ↦ by
        rw [mem_permLeftCosetFinset_iff, mem_leftCoset_iff, SetLike.mem_coe] at hσ
        exact ⟨⟨⟨q.out.1⁻¹ * σ, hH hσ⟩, hσ⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ ↦ rfl)).symm
  refine (Finset.prod_congr rfl fun q _ ↦ hfactor q).trans ?_
  rw [show (Set.finite_univ : (Set.univ : Set (Gp ⧸ Hs)).Finite).toFinset = Finset.univ by
      ext; simp,
    ← Fintype.prod_prod_type']
  exact (Fintype.prod_equiv Hs.groupEquivQuotientProdSubgroup.symm
    (fun p ↦ X - C (linearFormVal c x (p.1.out.1 * p.2.1.1)))
    (fun σ : Gp ↦ X - C (linearFormVal c x σ.1)) fun ⟨q, h⟩ ↦ by
      simp [Subgroup.groupEquivQuotientProdSubgroup_symm_apply]).trans
    (prod_galPermGroup_eq_minpoly_map c f hf x hx hsplit hgen hinj)

omit hinj in
/-- Coincidence of left and right cosets under normality: when `H.subgroupOf galPermGroup` is
normal, left cosets equal right cosets and all conjugate intermediate fields `M.map γ_a`
equal `M`. -/
theorem leftCoset_eq_rightCoset_of_normal (H : Subgroup (Equiv.Perm (Fin n)))
    (hH : H ≤ galPermGroup f hf x hx hsplit)
    (hN : (H.subgroupOf (galPermGroup f hf x hx hsplit)).Normal)
    {a : Equiv.Perm (Fin n)} (ha : a ∈ galPermGroup f hf x hx hsplit) :
    let M := IntermediateField.fixedField (H.comap (galPermHom f hf x hx hsplit))
    a • (H : Set (Equiv.Perm (Fin n))) = MulOpposite.op a • (H : Set (Equiv.Perm (Fin n))) ∧
      M.map (galAutOfPerm hgen ha).toAlgHom = M := by
  have _ := finiteDimensional_of_split_adjoin f hf x hsplit hgen
  have _ := isGalois_of_split_adjoin f hf x hx hsplit hgen
  let M := IntermediateField.fixedField (H.comap (galPermHom f hf x hx hsplit))
  have hconjH : MulAut.conj a • H = H := by
    ext s; rw [mem_conj_subgroup_iff]
    exact ⟨fun hs ↦ by
        simpa [Subgroup.mem_subgroupOf, mul_assoc] using
          hN.conj_mem ⟨a⁻¹ * s * a, hH hs⟩ hs ⟨a, ha⟩,
      fun hs ↦ by
        simpa [Subgroup.mem_subgroupOf, mul_assoc] using
          hN.conj_mem ⟨s, hH hs⟩ hs ⟨a⁻¹, (galPermGroup f hf x hx hsplit).inv_mem ha⟩⟩
  refine ⟨?_, ?_⟩
  · ext σ; simp only [mem_leftCoset_iff, mem_rightCoset_iff, SetLike.mem_coe]
    have hiff := fun z ↦ show a⁻¹ * z * a ∈ H ↔ z ∈ H by rw [← mem_conj_subgroup_iff, hconjH]
    simpa [mul_assoc] using hiff (σ * a⁻¹)
  · have hM : galPermSubgroup f hf x hx hsplit M.fixingSubgroup = H := by
      dsimp only [M]; rw [IntermediateField.fixingSubgroup_fixedField]
      exact galPermSubgroup_comap_eq_self f hf x hx hsplit hH
    have heq : galPermSubgroup f hf x hx hsplit
          (M.map (galAutOfPerm hgen ha).toAlgHom).fixingSubgroup =
        galPermSubgroup f hf x hx hsplit M.fixingSubgroup := by
      rw [IsGalois.map_fixingSubgroup M (galAutOfPerm hgen ha),
        galPermSubgroup_conj f hf x hx hsplit, galPermHom_galAutOfPerm, hM, hconjH]
    have hfix := congrArg (Subgroup.comap (galPermHom f hf x hx hsplit)) heq
    rw [galPermSubgroup_fixingSubgroup f hf x hx hsplit hgen _,
      galPermSubgroup_fixingSubgroup f hf x hx hsplit hgen _] at hfix
    rw [← IsGalois.fixedField_fixingSubgroup (M.map (galAutOfPerm hgen ha).toAlgHom), hfix,
      IsGalois.fixedField_fixingSubgroup M]
end CosetFactorizations
end SectionSix

section SectionSeven
variable {n : ℕ} {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The finite set of permutations `σ : Equiv.Perm (Fin n)` for which `V_σ` is a root of
`minpoly M V₁`. -/
noncomputable def galRootsPermFinset (c : Fin n → K) (x : Fin n → L)
    (M : IntermediateField K L) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun σ ↦
    aeval (linearFormVal c x σ) (minpoly M (baseLinearForm c x)) = 0
@[simp] theorem mem_galRootsPermFinset_iff {c : Fin n → K} {x : Fin n → L}
    {M : IntermediateField K L} {σ : Equiv.Perm (Fin n)} :
    σ ∈ galRootsPermFinset c x M ↔
      aeval (linearFormVal c x σ) (minpoly M (baseLinearForm c x)) = 0 := by
  classical simp [galRootsPermFinset]
/-- The identity permutation belongs to `galRootsPermFinset c x M`. -/
theorem one_mem_galRootsPermFinset (c : Fin n → K) (x : Fin n → L) (M : IntermediateField K L) :
    (1 : Equiv.Perm (Fin n)) ∈ galRootsPermFinset c x M := by
  rw [mem_galRootsPermFinset_iff, ← baseLinearForm_eq]; exact minpoly.aeval M (baseLinearForm c x)
private theorem galRootsPermFinset_nonempty (c : Fin n → K) (x : Fin n → L)
    (M : IntermediateField K L) : (galRootsPermFinset c x M).Nonempty :=
  ⟨1, one_mem_galRootsPermFinset c x M⟩

/-- Divisibility step for closure of Galois substitutions: for `i ∈ galRootsPermFinset c x M`,
`minpoly M V₁` divides `(minpoly M V₁).comp (F_i.map (algebraMap K M))` in `M[X]`. -/
theorem minpoly_dvd_comp_permReprPoly (c : Fin n → K) (x : Fin n → L) [FiniteDimensional K L]
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤) (M : IntermediateField K L)
    {i : Equiv.Perm (Fin n)} (hi : i ∈ galRootsPermFinset c x M) :
    minpoly M (baseLinearForm c x) ∣
      (minpoly M (baseLinearForm c x)).comp ((permReprPoly c x hv i).map (algebraMap K M)) := by
  refine minpoly.dvd M (baseLinearForm c x) ?_
  rw [aeval_comp, aeval_map_algebraMap, permReprPoly_aeval]
  exact mem_galRootsPermFinset_iff.mp hi

section ClosureProofs
variable (c : Fin n → K) (f : K[X]) (hf : f ≠ 0) (x : Fin n → L)
  (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
  [FiniteDimensional K L] (hinj : Function.Injective (linearFormVal c x))
  (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤)
include hf hsplit hinj hv

private theorem aeval_permReprPoly_root_intermediateField (M : IntermediateField K L)
    {i j : Equiv.Perm (Fin n)} (hi : i ∈ galRootsPermFinset c x M)
    (hj : j ∈ galRootsPermFinset c x M) :
    aeval (linearFormVal c x (j * i)) (minpoly M (baseLinearForm c x)) = 0 ∧
      aeval (linearFormVal c x j) (permReprPoly c x hv i) = linearFormVal c x (j * i) := by
  rw [mem_galRootsPermFinset_iff] at hi hj
  have hFq := permReprPoly_aeval_root_minpoly c f hf x hsplit hinj hv i j
    (aeval_minpoly_eq_zero_of_intermediateField M hj)
  have hlem := lemma_one_aeval_eq_zero (K := M) (P := (minpoly M (baseLinearForm c x)).comp
    ((permReprPoly c x hv i).map (algebraMap K M)))
    (by rw [aeval_comp, aeval_map_algebraMap, permReprPoly_aeval, hi]) hj
  rw [aeval_comp, aeval_map_algebraMap, hFq] at hlem; exact ⟨hlem, hFq⟩

/-- Two-sided root-set invariance on `P_M = galRootsPermFinset c x M`: for all `i, j ∈ P_M`,
`{F_i(V_k) | k ∈ P_M} = {V_k | k ∈ P_M} = {F_k(V_j) | k ∈ P_M}`. -/
theorem gel_two_sided_eq [DecidableEq L] (M : IntermediateField K L) {i j : Equiv.Perm (Fin n)}
    (hi : i ∈ galRootsPermFinset c x M) (hj : j ∈ galRootsPermFinset c x M) :
    (galRootsPermFinset c x M).image
        (fun k ↦ aeval (linearFormVal c x k) (permReprPoly c x hv i)) =
      (galRootsPermFinset c x M).image (linearFormVal c x) ∧
    (galRootsPermFinset c x M).image (linearFormVal c x) =
      (galRootsPermFinset c x M).image
        (fun k ↦ aeval (linearFormVal c x j) (permReprPoly c x hv k)) := by
  have hcard : ∀ g : Equiv.Perm (Fin n) → L,
      (galRootsPermFinset c x M).image g ⊆ (galRootsPermFinset c x M).image (linearFormVal c x) →
      Set.InjOn g (galRootsPermFinset c x M : Set _) →
      (galRootsPermFinset c x M).image g = (galRootsPermFinset c x M).image (linearFormVal c x) :=
    fun g hg hinjg ↦ Finset.eq_of_subset_of_card_le hg
      (by rw [Finset.card_image_of_injOn hinjg, Finset.card_image_of_injOn hinj.injOn])
  refine ⟨hcard _ (fun _ hvm ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_),
    (hcard _ (fun _ hvm ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)).symm⟩
  · rcases Finset.mem_image.mp hvm with ⟨k, hk, rfl⟩
    obtain ⟨hm, heq⟩ := aeval_permReprPoly_root_intermediateField c f hf x hsplit hinj hv M hi hk
    exact Finset.mem_image.mpr ⟨k * i, mem_galRootsPermFinset_iff.mpr hm, heq.symm⟩
  · have h1 := (aeval_permReprPoly_root_intermediateField c f hf x hsplit hinj hv M hi hk₁).2
    have h2 := (aeval_permReprPoly_root_intermediateField c f hf x hsplit hinj hv M hi hk₂).2
    exact mul_right_cancel (hinj (by rwa [h1, h2] at heq))
  · rcases Finset.mem_image.mp hvm with ⟨k, hk, rfl⟩
    obtain ⟨hm, heq⟩ := aeval_permReprPoly_root_intermediateField c f hf x hsplit hinj hv M hk hj
    exact Finset.mem_image.mpr ⟨j * k, mem_galRootsPermFinset_iff.mpr hm, heq.symm⟩
  · have h1 := (aeval_permReprPoly_root_intermediateField c f hf x hsplit hinj hv M hk₁ hj).2
    have h2 := (aeval_permReprPoly_root_intermediateField c f hf x hsplit hinj hv M hk₂ hj).2
    exact mul_left_cancel (hinj (by rwa [h1, h2] at heq))

/-- Multiplicative closure of `galRootsPermFinset c x M` via two-sided root-set invariance and
`F_i(F_j(V₁)) = V_{j * i}`. -/
theorem galRootsPermFinset_mul_mem (M : IntermediateField K L) {i j : Equiv.Perm (Fin n)}
    (hi : i ∈ galRootsPermFinset c x M) (hj : j ∈ galRootsPermFinset c x M) :
    j * i ∈ galRootsPermFinset c x M := by
  classical
  have hgel := gel_two_sided_eq c f hf x hsplit hinj hv M hi hj
  have hgel1 := gel_two_sided_eq c f hf x hsplit hinj hv M hi (one_mem_galRootsPermFinset c x M)
  have hmem_lhs : linearFormVal c x (j * i) ∈ (galRootsPermFinset c x M).image
      (fun k ↦ aeval (linearFormVal c x k) (permReprPoly c x hv i)) := by
    rw [← (aeval_permReprPoly_root_intermediateField c f hf x hsplit hinj hv M hi hj).2]
    exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
  rw [hgel.1, hgel1.2] at hmem_lhs
  rcases Finset.mem_image.mp hmem_lhs with ⟨s, hs, hs_eq⟩
  rw [permReprPoly_aeval_root_minpoly c f hf x hsplit hinj hv s 1
    (aeval_minpoly_eq_zero_of_intermediateField M
      (mem_galRootsPermFinset_iff.mp (one_mem_galRootsPermFinset c x M))), one_mul] at hs_eq
  exact (hinj hs_eq) ▸ hs

/-- `P_M` is a *groupe de permutations*. -/
theorem galRootsPermFinset_isGroupeDePermutations (M : IntermediateField K L) :
    IsGroupeDePermutations (galRootsPermFinset c x M : Set (Equiv.Perm (Fin n))) :=
  isGroupeDePermutations_of_finset_mul_closed (galRootsPermFinset_nonempty c x M)
    fun _ hp _ hq ↦ galRootsPermFinset_mul_mem c f hf x hsplit hinj hv M hq hp

/-- The root-permutation set `galRootsPermFinset c x M` packaged as a `Subgroup` of
`Equiv.Perm (Fin n)`. -/
noncomputable def galRootsPermSubgroup (M : IntermediateField K L) :
    Subgroup (Equiv.Perm (Fin n)) :=
  subgroupOfFinsetMulClosed (galRootsPermFinset c x M) (galRootsPermFinset_nonempty c x M)
    fun _ hp _ hq ↦ galRootsPermFinset_mul_mem c f hf x hsplit hinj hv M hq hp
@[simp] theorem mem_galRootsPermSubgroup_iff (M : IntermediateField K L)
    {σ : Equiv.Perm (Fin n)} :
    σ ∈ galRootsPermSubgroup c f hf x hsplit hinj hv M ↔ σ ∈ galRootsPermFinset c x M := by
  rw [galRootsPermSubgroup, mem_subgroupOfFinsetMulClosed_iff]

/-- The *groupe de substitutions* associated with `P_M` is a subgroup equal to `P_M`. -/
theorem substitutionSubgroup_galRootsPermFinset_eq (M : IntermediateField K L) :
    substitutionSubgroup (galRootsPermFinset c x M : Set (Equiv.Perm (Fin n)))
        (galRootsPermFinset_isGroupeDePermutations c f hf x hsplit hinj hv M) =
      galRootsPermSubgroup c f hf x hsplit hinj hv M := by
  ext s
  have hcoe : (galRootsPermSubgroup c f hf x hsplit hinj hv M : Set (Equiv.Perm (Fin n))) =
      (galRootsPermFinset c x M : Set (Equiv.Perm (Fin n))) := by
    rw [galRootsPermSubgroup, coe_subgroupOfFinsetMulClosed]
  rw [mem_substitutionSubgroup_iff, ← hcoe, groupeDeSubstitutions_subgroup, SetLike.mem_coe]

/-- Multiplicative closure of `galRootsPermFinset c x M` via divisibility
`minpoly M V₁ ∣ (minpoly M V₁).comp F_i`, showing `F_i(F_j(V₁)) = V_{j * i}` is a root of
`minpoly M V₁`. -/
theorem galRootsPermFinset_mul_mem_via_propII (M : IntermediateField K L)
    {i j : Equiv.Perm (Fin n)} (hi : i ∈ galRootsPermFinset c x M)
    (hj : j ∈ galRootsPermFinset c x M) :
    j * i ∈ galRootsPermFinset c x M := by
  obtain ⟨sr, hsr⟩ := minpoly_dvd_comp_permReprPoly c x hv M hi
  have hjK := aeval_minpoly_eq_zero_of_intermediateField M (mem_galRootsPermFinset_iff.mp hj)
  have hcomp := congrArg (aeval (linearFormVal c x j)) hsr
  rw [aeval_comp, aeval_map_algebraMap, map_mul, mem_galRootsPermFinset_iff.mp hj,
    zero_mul] at hcomp
  rwa [mem_galRootsPermFinset_iff,
    ← permReprPoly_aeval_root_minpoly c f hf x hsplit hinj hv i j hjK]
end ClosureProofs

/-- Identification of `galRootsPermFinset` and `galRootsPermSubgroup` with
`galPermSubgroup M.fixingSubgroup`. -/
theorem galRootsPermFinset_eq_galPermSubgroup (c : Fin n → K) (f : K[X]) (hf : f ≠ 0)
    (x : Fin n → L) (hx : Function.Injective x)
    (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hinj : Function.Injective (linearFormVal c x)) (M : IntermediateField K L) :
    let _ : FiniteDimensional K L := finiteDimensional_of_split_adjoin f hf x hsplit hgen
    let hv := adjoin_baseLinearForm_eq_top c f hf x hsplit hgen hinj
    galRootsPermFinset c x M =
        permSubgroupFinset (galPermSubgroup f hf x hx hsplit M.fixingSubgroup) ∧
      galRootsPermSubgroup c f hf x hsplit hinj hv M =
        galPermSubgroup f hf x hx hsplit M.fixingSubgroup := by
  let _ := finiteDimensional_of_split_adjoin f hf x hsplit hgen
  let hv := adjoin_baseLinearForm_eq_top c f hf x hsplit hgen hinj
  have h1 : galRootsPermFinset c x M =
      permSubgroupFinset (galPermSubgroup f hf x hx hsplit M.fixingSubgroup) := by
    ext σ; rw [mem_galRootsPermFinset_iff, mem_permSubgroupFinset_iff]
    exact aeval_linearForm_minpoly_intermediateField_eq_zero_iff c f hf x hx hsplit hgen hinj M σ
  exact ⟨h1, by ext σ; rw [mem_galRootsPermSubgroup_iff, h1, mem_permSubgroupFinset_iff]⟩
end SectionSeven

end Papers.arxiv_2607_20147
