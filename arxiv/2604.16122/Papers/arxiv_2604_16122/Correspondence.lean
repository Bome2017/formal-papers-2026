module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Math Dicker, "Adolf Hurwitz and the
   Fundamental Theorem of Galois Theorie: The Königsberg Lectures of 1890-1891",
   arXiv:2604.16122 (v1), https://arxiv.org/abs/2604.16122v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.Order.Hom.Basic
public import Papers.arxiv_2604_16122.GaloisGroup
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.PowerBasis
import Papers.arxiv_2604_16122.PrimitiveInvariant

/-!
# Hurwitz's Property IV, Galois Group Isomorphism, and the Fundamental Theorem

Formalization of Property IV and Footnote 4 (the isomorphism `G ≃* Gal(L/R)`, fixed-field
recovery `L^G = R`, subgroup recovery `G(L^T) = T`, and the fundamental theorem of Galois
theory) from `arXiv:2604.16122v1`, under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). The concrete degree-4 quartic specialization and
biquadratic witness live in `Papers.arxiv_2604_16122.QuarticSpecialization`.

## Main declarations

- `Papers.arxiv_2604_16122.hurwitz_property_IV`: Hurwitz's Property IV characterizing
  membership in `G` by invariance of all `R`-rational functions taking values in `R`.
- `Papers.arxiv_2604_16122.hurwitzPermToAlgEquiv` and
  `Papers.arxiv_2604_16122.hurwitzSubgroupEquivGal`: isomorphism
  `hurwitzSubgroup x R hx_symm a ha_inj ≃* (L ≃ₐ[↥R] L)` sending `σ` to the automorphism
  acting on roots by `x k ↦ x (σ k)`.
- `Papers.arxiv_2604_16122.hurwitzFixedSubfield`,
  `Papers.arxiv_2604_16122.hurwitz_fixedField_eq`, and
  `Papers.arxiv_2604_16122.hurwitz_subgroup_fixedField_eq`: fixed-field recovery `L^{G(R)} = R`
  via Properties I–II and subgroup recovery `G(L^T) = T` via Hurwitz's Footnote 3 construction.
- `Papers.arxiv_2604_16122.hurwitz_fundamental_theorem` and
  `Papers.arxiv_2604_16122.hurwitz_galois_correspondence`: the order-reversing Galois
  correspondence derived directly from Hurwitz's argument.

## Source correspondence

- `artikel1.tex:288-297, 432-472` (Property IV and Footnote 3)
- `artikel1.tex:473-477` (Footnote 4: Galois group isomorphism and Galois correspondence)
-/

namespace Papers.arxiv_2604_16122

public section

open scoped BigOperators

section PropertyFour

/-- Hurwitz's Property IV (`artikel1.tex:288-292, 432-472`): in characteristic zero, a
permutation `s : Equiv.Perm (Fin n)` belongs to `hurwitzSubgroup x R hx_symm a ha_inj` if and
only if every `R`-rational expression `P / Q` with `Q(x) ≠ 0` whose value at `x` lies in `R`
admits the substitution `s`. -/
theorem hurwitz_property_IV {n : ℕ} {L : Type*} [Field L] [CharZero L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (s : Equiv.Perm (Fin n)) :
    s ∈ hurwitzSubgroup x R hx_symm a ha_inj ↔
      ∀ P Q : MvPolynomial (Fin n) ↥R,
        MvPolynomial.eval x (MvPolynomial.map R.subtype Q) ≠ 0 →
        evalRatExpr R P Q x ∈ R → AdmitsSubst R x P Q s := by
  constructor
  · intro hs P Q hQ hmem
    have hs_gamma : s ∈ hurwitzGamma x R a :=
      (mem_hurwitzSubgroup_iff x R hx_symm a ha_inj s).mp hs
    exact hurwitz_property_II x R hx_symm a ha_inj P Q hQ hmem s hs_gamma
  · intro h
    obtain ⟨φ, hφ⟩ := exists_invariant_poly_exact_subgroup R ha_inj
      (hurwitzSubgroup x R hx_symm a ha_inj)
    have hQ1 :
        MvPolynomial.eval x (MvPolynomial.map R.subtype (1 : MvPolynomial (Fin n) ↥R)) ≠ 0 := by
      simp
    have hinv : ∀ σ ∈ hurwitzGamma x R a, AdmitsSubst R x φ 1 σ := by
      intro σ hσ
      exact (hφ σ).mpr ((mem_hurwitzSubgroup_iff x R hx_symm a ha_inj σ).mpr hσ)
    have hmem : evalRatExpr R φ 1 x ∈ R :=
      hurwitz_property_I x R hx_symm a ha_inj φ 1 hQ1 hinv
    exact (hφ s).mp (h φ 1 hQ1 hmem)

end PropertyFour

section GaloisGroupIsomorphism

/-- For every permutation `σ`, the field generated over `R` by `x_0, ..., x_{n-1}` equals the
simple extension `R(V_σ)`. -/
theorem adjoin_range_eq_adjoin_hurwitzLinearForm_of_perm {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (σ : Equiv.Perm (Fin n)) :
    IntermediateField.adjoin ↥R (Set.range x) =
      IntermediateField.adjoin ↥R ({hurwitzLinearForm x a σ} : Set L) := by
  have halgMap : (algebraMap ↥R L) = R.subtype := rfl
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, IntermediateField.mem_adjoin_simple_iff]
    refine ⟨hurwitzRatNumer x R hx_symm a (σ⁻¹ k), hurwitzRatDenom x R hx_symm a, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.aeval_def, halgMap]
    simpa using (hurwitzRatNumer_div_denom_eq x R hx_symm a ha_inj σ (σ⁻¹ k)).symm
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      hurwitzLinearForm_apply]
    refine sum_mem fun k _ ↦ mul_mem ?_ (IntermediateField.subset_adjoin _ _ ⟨σ k, rfl⟩)
    rw [← map_intCast (algebraMap ↥R L)]
    exact IntermediateField.algebraMap_mem _ _

/-- When `L = R(x_0, ..., x_{n-1})`, every conjugate `V_σ` is a primitive element for `L / R`. -/
theorem adjoin_hurwitzLinearForm_eq_top {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj : IntermediateField.adjoin ↥R (Set.range x) = ⊤)
    (σ : Equiv.Perm (Fin n)) :
    IntermediateField.adjoin ↥R ({hurwitzLinearForm x a σ} : Set L) = ⊤ := by
  rw [← adjoin_range_eq_adjoin_hurwitzLinearForm_of_perm x R hx_symm a ha_inj σ, hadj]

/-- Every linear form `V_σ` is integral over `R` when the elementary symmetric functions of `x`
lie in `R`. -/
theorem hurwitzLinearForm_isIntegral {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    IsIntegral ↥R (hurwitzLinearForm x a σ) := by
  refine ⟨hurwitzSpecPoly x R hx_symm a, hurwitzSpecPoly_monic x R hx_symm a, ?_⟩
  change (hurwitzSpecPoly x R hx_symm a).eval₂ R.subtype (hurwitzLinearForm x a σ) = 0
  exact hurwitzSpecPoly_eval₂_eq_zero x R hx_symm a σ

/-- If `L = R(x_0, ..., x_{n-1})`, then `L` is finite-dimensional over `R`. -/
theorem finiteDimensional_of_adjoin_range_eq_top {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj : IntermediateField.adjoin ↥R (Set.range x) = ⊤) :
    FiniteDimensional ↥R L := by
  have htop : IntermediateField.adjoin ↥R ({hurwitzLinearForm x a 1} : Set L) = ⊤ :=
    adjoin_hurwitzLinearForm_eq_top x R hx_symm a ha_inj hadj 1
  have hfin : FiniteDimensional ↥R
      (IntermediateField.adjoin ↥R ({hurwitzLinearForm x a 1} : Set L)) :=
    IntermediateField.adjoin.finiteDimensional (hurwitzMinPoly_isIntegral x R hx_symm a)
  exact ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv
    |>.finiteDimensional

/-- When `L = R(x_0, ..., x_{n-1})` and the `n!` values `V_σ` are distinct, `L` is a splitting
field over `R` for the minimal polynomial `G(v) = hurwitzMinPoly x R a`. -/
theorem hurwitzMinPoly_isSplittingField {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj : IntermediateField.adjoin ↥R (Set.range x) = ⊤) :
    Polynomial.IsSplittingField ↥R L (hurwitzMinPoly x R a) := by
  have hsplits : ((hurwitzMinPoly x R a).map (algebraMap ↥R L)).Splits := by
    change ((hurwitzMinPoly x R a).map R.subtype).Splits
    rw [hurwitzMinPoly_map_eq_prod x R hx_symm a ha_inj]
    exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _
  refine isSplittingField_iff_intermediateField.mpr ⟨hsplits, ?_⟩
  rw [eq_top_iff, ← adjoin_hurwitzLinearForm_eq_top x R hx_symm a ha_inj hadj 1,
    IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe]
  refine IntermediateField.subset_adjoin ↥R _ ?_
  rw [Polynomial.mem_rootSet_of_ne (hurwitzMinPoly_ne_zero x R hx_symm a)]
  exact hurwitzMinPoly_eval₂_one x R a

private noncomputable def hurwitzPowerBasis {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj : IntermediateField.adjoin ↥R (Set.range x) = ⊤)
    (σ : Equiv.Perm (Fin n)) : PowerBasis ↥R L :=
  PowerBasis.ofAdjoinSimpleEqTop
    (hurwitzLinearForm_isIntegral x R hx_symm a σ)
    (adjoin_hurwitzLinearForm_eq_top x R hx_symm a ha_inj hadj σ)

/-- Automorphism of `L / R` associated to `σ ∈ hurwitzSubgroup x R hx_symm a ha_inj`, sending
`V_1 ↦ V_σ` and hence `x_k ↦ x_{σ(k)}` (`artikel1.tex:146-152, 263-268, 473-477`). -/
noncomputable def hurwitzPermToAlgEquiv {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj : IntermediateField.adjoin ↥R (Set.range x) = ⊤)
    (σ : hurwitzSubgroup x R hx_symm a ha_inj) : L ≃ₐ[↥R] L :=
  (hurwitzPowerBasis x R hx_symm a ha_inj hadj 1).equivOfMinpoly
    (hurwitzPowerBasis x R hx_symm a ha_inj hadj σ.1)
    (by
      simp only [hurwitzPowerBasis, PowerBasis.ofAdjoinSimpleEqTop_gen]
      rw [← hurwitzMinPoly_def x R a]
      exact (hurwitzMinPoly_eq_minpoly_of_mem_hurwitzGamma x R hx_symm a
        ((mem_hurwitzSubgroup_iff x R hx_symm a ha_inj σ.1).mp σ.2)).symm)

theorem hurwitzPermToAlgEquiv_apply_hurwitzLinearForm {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj : IntermediateField.adjoin ↥R (Set.range x) = ⊤)
    (σ : hurwitzSubgroup x R hx_symm a ha_inj) :
    hurwitzPermToAlgEquiv x R hx_symm a ha_inj hadj σ (hurwitzLinearForm x a 1) =
      hurwitzLinearForm x a σ.1 := by
  have h1 : (hurwitzPowerBasis x R hx_symm a ha_inj hadj 1).gen = hurwitzLinearForm x a 1 := by
    simp [hurwitzPowerBasis]
  have hσ : (hurwitzPowerBasis x R hx_symm a ha_inj hadj σ.1).gen =
      hurwitzLinearForm x a σ.1 := by
    simp [hurwitzPowerBasis]
  rw [← h1, ← hσ]
  exact PowerBasis.equivOfMinpoly_gen (hurwitzPowerBasis x R hx_symm a ha_inj hadj 1)
    (hurwitzPowerBasis x R hx_symm a ha_inj hadj σ.1) _

private lemma algEquiv_eval₂_eq {L : Type*} [Field L] (R : Subfield L)
    (τ : L ≃ₐ[↥R] L) (P : Polynomial ↥R) (z : L) :
    τ (P.eval₂ R.subtype z) = P.eval₂ R.subtype (τ z) := by
  change τ (Polynomial.aeval z P) = Polynomial.aeval (τ z) P
  exact (Polynomial.aeval_algHom_apply τ.toAlgHom z P).symm

@[simp]
theorem hurwitzPermToAlgEquiv_apply_root {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj : IntermediateField.adjoin ↥R (Set.range x) = ⊤)
    (σ : hurwitzSubgroup x R hx_symm a ha_inj) (k : Fin n) :
    hurwitzPermToAlgEquiv x R hx_symm a ha_inj hadj σ (x k) = x (σ.1 k) := by
  let τ := hurwitzPermToAlgEquiv x R hx_symm a ha_inj hadj σ
  have h1 := hurwitzRatNumer_div_denom_eq x R hx_symm a ha_inj 1 k
  have hσ := hurwitzRatNumer_div_denom_eq x R hx_symm a ha_inj σ.1 k
  simp only [Equiv.Perm.one_apply] at h1
  rw [← h1, map_div₀, algEquiv_eval₂_eq, algEquiv_eval₂_eq,
    hurwitzPermToAlgEquiv_apply_hurwitzLinearForm]
  exact hσ

private lemma algEquiv_ext_of_hurwitzLinearForm {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj : IntermediateField.adjoin ↥R (Set.range x) = ⊤)
    {τ₁ τ₂ : L ≃ₐ[↥R] L}
    (h : τ₁ (hurwitzLinearForm x a 1) = τ₂ (hurwitzLinearForm x a 1)) :
    τ₁ = τ₂ := by
  let pb := hurwitzPowerBasis x R hx_symm a ha_inj hadj 1
  apply AlgEquiv.coe_toAlgHom_injective
  apply pb.algHom_ext
  simpa [pb, hurwitzPowerBasis] using h

@[simp]
theorem hurwitzPermToAlgEquiv_one {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj : IntermediateField.adjoin ↥R (Set.range x) = ⊤) :
    hurwitzPermToAlgEquiv x R hx_symm a ha_inj hadj 1 = 1 := by
  apply algEquiv_ext_of_hurwitzLinearForm x R hx_symm a ha_inj hadj
  rw [hurwitzPermToAlgEquiv_apply_hurwitzLinearForm, Subgroup.coe_one, AlgEquiv.one_apply]

@[simp]
theorem hurwitzPermToAlgEquiv_mul {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj : IntermediateField.adjoin ↥R (Set.range x) = ⊤)
    (σ₁ σ₂ : hurwitzSubgroup x R hx_symm a ha_inj) :
    hurwitzPermToAlgEquiv x R hx_symm a ha_inj hadj (σ₁ * σ₂) =
      hurwitzPermToAlgEquiv x R hx_symm a ha_inj hadj σ₁ *
        hurwitzPermToAlgEquiv x R hx_symm a ha_inj hadj σ₂ := by
  apply algEquiv_ext_of_hurwitzLinearForm x R hx_symm a ha_inj hadj
  rw [hurwitzPermToAlgEquiv_apply_hurwitzLinearForm, AlgEquiv.mul_apply,
    hurwitzPermToAlgEquiv_apply_hurwitzLinearForm]
  simp only [Subgroup.coe_mul, hurwitzLinearForm_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcast : (hurwitzPermToAlgEquiv x R hx_symm a ha_inj hadj σ₁) ((a k : ℤ) : L) =
      ((a k : ℤ) : L) := by
    change (hurwitzPermToAlgEquiv x R hx_symm a ha_inj hadj σ₁)
      (algebraMap ↥R L (a k : ↥R)) = algebraMap ↥R L (a k : ↥R)
    exact AlgEquiv.commutes _ _
  rw [hcast, hurwitzPermToAlgEquiv_apply_root, Equiv.Perm.mul_apply]

theorem hurwitzPermToAlgEquiv_injective {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj : IntermediateField.adjoin ↥R (Set.range x) = ⊤) :
    Function.Injective (hurwitzPermToAlgEquiv x R hx_symm a ha_inj hadj) := by
  intro σ₁ σ₂ h
  apply Subtype.ext
  apply ha_inj
  have h1 := congrArg (fun τ : L ≃ₐ[↥R] L ↦ τ (hurwitzLinearForm x a 1)) h
  rwa [hurwitzPermToAlgEquiv_apply_hurwitzLinearForm,
    hurwitzPermToAlgEquiv_apply_hurwitzLinearForm] at h1

/-- Every `R`-algebra automorphism of `L` maps `V_1` to `V_σ` for some `σ ∈ Γ`. -/
theorem algEquiv_hurwitzLinearForm_mem {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (τ : L ≃ₐ[↥R] L) :
    ∃ σ ∈ hurwitzGamma x R a, τ (hurwitzLinearForm x a 1) = hurwitzLinearForm x a σ := by
  have hroot : (hurwitzMinPoly x R a).eval₂ R.subtype (τ (hurwitzLinearForm x a 1)) = 0 := by
    rw [← algEquiv_eval₂_eq R τ, hurwitzMinPoly_eval₂_one, map_zero]
  rw [← Polynomial.eval_map, hurwitzMinPoly_map_eq_prod x R hx_symm a ha_inj,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨σ, hσ, heq⟩ := hroot
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at heq
  exact ⟨σ, hσ, heq⟩

/-- Every `R`-algebra automorphism of `L` permutes the roots `x_0, ..., x_{n-1}` by an element of
`hurwitzSubgroup x R hx_symm a ha_inj`. -/
theorem algEquiv_permutes_roots {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (τ : L ≃ₐ[↥R] L) :
    ∃ σ : hurwitzSubgroup x R hx_symm a ha_inj, ∀ k : Fin n, τ (x k) = x (σ.1 k) := by
  obtain ⟨σ, hσ, hV⟩ := algEquiv_hurwitzLinearForm_mem x R hx_symm a ha_inj τ
  refine ⟨⟨σ, (mem_hurwitzSubgroup_iff x R hx_symm a ha_inj σ).mpr hσ⟩, fun k ↦ ?_⟩
  have h1 := hurwitzRatNumer_div_denom_eq x R hx_symm a ha_inj 1 k
  have hσ_eq := hurwitzRatNumer_div_denom_eq x R hx_symm a ha_inj σ k
  simp only [Equiv.Perm.one_apply] at h1
  rw [← h1, map_div₀, algEquiv_eval₂_eq, algEquiv_eval₂_eq, hV]
  exact hσ_eq

/-- Inverse map sending an automorphism `τ : L ≃ₐ[↥R] L` to the corresponding permutation in
`hurwitzSubgroup x R hx_symm a ha_inj`. -/
noncomputable def algEquivToHurwitzPerm {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (τ : L ≃ₐ[↥R] L) : hurwitzSubgroup x R hx_symm a ha_inj :=
  let h := algEquiv_hurwitzLinearForm_mem x R hx_symm a ha_inj τ
  ⟨Classical.choose h, (mem_hurwitzSubgroup_iff x R hx_symm a ha_inj _).mpr
    (Classical.choose_spec h).1⟩

theorem algEquivToHurwitzPerm_apply_hurwitzLinearForm {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (τ : L ≃ₐ[↥R] L) :
    hurwitzLinearForm x a (algEquivToHurwitzPerm x R hx_symm a ha_inj τ).1 =
      τ (hurwitzLinearForm x a 1) :=
  (Classical.choose_spec (algEquiv_hurwitzLinearForm_mem x R hx_symm a ha_inj τ)).2.symm

theorem algEquivToHurwitzPerm_apply_root {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (τ : L ≃ₐ[↥R] L) (k : Fin n) :
    x ((algEquivToHurwitzPerm x R hx_symm a ha_inj τ).1 k) = τ (x k) := by
  have h1 := hurwitzRatNumer_div_denom_eq x R hx_symm a ha_inj 1 k
  have hσ := hurwitzRatNumer_div_denom_eq x R hx_symm a ha_inj
    (algEquivToHurwitzPerm x R hx_symm a ha_inj τ).1 k
  simp only [Equiv.Perm.one_apply] at h1
  rw [← hσ, algEquivToHurwitzPerm_apply_hurwitzLinearForm, ← algEquiv_eval₂_eq,
    ← algEquiv_eval₂_eq, ← map_div₀, h1]

@[simp]
theorem hurwitzPermToAlgEquiv_algEquivToHurwitzPerm {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj : IntermediateField.adjoin ↥R (Set.range x) = ⊤)
    (τ : L ≃ₐ[↥R] L) :
    hurwitzPermToAlgEquiv x R hx_symm a ha_inj hadj
      (algEquivToHurwitzPerm x R hx_symm a ha_inj τ) = τ := by
  apply algEquiv_ext_of_hurwitzLinearForm x R hx_symm a ha_inj hadj
  rw [hurwitzPermToAlgEquiv_apply_hurwitzLinearForm,
    algEquivToHurwitzPerm_apply_hurwitzLinearForm]

@[simp]
theorem algEquivToHurwitzPerm_hurwitzPermToAlgEquiv {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj : IntermediateField.adjoin ↥R (Set.range x) = ⊤)
    (σ : hurwitzSubgroup x R hx_symm a ha_inj) :
    algEquivToHurwitzPerm x R hx_symm a ha_inj
      (hurwitzPermToAlgEquiv x R hx_symm a ha_inj hadj σ) = σ := by
  apply Subtype.ext
  apply ha_inj
  dsimp only
  rw [algEquivToHurwitzPerm_apply_hurwitzLinearForm,
    hurwitzPermToAlgEquiv_apply_hurwitzLinearForm]

/-- Hurwitz's Galois group `hurwitzSubgroup x R hx_symm a ha_inj` is canonically isomorphic as a
group to the Galois group `L ≃ₐ[↥R] L` (`artikel1.tex:473-477`, Footnote 4). -/
noncomputable def hurwitzSubgroupEquivGal {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj : IntermediateField.adjoin ↥R (Set.range x) = ⊤) :
    hurwitzSubgroup x R hx_symm a ha_inj ≃* (L ≃ₐ[↥R] L) where
  toFun := hurwitzPermToAlgEquiv x R hx_symm a ha_inj hadj
  invFun := algEquivToHurwitzPerm x R hx_symm a ha_inj
  left_inv := algEquivToHurwitzPerm_hurwitzPermToAlgEquiv x R hx_symm a ha_inj hadj
  right_inv := hurwitzPermToAlgEquiv_algEquivToHurwitzPerm x R hx_symm a ha_inj hadj
  map_mul' := hurwitzPermToAlgEquiv_mul x R hx_symm a ha_inj hadj

@[simp]
theorem hurwitzSubgroupEquivGal_apply {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj : IntermediateField.adjoin ↥R (Set.range x) = ⊤)
    (σ : hurwitzSubgroup x R hx_symm a ha_inj) :
    hurwitzSubgroupEquivGal x R hx_symm a ha_inj hadj σ =
      hurwitzPermToAlgEquiv x R hx_symm a ha_inj hadj σ := by rfl

@[simp]
theorem hurwitzSubgroupEquivGal_symm_apply {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj : IntermediateField.adjoin ↥R (Set.range x) = ⊤)
    (τ : L ≃ₐ[↥R] L) :
    (hurwitzSubgroupEquivGal x R hx_symm a ha_inj hadj).symm τ =
      algEquivToHurwitzPerm x R hx_symm a ha_inj τ := by rfl

/-- The Galois group `L ≃ₐ[↥R] L` has cardinality equal to `deg G(v)`. -/
theorem gal_card_eq_natDegree_hurwitzMinPoly {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj : IntermediateField.adjoin ↥R (Set.range x) = ⊤) :
    Nat.card (L ≃ₐ[↥R] L) = (hurwitzMinPoly x R a).natDegree := by
  rw [← Nat.card_congr (hurwitzSubgroupEquivGal x R hx_symm a ha_inj hadj).toEquiv,
    hurwitzSubgroup_card_eq]

end GaloisGroupIsomorphism

section FixedFieldAndFundamentalTheorem

/-- Elementary symmetric functions remain in any larger subfield `R ≥ K`. -/
theorem esymm_mem_of_le {n : ℕ} {L : Type*} [Field L]
    {x : Fin n → L} {K R : Subfield L} (hKR : K ≤ R)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ K) (k : ℕ) :
    MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R :=
  hKR (hx_symm k)

/-- If `x_0, ..., x_{n-1}` generate `L` over `K`, then they also generate `L` over any
larger subfield `R ≥ K`. -/
theorem adjoin_range_eq_top_of_le {n : ℕ} {L : Type*} [Field L]
    {x : Fin n → L} {K R : Subfield L} (hKR : K ≤ R)
    (hadj : IntermediateField.adjoin ↥K (Set.range x) = ⊤) :
    IntermediateField.adjoin ↥R (Set.range x) = ⊤ := by
  let M : IntermediateField ↥K L :=
    { (IntermediateField.adjoin ↥R (Set.range x)).toSubfield with
      algebraMap_mem' := fun c ↦
        IntermediateField.algebraMap_mem (IntermediateField.adjoin ↥R (Set.range x))
          ⟨c.1, hKR c.2⟩ }
  have hle : IntermediateField.adjoin ↥K (Set.range x) ≤ M :=
    IntermediateField.adjoin_le_iff.mpr fun z hz ↦
      IntermediateField.subset_adjoin ↥R (Set.range x) hz
  rw [eq_top_iff]
  intro z _
  have hzM : z ∈ M := hle (by rw [hadj]; trivial)
  exact hzM

private lemma eval_eval₂_hurwitzLinearForm {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L) (a : Fin n → ℤ)
    (Φ : Polynomial ↥R) (σ : Equiv.Perm (Fin n)) :
    let L₁ : MvPolynomial (Fin n) ↥R :=
      ∑ k : Fin n, MvPolynomial.C (a k : ↥R) * MvPolynomial.X k
    let P : MvPolynomial (Fin n) ↥R := Φ.eval₂ MvPolynomial.C L₁
    MvPolynomial.eval (x ∘ σ) (MvPolynomial.map R.subtype P) =
      Φ.eval₂ R.subtype (hurwitzLinearForm x a σ) := by
  intro L₁ P
  let f : MvPolynomial (Fin n) ↥R →+* L :=
    (MvPolynomial.eval (x ∘ σ)).comp (MvPolynomial.map R.subtype)
  change f (Φ.eval₂ MvPolynomial.C L₁) = _
  rw [Polynomial.hom_eval₂]
  have hf_comp : f.comp MvPolynomial.C = R.subtype := by
    ext r
    simp [f]
  have hf_L₁ : f L₁ = hurwitzLinearForm x a σ := by
    simp [f, L₁, hurwitzLinearForm_apply]
  rw [hf_comp, hf_L₁]

/-- Fixed subfield `L^G` of Hurwitz's group `G = hurwitzSubgroup x R hx_symm a ha_inj`. -/
noncomputable def hurwitzFixedSubfield {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj : IntermediateField.adjoin ↥R (Set.range x) = ⊤) : Subfield L where
  carrier := {y : L | ∀ σ : hurwitzSubgroup x R hx_symm a ha_inj,
    hurwitzPermToAlgEquiv x R hx_symm a ha_inj hadj σ y = y}
  zero_mem' _ := map_zero _
  one_mem' _ := map_one _
  add_mem' {y z} hy hz σ := by rw [map_add, hy σ, hz σ]
  neg_mem' {y} hy σ := by rw [map_neg, hy σ]
  mul_mem' {y z} hy hz σ := by rw [map_mul, hy σ, hz σ]
  inv_mem' {y} hy σ := by rw [map_inv₀, hy σ]

theorem hurwitzFixedSubfield_coe {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj : IntermediateField.adjoin ↥R (Set.range x) = ⊤) :
    (hurwitzFixedSubfield x R hx_symm a ha_inj hadj : Set L) =
      {y : L | ∀ σ : hurwitzSubgroup x R hx_symm a ha_inj,
        hurwitzPermToAlgEquiv x R hx_symm a ha_inj hadj σ y = y} := by rfl

@[simp]
theorem mem_hurwitzFixedSubfield_iff {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj : IntermediateField.adjoin ↥R (Set.range x) = ⊤) (y : L) :
    y ∈ hurwitzFixedSubfield x R hx_symm a ha_inj hadj ↔
      ∀ σ : hurwitzSubgroup x R hx_symm a ha_inj,
        hurwitzPermToAlgEquiv x R hx_symm a ha_inj hadj σ y = y := by rfl

/-- Hurwitz's fixed-field theorem `L^G = R` (`artikel1.tex:473-477`, Footnote 4), proved
directly from Hurwitz's Properties I and II. -/
theorem hurwitz_fixedField_eq {n : ℕ} {L : Type*} [Field L] [CharZero L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj : IntermediateField.adjoin ↥R (Set.range x) = ⊤) :
    hurwitzFixedSubfield x R hx_symm a ha_inj hadj = R := by
  ext y
  have hy_adj : y ∈ IntermediateField.adjoin ↥R (Set.range x) := by
    rw [hadj]
    trivial
  obtain ⟨Φ, hΦ⟩ := exists_poly_eval₂_eq_of_mem_adjoin_range x R hx_symm a ha_inj hy_adj
  let L₁ : MvPolynomial (Fin n) ↥R :=
    ∑ k : Fin n, MvPolynomial.C (a k : ↥R) * MvPolynomial.X k
  let P : MvPolynomial (Fin n) ↥R := Φ.eval₂ MvPolynomial.C L₁
  have hQ1 :
      MvPolynomial.eval x (MvPolynomial.map R.subtype (1 : MvPolynomial (Fin n) ↥R)) ≠ 0 := by
    simp
  have hPx : evalRatExpr R P 1 x = y := by
    rw [evalRatExpr_one]
    exact (eval_eval₂_hurwitzLinearForm x R a Φ 1).trans hΦ
  have hiff : ∀ σ (hσ : σ ∈ hurwitzGamma x R a),
      hurwitzPermToAlgEquiv x R hx_symm a ha_inj hadj
          ⟨σ, (mem_hurwitzSubgroup_iff x R hx_symm a ha_inj σ).mpr hσ⟩ y = y ↔
        AdmitsSubst R x P 1 σ := by
    intro σ hσ
    let σ' : hurwitzSubgroup x R hx_symm a ha_inj :=
      ⟨σ, (mem_hurwitzSubgroup_iff x R hx_symm a ha_inj σ).mpr hσ⟩
    have hτy : hurwitzPermToAlgEquiv x R hx_symm a ha_inj hadj σ' y =
        MvPolynomial.eval (x ∘ σ) (MvPolynomial.map R.subtype P) := by
      rw [← hΦ, algEquiv_eval₂_eq, hurwitzPermToAlgEquiv_apply_hurwitzLinearForm]
      exact (eval_eval₂_hurwitzLinearForm x R a Φ σ).symm
    have hPx' : MvPolynomial.eval x (MvPolynomial.map R.subtype P) = y := by
      simpa [evalRatExpr_one] using hPx
    rw [hτy, admitsSubst_one_iff, hPx']
  rw [mem_hurwitzFixedSubfield_iff]
  constructor
  · intro hy
    have hinv : ∀ σ ∈ hurwitzGamma x R a, AdmitsSubst R x P 1 σ :=
      fun σ hσ ↦ (hiff σ hσ).mp (hy ⟨σ, (mem_hurwitzSubgroup_iff x R hx_symm a ha_inj σ).mpr hσ⟩)
    rw [← hPx]
    exact hurwitz_property_I x R hx_symm a ha_inj P 1 hQ1 hinv
  · intro hy σ
    have hinv := hurwitz_property_II x R hx_symm a ha_inj P 1 hQ1 (by rwa [hPx])
    exact (hiff σ.1 ((mem_hurwitzSubgroup_iff x R hx_symm a ha_inj σ.1).mp σ.2)).mpr
      (hinv σ.1 ((mem_hurwitzSubgroup_iff x R hx_symm a ha_inj σ.1).mp σ.2))

/-- In `↥R`, the fixed field of the full Galois group `L ≃ₐ[↥R] L` is `⊥`, yielding `IsGalois`
from Hurwitz's fixed-field theorem (`artikel1.tex:473-477`). -/
theorem hurwitz_intermediateField_fixedField_eq_bot {n : ℕ} {L : Type*} [Field L] [CharZero L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj : IntermediateField.adjoin ↥R (Set.range x) = ⊤) :
    IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[↥R] L)) = ⊥ := by
  have hfix : hurwitzFixedSubfield x R hx_symm a ha_inj hadj = R :=
    hurwitz_fixedField_eq x R hx_symm a ha_inj hadj
  ext y
  rw [IntermediateField.mem_fixedField_iff, IntermediateField.mem_bot]
  constructor
  · intro hy
    have hy_hurw : y ∈ hurwitzFixedSubfield x R hx_symm a ha_inj hadj := by
      rw [mem_hurwitzFixedSubfield_iff]
      intro σ
      exact hy _ (Subgroup.mem_top _)
    rw [hfix] at hy_hurw
    exact ⟨⟨y, hy_hurw⟩, rfl⟩
  · rintro ⟨r, rfl⟩ τ _
    exact AlgEquiv.commutes τ r

/-- Deduction of `IsGalois ↥R L` directly from Hurwitz's fixed-field theorem. -/
theorem hurwitz_isGalois {n : ℕ} {L : Type*} [Field L] [CharZero L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj : IntermediateField.adjoin ↥R (Set.range x) = ⊤) :
    IsGalois ↥R L := by
  have : FiniteDimensional ↥R L :=
    finiteDimensional_of_adjoin_range_eq_top x R hx_symm a ha_inj hadj
  exact IsGalois.of_fixedField_eq_bot ↥R L
    (hurwitz_intermediateField_fixedField_eq_bot x R hx_symm a ha_inj hadj)

/-- Antitonicity of Hurwitz's subgroup under subfield inclusion (`K ≤ R → G(R) ≤ G(K)`). -/
theorem hurwitzSubgroup_le_of_le {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) {K R : Subfield L} (hKR : K ≤ R)
    (hx_symm_K : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ K)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ)) :
    hurwitzSubgroup x R (esymm_mem_of_le hKR hx_symm_K) a ha_inj ≤
      hurwitzSubgroup x K hx_symm_K a ha_inj := by
  intro σ hσ
  rw [mem_hurwitzSubgroup_iff, mem_hurwitzGamma_iff] at hσ ⊢
  have hcomp : R.subtype.comp (Subfield.inclusion hKR) = K.subtype := by
    ext r
    rfl
  have hdvd : hurwitzMinPoly x R a ∣ (hurwitzMinPoly x K a).map (Subfield.inclusion hKR) := by
    rw [hurwitzMinPoly_def]
    refine minpoly.dvd ↥R (hurwitzLinearForm x a 1) ?_
    change ((hurwitzMinPoly x K a).map (Subfield.inclusion hKR)).eval₂ R.subtype
      (hurwitzLinearForm x a 1) = 0
    rw [Polynomial.eval₂_map, hcomp]
    exact hurwitzMinPoly_eval₂_one x K a
  have hzero := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero R.subtype
    (hurwitzLinearForm x a σ) hdvd hσ
  rwa [Polynomial.eval₂_map, hcomp] at hzero

/-- Any intermediate field `E : IntermediateField ↥K L` satisfies `K ≤ E.toSubfield`. -/
theorem le_toSubfield_of_intermediateField {L : Type*} [Field L]
    (K : Subfield L) (E : IntermediateField ↥K L) : K ≤ E.toSubfield :=
  fun c hc ↦ E.algebraMap_mem ⟨c, hc⟩

/-- Subgroup of `G(K) = hurwitzSubgroup x K ...` corresponding to an intermediate field
`E : IntermediateField ↥K L`. -/
noncomputable def hurwitzSubgroupOfIntermediateField {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (K : Subfield L)
    (hx_symm_K : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ K)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (E : IntermediateField ↥K L) :
    Subgroup (hurwitzSubgroup x K hx_symm_K a ha_inj) :=
  (hurwitzSubgroup x E.toSubfield
      (esymm_mem_of_le (le_toSubfield_of_intermediateField K E) hx_symm_K) a ha_inj).comap
    (hurwitzSubgroup x K hx_symm_K a ha_inj).subtype

theorem hurwitzSubgroupOfIntermediateField_def {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (K : Subfield L)
    (hx_symm_K : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ K)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (E : IntermediateField ↥K L) :
    hurwitzSubgroupOfIntermediateField x K hx_symm_K a ha_inj E =
      (hurwitzSubgroup x E.toSubfield
          (esymm_mem_of_le (le_toSubfield_of_intermediateField K E) hx_symm_K) a ha_inj).comap
        (hurwitzSubgroup x K hx_symm_K a ha_inj).subtype := by rfl

@[simp]
theorem mem_hurwitzSubgroupOfIntermediateField_iff {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (K : Subfield L)
    (hx_symm_K : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ K)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (E : IntermediateField ↥K L)
    (σ : hurwitzSubgroup x K hx_symm_K a ha_inj) :
    σ ∈ hurwitzSubgroupOfIntermediateField x K hx_symm_K a ha_inj E ↔
      σ.1 ∈ hurwitzSubgroup x E.toSubfield
        (esymm_mem_of_le (le_toSubfield_of_intermediateField K E) hx_symm_K) a ha_inj := by rfl

private lemma hurwitzPermToAlgEquiv_eq_of_le {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) {K R : Subfield L} (hKR : K ≤ R)
    (hx_symm_K : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ K)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj_K : IntermediateField.adjoin ↥K (Set.range x) = ⊤)
    (σ : hurwitzSubgroup x R (esymm_mem_of_le hKR hx_symm_K) a ha_inj) (y : L) :
    hurwitzPermToAlgEquiv x K hx_symm_K a ha_inj hadj_K
        ⟨σ.1, hurwitzSubgroup_le_of_le x hKR hx_symm_K a ha_inj σ.2⟩ y =
      hurwitzPermToAlgEquiv x R (esymm_mem_of_le hKR hx_symm_K) a ha_inj
        (adjoin_range_eq_top_of_le hKR hadj_K) σ y := by
  let τR := hurwitzPermToAlgEquiv x R (esymm_mem_of_le hKR hx_symm_K) a ha_inj
    (adjoin_range_eq_top_of_le hKR hadj_K) σ
  let τR_K : L ≃ₐ[↥K] L :=
    { τR.toRingEquiv with
      commutes' := fun c ↦ τR.commutes ⟨c.1, hKR c.2⟩ }
  have heq : hurwitzPermToAlgEquiv x K hx_symm_K a ha_inj hadj_K
      ⟨σ.1, hurwitzSubgroup_le_of_le x hKR hx_symm_K a ha_inj σ.2⟩ = τR_K := by
    apply algEquiv_ext_of_hurwitzLinearForm x K hx_symm_K a ha_inj hadj_K
    rw [hurwitzPermToAlgEquiv_apply_hurwitzLinearForm]
    exact (hurwitzPermToAlgEquiv_apply_hurwitzLinearForm x R (esymm_mem_of_le hKR hx_symm_K)
      a ha_inj (adjoin_range_eq_top_of_le hKR hadj_K) σ).symm
  exact congrArg (fun f : L ≃ₐ[↥K] L ↦ f y) heq

private lemma algEquiv_eval_mvPolynomial_map {n : ℕ} {L : Type*} [Field L]
    {K : Subfield L} (τ : L ≃ₐ[↥K] L)
    (x : Fin n → L) (σ : Equiv.Perm (Fin n)) (hxσ : ∀ k, τ (x k) = x (σ k))
    (R : Subfield L) (hτR : ∀ y ∈ R, τ y = y) (M : MvPolynomial (Fin n) ↥R) :
    τ (MvPolynomial.eval x (MvPolynomial.map R.subtype M)) =
      MvPolynomial.eval (x ∘ σ) (MvPolynomial.map R.subtype M) := by
  induction M using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.map_C, MvPolynomial.eval_C]
    exact hτR r.1 r.2
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, Function.comp_apply, hp, hxσ k]

private lemma admitsSubst_of_algEquiv_fixes {n : ℕ} {L : Type*} [Field L]
    {K : Subfield L} (τ : L ≃ₐ[↥K] L)
    (x : Fin n → L) (σ : Equiv.Perm (Fin n)) (hxσ : ∀ k, τ (x k) = x (σ k))
    (R : Subfield L) (hτR : ∀ y ∈ R, τ y = y)
    (P Q : MvPolynomial (Fin n) ↥R)
    (hQ : MvPolynomial.eval x (MvPolynomial.map R.subtype Q) ≠ 0)
    (hmem : evalRatExpr R P Q x ∈ R) :
    AdmitsSubst R x P Q σ := by
  have hQσ_eq : MvPolynomial.eval (x ∘ σ) (MvPolynomial.map R.subtype Q) =
      τ (MvPolynomial.eval x (MvPolynomial.map R.subtype Q)) :=
    (algEquiv_eval_mvPolynomial_map τ x σ hxσ R hτR Q).symm
  have hQσ_ne : MvPolynomial.eval (x ∘ σ) (MvPolynomial.map R.subtype Q) ≠ 0 := by
    rw [hQσ_eq]
    exact fun h0 ↦ hQ (τ.injective (by simpa using h0))
  refine (admitsSubst_iff R x P Q σ).mpr ⟨hQ, hQσ_ne, ?_⟩
  rw [evalRatExpr_def, ← algEquiv_eval_mvPolynomial_map τ x σ hxσ R hτR P,
    ← algEquiv_eval_mvPolynomial_map τ x σ hxσ R hτR Q, ← map_div₀, ← evalRatExpr_def]
  exact hτR _ hmem

/-- Membership in `hurwitzSubgroupOfIntermediateField E` is equivalent to fixing `E` pointwise
via `hurwitzPermToAlgEquiv`. -/
theorem mem_hurwitzSubgroupOfIntermediateField_iff_fixes {n : ℕ} {L : Type*} [Field L]
    [CharZero L] (x : Fin n → L) (K : Subfield L)
    (hx_symm_K : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ K)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj_K : IntermediateField.adjoin ↥K (Set.range x) = ⊤)
    (E : IntermediateField ↥K L)
    (σ : hurwitzSubgroup x K hx_symm_K a ha_inj) :
    σ ∈ hurwitzSubgroupOfIntermediateField x K hx_symm_K a ha_inj E ↔
      ∀ y ∈ E, hurwitzPermToAlgEquiv x K hx_symm_K a ha_inj hadj_K σ y = y := by
  constructor
  · intro hσ y hy
    rw [mem_hurwitzSubgroupOfIntermediateField_iff] at hσ
    have hKE := le_toSubfield_of_intermediateField K E
    have heq := hurwitzPermToAlgEquiv_eq_of_le x hKE hx_symm_K a ha_inj hadj_K ⟨σ.1, hσ⟩ y
    dsimp only at heq
    rw [show (⟨σ.1, hurwitzSubgroup_le_of_le x hKE hx_symm_K a ha_inj hσ⟩ :
        hurwitzSubgroup x K hx_symm_K a ha_inj) = σ from Subtype.ext rfl] at heq
    rw [heq]
    exact AlgEquiv.commutes _ (⟨y, hy⟩ : ↥E.toSubfield)
  · intro hfix
    have hKE := le_toSubfield_of_intermediateField K E
    rw [mem_hurwitzSubgroupOfIntermediateField_iff]
    rw [hurwitz_property_IV x E.toSubfield (esymm_mem_of_le hKE hx_symm_K) a ha_inj σ.1]
    intro P Q hQ hmem
    exact admitsSubst_of_algEquiv_fixes
      (hurwitzPermToAlgEquiv x K hx_symm_K a ha_inj hadj_K σ) x σ.1
      (hurwitzPermToAlgEquiv_apply_root x K hx_symm_K a ha_inj hadj_K σ)
      E.toSubfield hfix P Q hQ hmem

/-- Fixed intermediate field `L^T : IntermediateField ↥K L` of a subgroup
`T ≤ hurwitzSubgroup x K hx_symm_K a ha_inj`. -/
noncomputable def hurwitzSubgroupFixedField {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (K : Subfield L)
    (hx_symm_K : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ K)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj_K : IntermediateField.adjoin ↥K (Set.range x) = ⊤)
    (T : Subgroup (hurwitzSubgroup x K hx_symm_K a ha_inj)) :
    IntermediateField ↥K L where
  carrier := {y : L | ∀ σ ∈ T,
    hurwitzPermToAlgEquiv x K hx_symm_K a ha_inj hadj_K σ y = y}
  zero_mem' _ _ := map_zero _
  one_mem' _ _ := map_one _
  add_mem' {y z} hy hz σ hσ := by rw [map_add, hy σ hσ, hz σ hσ]
  mul_mem' {y z} hy hz σ hσ := by rw [map_mul, hy σ hσ, hz σ hσ]
  inv_mem' {y} hy σ hσ := by rw [map_inv₀, hy σ hσ]
  algebraMap_mem' c σ _ := AlgEquiv.commutes _ c

theorem hurwitzSubgroupFixedField_coe {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (K : Subfield L)
    (hx_symm_K : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ K)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj_K : IntermediateField.adjoin ↥K (Set.range x) = ⊤)
    (T : Subgroup (hurwitzSubgroup x K hx_symm_K a ha_inj)) :
    (hurwitzSubgroupFixedField x K hx_symm_K a ha_inj hadj_K T : Set L) =
      {y : L | ∀ σ ∈ T,
        hurwitzPermToAlgEquiv x K hx_symm_K a ha_inj hadj_K σ y = y} := by rfl

@[simp]
theorem mem_hurwitzSubgroupFixedField_iff {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (K : Subfield L)
    (hx_symm_K : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ K)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj_K : IntermediateField.adjoin ↥K (Set.range x) = ⊤)
    (T : Subgroup (hurwitzSubgroup x K hx_symm_K a ha_inj)) (y : L) :
    y ∈ hurwitzSubgroupFixedField x K hx_symm_K a ha_inj hadj_K T ↔
      ∀ σ ∈ T, hurwitzPermToAlgEquiv x K hx_symm_K a ha_inj hadj_K σ y = y := by rfl

/-- Recovery of an intermediate field as the fixed field of its Hurwitz subgroup:
`L^{G(E)} = E` (`artikel1.tex:473-477`, Footnote 4). -/
theorem hurwitz_fixedField_intermediateField_eq {n : ℕ} {L : Type*} [Field L] [CharZero L]
    (x : Fin n → L) (K : Subfield L)
    (hx_symm_K : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ K)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj_K : IntermediateField.adjoin ↥K (Set.range x) = ⊤)
    (E : IntermediateField ↥K L) :
    hurwitzSubgroupFixedField x K hx_symm_K a ha_inj hadj_K
      (hurwitzSubgroupOfIntermediateField x K hx_symm_K a ha_inj E) = E := by
  have hKE := le_toSubfield_of_intermediateField K E
  have hfix := hurwitz_fixedField_eq x E.toSubfield (esymm_mem_of_le hKE hx_symm_K) a ha_inj
    (adjoin_range_eq_top_of_le hKE hadj_K)
  ext y
  rw [mem_hurwitzSubgroupFixedField_iff, ← IntermediateField.mem_toSubfield]
  conv_rhs => rw [← hfix, mem_hurwitzFixedSubfield_iff]
  constructor
  · intro hy σ
    have hσ : (⟨σ.1, hurwitzSubgroup_le_of_le x hKE hx_symm_K a ha_inj σ.2⟩ :
        hurwitzSubgroup x K hx_symm_K a ha_inj) ∈
        hurwitzSubgroupOfIntermediateField x K hx_symm_K a ha_inj E := σ.2
    rw [← hurwitzPermToAlgEquiv_eq_of_le x hKE hx_symm_K a ha_inj hadj_K σ y]
    exact hy _ hσ
  · intro hy σ hσ
    rw [mem_hurwitzSubgroupOfIntermediateField_iff] at hσ
    have heq := hurwitzPermToAlgEquiv_eq_of_le x hKE hx_symm_K a ha_inj hadj_K ⟨σ.1, hσ⟩ y
    dsimp only at heq
    rw [show (⟨σ.1, hurwitzSubgroup_le_of_le x hKE hx_symm_K a ha_inj hσ⟩ :
        hurwitzSubgroup x K hx_symm_K a ha_inj) = σ from Subtype.ext rfl] at heq
    rw [heq]
    exact hy ⟨σ.1, hσ⟩

/-- Subgroup recovery `G(L^T) = T` (`artikel1.tex:439-477`, Footnotes 3 and 4), proved directly
from Hurwitz's subgroup-invariant polynomial (`exists_invariant_poly_exact_subgroup`) and
Property II (`hurwitz_property_II`). -/
theorem hurwitz_subgroup_fixedField_eq {n : ℕ} {L : Type*} [Field L] [CharZero L]
    (x : Fin n → L) (K : Subfield L)
    (hx_symm_K : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ K)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj_K : IntermediateField.adjoin ↥K (Set.range x) = ⊤)
    (T : Subgroup (hurwitzSubgroup x K hx_symm_K a ha_inj)) :
    hurwitzSubgroupOfIntermediateField x K hx_symm_K a ha_inj
      (hurwitzSubgroupFixedField x K hx_symm_K a ha_inj hadj_K T) = T := by
  let R_if := hurwitzSubgroupFixedField x K hx_symm_K a ha_inj hadj_K T
  let R := R_if.toSubfield
  have hKR := le_toSubfield_of_intermediateField K R_if
  let T_perm : Subgroup (Equiv.Perm (Fin n)) :=
    T.map (hurwitzSubgroup x K hx_symm_K a ha_inj).subtype
  obtain ⟨φ, hφ⟩ := exists_invariant_poly_exact_subgroup K ha_inj T_perm
  let α : L := MvPolynomial.eval x (MvPolynomial.map K.subtype φ)
  have hα_mem : α ∈ R_if := by
    rw [mem_hurwitzSubgroupFixedField_iff]
    intro ρ hρ
    have hρ_perm : ρ.1 ∈ T_perm := ⟨ρ, hρ, rfl⟩
    have hadm : AdmitsSubst K x φ 1 ρ.1 := (hφ ρ.1).mpr hρ_perm
    rw [admitsSubst_one_iff] at hadm
    have hev := algEquiv_eval_mvPolynomial_map
      (hurwitzPermToAlgEquiv x K hx_symm_K a ha_inj hadj_K ρ)
      x ρ.1 (hurwitzPermToAlgEquiv_apply_root x K hx_symm_K a ha_inj hadj_K ρ)
      K (fun y hy ↦ AlgEquiv.commutes _ (⟨y, hy⟩ : ↥K)) φ
    exact hev.trans hadm
  let φ_R : MvPolynomial (Fin n) ↥R := MvPolynomial.map (Subfield.inclusion hKR) φ
  have hmap_φ : MvPolynomial.map R.subtype φ_R = MvPolynomial.map K.subtype φ := by
    dsimp only [φ_R]
    rw [MvPolynomial.map_map]
    rfl
  have hQ1 :
      MvPolynomial.eval x (MvPolynomial.map R.subtype (1 : MvPolynomial (Fin n) ↥R)) ≠ 0 := by
    simp
  have hα_eval : evalRatExpr R φ_R 1 x ∈ R := by
    rw [evalRatExpr_one, hmap_φ]
    exact hα_mem
  ext σ
  constructor
  · intro hσ
    rw [mem_hurwitzSubgroupOfIntermediateField_iff] at hσ
    have hσ_gamma : σ.1 ∈ hurwitzGamma x R a :=
      (mem_hurwitzSubgroup_iff x R (esymm_mem_of_le hKR hx_symm_K) a ha_inj σ.1).mp hσ
    have hadmR := hurwitz_property_II x R (esymm_mem_of_le hKR hx_symm_K) a ha_inj
      φ_R 1 hQ1 hα_eval σ.1 hσ_gamma
    rw [admitsSubst_one_iff, hmap_φ] at hadmR
    have hσ_perm : σ.1 ∈ T_perm := (hφ σ.1).mp ((admitsSubst_one_iff K x φ σ.1).mpr hadmR)
    obtain ⟨ρ, hρ, hρeq⟩ := hσ_perm
    have hsub : ρ = σ := Subtype.ext hρeq
    rwa [← hsub]
  · intro hσ
    rw [mem_hurwitzSubgroupOfIntermediateField_iff_fixes x K hx_symm_K a ha_inj hadj_K R_if σ]
    intro y hy
    exact (mem_hurwitzSubgroupFixedField_iff x K hx_symm_K a ha_inj hadj_K T y).mp hy σ hσ

/-- Hurwitz's Fundamental Theorem of Galois Theory (`artikel1.tex:295-297, 473-477`,
Footnote 4): order-reversing isomorphism between intermediate fields `IntermediateField ↥K L`
and subgroups of `hurwitzSubgroup x K hx_symm_K a ha_inj`, established directly from Hurwitz's
Properties I–IV and Footnote 3. -/
noncomputable def hurwitz_fundamental_theorem {n : ℕ} {L : Type*} [Field L] [CharZero L]
    (x : Fin n → L) (K : Subfield L)
    (hx_symm_K : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ K)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj_K : IntermediateField.adjoin ↥K (Set.range x) = ⊤) :
    IntermediateField ↥K L ≃o
      (Subgroup (hurwitzSubgroup x K hx_symm_K a ha_inj))ᵒᵈ where
  toFun E := OrderDual.toDual (hurwitzSubgroupOfIntermediateField x K hx_symm_K a ha_inj E)
  invFun T := hurwitzSubgroupFixedField x K hx_symm_K a ha_inj hadj_K T.ofDual
  left_inv E := hurwitz_fixedField_intermediateField_eq x K hx_symm_K a ha_inj hadj_K E
  right_inv T := OrderDual.ofDual_inj.mp
    (hurwitz_subgroup_fixedField_eq x K hx_symm_K a ha_inj hadj_K T.ofDual)
  map_rel_iff' {E₁ E₂} := by
    change hurwitzSubgroupOfIntermediateField x K hx_symm_K a ha_inj E₂ ≤
      hurwitzSubgroupOfIntermediateField x K hx_symm_K a ha_inj E₁ ↔ E₁ ≤ E₂
    constructor
    · intro hle y hy
      rw [← hurwitz_fixedField_intermediateField_eq x K hx_symm_K a ha_inj hadj_K E₁,
        mem_hurwitzSubgroupFixedField_iff] at hy
      rw [← hurwitz_fixedField_intermediateField_eq x K hx_symm_K a ha_inj hadj_K E₂,
        mem_hurwitzSubgroupFixedField_iff]
      intro σ hσ
      exact hy σ (hle hσ)
    · intro hle σ hσ
      rw [mem_hurwitzSubgroupOfIntermediateField_iff_fixes x K hx_symm_K a ha_inj hadj_K E₂ σ]
        at hσ
      rw [mem_hurwitzSubgroupOfIntermediateField_iff_fixes x K hx_symm_K a ha_inj hadj_K E₁ σ]
      intro y hy
      exact hσ y (hle hy)

/-- Order isomorphism on lattices of subgroups induced by a group isomorphism `e : G ≃* H`. -/
noncomputable def subgroupOrderIsoOfMulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : Subgroup G ≃o Subgroup H where
  toFun T := T.map e.toMonoidHom
  invFun U := U.comap e.toMonoidHom
  left_inv T := Subgroup.comap_map_eq_self_of_injective e.injective T
  right_inv U := Subgroup.map_comap_eq_self_of_surjective e.surjective U
  map_rel_iff' {T₁ T₂} := by
    constructor
    · intro h x hx
      have hmem : e x ∈ T₂.map e.toMonoidHom := h ⟨x, hx, rfl⟩
      rw [Subgroup.mem_map] at hmem
      obtain ⟨y, hy, hyx⟩ := hmem
      rwa [← e.injective hyx]
    · intro h
      exact Subgroup.map_mono h

@[simp]
theorem subgroupOrderIsoOfMulEquiv_apply {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (T : Subgroup G) :
    subgroupOrderIsoOfMulEquiv e T = T.map e.toMonoidHom := by rfl

@[simp]
theorem subgroupOrderIsoOfMulEquiv_symm_apply {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (U : Subgroup H) :
    (subgroupOrderIsoOfMulEquiv e).symm U = U.comap e.toMonoidHom := by rfl

/-- Galois correspondence `IntermediateField ↥K L ≃o (Subgroup (L ≃ₐ[↥K] L))ᵒᵈ` obtained by
transporting `hurwitz_fundamental_theorem` along `hurwitzSubgroupEquivGal`. -/
noncomputable def hurwitz_galois_correspondence {n : ℕ} {L : Type*} [Field L] [CharZero L]
    (x : Fin n → L) (K : Subfield L)
    (hx_symm_K : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ K)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj_K : IntermediateField.adjoin ↥K (Set.range x) = ⊤) :
    IntermediateField ↥K L ≃o (Subgroup (L ≃ₐ[↥K] L))ᵒᵈ :=
  (hurwitz_fundamental_theorem x K hx_symm_K a ha_inj hadj_K).trans
    (subgroupOrderIsoOfMulEquiv
      (hurwitzSubgroupEquivGal x K hx_symm_K a ha_inj hadj_K)).dual

theorem hurwitz_galois_correspondence_apply_ofDual {n : ℕ} {L : Type*} [Field L] [CharZero L]
    (x : Fin n → L) (K : Subfield L)
    (hx_symm_K : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ K)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj_K : IntermediateField.adjoin ↥K (Set.range x) = ⊤)
    (E : IntermediateField ↥K L) :
    (hurwitz_galois_correspondence x K hx_symm_K a ha_inj hadj_K E).ofDual =
      E.fixingSubgroup := by
  ext τ
  change τ ∈ (hurwitzSubgroupOfIntermediateField x K hx_symm_K a ha_inj E).map
      (hurwitzSubgroupEquivGal x K hx_symm_K a ha_inj hadj_K).toMonoidHom ↔
    τ ∈ E.fixingSubgroup
  rw [Subgroup.mem_map, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩ y hy
    exact (mem_hurwitzSubgroupOfIntermediateField_iff_fixes x K hx_symm_K a ha_inj hadj_K E σ).mp
      hσ y hy
  · intro hτ
    refine ⟨(hurwitzSubgroupEquivGal x K hx_symm_K a ha_inj hadj_K).symm τ, ?_, ?_⟩
    · rw [mem_hurwitzSubgroupOfIntermediateField_iff_fixes x K hx_symm_K a ha_inj hadj_K E]
      intro y hy
      rw [hurwitzSubgroupEquivGal_symm_apply, hurwitzPermToAlgEquiv_algEquivToHurwitzPerm]
      exact hτ y hy
    · exact (hurwitzSubgroupEquivGal x K hx_symm_K a ha_inj hadj_K).apply_symm_apply τ

theorem hurwitz_galois_correspondence_symm_apply {n : ℕ} {L : Type*} [Field L] [CharZero L]
    (x : Fin n → L) (K : Subfield L)
    (hx_symm_K : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ K)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (hadj_K : IntermediateField.adjoin ↥K (Set.range x) = ⊤)
    (U : Subgroup (L ≃ₐ[↥K] L)) :
    (hurwitz_galois_correspondence x K hx_symm_K a ha_inj hadj_K).symm (OrderDual.toDual U) =
      IntermediateField.fixedField U := by
  ext y
  change y ∈ hurwitzSubgroupFixedField x K hx_symm_K a ha_inj hadj_K
      (U.comap (hurwitzSubgroupEquivGal x K hx_symm_K a ha_inj hadj_K).toMonoidHom) ↔
    y ∈ IntermediateField.fixedField U
  rw [mem_hurwitzSubgroupFixedField_iff, IntermediateField.mem_fixedField_iff]
  constructor
  · intro hy τ hτ
    have hmem : (hurwitzSubgroupEquivGal x K hx_symm_K a ha_inj hadj_K).symm τ ∈
        U.comap (hurwitzSubgroupEquivGal x K hx_symm_K a ha_inj hadj_K).toMonoidHom := by
      simpa using hτ
    have hy' := hy _ hmem
    simpa using hy'
  · intro hy σ hσ
    exact hy _ hσ

end FixedFieldAndFundamentalTheorem

end

end Papers.arxiv_2604_16122

