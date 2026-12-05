module

public import Papers.arxiv_2605_09380.StableHom
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import TauCeti.Algebra.Module.ProjectiveCover.Simple
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Reciprocity Theorem for Finite-Dimensional Symmetric Algebras

This module formalizes Koshitani's reciprocity theorem for finite-dimensional symmetric algebras
(`Theorem 1.1`), together with all intermediate equations `(1)`--`(4)` of
Section 2:

1. **Equation `(1)`**: for a finite-dimensional symmetric $k$-algebra $A$ over an
   algebraically closed field $k$, a simple right $A$-module $S$ with projective cover $P(S)$, and a
   finite-dimensional right $A$-module $U \simeq_{A^{\mathrm{op}}} \Omega^0(U) \times Q$ with
   $\Omega^0(U)$ projective-free and $Q$ projective,
   $$\dim_k \mathrm{Hom}_A(S, U) = \dim_k \mathrm{Hom}_A(S, \Omega^0(U)) + [P(S) \mid U]^A.$$
2. **Equation `(2)`**: for a finite-dimensional $k$-algebra $B$ over an
   algebraically closed field $k$, a simple right $B$-module $T$ with projective cover $P(T)$, and a
   finite-dimensional right $B$-module $N \simeq_{B^{\mathrm{op}}} \Omega^0(N) \times Q$ with
   $\Omega^0(N)$ projective-free and $Q$ projective,
   $$\dim_k \mathrm{Hom}_B(N, T) = \dim_k \mathrm{Hom}_B(\Omega^0(N), T) + [P(T) \mid N]^B.$$
3. **Equation `(3)`**: for finite-dimensional symmetric $k$-algebras $A, B$, a
   finitely generated $(A, B)$-bimodule $M$ projective on both sides, simple right modules $S, T$,
   and projective-free parts $\Omega^0(T \otimes_B M^*)$ and $\Omega^0(S \otimes_A M)$,
   $$\dim_k \mathrm{Hom}_A(S, \Omega^0(T \otimes_B M^*)) =
     \dim_k \mathrm{Hom}_B(\Omega^0(S \otimes_A M), T).$$
4. **Theorem 1.1**:
   $$[P(T) \mid S \otimes_A M]^B = [P(S) \mid T \otimes_B M^*]^A.$$

## Main declarations

- `Papers.arxiv_2605_09380.finrank_simple_hom_eq_finrank_projectiveFree_add_multiplicity`:
  Equation `(1)`.
- `Papers.arxiv_2605_09380.finrank_hom_simple_right_eq_finrank_projectiveFree_add_multiplicity`:
  Equation `(2)`.
- `Papers.arxiv_2605_09380.finrank_hom_simple_projectiveFree_eq`:
  Equation `(3)`.
- `Papers.arxiv_2605_09380.koshitani_reciprocity`: **Theorem 1.1**.

## Source correspondence

- `Robinson-Benson-Webb-arXiv.tex`, Section 1, Theorem 1.1
  (`\label{MainTheorem}`, lines 315--333) and Section 2 (lines 398--450).
-/

public section

namespace Papers.arxiv_2605_09380

open MulOpposite TauCeti

open scoped Papers.arxiv_2605_09380

universe u v₁ v₂ w u₁ u₁' u₂ u₂'

/-! ### Finite-Dimensionality and Hom Decomposition Helpers -/

section Helpers

private lemma finiteDimensional_of_isSimpleModule_right
    (k : Type u) [Field k] {R : Type v₁} [Ring R] [Algebra k R] [FiniteDimensional k R]
    (S : Type u₁) [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S] [IsScalarTower k Rᵐᵒᵖ S]
    [IsSimpleModule Rᵐᵒᵖ S] :
    FiniteDimensional k S := by
  have : Nontrivial S := IsSimpleModule.nontrivial Rᵐᵒᵖ S
  obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S)
  let φ : R →ₗ[k] S :=
    { toFun := fun r ↦ op r • s₀
      map_add' := fun r₁ r₂ ↦ by rw [op_add, add_smul]
      map_smul' := fun c r ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, op_mul, ← MulOpposite.algebraMap_apply,
          mul_smul, IsScalarTower.algebraMap_smul, smul_comm] }
  let φR : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] S :=
    { toFun := fun r ↦ r • s₀
      map_add' := fun r₁ r₂ ↦ add_smul r₁ r₂ s₀
      map_smul' := fun c r ↦ by rw [RingHom.id_apply, smul_eq_mul, mul_smul] }
  have hne : φR ≠ 0 := fun h0 ↦ hs₀ (by simpa [φR] using LinearMap.congr_fun h0 1)
  have hsurjR : Function.Surjective φR :=
    LinearMap.range_eq_top.mp
      ((eq_bot_or_eq_top (LinearMap.range φR)).resolve_left
        (by rw [LinearMap.range_eq_bot]; exact hne))
  have hsurj : Function.Surjective φ := fun s ↦ by
    obtain ⟨r, hr⟩ := hsurjR s
    exact ⟨r.unop, hr⟩
  exact Module.Finite.of_surjective φ hsurj

private lemma finiteDimensional_balancedTensorProduct
    {k : Type u} [Field k] {A : Type v₁} [Ring A]
    {U : Type u₁} [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U]
    [FiniteDimensional k U]
    {N : Type w} [AddCommGroup N] [Module k N] [Module A N]
    [FiniteDimensional k N] :
    FiniteDimensional k (BalancedTensorProduct k A U N) := by
  let ψ : TensorProduct k U N →ₗ[k] BalancedTensorProduct k A U N :=
    TensorProduct.lift (BalancedTensorProduct.mk k A)
  have hsurj : Function.Surjective ψ := fun z ↦ by
    induction z using BalancedTensorProduct.induction_on with
    | ht u n => exact ⟨u ⊗ₜ[k] n, by simp [ψ]⟩
    | ha x y hx hy =>
      obtain ⟨tx, rfl⟩ := hx
      obtain ⟨ty, rfl⟩ := hy
      exact ⟨tx + ty, map_add ψ tx ty⟩
  exact Module.Finite.of_surjective ψ hsurj

private lemma finiteDimensional_hom_right
    (k : Type u) [Field k] (R : Type v₁) [Ring R] [Algebra k R]
    (U : Type w) [AddCommGroup U] [Module k U] [Module R U] [IsScalarTower k R U]
    [FiniteDimensional k U]
    (V : Type u₁) [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
    [FiniteDimensional k V] :
    FiniteDimensional k (U →ₗ[R] V) := by
  let inj : (U →ₗ[R] V) →ₗ[k] (U →ₗ[k] V) :=
    { toFun := LinearMap.restrictScalars k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_injective inj
    (fun f g h ↦ LinearMap.ext fun u ↦ DFunLike.congr_fun h u)

private def homProdLeftEquiv (k : Type u) [CommRing k] (R : Type v₁) [Ring R]
    (W : Type u₁) [AddCommGroup W] [Module R W]
    (Q : Type u₂) [AddCommGroup Q] [Module R Q]
    (V : Type w) [AddCommGroup V] [Module k V] [Module R V] [SMulCommClass R k V] :
    ((W × Q) →ₗ[R] V) ≃ₗ[k] (W →ₗ[R] V) × (Q →ₗ[R] V) where
  toFun f := (f.comp (LinearMap.inl R W Q), f.comp (LinearMap.inr R W Q))
  invFun p := p.1.coprod p.2
  left_inv f := by ext w <;> simp
  right_inv p := by ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def homProdRightEquiv (k : Type u) [CommRing k] (R : Type v₁) [Ring R]
    (U : Type w) [AddCommGroup U] [Module R U]
    (W : Type u₁) [AddCommGroup W] [Module k W] [Module R W] [SMulCommClass R k W]
    (Q : Type u₂) [AddCommGroup Q] [Module k Q] [Module R Q] [SMulCommClass R k Q] :
    (U →ₗ[R] (W × Q)) ≃ₗ[k] (U →ₗ[R] W) × (U →ₗ[R] Q) where
  toFun f := ((LinearMap.fst R W Q).comp f, (LinearMap.snd R W Q).comp f)
  invFun p := p.1.prod p.2
  left_inv f := by ext u <;> rfl
  right_inv p := by ext <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def homCongrRight (k : Type u) [CommRing k] (R : Type v₁) [Ring R] [SMul k R]
    (U : Type w) [AddCommGroup U] [Module R U]
    {V₁ : Type u₁} [AddCommGroup V₁] [Module k V₁] [Module R V₁]
    [SMulCommClass R k V₁] [IsScalarTower k R V₁]
    {V₂ : Type u₂} [AddCommGroup V₂] [Module k V₂] [Module R V₂]
    [SMulCommClass R k V₂] [IsScalarTower k R V₂]
    (e : V₁ ≃ₗ[R] V₂) :
    (U →ₗ[R] V₁) ≃ₗ[k] (U →ₗ[R] V₂) where
  toFun f := e.toLinearMap ∘ₗ f
  invFun g := e.symm.toLinearMap ∘ₗ g
  left_inv f := by ext u; exact e.symm_apply_apply (f u)
  right_inv g := by ext u; exact e.apply_symm_apply (g u)
  map_add' f g := by ext u; change e (f u + g u) = e (f u) + e (g u); exact map_add e _ _
  map_smul' c f := by ext u; change e (c • f u) = c • e (f u); exact e.map_smul_of_tower c (f u)

end Helpers

/-! ### Equations (1) and (2): Hom-Dimension Splitting Over Symmetric Algebras -/

section HomSplitting

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- **Equation `(2)`**: for a finite-dimensional $k$-algebra $B$ over an
algebraically closed field $k$, a simple right $B$-module $T$ with projective cover
$f_T : P_T \to T$, and a finite-dimensional right $B$-module $N \simeq_{B^{\mathrm{op}}} W \times Q$
projective-free and $Q$ projective,
$$\dim_k \mathrm{Hom}_B(N, T) = \dim_k \mathrm{Hom}_B(W, T) + [P(T) \mid N]^B.$$ -/
theorem finrank_hom_simple_right_eq_finrank_projectiveFree_add_multiplicity
    {B : Type v₂} [Ring B] [Algebra k B] [FiniteDimensional k B]
    {T : Type u₂} [AddCommGroup T] [Module k T] [Module Bᵐᵒᵖ T] [IsScalarTower k Bᵐᵒᵖ T]
    [IsSimpleModule Bᵐᵒᵖ T]
    {P_T : Type u₂'} [AddCommGroup P_T] [Module Bᵐᵒᵖ P_T]
    {fT : P_T →ₗ[Bᵐᵒᵖ] T} (hfT : TauCeti.IsProjectiveCover fT)
    {N W Q : Type u₁} [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N]
    [FiniteDimensional k N] [IsArtinian Bᵐᵒᵖ N]
    [AddCommGroup W] [Module k W] [Module Bᵐᵒᵖ W] [IsScalarTower k Bᵐᵒᵖ W]
    [AddCommGroup Q] [Module k Q] [Module Bᵐᵒᵖ Q] [IsScalarTower k Bᵐᵒᵖ Q]
    [Module.Projective Bᵐᵒᵖ Q] (hW : Module.IsProjectiveFree Bᵐᵒᵖ W)
    (e : N ≃ₗ[Bᵐᵒᵖ] (W × Q)) :
    Module.finrank k (N →ₗ[Bᵐᵒᵖ] T) =
      Module.finrank k (W →ₗ[Bᵐᵒᵖ] T) + TauCeti.indecomposableMultiplicity Bᵐᵒᵖ N P_T := by
  have : FiniteDimensional k T := finiteDimensional_of_isSimpleModule_right k (R := B) T
  have : FiniteDimensional k Bᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k)
  have hArtK : IsArtinian k Bᵐᵒᵖ := inferInstance
  have : IsArtinianRing Bᵐᵒᵖ :=
    RelEmbedding.wellFounded
      ⟨⟨Submodule.restrictScalars k, Submodule.restrictScalars_injective k Bᵐᵒᵖ Bᵐᵒᵖ⟩, Iff.rfl⟩
      hArtK
  have : Module.Projective Bᵐᵒᵖ P_T := hfT.projective
  have : Module.Finite Bᵐᵒᵖ N := Module.Finite.of_restrictScalars_finite k Bᵐᵒᵖ N
  have : IsNoetherian Bᵐᵒᵖ N :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength_of_finite Bᵐᵒᵖ N)).1
  have : FiniteDimensional k (W × Q) := Module.Finite.equiv (e.restrictScalars k)
  have : FiniteDimensional k W :=
    Module.Finite.of_surjective (LinearMap.fst k W Q) Prod.fst_surjective
  have : FiniteDimensional k Q :=
    Module.Finite.of_surjective (LinearMap.snd k W Q) Prod.snd_surjective
  have : Module.Finite Bᵐᵒᵖ W := Module.Finite.of_restrictScalars_finite k Bᵐᵒᵖ W
  have : Module.Finite Bᵐᵒᵖ Q := Module.Finite.of_restrictScalars_finite k Bᵐᵒᵖ Q
  have : IsNoetherian Bᵐᵒᵖ W :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength_of_finite Bᵐᵒᵖ W)).1
  have : IsArtinian Bᵐᵒᵖ W :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength_of_finite Bᵐᵒᵖ W)).2
  have : IsNoetherian Bᵐᵒᵖ Q :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength_of_finite Bᵐᵒᵖ Q)).1
  have : IsArtinian Bᵐᵒᵖ Q :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength_of_finite Bᵐᵒᵖ Q)).2
  have : FiniteDimensional k (W →ₗ[Bᵐᵒᵖ] T) := finiteDimensional_hom_right k Bᵐᵒᵖ W T
  have : FiniteDimensional k (Q →ₗ[Bᵐᵒᵖ] T) := finiteDimensional_hom_right k Bᵐᵒᵖ Q T
  have heHom : (N →ₗ[Bᵐᵒᵖ] T) ≃ₗ[k] (W →ₗ[Bᵐᵒᵖ] T) × (Q →ₗ[Bᵐᵒᵖ] T) :=
    (LinearEquiv.congrLeft T k e).trans (homProdLeftEquiv k Bᵐᵒᵖ W Q T)
  have hmult : TauCeti.indecomposableMultiplicity Bᵐᵒᵖ N P_T =
      TauCeti.indecomposableMultiplicity Bᵐᵒᵖ Q P_T :=
    Module.indecomposableMultiplicity_eq_of_isProjectiveFree_prod hW e
  rw [heHom.finrank_eq, Module.finrank_prod,
    hfT.finrank_linearMap_eq_indecomposableMultiplicity (Q := Q) k, hmult]

omit [IsAlgClosed k] in
/-- Over a finite-dimensional symmetric $k$-algebra $A$, the socle of the projective cover $P_S$
of a simple right $A$-module $S$ is $A^{\mathrm{op}}$-linearly isomorphic to $S$. -/
private theorem nonempty_socle_linearEquiv_of_isProjectiveCover
    {A : Type v₁} [Ring A] [Algebra k A] [FiniteDimensional k A] (hA : IsSymmetricAlgebra k A)
    {S : Type u₁} [AddCommGroup S] [Module Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S]
    {P_S : Type u₁'} [AddCommGroup P_S] [Module Aᵐᵒᵖ P_S]
    {fS : P_S →ₗ[Aᵐᵒᵖ] S} (hfS : TauCeti.IsProjectiveCover fS) :
    Nonempty (S ≃ₗ[Aᵐᵒᵖ] TauCeti.socle Aᵐᵒᵖ P_S) := by
  have hQF : Ring.IsQuasiFrobenius A := hA.toIsQuasiFrobenius
  have hQFop : Ring.IsQuasiFrobenius Aᵐᵒᵖ := Ring.isQuasiFrobenius_mulOpposite_iff.mpr hQF
  have : IsArtinianRing Aᵐᵒᵖ := hQFop.isArtinianRing
  have : Ring.IsLeftSelfInjective Aᵐᵒᵖ := hQFop.toIsLeftSelfInjective
  have : Module.Projective Aᵐᵒᵖ P_S := hfS.projective
  have hPS_ind : TauCeti.IsIndecomposableModule Aᵐᵒᵖ P_S := hfS.isIndecomposableModule
  obtain ⟨e, he, ⟨φPS⟩⟩ :=
    Ring.exists_isPrimitiveIdempotent_linearEquiv_of_projective_of_isIndecomposableModule hPS_ind
  let I : Ideal Aᵐᵒᵖ := Ideal.span {e}
  have : Module.Projective Aᵐᵒᵖ I := he.isIdempotentElem.projective_span_singleton
  have : IsSimpleModule Aᵐᵒᵖ (TauCeti.socle Aᵐᵒᵖ I) :=
    he.isSimpleModule_socle_span_singleton
  have : IsSimpleModule Aᵐᵒᵖ (I ⧸ Ring.jacobson Aᵐᵒᵖ • (⊤ : Submodule Aᵐᵒᵖ I)) :=
    he.isIndecomposableModule.isSimpleModule_quotient_jacobson_smul_top
      (isFiniteLength_of_finite Aᵐᵒᵖ I)
  have : Nontrivial (TauCeti.socle Aᵐᵒᵖ I) :=
    IsSimpleModule.nontrivial Aᵐᵒᵖ (TauCeti.socle Aᵐᵒᵖ I)
  obtain ⟨t, ht_ne⟩ := exists_ne (0 : TauCeti.socle Aᵐᵒᵖ I)
  have hte : t.1.1 * e = t.1.1 :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self he.isIdempotentElem).mp t.1.2
  obtain ⟨φ, hφ⟩ := hA.exists_isSymmetricFrobeniusFunctional
  have hex_a : ∃ a : A, (e * op a) • t.1 ≠ 0 := by
    by_contra hall
    push Not at hall
    have ht0 : t.1.1.unop = 0 :=
      hφ.isFrobeniusFunctional.eq_of_forall_apply_mul_eq fun a ↦ by
        have ha0 : t.1.1.unop * (a * e.unop) = 0 := by
          have h1 : ((e * op a) • t.1).1.unop = 0 := congrArg (fun z : I ↦ z.1.unop) (hall a)
          change ((e * op a) * t.1.1).unop = 0 at h1
          simpa [unop_mul, unop_op, mul_assoc] using h1
        have hte_unop : e.unop * t.1.1.unop = t.1.1.unop := congrArg MulOpposite.unop hte
        rw [← hte_unop, ← mul_assoc, hφ.apply_mul_comm (a * e.unop), ha0, map_zero, mul_zero,
          map_zero]
    exact ht_ne (Subtype.ext (Subtype.ext (MulOpposite.unop_injective ht0)))
  obtain ⟨a, ha⟩ := hex_a
  let g : I →ₗ[Aᵐᵒᵖ] TauCeti.socle Aᵐᵒᵖ I :=
    { toFun := fun z ↦ ⟨(z.1 * op a) • t.1, (TauCeti.socle Aᵐᵒᵖ I).smul_mem (z.1 * op a) t.2⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext (by
        change ((z₁.1 + z₂.1) * op a) • t.1 = (z₁.1 * op a) • t.1 + (z₂.1 * op a) • t.1
        rw [add_mul, add_smul])
      map_smul' := fun c z ↦ Subtype.ext (by
        change ((c * z.1) * op a) • t.1 = c • ((z.1 * op a) • t.1)
        rw [mul_assoc, mul_smul]) }
  have hg_ne : g ≠ 0 := fun h0 ↦ ha (by
    have h1 := congrArg Subtype.val (LinearMap.congr_fun h0 ⟨e, Ideal.subset_span rfl⟩)
    simpa [g] using h1)
  have hg_ker : LinearMap.ker g = Ring.jacobson Aᵐᵒᵖ • (⊤ : Submodule Aᵐᵒᵖ I) :=
    TauCeti.ker_eq_jacobson_smul_top_of_ne_zero hg_ne
  have : Nontrivial S := IsSimpleModule.nontrivial Aᵐᵒᵖ S
  let h : I →ₗ[Aᵐᵒᵖ] S := fS ∘ₗ φPS.symm.toLinearMap
  have hh_surj : Function.Surjective h := hfS.surjective.comp φPS.symm.surjective
  have hh_ne : h ≠ 0 := LinearMap.ne_zero_of_surjective hh_surj
  have hh_ker : LinearMap.ker h = Ring.jacobson Aᵐᵒᵖ • (⊤ : Submodule Aᵐᵒᵖ I) :=
    TauCeti.ker_eq_jacobson_smul_top_of_ne_zero hh_ne
  let e1 : (I ⧸ Ring.jacobson Aᵐᵒᵖ • (⊤ : Submodule Aᵐᵒᵖ I)) ≃ₗ[Aᵐᵒᵖ] S :=
    (Submodule.quotEquivOfEq _ _ hh_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective h hh_surj)
  have hg_surj : Function.Surjective g :=
    LinearMap.range_eq_top.mp
      ((eq_bot_or_eq_top (LinearMap.range g)).resolve_left
        (by rw [LinearMap.range_eq_bot]; exact hg_ne))
  let e2 : (I ⧸ Ring.jacobson Aᵐᵒᵖ • (⊤ : Submodule Aᵐᵒᵖ I)) ≃ₗ[Aᵐᵒᵖ] TauCeti.socle Aᵐᵒᵖ I :=
    (Submodule.quotEquivOfEq _ _ hg_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective g hg_surj)
  exact ⟨e1.symm.trans (e2.trans (TauCeti.socleEquiv φPS.symm))⟩

private theorem finrank_simple_hom_indecomposable_projective
    {A : Type v₁} [Ring A] [Algebra k A] [FiniteDimensional k A] (hA : IsSymmetricAlgebra k A)
    {S : Type u₁} [AddCommGroup S] [Module k S] [Module Aᵐᵒᵖ S] [IsScalarTower k Aᵐᵒᵖ S]
    [IsSimpleModule Aᵐᵒᵖ S]
    {P_S : Type u₁'} [AddCommGroup P_S] [Module Aᵐᵒᵖ P_S]
    {fS : P_S →ₗ[Aᵐᵒᵖ] S} (hfS : TauCeti.IsProjectiveCover fS)
    {P : Type*} [AddCommGroup P] [Module k P] [Module Aᵐᵒᵖ P] [IsScalarTower k Aᵐᵒᵖ P]
    [Module.Projective Aᵐᵒᵖ P] (hP : TauCeti.IsIndecomposableModule Aᵐᵒᵖ P)
    [Decidable (Nonempty (P ≃ₗ[Aᵐᵒᵖ] P_S))] :
    Module.finrank k (S →ₗ[Aᵐᵒᵖ] P) = if Nonempty (P ≃ₗ[Aᵐᵒᵖ] P_S) then 1 else 0 := by
  have : FiniteDimensional k S := finiteDimensional_of_isSimpleModule_right k (R := A) S
  have hQF : Ring.IsQuasiFrobenius A := hA.toIsQuasiFrobenius
  have hQFop : Ring.IsQuasiFrobenius Aᵐᵒᵖ := Ring.isQuasiFrobenius_mulOpposite_iff.mpr hQF
  have : IsArtinianRing Aᵐᵒᵖ := hQFop.isArtinianRing
  have : Ring.IsLeftSelfInjective Aᵐᵒᵖ := hQFop.toIsLeftSelfInjective
  have : Nontrivial S := IsSimpleModule.nontrivial Aᵐᵒᵖ S
  have hP_art : IsArtinian Aᵐᵒᵖ P := by
    obtain ⟨e, he, ⟨φP⟩⟩ :=
      Ring.exists_isPrimitiveIdempotent_linearEquiv_of_projective_of_isIndecomposableModule hP
    exact isArtinian_of_linearEquiv φP.symm
  have hP_inj : Module.Injective Aᵐᵒᵖ P := by
    obtain ⟨e, he, ⟨φP⟩⟩ :=
      Ring.exists_isPrimitiveIdempotent_linearEquiv_of_projective_of_isIndecomposableModule hP
    exact ((Module.Baer.of_injective
      he.isIdempotentElem.moduleInjective_span_singleton).of_equiv φP.symm).injective
  have : IsSimpleModule Aᵐᵒᵖ (TauCeti.socle Aᵐᵒᵖ P) := hP.isSimpleModule_socle
  let eSocHom : (S →ₗ[Aᵐᵒᵖ] P) ≃ₗ[k] (S →ₗ[Aᵐᵒᵖ] TauCeti.socle Aᵐᵒᵖ P) :=
    LinearEquiv.ofLinearMap
      { toFun := fun g ↦ g.codRestrict (TauCeti.socle Aᵐᵒᵖ P) fun s ↦
          TauCeti.range_le_socle_of_isSimpleModule g ⟨s, rfl⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ((TauCeti.socle Aᵐᵒᵖ P).subtype.compRight k)
      (by ext g s; rfl)
      (by ext g s; rfl)
  obtain ⟨ePS⟩ := nonempty_socle_linearEquiv_of_isProjectiveCover hA hfS
  have hiff : Nonempty (P ≃ₗ[Aᵐᵒᵖ] P_S) ↔ Nonempty (S ≃ₗ[Aᵐᵒᵖ] TauCeti.socle Aᵐᵒᵖ P) := by
    constructor
    · rintro ⟨α⟩
      exact ⟨ePS.trans (TauCeti.socleEquiv α.symm)⟩
    · rintro ⟨β⟩
      have : Module.Finite Aᵐᵒᵖ P := by
        obtain ⟨e, he, ⟨φP⟩⟩ :=
          Ring.exists_isPrimitiveIdempotent_linearEquiv_of_projective_of_isIndecomposableModule hP
        have : Module.Finite Aᵐᵒᵖ (Ideal.span {e} : Ideal Aᵐᵒᵖ) :=
          Module.Finite.of_restrictScalars_finite k Aᵐᵒᵖ _
        exact Module.Finite.equiv φP.symm
      have : IsSimpleModule Aᵐᵒᵖ (P ⧸ Ring.jacobson Aᵐᵒᵖ • (⊤ : Submodule Aᵐᵒᵖ P)) :=
        hP.isSimpleModule_quotient_jacobson_smul_top (isFiniteLength_of_finite Aᵐᵒᵖ P)
      have : Nontrivial (P ⧸ Ring.jacobson Aᵐᵒᵖ • (⊤ : Submodule Aᵐᵒᵖ P)) :=
        IsSimpleModule.nontrivial Aᵐᵒᵖ _
      let mkJP : P →ₗ[Aᵐᵒᵖ] (P ⧸ Ring.jacobson Aᵐᵒᵖ • (⊤ : Submodule Aᵐᵒᵖ P)) :=
        (Ring.jacobson Aᵐᵒᵖ • (⊤ : Submodule Aᵐᵒᵖ P)).mkQ
      have hmkJP_cov : TauCeti.IsProjectiveCover mkJP :=
        TauCeti.isProjectiveCover_of_isSimpleModule_quotient_jacobson_smul_top
          (Submodule.mkQ_surjective _)
      obtain ⟨eP⟩ := nonempty_socle_linearEquiv_of_isProjectiveCover hA hmkJP_cov
      let fP : P →ₗ[Aᵐᵒᵖ] S := (eP.trans β.symm).toLinearMap ∘ₗ mkJP
      have hfP_surj : Function.Surjective fP :=
        (eP.trans β.symm).surjective.comp (Submodule.mkQ_surjective _)
      obtain ⟨α, -⟩ :=
        (TauCeti.isProjectiveCover_of_isSimpleModule_quotient_jacobson_smul_top
          hfP_surj).exists_linearEquiv hfS
      exact ⟨α⟩
  rw [eSocHom.finrank_eq]
  by_cases hPP : Nonempty (P ≃ₗ[Aᵐᵒᵖ] P_S)
  · simp only [hPP, ↓reduceIte]
    obtain ⟨β⟩ := hiff.mp hPP
    let eEnd : (S →ₗ[Aᵐᵒᵖ] TauCeti.socle Aᵐᵒᵖ P) ≃ₗ[k] k :=
      (homCongrRight k Aᵐᵒᵖ S β.symm).trans
        (TauCeti.endAlgEquivSelfOfIsSimpleModule (k := k) (A := Aᵐᵒᵖ) (S := S)).toLinearEquiv
    rw [eEnd.finrank_eq, Module.finrank_self]
  · simp only [hPP, ↓reduceIte]
    have hemp : IsEmpty (S ≃ₗ[Aᵐᵒᵖ] TauCeti.socle Aᵐᵒᵖ P) :=
      not_nonempty_iff.mp fun hne ↦ hPP (hiff.mpr hne)
    have : Subsingleton (S →ₗ[Aᵐᵒᵖ] TauCeti.socle Aᵐᵒᵖ P) :=
      TauCeti.subsingleton_linearMap_of_isEmpty_linearEquiv hemp
    exact Module.finrank_zero_of_subsingleton

private theorem finrank_simple_hom_projective_eq_multiplicity
    {A : Type v₁} [Ring A] [Algebra k A] [FiniteDimensional k A] (hA : IsSymmetricAlgebra k A)
    {S : Type u₁} [AddCommGroup S] [Module k S] [Module Aᵐᵒᵖ S] [IsScalarTower k Aᵐᵒᵖ S]
    [IsSimpleModule Aᵐᵒᵖ S]
    {P_S : Type u₁'} [AddCommGroup P_S] [Module Aᵐᵒᵖ P_S]
    {fS : P_S →ₗ[Aᵐᵒᵖ] S} (hfS : TauCeti.IsProjectiveCover fS)
    {Q : Type*} [AddCommGroup Q] [Module k Q] [Module Aᵐᵒᵖ Q] [IsScalarTower k Aᵐᵒᵖ Q]
    [FiniteDimensional k Q] [IsArtinian Aᵐᵒᵖ Q] [Module.Projective Aᵐᵒᵖ Q] :
    Module.finrank k (S →ₗ[Aᵐᵒᵖ] Q) = TauCeti.indecomposableMultiplicity Aᵐᵒᵖ Q P_S := by
  classical
  have hQF : Ring.IsQuasiFrobenius A := hA.toIsQuasiFrobenius
  have hQFop : Ring.IsQuasiFrobenius Aᵐᵒᵖ := Ring.isQuasiFrobenius_mulOpposite_iff.mpr hQF
  have : IsArtinianRing Aᵐᵒᵖ := hQFop.isArtinianRing
  have : FiniteDimensional k S := finiteDimensional_of_isSimpleModule_right k (R := A) S
  have : Module.Finite Aᵐᵒᵖ Q := Module.Finite.of_restrictScalars_finite k Aᵐᵒᵖ Q
  have : IsNoetherian Aᵐᵒᵖ Q :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength_of_finite Aᵐᵒᵖ Q)).1
  obtain ⟨s, hs, hsi, hsup⟩ :=
    TauCeti.exists_finset_isIndecomposableModule_supIndep_sup_eq (A := Aᵐᵒᵖ) (⊤ : Submodule Aᵐᵒᵖ Q)
  have hInt : DirectSum.IsInternal (fun P : s ↦ (P : Submodule Aᵐᵒᵖ Q)) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨hsi.independent, by simpa only [Finset.sup_eq_iSup, iSup_subtype, id_eq] using hsup⟩
  let eQ : (∀ P : s, ↥(P : Submodule Aᵐᵒᵖ Q)) ≃ₗ[Aᵐᵒᵖ] Q :=
    (DirectSum.linearEquivFunOnFintype Aᵐᵒᵖ ↥s (fun P : s ↦ ↥(P : Submodule Aᵐᵒᵖ Q))).symm.trans
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun P : s ↦ (P : Submodule Aᵐᵒᵖ Q))) hInt)
  have hP_proj : ∀ P : s, Module.Projective Aᵐᵒᵖ ↥(P : Submodule Aᵐᵒᵖ Q) := fun P ↦ by
    have hc : IsCompl (P : Submodule Aᵐᵒᵖ Q) ((s.erase P.1).sup id) :=
      hsi.isCompl_sup_erase hsup P.2
    let r : Q →ₗ[Aᵐᵒᵖ] ↥(P : Submodule Aᵐᵒᵖ Q) :=
      (LinearMap.fst Aᵐᵒᵖ ↥(P : Submodule Aᵐᵒᵖ Q) ↥((s.erase P.1).sup id)).comp
        (Submodule.prodEquivOfIsCompl _ _ hc).symm.toLinearMap
    exact Module.Projective.of_split (P : Submodule Aᵐᵒᵖ Q).subtype r (by ext x; simp [r])
  let eHom : (S →ₗ[Aᵐᵒᵖ] Q) ≃ₗ[k] (∀ P : s, (S →ₗ[Aᵐᵒᵖ] ↥(P : Submodule Aᵐᵒᵖ Q))) :=
    { toFun := fun g P ↦
        { toFun := fun x ↦ eQ.symm (g x) P
          map_add' := fun x y ↦ by rw [map_add, map_add, Pi.add_apply]
          map_smul' := fun r x ↦ by rw [RingHom.id_apply, map_smul, map_smul, Pi.smul_apply] }
      invFun := fun h ↦
        { toFun := fun x ↦ eQ fun P ↦ h P x
          map_add' := fun x y ↦ by
            have hfun : (fun P : s ↦ h P (x + y)) = (fun P : s ↦ h P x) + (fun P : s ↦ h P y) := by
              ext P; exact congrArg Subtype.val (map_add (h P) x y)
            rw [hfun, map_add]
          map_smul' := fun r x ↦ by
            have hfun : (fun P : s ↦ h P (r • x)) = r • (fun P : s ↦ h P x) := by
              ext P; exact congrArg Subtype.val (map_smul (h P) r x)
            rw [hfun, map_smul, RingHom.id_apply] }
      left_inv := fun g ↦ by ext x; simp
      right_inv := fun h ↦ by ext P x; simp
      map_add' := fun f g ↦ by ext P x; change ((eQ.symm (f x + g x)) P).1 = _; simp
      map_smul' := fun c f ↦ by
        ext P x
        change ((eQ.symm (c • f x)) P).1 = (c • (eQ.symm (f x) P)).1
        rw [← IsScalarTower.algebraMap_smul Aᵐᵒᵖ c (f x), map_smul, Pi.smul_apply,
          IsScalarTower.algebraMap_smul] }
  have : ∀ P : s, FiniteDimensional k (S →ₗ[Aᵐᵒᵖ] ↥(P : Submodule Aᵐᵒᵖ Q)) := fun P ↦ by
    have : FiniteDimensional k ↥(P.1.restrictScalars k) := inferInstance
    have : FiniteDimensional k ↥(P : Submodule Aᵐᵒᵖ Q) :=
      Module.Finite.equiv (LinearEquiv.refl k ↥(P.1.restrictScalars k))
    exact finiteDimensional_hom_right k Aᵐᵒᵖ S ↥(P : Submodule Aᵐᵒᵖ Q)
  rw [eHom.finrank_eq, Module.finrank_pi_fintype k]
  have hterm : ∀ P : s,
      Module.finrank k (S →ₗ[Aᵐᵒᵖ] ↥(P : Submodule Aᵐᵒᵖ Q)) =
        if Nonempty (↥(P : Submodule Aᵐᵒᵖ Q) ≃ₗ[Aᵐᵒᵖ] P_S) then 1 else 0 := fun P ↦ by
    have _ := hP_proj P
    exact finrank_simple_hom_indecomposable_projective hA hfS (hs P.1 P.2)
  simp_rw [hterm]
  rw [← Finset.card_filter, ← Fintype.card_coe, ← Nat.card_eq_fintype_card,
    ← TauCeti.decompositionMultiplicity_eq_indecomposableMultiplicity_of_supIndep
      hs hsi hsup, TauCeti.decompositionMultiplicity_def]
  refine Nat.card_congr ?_
  exact
    { toFun := fun P ↦ ⟨P.1.1, P.1.2, (Finset.mem_filter.mp P.2).2⟩
      invFun := fun P ↦ ⟨⟨P.1, P.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- **Equation `(1)`**: for a finite-dimensional symmetric $k$-algebra $A$ over
an algebraically closed field $k$, a simple right $A$-module $S$ with projective cover
$f_S : P_S \to S$, and a finite-dimensional right $A$-module $U \simeq_{A^{\mathrm{op}}} W \times Q$
with $W$ projective-free and $Q$ projective,
$$\dim_k \mathrm{Hom}_A(S, U) = \dim_k \mathrm{Hom}_A(S, W) + [P(S) \mid U]^A.$$ -/
theorem finrank_simple_hom_eq_finrank_projectiveFree_add_multiplicity
    {A : Type v₁} [Ring A] [Algebra k A] [FiniteDimensional k A] (hA : IsSymmetricAlgebra k A)
    {S : Type u₁} [AddCommGroup S] [Module k S] [Module Aᵐᵒᵖ S] [IsScalarTower k Aᵐᵒᵖ S]
    [IsSimpleModule Aᵐᵒᵖ S]
    {P_S : Type u₁'} [AddCommGroup P_S] [Module Aᵐᵒᵖ P_S]
    {fS : P_S →ₗ[Aᵐᵒᵖ] S} (hfS : TauCeti.IsProjectiveCover fS)
    {U W Q : Type u₂} [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U] [IsScalarTower k Aᵐᵒᵖ U]
    [FiniteDimensional k U] [IsArtinian Aᵐᵒᵖ U]
    [AddCommGroup W] [Module k W] [Module Aᵐᵒᵖ W] [IsScalarTower k Aᵐᵒᵖ W]
    [AddCommGroup Q] [Module k Q] [Module Aᵐᵒᵖ Q] [IsScalarTower k Aᵐᵒᵖ Q]
    [Module.Projective Aᵐᵒᵖ Q] (hW : Module.IsProjectiveFree Aᵐᵒᵖ W)
    (e : U ≃ₗ[Aᵐᵒᵖ] (W × Q)) :
    Module.finrank k (S →ₗ[Aᵐᵒᵖ] U) =
      Module.finrank k (S →ₗ[Aᵐᵒᵖ] W) + TauCeti.indecomposableMultiplicity Aᵐᵒᵖ U P_S := by
  have hQF : Ring.IsQuasiFrobenius A := hA.toIsQuasiFrobenius
  have hQFop : Ring.IsQuasiFrobenius Aᵐᵒᵖ := Ring.isQuasiFrobenius_mulOpposite_iff.mpr hQF
  have : IsArtinianRing Aᵐᵒᵖ := hQFop.isArtinianRing
  have : Module.Projective Aᵐᵒᵖ P_S := hfS.projective
  have : FiniteDimensional k S := finiteDimensional_of_isSimpleModule_right k (R := A) S
  have : Module.Finite Aᵐᵒᵖ U := Module.Finite.of_restrictScalars_finite k Aᵐᵒᵖ U
  have : IsNoetherian Aᵐᵒᵖ U :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength_of_finite Aᵐᵒᵖ U)).1
  have : FiniteDimensional k (W × Q) := Module.Finite.equiv (e.restrictScalars k)
  have : FiniteDimensional k W :=
    Module.Finite.of_surjective (LinearMap.fst k W Q) Prod.fst_surjective
  have : FiniteDimensional k Q :=
    Module.Finite.of_surjective (LinearMap.snd k W Q) Prod.snd_surjective
  have : Module.Finite Aᵐᵒᵖ W := Module.Finite.of_restrictScalars_finite k Aᵐᵒᵖ W
  have : Module.Finite Aᵐᵒᵖ Q := Module.Finite.of_restrictScalars_finite k Aᵐᵒᵖ Q
  have : IsNoetherian Aᵐᵒᵖ W :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength_of_finite Aᵐᵒᵖ W)).1
  have : IsArtinian Aᵐᵒᵖ W :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength_of_finite Aᵐᵒᵖ W)).2
  have : IsNoetherian Aᵐᵒᵖ Q :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength_of_finite Aᵐᵒᵖ Q)).1
  have : IsArtinian Aᵐᵒᵖ Q :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength_of_finite Aᵐᵒᵖ Q)).2
  have : FiniteDimensional k (S →ₗ[Aᵐᵒᵖ] W) := finiteDimensional_hom_right k Aᵐᵒᵖ S W
  have : FiniteDimensional k (S →ₗ[Aᵐᵒᵖ] Q) := finiteDimensional_hom_right k Aᵐᵒᵖ S Q
  have heHom : (S →ₗ[Aᵐᵒᵖ] U) ≃ₗ[k] (S →ₗ[Aᵐᵒᵖ] W) × (S →ₗ[Aᵐᵒᵖ] Q) :=
    (homCongrRight k Aᵐᵒᵖ S e).trans (homProdRightEquiv k Aᵐᵒᵖ S W Q)
  have hmult : TauCeti.indecomposableMultiplicity Aᵐᵒᵖ U P_S =
      TauCeti.indecomposableMultiplicity Aᵐᵒᵖ Q P_S :=
    Module.indecomposableMultiplicity_eq_of_isProjectiveFree_prod hW e
  rw [heHom.finrank_eq, Module.finrank_prod,
    finrank_simple_hom_projective_eq_multiplicity (Q := Q) hA hfS, hmult]

end HomSplitting

/-! ### Equation (3) and Main Reciprocity Theorem (Theorem 1.1) -/

section MainTheorem

variable {k : Type u} [Field k] [IsAlgClosed k]

section

attribute [local instance] tensorBimoduleRightModule tensorBimoduleDualRightModule
  tensorBimoduleDualRightIsScalarTower smulCommClassOpRightOfIsScalarTower
  BalancedTensorProduct.rightSMulCommClass BalancedTensorProduct.rightIsScalarTower

omit [IsAlgClosed k] in
/-- **Equation `(3)`**: for finite-dimensional symmetric $k$-algebras $A$ and
$B$, a finitely generated $(A, B)$-bimodule $M$ projective on both sides, simple right modules $S$
and $T$, and projective-free parts $W_A$ of $T \otimes_B M^*$ and $W_B$ of $S \otimes_A M$,
$$\dim_k \mathrm{Hom}_A(S, W_A) = \dim_k \mathrm{Hom}_B(W_B, T).$$ -/
theorem finrank_hom_simple_projectiveFree_eq
    {A : Type v₁} [Ring A] [Algebra k A] [FiniteDimensional k A] (hA : IsSymmetricAlgebra k A)
    {B : Type v₂} [Ring B] [Algebra k B] [FiniteDimensional k B] (hB : IsSymmetricAlgebra k B)
    {M : Type w} [AddCommGroup M] [Module k M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [Module.Finite A M] [Module.Projective A M]
    [Module.Finite Bᵐᵒᵖ M] [Module.Projective Bᵐᵒᵖ M]
    {S : Type u₁} [AddCommGroup S] [Module k S] [Module Aᵐᵒᵖ S] [IsScalarTower k Aᵐᵒᵖ S]
    [IsSimpleModule Aᵐᵒᵖ S]
    {T : Type u₂} [AddCommGroup T] [Module k T] [Module Bᵐᵒᵖ T] [IsScalarTower k Bᵐᵒᵖ T]
    [IsSimpleModule Bᵐᵒᵖ T]
    {W_A Q_A : Type*}
    [AddCommGroup W_A] [Module k W_A] [Module Aᵐᵒᵖ W_A] [IsScalarTower k Aᵐᵒᵖ W_A]
    [AddCommGroup Q_A] [Module k Q_A] [Module Aᵐᵒᵖ Q_A] [IsScalarTower k Aᵐᵒᵖ Q_A]
    [Module.Projective Aᵐᵒᵖ Q_A] (hWA : Module.IsProjectiveFree Aᵐᵒᵖ W_A)
    (eA : BalancedTensorProduct k B T (BimoduleDual k A B M) ≃ₗ[Aᵐᵒᵖ] (W_A × Q_A))
    {W_B Q_B : Type*}
    [AddCommGroup W_B] [Module Bᵐᵒᵖ W_B]
    [AddCommGroup Q_B] [Module Bᵐᵒᵖ Q_B]
    [Module.Projective Bᵐᵒᵖ Q_B] (hWB : Module.IsProjectiveFree Bᵐᵒᵖ W_B)
    (eB : BalancedTensorProduct k A S M ≃ₗ[Bᵐᵒᵖ] (W_B × Q_B)) :
    Module.finrank k (S →ₗ[Aᵐᵒᵖ] W_A) = Module.finrank k (W_B →ₗ[Bᵐᵒᵖ] T) := by
  have hQFA : Ring.IsQuasiFrobenius A := hA.toIsQuasiFrobenius
  have hQFAop : Ring.IsQuasiFrobenius Aᵐᵒᵖ := Ring.isQuasiFrobenius_mulOpposite_iff.mpr hQFA
  have hQFB : Ring.IsQuasiFrobenius B := hB.toIsQuasiFrobenius
  have hQFBop : Ring.IsQuasiFrobenius Bᵐᵒᵖ := Ring.isQuasiFrobenius_mulOpposite_iff.mpr hQFB
  have : IsArtinianRing Bᵐᵒᵖ := hQFBop.isArtinianRing
  have e1 : (S →ₗ[Aᵐᵒᵖ] W_A) ≃ₗ[k] StableHom k Aᵐᵒᵖ S W_A :=
    homEquivStableHomOfIsSimpleLeft S W_A hWA
  have e2 : StableHom k Aᵐᵒᵖ S W_A ≃ₗ[k] StableHom k Aᵐᵒᵖ S (W_A × Q_A) :=
    (stableHomProdRightEquiv W_A Q_A).symm
  have e3 : StableHom k Aᵐᵒᵖ S (W_A × Q_A) ≃ₗ[k]
      StableHom k Aᵐᵒᵖ S (BalancedTensorProduct k B T (BimoduleDual k A B M)) :=
    Submodule.Quotient.equiv _ _ (homCongrRight k Aᵐᵒᵖ S eA.symm) (by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨f, hf, rfl⟩
        dsimp [homCongrRight]
        exact projFactoringHom_comp_right hf eA.symm.toLinearMap
      · rintro g hg
        refine ⟨eA.toLinearMap ∘ₗ g, projFactoringHom_comp_right hg eA.toLinearMap, ?_⟩
        ext s
        dsimp [homCongrRight]
        exact eA.symm_apply_apply (g s))
  have e4 : StableHom k Aᵐᵒᵖ S (BalancedTensorProduct k B T (BimoduleDual k A B M)) ≃ₗ[k]
      StableHom k Bᵐᵒᵖ (BalancedTensorProduct k A S M) T :=
    symmetricBimoduleStableHomEquiv (M := M) hA hB S T
  have e5 : StableHom k Bᵐᵒᵖ (BalancedTensorProduct k A S M) T ≃ₗ[k]
      StableHom k Bᵐᵒᵖ (W_B × Q_B) T :=
    Submodule.Quotient.equiv _ _ (LinearEquiv.congrLeft T k eB) (by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨f, hf, rfl⟩
        change (f ∘ₗ eB.symm.toLinearMap) ∈ projFactoringHom k Bᵐᵒᵖ (W_B × Q_B) T
        exact projFactoringHom_comp_left hf eB.symm.toLinearMap
      · rintro g hg
        refine ⟨g ∘ₗ eB.toLinearMap, projFactoringHom_comp_left hg eB.toLinearMap, ?_⟩
        ext w
        · change g (eB (eB.symm (w, 0))) = g (w, 0); rw [eB.apply_symm_apply]
        · change g (eB (eB.symm (0, w))) = g (0, w); rw [eB.apply_symm_apply])
  have e6 : StableHom k Bᵐᵒᵖ (W_B × Q_B) T ≃ₗ[k] StableHom k Bᵐᵒᵖ W_B T :=
    stableHomProdLeftEquiv (V := T) W_B Q_B
  have e7 : StableHom k Bᵐᵒᵖ W_B T ≃ₗ[k] (W_B →ₗ[Bᵐᵒᵖ] T) :=
    (homEquivStableHomOfIsSimpleRight W_B T hWB).symm
  exact (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7)))))).finrank_eq

/-- **Theorem 1.1**: let $k$ be an algebraically closed field, $A$ and $B$
finite-dimensional symmetric $k$-algebras, and $M$ an $(A, B)$-bimodule projective as a left
$A$-module and as a right $B$-module. Then for any simple right $A$-module $S$ with projective cover
$P(S)$ and any simple right $B$-module $T$ with projective cover $P(T)$,
$$[P(T) \mid S \otimes_A M]^B = [P(S) \mid T \otimes_B M^*]^A.$$ -/
theorem koshitani_reciprocity
    {A : Type v₁} [Ring A] [Algebra k A] [FiniteDimensional k A] (hA : IsSymmetricAlgebra k A)
    {B : Type v₂} [Ring B] [Algebra k B] [FiniteDimensional k B] (hB : IsSymmetricAlgebra k B)
    {M : Type w} [AddCommGroup M] [Module k M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [Module.Finite A M] [Module.Projective A M]
    [Module.Finite Bᵐᵒᵖ M] [Module.Projective Bᵐᵒᵖ M]
    {S : Type u₁} [AddCommGroup S] [Module k S] [Module Aᵐᵒᵖ S] [IsScalarTower k Aᵐᵒᵖ S]
    [IsSimpleModule Aᵐᵒᵖ S]
    {P_S : Type u₁'} [AddCommGroup P_S] [Module Aᵐᵒᵖ P_S]
    {fS : P_S →ₗ[Aᵐᵒᵖ] S} (hfS : TauCeti.IsProjectiveCover fS)
    {T : Type u₂} [AddCommGroup T] [Module k T] [Module Bᵐᵒᵖ T] [IsScalarTower k Bᵐᵒᵖ T]
    [IsSimpleModule Bᵐᵒᵖ T]
    {P_T : Type u₂'} [AddCommGroup P_T] [Module Bᵐᵒᵖ P_T]
    {fT : P_T →ₗ[Bᵐᵒᵖ] T} (hfT : TauCeti.IsProjectiveCover fT)
    [IsArtinian Bᵐᵒᵖ (BalancedTensorProduct k A S M)]
    [IsArtinian Aᵐᵒᵖ (BalancedTensorProduct k B T (BimoduleDual k A B M))] :
    TauCeti.indecomposableMultiplicity Bᵐᵒᵖ (BalancedTensorProduct k A S M) P_T =
      TauCeti.indecomposableMultiplicity Aᵐᵒᵖ
        (BalancedTensorProduct k B T (BimoduleDual k A B M)) P_S := by
  have : FiniteDimensional k S := finiteDimensional_of_isSimpleModule_right k (R := A) S
  have : FiniteDimensional k T := finiteDimensional_of_isSimpleModule_right k (R := B) T
  have : FiniteDimensional k M := Module.Finite.trans A M
  have : FiniteDimensional k (BimoduleDual k A B M) :=
    Module.Finite.equiv (BimoduleDual.toDualLinearEquiv k A B M).symm
  have : FiniteDimensional k (BalancedTensorProduct k A S M) :=
    finiteDimensional_balancedTensorProduct
  have : FiniteDimensional k (BalancedTensorProduct k B T (BimoduleDual k A B M)) :=
    finiteDimensional_balancedTensorProduct
  have : Module.Finite Aᵐᵒᵖ (BalancedTensorProduct k B T (BimoduleDual k A B M)) :=
    Module.Finite.of_restrictScalars_finite k Aᵐᵒᵖ _
  have : Module.Finite Bᵐᵒᵖ (BalancedTensorProduct k A S M) :=
    Module.Finite.of_restrictScalars_finite k Bᵐᵒᵖ _
  obtain ⟨W_A, Q_A, _, _, _, _, hWA, hQA, ⟨eA⟩⟩ :=
    Module.exists_linearEquiv_isProjectiveFree_prod_projective
      (R := Aᵐᵒᵖ) (M := BalancedTensorProduct k B T (BimoduleDual k A B M))
  obtain ⟨W_B, Q_B, _, _, _, _, hWB, hQB, ⟨eB⟩⟩ :=
    Module.exists_linearEquiv_isProjectiveFree_prod_projective
      (R := Bᵐᵒᵖ) (M := BalancedTensorProduct k A S M)
  let _ : Module k W_A := Module.compHom W_A (algebraMap k Aᵐᵒᵖ)
  have : IsScalarTower k Aᵐᵒᵖ W_A := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : Module k Q_A := Module.compHom Q_A (algebraMap k Aᵐᵒᵖ)
  have : IsScalarTower k Aᵐᵒᵖ Q_A := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : Module k W_B := Module.compHom W_B (algebraMap k Bᵐᵒᵖ)
  have : IsScalarTower k Bᵐᵒᵖ W_B := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : Module k Q_B := Module.compHom Q_B (algebraMap k Bᵐᵒᵖ)
  have : IsScalarTower k Bᵐᵒᵖ Q_B := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have h1 := finrank_simple_hom_eq_finrank_projectiveFree_add_multiplicity
    (k := k) hA hfS hWA eA
  have h2 := finrank_hom_simple_right_eq_finrank_projectiveFree_add_multiplicity
    (k := k) hfT hWB eB
  have h3 := finrank_hom_simple_projectiveFree_eq
    (k := k) hA hB (M := M) (S := S) (T := T) hWA eA hWB eB
  have h4 := finrank_hom_tensorBimoduleDual_eq (A := A) (B := B) (M := M) hB S T
  omega

end

end MainTheorem

end Papers.arxiv_2605_09380

end
