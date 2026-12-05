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

public import Papers.arxiv_2607_20147.PermutationsAndSubstitutions
public import Papers.arxiv_2607_20147.PrimitiveElementAndTheta
public import Papers.arxiv_2607_20147.PropositionII

import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Substitutions of the Galois Group and Field Automorphisms

Formalizes Section 11 of Math Dicker's paper (`arXiv:2607.20147v1`, `L1235–1351`) under standard
Lean axioms, proving constructively that substitutions in the Galois group induce `K`-algebra
automorphisms of the splitting field `L`, and establishing the converse characterization
`\label{prop:auto}`.

## Main declarations

* `substMap`, `substMap_def`, `substMap_apply`: the map `α ↦ F_α(V_p)` on `L` induced by a
  permutation `p : Equiv.Perm (Fin n)` via `reprPoly`.
* `substMap_eq_aeval`, `substMap_eq_mvPolynomial_aeval`, `substMap_repr_independence`,
  `substMap_root`: independence of univariate (`F`, `G`) and multivariate (`δ`, `ε`) polynomial
  representations and recovery of `x (p s)` via `θ_s`.
* `substMap_zero`, `substMap_one_elem`, `substMap_algebraMap`, `substMap_add`, `substMap_mul`,
  `substAlgHom`: preservation of the `K`-algebra operations.
* `substMap_comp_aeval`, `substMap_inv_left`, `substMap_inv_right`, `substMap_bijective`,
  `galSubstAlgEquiv`, `galSubstAlgEquiv_eq_galAutOfPerm`: two-sided invertibility via `p⁻¹`,
  constructive `Gal(L/K)` element `galSubstAlgEquiv`, and agreement with `galAutOfPerm`.
* `IsAutomorphismSubst`, `PreservesPolyRelations`: predicates characterizing permutations realized
  by `Gal(L/K)` and permutations preserving all polynomial relations among the roots `x`.
* `isAutomorphismSubst_iff_mem_galPermGroup`, `preservesPolyRelations_iff_mem_galPermGroup`,
  `isAutomorphismSubst_iff_preservesPolyRelations`, `isAutomorphismSubst_iff_aeval_minpoly`,
  `isAutomorphismSubst_iff_forall_linearFormVal`: Section 11 equivalence.

## Source correspondence

Formalizes Section 11 (`\label{sec:subaut}`, `L1235–1351`) of `arXiv:2607.20147v1`:
* Representation independence (`L1273–1296`): `substMap_eq_aeval`, `substMap_repr_independence`.
* Preservation of addition and multiplication (`L1297–1330`): `substMap_add`, `substMap_mul`,
  `substAlgHom`.
* Invertibility via `p⁻¹` (`L1331–1335`): `substMap_inv_left`, `substMap_inv_right`,
  `galSubstAlgEquiv`.
* Converse and `\label{prop:auto}` (`L1338–1350`): `aeval_minpoly_of_isAutomorphismSubst`,
  `isAutomorphismSubst_iff_mem_galPermGroup`, `preservesPolyRelations_iff_mem_galPermGroup`,
  `isAutomorphismSubst_iff_preservesPolyRelations`, `isAutomorphismSubst_iff_aeval_minpoly`,
  `isAutomorphismSubst_iff_forall_linearFormVal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_20147

open Polynomial

section SubstMap

variable {n : ℕ} {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The map on `L` induced by substituting `V_p` for `V₁` in the canonical representing
polynomial `reprPoly (baseLinearForm c x) hv α`. -/
noncomputable def substMap [FiniteDimensional K L] (c : Fin n → K) (x : Fin n → L)
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤) (p : Equiv.Perm (Fin n))
    (α : L) : L :=
  aeval (linearFormVal c x p) (reprPoly (baseLinearForm c x) hv α)

/-- Unfolding identity for `substMap`. -/
theorem substMap_def [FiniteDimensional K L] (c : Fin n → K) (x : Fin n → L)
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤) (p : Equiv.Perm (Fin n)) :
    substMap c x hv p =
      fun α ↦ aeval (linearFormVal c x p) (reprPoly (baseLinearForm c x) hv α) := by
  rfl

/-- Applied unfolding identity for `substMap`. -/
@[simp]
theorem substMap_apply [FiniteDimensional K L] (c : Fin n → K) (x : Fin n → L)
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤) (p : Equiv.Perm (Fin n))
    (α : L) :
    substMap c x hv p α = aeval (linearFormVal c x p) (reprPoly (baseLinearForm c x) hv α) := by
  rfl

/-- The identity permutation acts as the identity map under `substMap`. -/
theorem substMap_one [FiniteDimensional K L] (c : Fin n → K) (x : Fin n → L)
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤) (α : L) :
    substMap c x hv 1 α = α := by
  rw [substMap_apply, ← baseLinearForm_eq, reprPoly_aeval]

/-- For any `F : K[X]` satisfying `F(V₁) = α`, `substMap c x hv p α = F(V_p)` whenever `V_p` is
a root of `minpoly K V₁`. -/
theorem substMap_eq_aeval [FiniteDimensional K L] (c : Fin n → K) (x : Fin n → L)
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤) {p : Equiv.Perm (Fin n)}
    (hp : aeval (linearFormVal c x p) (minpoly K (baseLinearForm c x)) = 0) {F : K[X]} {α : L}
    (hF : aeval (baseLinearForm c x) F = α) :
    substMap c x hv p α = aeval (linearFormVal c x p) F := by
  rw [substMap_apply]
  exact lemma_one_aeval_eq ((reprPoly_aeval (baseLinearForm c x) hv α).trans hF.symm) hp

/-- Two univariate polynomials `F, G : K[X]` agreeing at `V₁` take the same value at any root
`V_p` of `minpoly K V₁`. -/
theorem aeval_eq_of_aeval_baseLinearForm_eq (c : Fin n → K) (x : Fin n → L)
    {p : Equiv.Perm (Fin n)}
    (hp : aeval (linearFormVal c x p) (minpoly K (baseLinearForm c x)) = 0) {F G : K[X]} {α : L}
    (hF : aeval (baseLinearForm c x) F = α) (hG : aeval (baseLinearForm c x) G = α) :
    aeval (linearFormVal c x p) F = aeval (linearFormVal c x p) G :=
  lemma_one_aeval_eq (hF.trans hG.symm) hp

/-- Independence of univariate polynomial representations for `substMap`. -/
theorem substMap_repr_independence_poly [FiniteDimensional K L] (c : Fin n → K) (x : Fin n → L)
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤) {p : Equiv.Perm (Fin n)}
    (hp : aeval (linearFormVal c x p) (minpoly K (baseLinearForm c x)) = 0) {F G : K[X]} {α : L}
    (hF : aeval (baseLinearForm c x) F = α) (hG : aeval (baseLinearForm c x) G = α) :
    substMap c x hv p α = aeval (linearFormVal c x p) F ∧
      aeval (linearFormVal c x p) F = aeval (linearFormVal c x p) G :=
  ⟨substMap_eq_aeval c x hv hp hF, aeval_eq_of_aeval_baseLinearForm_eq c x hp hF hG⟩

/-- Evaluating `substMap c x hv p` at `0` yields `0`. -/
theorem substMap_zero [FiniteDimensional K L] (c : Fin n → K) (x : Fin n → L)
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤) {p : Equiv.Perm (Fin n)}
    (hp : aeval (linearFormVal c x p) (minpoly K (baseLinearForm c x)) = 0) :
    substMap c x hv p 0 = 0 := by
  rw [substMap_eq_aeval c x hv hp (F := 0) (map_zero _), map_zero]

/-- Evaluating `substMap c x hv p` at `1` yields `1`. -/
theorem substMap_one_elem [FiniteDimensional K L] (c : Fin n → K) (x : Fin n → L)
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤) {p : Equiv.Perm (Fin n)}
    (hp : aeval (linearFormVal c x p) (minpoly K (baseLinearForm c x)) = 0) :
    substMap c x hv p 1 = 1 := by
  rw [substMap_eq_aeval c x hv hp (F := 1) (map_one _), map_one]

/-- `substMap c x hv p` fixes every element of the base field `K`. -/
theorem substMap_algebraMap [FiniteDimensional K L] (c : Fin n → K) (x : Fin n → L)
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤) {p : Equiv.Perm (Fin n)}
    (hp : aeval (linearFormVal c x p) (minpoly K (baseLinearForm c x)) = 0) (k : K) :
    substMap c x hv p (algebraMap K L k) = algebraMap K L k := by
  rw [substMap_eq_aeval c x hv hp (F := C k) (aeval_C _ k), aeval_C]

/-- `substMap c x hv p` preserves addition whenever `V_p` is a root of `minpoly K V₁`. -/
theorem substMap_add [FiniteDimensional K L] (c : Fin n → K) (x : Fin n → L)
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤) {p : Equiv.Perm (Fin n)}
    (hp : aeval (linearFormVal c x p) (minpoly K (baseLinearForm c x)) = 0) (α β : L) :
    substMap c x hv p (α + β) = substMap c x hv p α + substMap c x hv p β := by
  have hsum : aeval (baseLinearForm c x)
      (reprPoly (baseLinearForm c x) hv α + reprPoly (baseLinearForm c x) hv β) = α + β := by
    rw [map_add, reprPoly_aeval, reprPoly_aeval]
  rw [substMap_eq_aeval c x hv hp hsum, map_add, substMap_apply, substMap_apply]

/-- `substMap c x hv p` preserves multiplication whenever `V_p` is a root of `minpoly K V₁`. -/
theorem substMap_mul [FiniteDimensional K L] (c : Fin n → K) (x : Fin n → L)
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤) {p : Equiv.Perm (Fin n)}
    (hp : aeval (linearFormVal c x p) (minpoly K (baseLinearForm c x)) = 0) (α β : L) :
    substMap c x hv p (α * β) = substMap c x hv p α * substMap c x hv p β := by
  have hprod : aeval (baseLinearForm c x)
      (reprPoly (baseLinearForm c x) hv α * reprPoly (baseLinearForm c x) hv β) = α * β := by
    rw [map_mul, reprPoly_aeval, reprPoly_aeval]
  rw [substMap_eq_aeval c x hv hp hprod, map_mul, substMap_apply, substMap_apply]

/-- `substMap c x hv p` sends `V₁ = baseLinearForm c x` to `V_p = linearFormVal c x p`. -/
theorem substMap_baseLinearForm [FiniteDimensional K L] (c : Fin n → K) (x : Fin n → L)
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤) {p : Equiv.Perm (Fin n)}
    (hp : aeval (linearFormVal c x p) (minpoly K (baseLinearForm c x)) = 0) :
    substMap c x hv p (baseLinearForm c x) = linearFormVal c x p := by
  rw [substMap_eq_aeval c x hv hp (F := X) (aeval_X _), aeval_X]

/-- The `K`-algebra endomorphism `L →ₐ[K] L` constructed directly from `substMap c x hv p` when
`V_p` is a root of `minpoly K V₁`. -/
noncomputable def substAlgHom [FiniteDimensional K L] (c : Fin n → K) (x : Fin n → L)
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤) {p : Equiv.Perm (Fin n)}
    (hp : aeval (linearFormVal c x p) (minpoly K (baseLinearForm c x)) = 0) : L →ₐ[K] L where
  toFun := substMap c x hv p
  map_one' := substMap_one_elem c x hv hp
  map_mul' := substMap_mul c x hv hp
  map_zero' := substMap_zero c x hv hp
  map_add' := substMap_add c x hv hp
  commutes' := substMap_algebraMap c x hv hp

/-- Evaluation of `substAlgHom` coincides with `substMap`. -/
@[simp]
theorem substAlgHom_apply [FiniteDimensional K L] (c : Fin n → K) (x : Fin n → L)
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤) {p : Equiv.Perm (Fin n)}
    (hp : aeval (linearFormVal c x p) (minpoly K (baseLinearForm c x)) = 0) (α : L) :
    substAlgHom c x hv hp α = substMap c x hv p α := by
  rfl

section SplittingFieldActions

variable (c : Fin n → K) (f : K[X]) (hf : f ≠ 0) (x : Fin n → L)
  (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
include hf hsplit

/-- Constructive evaluation of `substMap` on a root `x s` via the rational functions `θ_s`:
`substMap c x hv p (x s) = x (p s)`. -/
theorem substMap_root [FiniteDimensional K L]
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤)
    (hinj : Function.Injective (linearFormVal c x)) {p : Equiv.Perm (Fin n)}
    (hp : aeval (linearFormVal c x p) (minpoly K (baseLinearForm c x)) = 0) (s : Fin n) :
    substMap c x hv p (x s) = x (p s) := by
  let F := reprPoly (baseLinearForm c x) hv (x s)
  have h1 : aeval (baseLinearForm c x) (thetaNumBase c f s) =
      aeval (baseLinearForm c x) (F * thetaDenomBase c f) := by
    have hθ1 := aeval_thetaNumBase_div_eq c f hf x hsplit hinj s 1
    rw [← baseLinearForm_eq, Equiv.Perm.one_apply,
      div_eq_iff (by
        rw [baseLinearForm_eq]
        exact aeval_thetaDenomBase_ne_zero c f hf x hsplit hinj 1)] at hθ1
    rw [map_mul, reprPoly_aeval, hθ1]
  have hp_mul := lemma_one_aeval_eq h1 hp
  rw [map_mul] at hp_mul
  have hp_div : aeval (linearFormVal c x p) F =
      aeval (linearFormVal c x p) (thetaNumBase c f s) /
        aeval (linearFormVal c x p) (thetaDenomBase c f) :=
    (eq_div_iff (aeval_thetaDenomBase_ne_zero c f hf x hsplit hinj p)).mpr hp_mul.symm
  rw [substMap_apply, hp_div, aeval_thetaNumBase_div_eq c f hf x hsplit hinj s p]

/-- Evaluating a multivariate polynomial `δ` at the rational expressions `θ_s(V_p)` equals
evaluating `δ` at `x ∘ p`. -/
theorem mvPolynomial_aeval_theta_eq (hinj : Function.Injective (linearFormVal c x))
    (p : Equiv.Perm (Fin n)) (δ : MvPolynomial (Fin n) K) :
    MvPolynomial.aeval
        (fun s ↦ aeval (linearFormVal c x p) (thetaNumBase c f s) /
          aeval (linearFormVal c x p) (thetaDenomBase c f)) δ =
      MvPolynomial.aeval (x ∘ p) δ :=
  congrArg (fun g ↦ MvPolynomial.aeval g δ)
    (funext fun s ↦ aeval_thetaNumBase_div_eq c f hf x hsplit hinj s p)

/-- Action of `substMap c x hv p` on any permuted linear form `V_q = linearFormVal c x q`. -/
theorem substMap_linearFormVal [FiniteDimensional K L]
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤)
    (hinj : Function.Injective (linearFormVal c x)) {p : Equiv.Perm (Fin n)}
    (hp : aeval (linearFormVal c x p) (minpoly K (baseLinearForm c x)) = 0)
    (q : Equiv.Perm (Fin n)) :
    substMap c x hv p (linearFormVal c x q) = substLinearForm 1 p c x q := by
  rw [substMap_apply, ← permReprPoly_def c x hv q,
    permReprPoly_aeval_root_minpoly c f hf x hsplit hinj hv q p hp, substLinearForm_one_left]

/-- Composition step for `substMap`: applying `substMap c x hv q` after `substMap c x hv p`
evaluates `reprPoly _ hv α` at `V_{q * p}`. -/
theorem substMap_comp_aeval [FiniteDimensional K L]
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤)
    (hinj : Function.Injective (linearFormVal c x)) (p : Equiv.Perm (Fin n))
    {q : Equiv.Perm (Fin n)}
    (hq : aeval (linearFormVal c x q) (minpoly K (baseLinearForm c x)) = 0) (α : L) :
    substMap c x hv q (substMap c x hv p α) =
      aeval (linearFormVal c x (q * p)) (reprPoly (baseLinearForm c x) hv α) := by
  let F := reprPoly (baseLinearForm c x) hv α
  have hcomp : aeval (baseLinearForm c x) (F.comp (permReprPoly c x hv p)) =
      substMap c x hv p α := by
    rw [aeval_comp, permReprPoly_aeval, substMap_apply]
  rw [substMap_eq_aeval c x hv hq hcomp, aeval_comp,
    permReprPoly_aeval_root_minpoly c f hf x hsplit hinj hv p q hq]

/-- Multiplicativity of `substMap` under permutation multiplication when `q` yields a root of
`minpoly K V₁`. -/
theorem substMap_comp [FiniteDimensional K L]
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤)
    (hinj : Function.Injective (linearFormVal c x)) (p : Equiv.Perm (Fin n))
    {q : Equiv.Perm (Fin n)}
    (hq : aeval (linearFormVal c x q) (minpoly K (baseLinearForm c x)) = 0) (α : L) :
    substMap c x hv q (substMap c x hv p α) = substMap c x hv (q * p) α :=
  substMap_comp_aeval c f hf x hsplit hv hinj p hq α

end SplittingFieldActions

section AutomorphismConstruction

variable (c : Fin n → K) (f : K[X]) (hf : f ≠ 0) (x : Fin n → L) (hx : Function.Injective x)
  (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
  (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
  (hinj : Function.Injective (linearFormVal c x))
include hf hx hsplit hgen hinj

/-- For any multivariate polynomial `δ` representing `α = δ(x)`, `substMap c x hv p α = δ(x ∘ p)`
whenever `V_p` is a root of `minpoly K V₁`. -/
theorem substMap_eq_mvPolynomial_aeval [FiniteDimensional K L]
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤) {p : Equiv.Perm (Fin n)}
    (hp : aeval (linearFormVal c x p) (minpoly K (baseLinearForm c x)) = 0)
    {δ : MvPolynomial (Fin n) K} {α : L} (hδ : MvPolynomial.aeval x δ = α) :
    substMap c x hv p α = MvPolynomial.aeval (x ∘ p) δ := by
  have hpG := (aeval_linearForm_minpoly_eq_zero_iff c f hf x hx hsplit hgen hinj p).mp hp
  exact (mvPolynomial_aeval_comp_perm_eq c f hf x hx hsplit hgen hinj δ hδ
    (reprPoly_aeval (baseLinearForm c x) hv α) hpG).1.symm

/-- Full representation independence for `substMap`: if `α = F(V₁) = G(V₁) = δ(x) = ε(x)` and
`p ∈ galPermGroup f hf x hx hsplit`, all expressions evaluate identically under `p`. -/
theorem substMap_repr_independence [FiniteDimensional K L]
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤) {p : Equiv.Perm (Fin n)}
    (hp : p ∈ galPermGroup f hf x hx hsplit) {α : L} (δ ε : MvPolynomial (Fin n) K)
    (hδ : MvPolynomial.aeval x δ = α) (hε : MvPolynomial.aeval x ε = α) {F G : K[X]}
    (hF : aeval (baseLinearForm c x) F = α) (hG : aeval (baseLinearForm c x) G = α) :
    substMap c x hv p α = aeval (linearFormVal c x p) F ∧
      aeval (linearFormVal c x p) F = aeval (linearFormVal c x p) G ∧
      substMap c x hv p α = MvPolynomial.aeval (x ∘ p) δ ∧
      MvPolynomial.aeval (x ∘ p) δ = MvPolynomial.aeval (x ∘ p) ε := by
  have hp_root := (aeval_linearForm_minpoly_eq_zero_iff c f hf x hx hsplit hgen hinj p).mpr hp
  have hpoly := substMap_repr_independence_poly c x hv hp_root hF hG
  have hmv := repr_independence_of_mvPolynomial c f hf x hx hsplit hgen hinj δ ε hδ hε hF hG hp
  exact ⟨hpoly.1, hpoly.2,
    substMap_eq_mvPolynomial_aeval c f hf x hx hsplit hgen hinj hv hp_root hδ, hmv.1⟩

/-- Left invertibility via `p⁻¹`: `substMap c x hv p⁻¹ (substMap c x hv p α) = α` for
`p ∈ galPermGroup f hf x hx hsplit`. -/
theorem substMap_inv_left [FiniteDimensional K L]
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤) {p : Equiv.Perm (Fin n)}
    (hp : p ∈ galPermGroup f hf x hx hsplit) (α : L) :
    substMap c x hv p⁻¹ (substMap c x hv p α) = α := by
  have hpinv_root := (aeval_linearForm_minpoly_eq_zero_iff c f hf x hx hsplit hgen hinj p⁻¹).mpr
    ((galPermGroup f hf x hx hsplit).inv_mem hp)
  rw [substMap_comp_aeval c f hf x hsplit hv hinj p hpinv_root α, inv_mul_cancel,
    ← baseLinearForm_eq, reprPoly_aeval]

/-- Right invertibility via `p⁻¹`: `substMap c x hv p (substMap c x hv p⁻¹ α) = α` for
`p ∈ galPermGroup f hf x hx hsplit`. -/
theorem substMap_inv_right [FiniteDimensional K L]
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤) {p : Equiv.Perm (Fin n)}
    (hp : p ∈ galPermGroup f hf x hx hsplit) (α : L) :
    substMap c x hv p (substMap c x hv p⁻¹ α) = α := by
  have hpinv := (galPermGroup f hf x hx hsplit).inv_mem hp
  simpa only [inv_inv] using substMap_inv_left c f hf x hx hsplit hgen hinj hv hpinv α

/-- Every substitution `p ∈ galPermGroup f hf x hx hsplit` induces a bijective map `substMap`. -/
theorem substMap_bijective [FiniteDimensional K L]
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤) {p : Equiv.Perm (Fin n)}
    (hp : p ∈ galPermGroup f hf x hx hsplit) :
    Function.Bijective (substMap c x hv p) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨substMap c x hv p⁻¹,
      substMap_inv_left c f hf x hx hsplit hgen hinj hv hp,
      substMap_inv_right c f hf x hx hsplit hgen hinj hv hp⟩

/-- The Galois automorphism `Gal(L/K)` constructed from `substMap c x hv p` and its inverse
`substMap c x hv p⁻¹` for `p ∈ galPermGroup f hf x hx hsplit`. -/
noncomputable def galSubstAlgEquiv {p : Equiv.Perm (Fin n)}
    (hp : p ∈ galPermGroup f hf x hx hsplit) : Gal(L/K) :=
  let _ : FiniteDimensional K L := finiteDimensional_of_split_adjoin f hf x hsplit hgen
  let hv := adjoin_baseLinearForm_eq_top c f hf x hsplit hgen hinj
  have hp_root := (aeval_linearForm_minpoly_eq_zero_iff c f hf x hx hsplit hgen hinj p).mpr hp
  { toFun := substMap c x hv p
    invFun := substMap c x hv p⁻¹
    left_inv := substMap_inv_left c f hf x hx hsplit hgen hinj hv hp
    right_inv := substMap_inv_right c f hf x hx hsplit hgen hinj hv hp
    map_mul' := substMap_mul c x hv hp_root
    map_add' := substMap_add c x hv hp_root
    commutes' := substMap_algebraMap c x hv hp_root }

/-- Evaluation of `galSubstAlgEquiv` coincides with `substMap` for any `FiniteDimensional K L`
instance and primitivity proof `hv`. -/
theorem galSubstAlgEquiv_apply [FiniteDimensional K L]
    (hv : IntermediateField.adjoin K {baseLinearForm c x} = ⊤) {p : Equiv.Perm (Fin n)}
    (hp : p ∈ galPermGroup f hf x hx hsplit) (α : L) :
    galSubstAlgEquiv c f hf x hx hsplit hgen hinj hp α = substMap c x hv p α := by
  rfl

/-- Inversion of `galSubstAlgEquiv` corresponds to permutation inversion `p⁻¹`. -/
@[simp]
theorem galSubstAlgEquiv_symm {p : Equiv.Perm (Fin n)}
    (hp : p ∈ galPermGroup f hf x hx hsplit) :
    (galSubstAlgEquiv c f hf x hx hsplit hgen hinj hp).symm =
      galSubstAlgEquiv c f hf x hx hsplit hgen hinj
        ((galPermGroup f hf x hx hsplit).inv_mem hp) := by
  ext α; rfl

/-- `galSubstAlgEquiv` sends each root `x s` to `x (p s)`. -/
@[simp]
theorem galSubstAlgEquiv_root {p : Equiv.Perm (Fin n)}
    (hp : p ∈ galPermGroup f hf x hx hsplit) (s : Fin n) :
    galSubstAlgEquiv c f hf x hx hsplit hgen hinj hp (x s) = x (p s) := by
  let _ : FiniteDimensional K L := finiteDimensional_of_split_adjoin f hf x hsplit hgen
  let hv := adjoin_baseLinearForm_eq_top c f hf x hsplit hgen hinj
  have hp_root := (aeval_linearForm_minpoly_eq_zero_iff c f hf x hx hsplit hgen hinj p).mpr hp
  exact substMap_root c f hf x hsplit hv hinj hp_root s

/-- `galSubstAlgEquiv` maps `V_q` according to the left action `substLinearForm 1 p c x q`. -/
theorem galSubstAlgEquiv_linearFormVal {p : Equiv.Perm (Fin n)}
    (hp : p ∈ galPermGroup f hf x hx hsplit) (q : Equiv.Perm (Fin n)) :
    galSubstAlgEquiv c f hf x hx hsplit hgen hinj hp (linearFormVal c x q) =
      substLinearForm 1 p c x q := by
  let _ : FiniteDimensional K L := finiteDimensional_of_split_adjoin f hf x hsplit hgen
  let hv := adjoin_baseLinearForm_eq_top c f hf x hsplit hgen hinj
  have hp_root := (aeval_linearForm_minpoly_eq_zero_iff c f hf x hx hsplit hgen hinj p).mpr hp
  exact substMap_linearFormVal c f hf x hsplit hv hinj hp_root q

/-- `galSubstAlgEquiv` maps `V₁ = baseLinearForm c x` to `V_p = linearFormVal c x p`. -/
theorem galSubstAlgEquiv_baseLinearForm {p : Equiv.Perm (Fin n)}
    (hp : p ∈ galPermGroup f hf x hx hsplit) :
    galSubstAlgEquiv c f hf x hx hsplit hgen hinj hp (baseLinearForm c x) =
      linearFormVal c x p := by
  simp

/-- Under `galPermHom`, `galSubstAlgEquiv` recovers the permutation `p`. -/
@[simp]
theorem galPermHom_galSubstAlgEquiv {p : Equiv.Perm (Fin n)}
    (hp : p ∈ galPermGroup f hf x hx hsplit) :
    galPermHom f hf x hx hsplit (galSubstAlgEquiv c f hf x hx hsplit hgen hinj hp) = p :=
  (galPermHom_eq_of_forall fun s ↦
    (galSubstAlgEquiv_root c f hf x hx hsplit hgen hinj hp s).symm).symm

/-- The constructive automorphism `galSubstAlgEquiv` equals `galAutOfPerm hgen hp`. -/
theorem galSubstAlgEquiv_eq_galAutOfPerm {p : Equiv.Perm (Fin n)}
    (hp : p ∈ galPermGroup f hf x hx hsplit) :
    galSubstAlgEquiv c f hf x hx hsplit hgen hinj hp = galAutOfPerm hgen hp := by
  apply galPermHom_injective f hf x hx hsplit hgen
  rw [galPermHom_galSubstAlgEquiv, galPermHom_galAutOfPerm]

end AutomorphismConstruction

end SubstMap

section SubstAndAutomorphismProp

/-- A permutation `p : Equiv.Perm (Fin n)` is realized as an automorphism substitution on `x` if
there exists `γ : Gal(L/K)` mapping `x s ↦ x (p s)` for every `s : Fin n`. -/
def IsAutomorphismSubst (K : Type*) [Field K] {n : ℕ} {L : Type*} [Field L] [Algebra K L]
    (x : Fin n → L) (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ γ : Gal(L/K), ∀ s : Fin n, γ (x s) = x (p s)

/-- Unfolding equivalence for `IsAutomorphismSubst`. -/
theorem isAutomorphismSubst_def (K : Type*) [Field K] {n : ℕ} {L : Type*} [Field L] [Algebra K L]
    (x : Fin n → L) (p : Equiv.Perm (Fin n)) :
    IsAutomorphismSubst K x p ↔ ∃ γ : Gal(L/K), ∀ s : Fin n, γ (x s) = x (p s) := by
  rfl

/-- Simp characterization of `IsAutomorphismSubst`. -/
@[simp]
theorem isAutomorphismSubst_iff (K : Type*) [Field K] {n : ℕ} {L : Type*} [Field L] [Algebra K L]
    (x : Fin n → L) (p : Equiv.Perm (Fin n)) :
    IsAutomorphismSubst K x p ↔ ∃ γ : Gal(L/K), ∀ s : Fin n, γ (x s) = x (p s) := by
  rfl

/-- A permutation `p : Equiv.Perm (Fin n)` preserves all `K`-polynomial relations among `x` if
every `δ : MvPolynomial (Fin n) K` vanishing at `x` also vanishes at `x ∘ p`. -/
def PreservesPolyRelations (K : Type*) [Field K] {n : ℕ} {L : Type*} [Field L] [Algebra K L]
    (x : Fin n → L) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ δ : MvPolynomial (Fin n) K, MvPolynomial.aeval x δ = 0 → MvPolynomial.aeval (x ∘ p) δ = 0

/-- Unfolding equivalence for `PreservesPolyRelations`. -/
theorem preservesPolyRelations_def (K : Type*) [Field K] {n : ℕ} {L : Type*} [Field L]
    [Algebra K L] (x : Fin n → L) (p : Equiv.Perm (Fin n)) :
    PreservesPolyRelations K x p ↔
      ∀ δ : MvPolynomial (Fin n) K,
        MvPolynomial.aeval x δ = 0 → MvPolynomial.aeval (x ∘ p) δ = 0 := by
  rfl

/-- Simp characterization of `PreservesPolyRelations`. -/
@[simp]
theorem preservesPolyRelations_iff (K : Type*) [Field K] {n : ℕ} {L : Type*} [Field L]
    [Algebra K L] (x : Fin n → L) (p : Equiv.Perm (Fin n)) :
    PreservesPolyRelations K x p ↔
      ∀ δ : MvPolynomial (Fin n) K,
        MvPolynomial.aeval x δ = 0 → MvPolynomial.aeval (x ∘ p) δ = 0 := by
  rfl

variable {n : ℕ} {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- If `p` is realized by a `K`-automorphism `γ : Gal(L/K)` on `x`, then `γ` maps `V_q` to
`substLinearForm 1 p c x q = V_{p * q}` for every `q`. -/
theorem gal_linearFormVal_of_forall_root (c : Fin n → K) {x : Fin n → L}
    {p : Equiv.Perm (Fin n)} {γ : Gal(L/K)} (hγ : ∀ s : Fin n, γ (x s) = x (p s))
    (q : Equiv.Perm (Fin n)) :
    γ (linearFormVal c x q) = substLinearForm 1 p c x q := by
  simp only [linearFormVal_apply, substLinearForm_one_left, map_sum, map_mul,
    AlgEquiv.commutes, Equiv.Perm.mul_apply, hγ]

/-- Converse step: if `p` is realized as an automorphism substitution on `x`, then `V_p` is a
root of `minpoly K V₁`. -/
theorem aeval_minpoly_of_isAutomorphismSubst (c : Fin n → K) {x : Fin n → L}
    {p : Equiv.Perm (Fin n)} (hp : IsAutomorphismSubst K x p) :
    aeval (linearFormVal c x p) (minpoly K (baseLinearForm c x)) = 0 := by
  rcases hp with ⟨γ, hγ⟩
  have hV : γ (baseLinearForm c x) = linearFormVal c x p := by
    simpa [baseLinearForm_eq] using gal_linearFormVal_of_forall_root c hγ 1
  rw [← hV, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

/-- If `p` preserves all `K`-polynomial relations among `x`, then `V_p` is a root of
`minpoly K V₁`. -/
theorem aeval_minpoly_of_preservesPolyRelations (c : Fin n → K) {x : Fin n → L}
    {p : Equiv.Perm (Fin n)} (hp : PreservesPolyRelations K x p) :
    aeval (linearFormVal c x p) (minpoly K (baseLinearForm c x)) = 0 := by
  let V₁poly : MvPolynomial (Fin n) K :=
    ∑ i : Fin n, MvPolynomial.C (c i) * MvPolynomial.X i
  let δ : MvPolynomial (Fin n) K := aeval V₁poly (minpoly K (baseLinearForm c x))
  have hcomp : ∀ y : Fin n → L, MvPolynomial.aeval y δ =
      aeval (∑ i : Fin n, algebraMap K L (c i) * y i) (minpoly K (baseLinearForm c x)) :=
    fun y ↦ by
      have hmap : MvPolynomial.aeval y V₁poly = ∑ i : Fin n, algebraMap K L (c i) * y i := by
        simp [V₁poly]
      dsimp only [δ]
      rw [← hmap, Polynomial.aeval_algHom_apply]
  have h0 : MvPolynomial.aeval x δ = 0 := by
    have hV1 : ∑ i : Fin n, algebraMap K L (c i) * x i = baseLinearForm c x := by simp
    rw [hcomp x, hV1, minpoly.aeval]
  have hp0 := hp δ h0
  rw [hcomp (x ∘ p)] at hp0
  simpa [linearFormVal_apply] using hp0

/-- Every automorphism substitution preserves all `K`-polynomial relations among `x`. -/
theorem preservesPolyRelations_of_isAutomorphismSubst {x : Fin n → L}
    {p : Equiv.Perm (Fin n)} (hp : IsAutomorphismSubst K x p) :
    PreservesPolyRelations K x p := by
  rcases hp with ⟨γ, hγ⟩
  intro δ hδ
  have hxγ : x ∘ p = fun s ↦ γ.toAlgHom (x s) := funext fun s ↦ (hγ s).symm
  rw [hxγ, ← MvPolynomial.comp_aeval_apply, hδ, map_zero]

/-- When `x` generates a finite extension `L / K`, every permutation preserving all
`K`-polynomial relations among `x` is realized by an automorphism `γ : Gal(L/K)`. -/
theorem isAutomorphismSubst_of_preservesPolyRelations [FiniteDimensional K L] {x : Fin n → L}
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤) {p : Equiv.Perm (Fin n)}
    (hp : PreservesPolyRelations K x p) :
    IsAutomorphismSubst K x p := by
  have halg : ∀ y ∈ Set.range x, IsAlgebraic K y :=
    fun y _ ↦ (Algebra.IsIntegral.isIntegral y).isAlgebraic
  have hadj : Algebra.adjoin K (Set.range x) = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic halg).mp hgen
  have hsurj : Function.Surjective (MvPolynomial.aeval x : MvPolynomial (Fin n) K →ₐ[K] L) := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← hadj, Algebra.adjoin_le_iff]
    rintro y ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X x i⟩
  let pick : L → MvPolynomial (Fin n) K := fun y ↦ Classical.choose (hsurj y)
  have hpick : ∀ y : L, MvPolynomial.aeval x (pick y) = y :=
    fun y ↦ Classical.choose_spec (hsurj y)
  have hker : ∀ {δ₁ δ₂ : MvPolynomial (Fin n) K},
      MvPolynomial.aeval x δ₁ = MvPolynomial.aeval x δ₂ →
      MvPolynomial.aeval (x ∘ p) δ₁ = MvPolynomial.aeval (x ∘ p) δ₂ := fun h ↦
    sub_eq_zero.mp (by
      rw [← map_sub]
      exact hp _ (by rw [map_sub, h, sub_self]))
  let evp : MvPolynomial (Fin n) K →ₐ[K] L := MvPolynomial.aeval (x ∘ p)
  let γ₀ : L →ₐ[K] L :=
    { toFun := fun y ↦ evp (pick y)
      map_one' := by rw [← map_one evp]; exact hker (by simp [hpick])
      map_mul' := fun a b ↦ by rw [← map_mul evp]; exact hker (by simp [hpick])
      map_zero' := by rw [← map_zero evp]; exact hker (by simp [hpick])
      map_add' := fun a b ↦ by rw [← map_add evp]; exact hker (by simp [hpick])
      commutes' := fun k ↦ by
        rw [← MvPolynomial.aeval_C (x ∘ p) k]
        exact hker (by simp [hpick]) }
  have hinjγ : Function.Injective γ₀ := γ₀.toRingHom.injective
  have hsurjγ : Function.Surjective γ₀ :=
    (LinearMap.injective_iff_surjective (f := γ₀.toLinearMap)).mp hinjγ
  refine ⟨AlgEquiv.ofBijective γ₀ ⟨hinjγ, hsurjγ⟩, fun s ↦ ?_⟩
  exact (hker (by simp [hpick])).trans (MvPolynomial.aeval_X (x ∘ p) s)

/-- Equivalence between `IsAutomorphismSubst` and `PreservesPolyRelations` when `x` generates a
finite extension `L / K`. -/
theorem isAutomorphismSubst_iff_preservesPolyRelations [FiniteDimensional K L] {x : Fin n → L}
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤) (p : Equiv.Perm (Fin n)) :
    IsAutomorphismSubst K x p ↔ PreservesPolyRelations K x p :=
  ⟨preservesPolyRelations_of_isAutomorphismSubst,
    isAutomorphismSubst_of_preservesPolyRelations hgen⟩

/-- A permutation `p` is an automorphism substitution on `x` if and only if `p ∈ galPermGroup`. -/
theorem isAutomorphismSubst_iff_mem_galPermGroup (f : K[X]) (hf : f ≠ 0) (x : Fin n → L)
    (hx : Function.Injective x)
    (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
    (p : Equiv.Perm (Fin n)) :
    IsAutomorphismSubst K x p ↔ p ∈ galPermGroup f hf x hx hsplit := by
  rw [isAutomorphismSubst_def, mem_galPermGroup_iff]
  refine ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ, (galPermHom_eq_of_forall fun s ↦ (hγ s).symm).symm⟩, ?_⟩
  rintro ⟨γ, rfl⟩
  exact ⟨γ, fun s ↦ (x_galPermHom_apply γ s).symm⟩

/-- A permutation `p` preserves all `K`-polynomial relations among `x` if and only if
`p ∈ galPermGroup`. -/
theorem preservesPolyRelations_iff_mem_galPermGroup (f : K[X]) (hf : f ≠ 0) (x : Fin n → L)
    (hx : Function.Injective x)
    (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤) (p : Equiv.Perm (Fin n)) :
    PreservesPolyRelations K x p ↔ p ∈ galPermGroup f hf x hx hsplit := by
  have _ := finiteDimensional_of_split_adjoin f hf x hsplit hgen
  rw [← isAutomorphismSubst_iff_preservesPolyRelations hgen p,
    isAutomorphismSubst_iff_mem_galPermGroup f hf x hx hsplit p]

/-- Characterization of automorphism substitutions: `IsAutomorphismSubst K x p` holds if and
only if `V_p` is a root of `minpoly K V₁`. -/
theorem isAutomorphismSubst_iff_aeval_minpoly (c : Fin n → K) (f : K[X]) (hf : f ≠ 0)
    (x : Fin n → L) (hx : Function.Injective x)
    (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hinj : Function.Injective (linearFormVal c x)) (p : Equiv.Perm (Fin n)) :
    IsAutomorphismSubst K x p ↔
      aeval (linearFormVal c x p) (minpoly K (baseLinearForm c x)) = 0 := by
  rw [isAutomorphismSubst_iff_mem_galPermGroup f hf x hx hsplit p,
    aeval_linearForm_minpoly_eq_zero_iff c f hf x hx hsplit hgen hinj p]

/-- Characterization of polynomial-relation preservation: `PreservesPolyRelations K x p` holds
if and only if `V_p` is a root of `minpoly K V₁`. -/
theorem preservesPolyRelations_iff_aeval_minpoly (c : Fin n → K) (f : K[X]) (hf : f ≠ 0)
    (x : Fin n → L) (hx : Function.Injective x)
    (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hinj : Function.Injective (linearFormVal c x)) (p : Equiv.Perm (Fin n)) :
    PreservesPolyRelations K x p ↔
      aeval (linearFormVal c x p) (minpoly K (baseLinearForm c x)) = 0 := by
  rw [preservesPolyRelations_iff_mem_galPermGroup f hf x hx hsplit hgen p,
    aeval_linearForm_minpoly_eq_zero_iff c f hf x hx hsplit hgen hinj p]

/-- Characterization of `IsAutomorphismSubst` in terms of the left action on linear forms
`V_q ↦ substLinearForm 1 p c x q`. -/
theorem isAutomorphismSubst_iff_forall_linearFormVal (c : Fin n → K) (f : K[X]) (hf : f ≠ 0)
    (x : Fin n → L)
    (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
    (hinj : Function.Injective (linearFormVal c x)) (p : Equiv.Perm (Fin n)) :
    IsAutomorphismSubst K x p ↔
      ∃ γ : Gal(L/K), ∀ q : Equiv.Perm (Fin n), γ (linearFormVal c x q) =
        substLinearForm 1 p c x q := by
  refine ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ, fun q ↦ gal_linearFormVal_of_forall_root c hγ q⟩, fun ⟨γ, hγ⟩ ↦ ?_⟩
  refine ⟨γ, fun s ↦ ?_⟩
  have hbase : γ (baseLinearForm c x) = linearFormVal c x p := by
    simpa [baseLinearForm_eq] using hγ 1
  have hθ1 := aeval_thetaNumBase_div_eq c f hf x hsplit hinj s 1
  rw [← baseLinearForm_eq, Equiv.Perm.one_apply] at hθ1
  rw [← hθ1, map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, hbase]
  exact aeval_thetaNumBase_div_eq c f hf x hsplit hinj s p

/-- Characterization of `IsAutomorphismSubst` in terms of mapping the single base linear form
`V₁ = baseLinearForm c x` to `V_p = linearFormVal c x p`. -/
theorem isAutomorphismSubst_iff_exists_baseLinearForm (c : Fin n → K) (f : K[X]) (hf : f ≠ 0)
    (x : Fin n → L)
    (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
    (hinj : Function.Injective (linearFormVal c x)) (p : Equiv.Perm (Fin n)) :
    IsAutomorphismSubst K x p ↔ ∃ γ : Gal(L/K), γ (baseLinearForm c x) = linearFormVal c x p := by
  rw [isAutomorphismSubst_iff_forall_linearFormVal c f hf x hsplit hinj p]
  refine ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ, by simpa [baseLinearForm_eq] using hγ 1⟩, fun ⟨γ, hγ⟩ ↦ ⟨γ, ?_⟩⟩
  have hroot : ∀ s : Fin n, γ (x s) = x (p s) := fun s ↦ by
    have hθ1 := aeval_thetaNumBase_div_eq c f hf x hsplit hinj s 1
    rw [← baseLinearForm_eq, Equiv.Perm.one_apply] at hθ1
    rw [← hθ1, map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, hγ]
    exact aeval_thetaNumBase_div_eq c f hf x hsplit hinj s p
  exact fun q ↦ gal_linearFormVal_of_forall_root c hroot q

/-- Membership in `galPermGroup` is equivalent to the existence of `γ : Gal(L/K)` acting on all
linear forms by `substLinearForm 1 p c x`. -/
theorem mem_galPermGroup_iff_forall_linearFormVal (c : Fin n → K) (f : K[X]) (hf : f ≠ 0)
    (x : Fin n → L) (hx : Function.Injective x)
    (hsplit : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (x i)))
    (hinj : Function.Injective (linearFormVal c x)) (p : Equiv.Perm (Fin n)) :
    p ∈ galPermGroup f hf x hx hsplit ↔
      ∃ γ : Gal(L/K), ∀ q : Equiv.Perm (Fin n), γ (linearFormVal c x q) =
        substLinearForm 1 p c x q := by
  rw [← isAutomorphismSubst_iff_mem_galPermGroup f hf x hx hsplit p,
    isAutomorphismSubst_iff_forall_linearFormVal c f hf x hsplit hinj p]

end SubstAndAutomorphismProp

end Papers.arxiv_2607_20147
