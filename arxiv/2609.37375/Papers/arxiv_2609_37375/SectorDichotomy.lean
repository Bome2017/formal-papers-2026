module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37375.ProductStates

/-!
# The Kakutani--von Neumann Dichotomy for Product States and Sectors

This module formalizes representation unitary equivalence, quasi-equivalence, disjointness, and
the full Kakutani--von Neumann dichotomy (Theorem 4.2 `\label{thm:KvN}`) for Section 4.1 of
Andrew Lesniewski, *"Consistent histories and the ultrametric on infinite
tensor products of Hilbert spaces"* (`arXiv:2609.37375v1`), under standard Lean axioms.

## Main declarations

* `RepUnitaryEquiv`, `RepDisjoint`, `subRep`, `RepQuasiEquiv`, `StateQuasiEquiv`, `StateDisjoint`:
  unitary equivalence, disjointness (vanishing bounded intertwiners), subrepresentation restriction,
  quasi-equivalence of $C^*$-representations, and GNS quasi-equivalence/disjointness of states.
* `sectorRep_unitaryEquiv_phaseShift`, `sectorRep_unitaryEquiv_of_strongEquiv`,
  `sectorRep_unitaryEquiv_of_weakEquiv`, `sectorRep_quasiEquiv_of_weakEquiv`,
  `productState_quasiEquiv_of_weakEquiv`: unitary equivalence and quasi-equivalence of sector
  representations and product states across `WeakEquiv`.
* `disjoint_sectorRep_of_not_weakEquiv`, `disjoint_productFunctional_gns_of_not_weakEquiv`,
  `productState_disjoint_of_not_weakEquiv`: disjointness across weakly inequivalent sequences.
* `kakutani_vonNeumann_equiv`, `kakutani_vonNeumann_not_equiv`, `kakutani_vonNeumann_dichotomy`:
  the Kakutani--von Neumann dichotomy (Theorem 4.2 `\label{thm:KvN}`).

## Source correspondence

* Section 4.1, Theorem 4.2, and Equation
  `\eqref{eq:superselection}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_37375

open Filter
open scoped Real NNReal ENNReal ComplexOrder ComplexInnerProductSpace BigOperators Topology
open scoped TensorProduct lp

universe u

section RepresentationEquivalence

/-- Unitary equivalence of unital $*$-representations $\pi_1 \simeq \pi_2$ of a unital
$C^*$-algebra $A$. -/
def RepUnitaryEquiv {A H₁ H₂ : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) : Prop :=
  ∃ U : H₁ ≃ₗᵢ[ℂ] H₂,
    ∀ a : A, (U : H₁ →L[ℂ] H₂) ∘L π₁ a = π₂ a ∘L (U : H₁ →L[ℂ] H₂)

theorem RepUnitaryEquiv.refl {A H₁ : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (ρ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) :
    RepUnitaryEquiv ρ ρ :=
  ⟨LinearIsometryEquiv.refl ℂ H₁, fun _ => rfl⟩

theorem RepUnitaryEquiv.symm {A H₁ H₂ : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    (h : RepUnitaryEquiv π₁ π₂) : RepUnitaryEquiv π₂ π₁ := by
  rcases h with ⟨U, hU⟩
  refine ⟨U.symm, fun a => ContinuousLinearMap.ext fun y => ?_⟩
  apply U.injective
  have h1 := DFunLike.congr_fun (hU a) (U.symm y)
  simpa using h1.symm

theorem RepUnitaryEquiv.trans {A H₁ H₂ H₃ : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    {π₃ : A →⋆ₐ[ℂ] (H₃ →L[ℂ] H₃)}
    (h₁₂ : RepUnitaryEquiv π₁ π₂) (h₂₃ : RepUnitaryEquiv π₂ π₃) :
    RepUnitaryEquiv π₁ π₃ := by
  rcases h₁₂ with ⟨U, hU⟩; rcases h₂₃ with ⟨V, hV⟩
  refine ⟨U.trans V, fun a => ContinuousLinearMap.ext fun x => ?_⟩
  have hU' : V (U (π₁ a x)) = V (π₂ a (U x)) :=
    congrArg V (by simpa using DFunLike.congr_fun (hU a) x)
  have hV' : V (π₂ a (U x)) = π₃ a (V (U x)) := by
    simpa using DFunLike.congr_fun (hV a) (U x)
  exact hU'.trans hV'

/-- Disjointness of unital $*$-representations $\pi_1 \perp \pi_2$: every bounded linear
intertwiner vanishes identically. -/
def RepDisjoint {A H₁ H₂ : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) : Prop :=
  ∀ T : H₁ →L[ℂ] H₂, (∀ a : A, T ∘L π₁ a = π₂ a ∘L T) → T = 0

theorem RepDisjoint.symm {A H₁ H₂ : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    (h : RepDisjoint π₁ π₂) : RepDisjoint π₂ π₁ := by
  intro T hT
  have hTadj : ∀ a : A, T.adjoint ∘L π₁ a = π₂ a ∘L T.adjoint := by
    intro a
    calc
      T.adjoint ∘L π₁ a
        = T.adjoint ∘L (π₁ (star a)).adjoint := by
          rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]
      _ = (π₁ (star a) ∘L T).adjoint := (ContinuousLinearMap.adjoint_comp _ _).symm
      _ = (T ∘L π₂ (star a)).adjoint := by rw [← hT (star a)]
      _ = (π₂ (star a)).adjoint ∘L T.adjoint := ContinuousLinearMap.adjoint_comp _ _
      _ = π₂ a ∘L T.adjoint := by
          rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]
  have h0 : T.adjoint = 0 := h T.adjoint hTadj
  simpa using congrArg ContinuousLinearMap.adjoint h0

theorem RepDisjoint.of_unitaryEquiv_left {A H₁ H₂ H₃ : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    {π₃ : A →⋆ₐ[ℂ] (H₃ →L[ℂ] H₃)}
    (h₁₂ : RepUnitaryEquiv π₁ π₂) (h₂₃ : RepDisjoint π₂ π₃) :
    RepDisjoint π₁ π₃ := by
  rcases h₁₂ with ⟨U, hU⟩
  intro T hT
  have hT' : T ∘L (U.symm : H₂ →L[ℂ] H₁) = 0 := by
    refine h₂₃ _ fun a => ContinuousLinearMap.ext fun y => ?_
    have hUa : U (π₁ a (U.symm y)) = π₂ a (U (U.symm y)) := by
      simpa using DFunLike.congr_fun (hU a) (U.symm y)
    have hUa' : π₁ a (U.symm y) = U.symm (π₂ a y) :=
      U.injective (by simpa using hUa)
    have hTa : T (π₁ a (U.symm y)) = π₃ a (T (U.symm y)) := by
      simpa using DFunLike.congr_fun (hT a) (U.symm y)
    change T (U.symm (π₂ a y)) = π₃ a (T (U.symm y))
    rw [← hUa', hTa]
  refine ContinuousLinearMap.ext fun x => ?_
  simpa using DFunLike.congr_fun hT' (U x)

theorem RepDisjoint.of_unitaryEquiv_right {A H₁ H₂ H₃ : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    {π₃ : A →⋆ₐ[ℂ] (H₃ →L[ℂ] H₃)}
    (h₂₃ : RepUnitaryEquiv π₂ π₃) (h₁₂ : RepDisjoint π₁ π₂) :
    RepDisjoint π₁ π₃ :=
  (h₁₂.symm.of_unitaryEquiv_left h₂₃.symm).symm

/-- Restriction of a unital $*$-representation $\rho$ to a closed $\rho$-invariant subspace
$K$. -/
noncomputable def subRep {A H₁ : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (ρ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) {K : Submodule ℂ H₁} [CompleteSpace K]
    (hK : ∀ a : A, ∀ x ∈ K, ρ a x ∈ K) : A →⋆ₐ[ℂ] (K →L[ℂ] K) where
  toFun a := (ρ a).restrict (hK a)
  map_one' := by
    refine ContinuousLinearMap.ext fun ⟨x, hx⟩ => Subtype.ext ?_
    change ((ρ 1).restrict (hK 1) ⟨x, hx⟩ : H₁) = x
    simp
  map_mul' a b := by
    refine ContinuousLinearMap.ext fun ⟨x, hx⟩ => Subtype.ext ?_
    change ((ρ (a * b)).restrict (hK (a * b)) ⟨x, hx⟩ : H₁) =
      (((ρ a).restrict (hK a) * (ρ b).restrict (hK b)) ⟨x, hx⟩ : H₁)
    simp [ContinuousLinearMap.mul_def]
  map_zero' := by
    refine ContinuousLinearMap.ext fun ⟨x, hx⟩ => Subtype.ext ?_
    change ((ρ 0).restrict (hK 0) ⟨x, hx⟩ : H₁) = 0
    simp
  map_add' a b := by
    refine ContinuousLinearMap.ext fun ⟨x, hx⟩ => Subtype.ext ?_
    change ((ρ (a + b)).restrict (hK (a + b)) ⟨x, hx⟩ : H₁) =
      (((ρ a).restrict (hK a) + (ρ b).restrict (hK b)) ⟨x, hx⟩ : H₁)
    simp
  commutes' z := by
    refine ContinuousLinearMap.ext fun ⟨x, hx⟩ => Subtype.ext ?_
    calc
      ((ρ (algebraMap ℂ A z)).restrict (hK _) ⟨x, hx⟩ : H₁)
        = ρ (algebraMap ℂ A z) x := rfl
      _ = (algebraMap ℂ (H₁ →L[ℂ] H₁) z) x := by rw [AlgHomClass.commutes ρ z]
      _ = z • x := by rw [Algebra.algebraMap_eq_smul_one]; rfl
      _ = ((algebraMap ℂ (K →L[ℂ] K) z) ⟨x, hx⟩ : H₁) := by
          rw [Algebra.algebraMap_eq_smul_one]; rfl
  map_star' a := by
    refine ContinuousLinearMap.ext fun ⟨x, hx⟩ => ext_inner_left ℂ fun y => ?_
    have hL : ⟪y, (ρ (star a)).restrict (hK (star a)) ⟨x, hx⟩⟫ =
        ⟪(y : H₁), (star (ρ a)) x⟫ := by
      rw [← map_star]
      rfl
    have hR : ⟪y, (star ((ρ a).restrict (hK a))) ⟨x, hx⟩⟫ =
        ⟪(y : H₁), (star (ρ a)) x⟫ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      rfl
    exact hL.trans hR.symm

/-- Disjoint representations have no nonzero unitarily equivalent closed subrepresentations. -/
theorem RepDisjoint.no_unitaryEquiv_subrep {A H₁ H₂ : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    (hdisj : RepDisjoint π₁ π₂)
    {K₁ : Submodule ℂ H₁} [CompleteSpace K₁]
    (hK₁ : ∀ a : A, ∀ x ∈ K₁, π₁ a x ∈ K₁)
    {K₂ : Submodule ℂ H₂} [CompleteSpace K₂]
    (hK₂ : ∀ a : A, ∀ x ∈ K₂, π₂ a x ∈ K₂)
    (hK₁_ne : K₁ ≠ ⊥) :
    ¬ RepUnitaryEquiv (subRep π₁ hK₁) (subRep π₂ hK₂) := by
  rintro ⟨V, hV⟩
  let P₁ : H₁ →L[ℂ] K₁ := K₁.subtypeL.adjoint
  have hP₁ : ∀ a : A, P₁ ∘L π₁ a = subRep π₁ hK₁ a ∘L P₁ := by
    intro a
    refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
    have h1 : ⟪y, P₁ (π₁ a x)⟫ = ⟪(y : H₁), π₁ a x⟫ :=
      ContinuousLinearMap.adjoint_inner_right K₁.subtypeL y (π₁ a x)
    have h2 : ⟪(y : H₁), π₁ a x⟫ = ⟪π₁ (star a) (y : H₁), x⟫ := by
      have hadj : (π₁ a).adjoint = π₁ (star a) := by
        rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
      rw [← ContinuousLinearMap.adjoint_inner_left (π₁ a), hadj]
    have h3 : ⟪π₁ (star a) (y : H₁), x⟫ = ⟪subRep π₁ hK₁ (star a) y, P₁ x⟫ :=
      (ContinuousLinearMap.adjoint_inner_right K₁.subtypeL (subRep π₁ hK₁ (star a) y) x).symm
    have h4 : ⟪subRep π₁ hK₁ (star a) y, P₁ x⟫ = ⟪y, subRep π₁ hK₁ a (P₁ x)⟫ := by
      have hadj : (subRep π₁ hK₁ a).adjoint = subRep π₁ hK₁ (star a) := by
        rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
      rw [← hadj, ContinuousLinearMap.adjoint_inner_left]
    exact h1.trans (h2.trans (h3.trans h4))
  let T : H₁ →L[ℂ] H₂ := K₂.subtypeL ∘L (V : K₁ →L[ℂ] K₂) ∘L P₁
  have hT : ∀ a : A, T ∘L π₁ a = π₂ a ∘L T := fun a => by
    calc
      T ∘L π₁ a = K₂.subtypeL ∘L (V : K₁ →L[ℂ] K₂) ∘L (P₁ ∘L π₁ a) := by
        simp [T, ContinuousLinearMap.comp_assoc]
      _ = K₂.subtypeL ∘L ((V : K₁ →L[ℂ] K₂) ∘L subRep π₁ hK₁ a) ∘L P₁ := by
        rw [hP₁ a]; simp [ContinuousLinearMap.comp_assoc]
      _ = (K₂.subtypeL ∘L subRep π₂ hK₂ a) ∘L (V : K₁ →L[ℂ] K₂) ∘L P₁ := by
        rw [hV a]; simp [ContinuousLinearMap.comp_assoc]
      _ = (π₂ a ∘L K₂.subtypeL) ∘L (V : K₁ →L[ℂ] K₂) ∘L P₁ := by
        have hsub : K₂.subtypeL ∘L subRep π₂ hK₂ a = π₂ a ∘L K₂.subtypeL := by
          ext ⟨z, hz⟩; rfl
        rw [hsub]
      _ = π₂ a ∘L T := by simp [T, ContinuousLinearMap.comp_assoc]
  have hT0 : T = 0 := hdisj T hT
  obtain ⟨x, hxK₁, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK₁_ne
  have hTx : T x = 0 := by simp [hT0]
  have hVP : V (P₁ x) = 0 := Subtype.ext hTx
  have hPx : P₁ x = 0 := V.injective (by simpa using hVP)
  have hinner0 : ⟪x, x⟫ = 0 := by
    have h1 : ⟪x, x⟫ = ⟪(⟨x, hxK₁⟩ : K₁), P₁ x⟫ :=
      (ContinuousLinearMap.adjoint_inner_right K₁.subtypeL ⟨x, hxK₁⟩ x).symm
    rw [h1, hPx, inner_zero_right]
  exact hx0 (inner_self_eq_zero.mp hinner0)

/-- Quasi-equivalence of unital $*$-representations $\pi_1 \approx \pi_2$ (Kadison--Ringrose /
Dixmier): no nonzero closed invariant subrepresentation of $\pi_1$ is disjoint from $\pi_2$, and
symmetrically no nonzero closed invariant subrepresentation of $\pi_2$ is disjoint from $\pi_1$. -/
def RepQuasiEquiv {A H₁ H₂ : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) : Prop :=
  (∀ (K₁ : Submodule ℂ H₁) [CompleteSpace K₁],
    (hK₁ : ∀ a : A, ∀ x ∈ K₁, π₁ a x ∈ K₁) → K₁ ≠ ⊥ → ¬ RepDisjoint (subRep π₁ hK₁) π₂) ∧
  (∀ (K₂ : Submodule ℂ H₂) [CompleteSpace K₂],
    (hK₂ : ∀ a : A, ∀ x ∈ K₂, π₂ a x ∈ K₂) → K₂ ≠ ⊥ → ¬ RepDisjoint π₁ (subRep π₂ hK₂))

theorem RepQuasiEquiv.symm {A H₁ H₂ : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    (h : RepQuasiEquiv π₁ π₂) : RepQuasiEquiv π₂ π₁ :=
  ⟨fun K₂ _ hK₂ hne hdisj => h.2 K₂ hK₂ hne hdisj.symm,
    fun K₁ _ hK₁ hne hdisj => h.1 K₁ hK₁ hne hdisj.symm⟩

private theorem RepUnitaryEquiv.not_disjoint_subrep_left {A H₁ H₂ : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    (h : RepUnitaryEquiv π₁ π₂) {K₁ : Submodule ℂ H₁} [CompleteSpace K₁]
    (hK₁ : ∀ a : A, ∀ x ∈ K₁, π₁ a x ∈ K₁) (hne : K₁ ≠ ⊥) :
    ¬ RepDisjoint (subRep π₁ hK₁) π₂ := by
  rcases h with ⟨U, hU⟩
  intro hdisj
  let T : K₁ →L[ℂ] H₂ := (U : H₁ →L[ℂ] H₂).comp K₁.subtypeL
  have hT : ∀ a : A, T ∘L subRep π₁ hK₁ a = π₂ a ∘L T := fun a => by
    ext ⟨x, hx⟩
    exact DFunLike.congr_fun (hU a) x
  have hT0 : T = 0 := hdisj T hT
  obtain ⟨x, hxK₁, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hUx : U x = 0 := by simpa [T] using DFunLike.congr_fun hT0 ⟨x, hxK₁⟩
  exact hx0 (U.injective (by simpa using hUx))

/-- Unitarily equivalent $*$-representations are quasi-equivalent. -/
theorem RepUnitaryEquiv.repQuasiEquiv {A H₁ H₂ : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    (h : RepUnitaryEquiv π₁ π₂) : RepQuasiEquiv π₁ π₂ :=
  ⟨fun _ _ hK₁ hne => h.not_disjoint_subrep_left hK₁ hne,
    fun _ _ hK₂ hne hdisj => h.symm.not_disjoint_subrep_left hK₂ hne hdisj.symm⟩

private theorem repUnitaryEquiv_subRep_top {A H₁ : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [CompleteSpace ↥(⊤ : Submodule ℂ H₁)]
    (ρ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) :
    RepUnitaryEquiv ρ (subRep ρ fun _ _ _ => Submodule.mem_top) := by
  let U : H₁ ≃ₗᵢ[ℂ] (⊤ : Submodule ℂ H₁) :=
    { toFun x := ⟨x, Submodule.mem_top⟩
      invFun y := y.1
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      norm_map' _ := rfl }
  exact ⟨U, fun _ => rfl⟩

/-- Quasi-equivalent representations on nontrivial spaces cannot be disjoint. -/
theorem RepQuasiEquiv.not_repDisjoint {A H₁ H₂ : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [Nontrivial H₁]
    {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    (hq : RepQuasiEquiv π₁ π₂) : ¬ RepDisjoint π₁ π₂ := by
  intro hdisj
  have htop_cl : IsClosed ((⊤ : Submodule ℂ H₁) : Set H₁) := by
    rw [Submodule.top_coe]; exact isClosed_univ
  have : CompleteSpace ↥(⊤ : Submodule ℂ H₁) := htop_cl.completeSpace_coe
  have htop_ne : (⊤ : Submodule ℂ H₁) ≠ ⊥ := top_ne_bot
  exact hq.1 ⊤ (fun _ _ _ => Submodule.mem_top) htop_ne
    (hdisj.of_unitaryEquiv_left (repUnitaryEquiv_subRep_top π₁).symm)

theorem RepQuasiEquiv.of_unitaryEquiv_left {A H₁ H₂ H₃ : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    {π₃ : A →⋆ₐ[ℂ] (H₃ →L[ℂ] H₃)}
    (h₁₂ : RepUnitaryEquiv π₁ π₂) (h₂₃ : RepQuasiEquiv π₂ π₃) :
    RepQuasiEquiv π₁ π₃ := by
  rcases h₁₂ with ⟨U, hU⟩
  refine ⟨fun K₁ _ hK₁ hne => ?_, fun K₃ _ hK₃ hne hdisj => ?_⟩
  · let K₂ : Submodule ℂ H₂ := K₁.map U.toLinearEquiv.toLinearMap
    have hK₁_cl : IsClosed (K₁ : Set H₁) :=
      (completeSpace_coe_iff_isComplete.mp ‹CompleteSpace ↥K₁›).isClosed
    have hK₂_cl : IsClosed (K₂ : Set H₂) := by
      have heq : (K₂ : Set H₂) = U.symm ⁻¹' (K₁ : Set H₁) := by
        ext y
        simp only [SetLike.mem_coe, Submodule.mem_map, Set.mem_preimage, K₂]
        exact ⟨fun ⟨x, hx, heq⟩ => by
            change U x = y at heq; rw [← heq, U.symm_apply_apply]; exact hx,
          fun hy => ⟨U.symm y, hy, U.apply_symm_apply y⟩⟩
      rw [heq]; exact hK₁_cl.preimage U.symm.continuous
    have : CompleteSpace K₂ := hK₂_cl.completeSpace_coe
    have hK₂ : ∀ a : A, ∀ y ∈ K₂, π₂ a y ∈ K₂ := by
      intro a y hy
      rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
      change π₂ a (U x) ∈ K₂
      have hUx : U (π₁ a x) = π₂ a (U x) := by
        simpa using DFunLike.congr_fun (hU a) x
      rw [← hUx]
      exact Submodule.mem_map.mpr ⟨π₁ a x, hK₁ a x hx, rfl⟩
    have hK₂_ne : K₂ ≠ ⊥ := by
      intro hbot
      obtain ⟨x, hxK₁, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hUx0 : U x = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.mem_map.mpr ⟨x, hxK₁, rfl⟩)
      exact hx0 (U.injective (by simpa using hUx0))
    let V : K₁ ≃ₗᵢ[ℂ] K₂ :=
      { toFun x := ⟨U x.1, Submodule.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
        invFun y := ⟨U.symm y.1, by
          rcases Submodule.mem_map.mp y.2 with ⟨x, hx, hxy⟩
          change U x = y.1 at hxy; rw [← hxy, U.symm_apply_apply]; exact hx⟩
        left_inv x := Subtype.ext (U.symm_apply_apply x.1)
        right_inv y := Subtype.ext (U.apply_symm_apply y.1)
        map_add' _ _ := Subtype.ext (U.map_add _ _)
        map_smul' _ _ := Subtype.ext (U.map_smul _ _)
        norm_map' x := U.norm_map x.1 }
    have hsub_eq : RepUnitaryEquiv (subRep π₁ hK₁) (subRep π₂ hK₂) := by
      refine ⟨V, fun a => ContinuousLinearMap.ext fun ⟨x, hx⟩ => Subtype.ext ?_⟩
      change U ((π₁ a) x) = (π₂ a) (U x)
      simpa using DFunLike.congr_fun (hU a) x
    exact fun hdisj => h₂₃.1 K₂ hK₂ hK₂_ne (hdisj.of_unitaryEquiv_left hsub_eq.symm)
  · exact h₂₃.2 K₃ hK₃ hne (hdisj.of_unitaryEquiv_left (RepUnitaryEquiv.symm ⟨U, hU⟩))

theorem RepQuasiEquiv.of_unitaryEquiv_right {A H₁ H₂ H₃ : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {π₂ : A →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)}
    {π₃ : A →⋆ₐ[ℂ] (H₃ →L[ℂ] H₃)}
    (h₂₃ : RepUnitaryEquiv π₂ π₃) (h₁₂ : RepQuasiEquiv π₁ π₂) :
    RepQuasiEquiv π₁ π₃ :=
  (h₁₂.symm.of_unitaryEquiv_left h₂₃.symm).symm

/-- Quasi-equivalence of states $\varphi_1, \varphi_2 \in \mathcal{S}(A)$ via their GNS
representations. -/
def StateQuasiEquiv {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ₁ φ₂ : WeakDual ℂ A) (hφ₁ : φ₁ ∈ TauCeti.stateSpace A)
    (hφ₂ : φ₂ ∈ TauCeti.stateSpace A) : Prop :=
  RepQuasiEquiv (TauCeti.stateToPositiveLinearMap φ₁ hφ₁).gnsStarAlgHom
    (TauCeti.stateToPositiveLinearMap φ₂ hφ₂).gnsStarAlgHom

/-- Disjointness of states $\varphi_1, \varphi_2 \in \mathcal{S}(A)$ via their GNS
representations. -/
def StateDisjoint {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ₁ φ₂ : WeakDual ℂ A) (hφ₁ : φ₁ ∈ TauCeti.stateSpace A)
    (hφ₂ : φ₂ ∈ TauCeti.stateSpace A) : Prop :=
  RepDisjoint (TauCeti.stateToPositiveLinearMap φ₁ hφ₁).gnsStarAlgHom
    (TauCeti.stateToPositiveLinearMap φ₂ hφ₂).gnsStarAlgHom

end RepresentationEquivalence

section KakutaniVonNeumann

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem gns_repUnitaryEquiv_of_eq {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {f₁ f₂ : A →ₚ[ℂ] ℂ} (h : f₁ = f₂) :
    RepUnitaryEquiv f₁.gnsStarAlgHom f₂.gnsStarAlgHom := by
  subst h; exact RepUnitaryEquiv.refl _

private theorem productFunctional_gns_unitaryEquiv_sectorRep (R : RecordSeq H) :
    RepUnitaryEquiv (productFunctional R).gnsStarAlgHom (sectorRep R) :=
  ⟨productFunctional_gnsEquiv R, fun A => ContinuousLinearMap.ext fun v =>
    productFunctional_gnsEquiv_intertwines R A v⟩

omit [CompleteSpace H] in
private theorem productFunctional_stateToPositiveLinearMap_eq (R : RecordSeq H) :
    TauCeti.stateToPositiveLinearMap (productState R) (productState_mem_stateSpace R) =
      productFunctional R :=
  PositiveLinearMap.ext fun A => by
    rw [TauCeti.stateToPositiveLinearMap_apply, productState_apply]

/-- Register-wise phase shifts $R \mapsto R^\theta$ induce unitarily equivalent sector
representations. -/
theorem sectorRep_unitaryEquiv_phaseShift (R : RecordSeq H) (θ : ℕ → ℝ) :
    RepUnitaryEquiv (sectorRep R) (sectorRep (R.phaseShift θ)) :=
  (productFunctional_gns_unitaryEquiv_sectorRep R).symm.trans
    ((gns_repUnitaryEquiv_of_eq (productFunctional_phaseShift R θ).symm).trans
      (productFunctional_gns_unitaryEquiv_sectorRep (R.phaseShift θ)))

/-- Strongly equivalent record sequences have unitarily equivalent sector representations. -/
theorem sectorRep_unitaryEquiv_of_strongEquiv {R R' : RecordSeq H} (h : StrongEquiv R R') :
    RepUnitaryEquiv (sectorRep R) (sectorRep R') := by
  have heq : sectorSubspace R = sectorSubspace R' := sectorSubspace_eq_of_strongEquiv h
  let U : sectorSubspace R ≃ₗᵢ[ℂ] sectorSubspace R' :=
    { toFun x := ⟨x.1, heq ▸ x.2⟩
      invFun y := ⟨y.1, heq.symm ▸ y.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      norm_map' _ := rfl }
  refine ⟨U, fun A => ContinuousLinearMap.ext fun x => Subtype.ext ?_⟩
  change ((sectorRep R A x : InfiniteTensorSpace H)) =
    ((sectorRep R' A (U x) : InfiniteTensorSpace H))
  rw [coe_sectorRep_apply, coe_sectorRep_apply]; rfl

/-- Weakly equivalent record sequences have unitarily equivalent sector representations. -/
theorem sectorRep_unitaryEquiv_of_weakEquiv {R R' : RecordSeq H} (h : WeakEquiv R R') :
    RepUnitaryEquiv (sectorRep R) (sectorRep R') := by
  rcases (weakEquiv_iff_exists_phaseShift_strongEquiv R R').mp h with ⟨θ, hθ⟩
  exact (sectorRep_unitaryEquiv_phaseShift R θ).trans (sectorRep_unitaryEquiv_of_strongEquiv hθ)

/-- Weakly equivalent record sequences have quasi-equivalent sector representations. -/
theorem sectorRep_quasiEquiv_of_weakEquiv {R R' : RecordSeq H} (h : WeakEquiv R R') :
    RepQuasiEquiv (sectorRep R) (sectorRep R') :=
  (sectorRep_unitaryEquiv_of_weakEquiv h).repQuasiEquiv

/-- Weakly equivalent record sequences induce unitarily equivalent GNS representations of their
product functionals on $\mathfrak{A}$. -/
theorem productFunctional_gns_unitaryEquiv_of_weakEquiv {R R' : RecordSeq H}
    (h : WeakEquiv R R') :
    RepUnitaryEquiv (productFunctional R).gnsStarAlgHom (productFunctional R').gnsStarAlgHom :=
  (productFunctional_gns_unitaryEquiv_sectorRep R).trans
    ((sectorRep_unitaryEquiv_of_weakEquiv h).trans
      (productFunctional_gns_unitaryEquiv_sectorRep R').symm)

/-- Weakly equivalent record sequences induce quasi-equivalent product states on $\mathfrak{A}$. -/
theorem productState_quasiEquiv_of_weakEquiv {R R' : RecordSeq H} (h : WeakEquiv R R') :
    StateQuasiEquiv (productState R) (productState R')
      (productState_mem_stateSpace R) (productState_mem_stateSpace R') :=
  ((gns_repUnitaryEquiv_of_eq (productFunctional_stateToPositiveLinearMap_eq R)).trans
    ((productFunctional_gns_unitaryEquiv_of_weakEquiv h).trans
      (gns_repUnitaryEquiv_of_eq
        (productFunctional_stateToPositiveLinearMap_eq R').symm))).repQuasiEquiv

omit [CompleteSpace H] in
private theorem tendsto_prefixRankOneProd_zero_of_not_weakEquiv {R R' : RecordSeq H}
    (h : ¬ WeakEquiv R R') (Ψ : sectorSubspace R') :
    Tendsto (fun N => prefixRankOneProd R N (Ψ : InfiniteTensorSpace H)) atTop (𝓝 0) := by
  let S₀ : Submodule ℂ (InfiniteTensorSpace H) :=
    Submodule.span ℂ {Φ | ∃ S, StrongEquiv S R' ∧ infiniteProductVec S = Φ}
  have htend_span : ∀ x ∈ S₀,
      Tendsto (fun N => prefixRankOneProd R N x) atTop (𝓝 0) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ hmem =>
      rcases hmem with ⟨S, hS, rfl⟩
      have hnRS : ¬ WeakEquiv R S := fun hRS => h (weakEquiv_trans hRS hS.weakEquiv)
      have hb_nn : ∀ m, 0 ≤ 1 - ‖⟪R.vec m, S.vec m⟫‖ :=
        fun m => sub_nonneg.mpr (pureFidelity_le_one (R.norm_vec m) (S.norm_vec m))
      have hsum_top : Tendsto
          (fun N : ℕ => ∑ m ∈ Finset.range N, (1 - ‖⟪R.vec m, S.vec m⟫‖)) atTop atTop :=
        (not_summable_iff_tendsto_nat_atTop_of_nonneg hb_nn).mp hnRS
      have hexp_zero : Tendsto
          (fun N : ℕ => Real.exp (-∑ m ∈ Finset.range N, (1 - ‖⟪R.vec m, S.vec m⟫‖)))
          atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum_top)
      have hprod_zero : Tendsto (partialOverlapProd R S) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_zero
          (partialOverlapProd_nonneg R S) (partialOverlapProd_le_exp_neg_sum R S)
      have hnorm : Tendsto (fun N => ‖prefixRankOneProd R N (infiniteProductVec S)‖)
          atTop (𝓝 0) := by
        simpa [norm_prefixRankOneProd_infiniteProductVec] using hprod_zero
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    | zero => simp
    | add x y _ _ hx hy => simpa [map_add] using hx.add hy
    | smul z x _ hx => simpa [map_smul] using hx.const_smul z
  rw [Metric.tendsto_atTop]; intro ε hε
  have hcl : (Ψ : InfiniteTensorSpace H) ∈ closure (S₀ : Set (InfiniteTensorSpace H)) := by
    let vΨ : InfiniteTensorSpace H := Ψ
    have hmem : vΨ ∈ sectorSubspace R' := Ψ.2
    rwa [sectorSubspace_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hmem
  rcases Metric.mem_closure_iff.mp hcl (ε / 2) (by positivity) with ⟨y, hyS, hΨy⟩
  rcases Metric.tendsto_atTop.mp (htend_span y hyS) (ε / 2) (by positivity) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  simp only [dist_zero_right] at hN₀
  rw [dist_zero_right]
  rw [dist_eq_norm] at hΨy
  have h1 : ‖prefixRankOneProd R N ((Ψ : InfiniteTensorSpace H) - y)‖ < ε / 2 := by
    refine lt_of_le_of_lt ((prefixRankOneProd R N).le_opNorm _) ?_
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left (norm_nonneg _) (norm_prefixRankOneProd_le_one R N)) hΨy
  have h2 : ‖prefixRankOneProd R N y‖ < ε / 2 := hN₀ N hN
  calc
    ‖prefixRankOneProd R N (Ψ : InfiniteTensorSpace H)‖
      = ‖prefixRankOneProd R N ((Ψ : InfiniteTensorSpace H) - y) + prefixRankOneProd R N y‖ := by
        rw [← map_add, sub_add_cancel]
    _ ≤ ‖prefixRankOneProd R N ((Ψ : InfiniteTensorSpace H) - y)‖ +
          ‖prefixRankOneProd R N y‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Weakly inequivalent record sequences yield disjoint sector representations on $\mathfrak{A}$. -/
theorem disjoint_sectorRep_of_not_weakEquiv {R R' : RecordSeq H} (h : ¬ WeakEquiv R R') :
    RepDisjoint (sectorRep R) (sectorRep R') := by
  intro T hT
  let A : ℕ → quasiLocalAlgebra H :=
    fun N => ⟨prefixRankOneProd R N, prefixRankOneProd_mem_quasiLocalAlgebra R N⟩
  have hT_const : ∀ N, T (sectorVec R) = sectorRep R' (A N) (T (sectorVec R)) := fun N => by
    have hA_fix : sectorRep R (A N) (sectorVec R) = sectorVec R := by
      apply Subtype.ext
      rw [coe_sectorRep_apply, coe_sectorVec, prefixRankOneProd_infiniteProductVec_self]
    calc
      T (sectorVec R) = T (sectorRep R (A N) (sectorVec R)) := by rw [hA_fix]
      _ = sectorRep R' (A N) (T (sectorVec R)) := by
        simpa using DFunLike.congr_fun (hT (A N)) (sectorVec R)
  have htend_coe :
      Tendsto (fun N => (sectorRep R' (A N) (T (sectorVec R)) : InfiniteTensorSpace H))
        atTop (𝓝 0) := by
    simpa [coe_sectorRep_apply] using
      tendsto_prefixRankOneProd_zero_of_not_weakEquiv h (T (sectorVec R))
  have htend : Tendsto (fun N => sectorRep R' (A N) (T (sectorVec R))) atTop (𝓝 0) := by
    have h0 :
        (0 : InfiniteTensorSpace H) = ((0 : sectorSubspace R') : InfiniteTensorSpace H) := rfl
    exact tendsto_subtype_rng.mpr (h0 ▸ htend_coe)
  have hTvec0 : T (sectorVec R) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr (fun N => hT_const N)) htend
  refine ContinuousLinearMap.ext fun Φ => ?_
  exact (sectorRep_denseRange_sectorVec R).induction_on Φ
    (isClosed_eq T.continuous continuous_const) fun B => by
      have hB := DFunLike.congr_fun (hT B) (sectorVec R)
      change T (sectorRep R B (sectorVec R)) = sectorRep R' B (T (sectorVec R)) at hB
      rw [hB, hTvec0, map_zero]; rfl

/-- Weakly inequivalent record sequences induce disjoint GNS representations of their product
functionals on $\mathfrak{A}$. -/
theorem disjoint_productFunctional_gns_of_not_weakEquiv {R R' : RecordSeq H}
    (h : ¬ WeakEquiv R R') :
    RepDisjoint (productFunctional R).gnsStarAlgHom (productFunctional R').gnsStarAlgHom :=
  ((disjoint_sectorRep_of_not_weakEquiv h).of_unitaryEquiv_left
    (productFunctional_gns_unitaryEquiv_sectorRep R)).of_unitaryEquiv_right
    (productFunctional_gns_unitaryEquiv_sectorRep R').symm

/-- Weakly inequivalent record sequences induce disjoint product states on $\mathfrak{A}$. -/
theorem productState_disjoint_of_not_weakEquiv {R R' : RecordSeq H} (h : ¬ WeakEquiv R R') :
    StateDisjoint (productState R) (productState R')
      (productState_mem_stateSpace R) (productState_mem_stateSpace R') :=
  ((disjoint_productFunctional_gns_of_not_weakEquiv h).of_unitaryEquiv_left
    (gns_repUnitaryEquiv_of_eq
      (productFunctional_stateToPositiveLinearMap_eq R))).of_unitaryEquiv_right
    (gns_repUnitaryEquiv_of_eq (productFunctional_stateToPositiveLinearMap_eq R')).symm

/-- First half of the Kakutani--von Neumann dichotomy: if $R \sim_w R'$,
then $\prod_m |\langle r_m, r'_m\rangle|$ converges with a strictly positive limit if and only if
$\langle r_m, r'_m\rangle \neq 0$ for every $m$, per-register phases $\theta$ can be chosen so that
$R^{\theta} \sim R'$ and $\mathcal{H}_{R^{\theta}} = \mathcal{H}_{R'}$, and the induced pure
product states on the quasi-local $C^*$-algebra $\mathfrak{A}$ are unitarily equivalent and hence
quasi-equivalent. -/
theorem kakutani_vonNeumann_equiv {R R' : RecordSeq H} (h : WeakEquiv R R') :
    Tendsto (partialOverlapProd R R') atTop (𝓝 (infiniteOverlapProd R R')) ∧
      (0 < infiniteOverlapProd R R' ↔ ∀ m, ⟪R.vec m, R'.vec m⟫ ≠ 0) ∧
      (∃ θ : ℕ → ℝ, StrongEquiv (R.phaseShift θ) R' ∧
        sectorSubspace (R.phaseShift θ) = sectorSubspace R') ∧
      RepUnitaryEquiv (productFunctional R).gnsStarAlgHom (productFunctional R').gnsStarAlgHom ∧
      StateQuasiEquiv (productState R) (productState R')
        (productState_mem_stateSpace R) (productState_mem_stateSpace R') := by
  refine ⟨tendsto_partialOverlapProd R R', ?_, ?_,
    productFunctional_gns_unitaryEquiv_of_weakEquiv h,
    productState_quasiEquiv_of_weakEquiv h⟩
  · refine ⟨fun hpos m hzero => ?_, fun hne => ?_⟩
    · have hle := infiniteOverlapProd_le_partialOverlapProd R R' (m + 1)
      have hprod_zero : partialOverlapProd R R' (m + 1) = 0 := by
        change ∏ k ∈ Finset.range (m + 1), ‖⟪R.vec k, R'.vec k⟫‖ = 0
        exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self m)) (by simp [hzero])
      linarith
    · let b : ℕ → ℝ := fun m => 1 - ‖⟪R.vec m, R'.vec m⟫‖
      have hb_nn : ∀ m, 0 ≤ b m :=
        fun m => sub_nonneg.mpr (pureFidelity_le_one (R.norm_vec m) (R'.norm_vec m))
      have hev : ∀ᶠ m in atTop, b m < 1 / 2 :=
        h.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      rcases Filter.eventually_atTop.mp hev with ⟨M, hM⟩
      have hprod_M_pos : 0 < partialOverlapProd R R' M :=
        Finset.prod_pos fun m _ => norm_pos_iff.mpr (hne m)
      let c₀ : ℝ := partialOverlapProd R R' M * Real.exp (-2 * ∑' m, b m)
      have hc₀_pos : 0 < c₀ := mul_pos hprod_M_pos (Real.exp_pos _)
      refine lt_of_lt_of_le hc₀_pos (le_ciInf fun N => ?_)
      let K := max N M
      have hsplit : partialOverlapProd R R' K =
          partialOverlapProd R R' M * ∏ m ∈ Finset.Ico M K, ‖⟪R.vec m, R'.vec m⟫‖ := by
        change (∏ k ∈ Finset.range K, ‖⟪R.vec k, R'.vec k⟫‖) =
          (∏ k ∈ Finset.range M, ‖⟪R.vec k, R'.vec k⟫‖) *
            ∏ k ∈ Finset.Ico M K, ‖⟪R.vec k, R'.vec k⟫‖
        rw [← Finset.prod_range_mul_prod_Ico _ (le_max_right N M)]
      have htail : Real.exp (-2 * ∑' m, b m) ≤
          ∏ m ∈ Finset.Ico M K, ‖⟪R.vec m, R'.vec m⟫‖ := by
        have hsum_le : ∑ m ∈ Finset.Ico M K, (2 * b m) ≤ 2 * ∑' m, b m := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (h.sum_le_tsum (Finset.Ico M K) (fun m _ => hb_nn m))
            (by norm_num)
        calc
          Real.exp (-2 * ∑' m, b m)
            ≤ Real.exp (-∑ m ∈ Finset.Ico M K, (2 * b m)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = ∏ m ∈ Finset.Ico M K, Real.exp (-2 * b m) := by
              rw [← Finset.sum_neg_distrib, Real.exp_sum]
              exact Finset.prod_congr rfl fun m _ => by ring_nf
          _ ≤ ∏ m ∈ Finset.Ico M K, ‖⟪R.vec m, R'.vec m⟫‖ := by
              refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun m hm => ?_
              have hexp := exp_neg_two_mul_le_one_sub (hb_nn m)
                (hM m (Finset.mem_Ico.mp hm).1).le
              dsimp [b] at hexp; linarith
      calc
        c₀ ≤ partialOverlapProd R R' M * ∏ m ∈ Finset.Ico M K, ‖⟪R.vec m, R'.vec m⟫‖ :=
          mul_le_mul_of_nonneg_left htail hprod_M_pos.le
        _ = partialOverlapProd R R' K := hsplit.symm
        _ ≤ partialOverlapProd R R' N := partialOverlapProd_antitone R R' (le_max_left N M)
  · rcases (weakEquiv_iff_exists_phaseShift_strongEquiv R R').mp h with ⟨θ, hθ⟩
    exact ⟨θ, hθ, sectorSubspace_eq_of_strongEquiv hθ⟩

/-- Second half of the Kakutani--von Neumann dichotomy: if
$R \not\sim_w R'$, then $\prod_m |\langle r_m, r'_m\rangle| = 0$, the sectors
$\mathcal{H}_{R^{\theta}}$ and $\mathcal{H}_{(R')^{\theta'}}$ are orthogonal for every choice of
per-register phases, the induced product states on $\mathfrak{A}$ are disjoint, and no quasi-local
observable $A \in \mathfrak{A}$ connects $\mathcal{H}_R$ and $\mathcal{H}_{R'}$. -/
theorem kakutani_vonNeumann_not_equiv {R R' : RecordSeq H} (h : ¬ WeakEquiv R R') :
    infiniteOverlapProd R R' = 0 ∧
      Tendsto (partialOverlapProd R R') atTop (𝓝 0) ∧
      (∀ (θ θ' : ℕ → ℝ) ⦃Φ Ψ : InfiniteTensorSpace H⦄,
        Φ ∈ sectorSubspace (R.phaseShift θ) →
        Ψ ∈ sectorSubspace (R'.phaseShift θ') → ⟪Φ, Ψ⟫ = 0) ∧
      StateDisjoint (productState R) (productState R')
        (productState_mem_stateSpace R) (productState_mem_stateSpace R') ∧
      (∀ ⦃A : InfiniteTensorSpace H →L[ℂ] InfiniteTensorSpace H⦄,
        A ∈ quasiLocalAlgebra H →
        ∀ ⦃Φ Ψ : InfiniteTensorSpace H⦄,
          Φ ∈ sectorSubspace R → Ψ ∈ sectorSubspace R' → ⟪Φ, A Ψ⟫ = 0) := by
  have hb_nn : ∀ m, 0 ≤ 1 - ‖⟪R.vec m, R'.vec m⟫‖ :=
    fun m => sub_nonneg.mpr (pureFidelity_le_one (R.norm_vec m) (R'.norm_vec m))
  have hsum_top : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, (1 - ‖⟪R.vec m, R'.vec m⟫‖))
      atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hb_nn).mp h
  have hexp_zero : Tendsto
      (fun N : ℕ => Real.exp (-∑ m ∈ Finset.range N, (1 - ‖⟪R.vec m, R'.vec m⟫‖)))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum_top)
  have hprod_zero : Tendsto (partialOverlapProd R R') atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_zero
      (partialOverlapProd_nonneg R R') (partialOverlapProd_le_exp_neg_sum R R')
  have hinf_zero : infiniteOverlapProd R R' = 0 :=
    tendsto_nhds_unique (tendsto_partialOverlapProd R R') hprod_zero
  refine ⟨hinf_zero, hprod_zero,
    fun θ θ' _ _ hΦ hΨ => sectorSubspace_orthogonal_of_not_weakEquiv h θ θ' hΦ hΨ,
    productState_disjoint_of_not_weakEquiv h,
    fun _ hA _ _ hΦ hΨ => superselection_of_not_weakEquiv h hA hΦ hΨ⟩

/-- Combined mutually-exclusive form of the Kakutani--von Neumann dichotomy:
quasi-equivalence and disjointness of the induced product states cannot hold simultaneously, and
for any $R, R'$ exactly one of the two alternatives holds. -/
theorem kakutani_vonNeumann_dichotomy (R R' : RecordSeq H) :
    ¬ (StateQuasiEquiv (productState R) (productState R')
          (productState_mem_stateSpace R) (productState_mem_stateSpace R') ∧
        StateDisjoint (productState R) (productState R')
          (productState_mem_stateSpace R) (productState_mem_stateSpace R')) ∧
      ((WeakEquiv R R' ∧ StateQuasiEquiv (productState R) (productState R')
          (productState_mem_stateSpace R) (productState_mem_stateSpace R')) ∨
        (¬ WeakEquiv R R' ∧ StateDisjoint (productState R) (productState R')
          (productState_mem_stateSpace R) (productState_mem_stateSpace R'))) := by
  have hnt : Nontrivial
      (TauCeti.stateToPositiveLinearMap (productState R) (productState_mem_stateSpace R)).GNS := by
    let ω := TauCeti.stateToPositiveLinearMap (productState R) (productState_mem_stateSpace R)
    have hω1 : ω 1 = 1 := by
      rw [TauCeti.stateToPositiveLinearMap_apply, productState_apply, productFunctional_apply_one]
    have hnorm := ω.norm_gnsVector hω1
    exact ⟨ω.gnsVector, 0, fun h0 => by rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm⟩
  refine ⟨fun ⟨hq, hd⟩ => hq.not_repDisjoint hd, ?_⟩
  by_cases hw : WeakEquiv R R'
  · exact Or.inl ⟨hw, productState_quasiEquiv_of_weakEquiv hw⟩
  · exact Or.inr ⟨hw, productState_disjoint_of_not_weakEquiv hw⟩

end KakutaniVonNeumann
end Papers.arxiv_2609_37375
