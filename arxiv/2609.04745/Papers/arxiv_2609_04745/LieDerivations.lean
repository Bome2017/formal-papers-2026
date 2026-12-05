module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thao Nhi Nguyen Huynh, Viet Khanh Huynh,
   "Lie Ideals and Lie Derivations of the Algebraic Toeplitz Algebra", arXiv:2609.04745,
   https://arxiv.org/abs/2609.04745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04745.FinitaryLieIdeals
public import Papers.arxiv_2609_04745.AssocDerivations
public import PaperLib.Algebra.LeavittPathAlgebra.Grading
public import TauCeti.LinearAlgebra.Graded.LinearMap

import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Tactic.Abel

/-!
# Lie Derivations of the Algebraic Toeplitz Algebra and Homogeneous Derivations

This module completes Section 5 of `arXiv:2609.04745`, proving the classification of all `K`-Lie
derivations of `ToeplitzAlgebra K` over a field (`thm:lie-derivations-toeplitz`) and the
classification of homogeneous associative and Lie derivations of any integer degree
(`cor:homogeneous-derivations`), under standard Lean axioms.

1. **Associative-to-Lie embedding and central Lie derivations**: embeds
   `TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K)` into
   `LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K)` via `assocDerivToLieDeriv`, defines
   `innerLieDeriv`, `partialLieDeriv`, and `centralLieDeriv` (`C_λ(x) = λ(ρ(x))1`), together with
   their `K`-linear constructors.
2. **Lie derivations of `T⁻` (`thm:lie-derivations-toeplitz`)**: proves existence
   (`lieDerivation_decomp`), uniqueness (`lieDerivation_decomp_unique`), the internal
   three-summand direct sum (`isInternal_lieDerivSummand`), and the explicit `K`-linear
   equivalence `lieDerivationEquiv`.
3. **Homogeneous derivations (`cor:homogeneous-derivations`)**: introduces the Laurent coefficient
   functionals `coeffFunctional`, verifies homogeneity degrees of `ad a`, `∂_{t^m}`, and
   `C_{ε_n}` with respect to `TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex`, and
   characterizes all degree-`d` homogeneous associative and Lie derivations over a field.

## Main declarations

* `assocDerivToLieDeriv`, `innerLieDeriv`, `innerLieDerivLinear`, `partialLieDeriv`,
  `partialLieDerivLinear`, `centralLieDeriv`, `centralLieDerivLinear`: Lie derivations of `T_K^-`.
* `lieDerivation_decomp`, `lieDerivation_decomp_unique`, `LieDerivSummand`, `lieDerivSummand`,
  `isInternal_lieDerivSummand`, `lieDerivationEquiv`: `thm:lie-derivations-toeplitz`.
* `coeffFunctional`, `isHomogeneous_innerAssocDeriv`, `isHomogeneous_partialDeriv_T`,
  `isHomogeneous_centralLieDeriv_coeffFunctional`, `homogeneous_assocDeriv_iff`,
  `homogeneous_lieDeriv_iff`: `cor:homogeneous-derivations`.

## Source correspondence

Corresponds to `Lie_ideals_of_Toeplitz_algebra.tex.tex`
(`arXiv:2609.04745`), Section 5, lines 615--626 and 704--928:
* Central Lie derivations `C_λ` (L620--624) — `centralLieDeriv`, `centralLieDerivLinear`.
* `thm:lie-derivations-toeplitz` (L706--813) — `lieDerivation_decomp`,
  `lieDerivation_decomp_unique`, `isInternal_lieDerivSummand`, `lieDerivationEquiv`.
* `cor:homogeneous-derivations` (L816--928) — `coeffFunctional`,
  `isHomogeneous_innerAssocDeriv`, `isHomogeneous_partialDeriv_T`,
  `isHomogeneous_centralLieDeriv_coeffFunctional`, `homogeneous_assocDeriv_iff`,
  `homogeneous_lieDeriv_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04745

open TauCeti LaurentPolynomial

universe u

/-! ### 1. Associative-to-Lie embedding, `innerLieDeriv`, `partialLieDeriv`, `centralLieDeriv` -/

section AssocAndCentral

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type u) [CommRing K]

/-- Every associative `K`-derivation of `ToeplitzAlgebra K` is a Lie derivation of
`ToeplitzAlgebra K` under the ring commutator bracket. -/
noncomputable def assocDerivToLieDeriv :
    TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K) →ₗ⁅K⁆
      LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K) where
  toFun D :=
    { toLinearMap := (D : Module.End K (ToeplitzAlgebra K))
      leibniz' := fun a b ↦ by
        simp only [Ring.lie_def, map_sub, derivationLieAlgebra.leibniz]
        abel }
  map_add' _ _ := LieDerivation.ext fun _ ↦ rfl
  map_smul' _ _ := LieDerivation.ext fun _ ↦ rfl
  map_lie' {D₁ D₂} := LieDerivation.ext fun x ↦ by
    change ((⁅D₁, D₂⁆ : TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K)) :
        Module.End K (ToeplitzAlgebra K)) x =
      (D₁ : Module.End K (ToeplitzAlgebra K)) ((D₂ : Module.End K (ToeplitzAlgebra K)) x) -
        (D₂ : Module.End K (ToeplitzAlgebra K)) ((D₁ : Module.End K (ToeplitzAlgebra K)) x)
    rw [LieSubalgebra.coe_bracket, Ring.lie_def, LinearMap.sub_apply,
      mul_apply_eq_comp, mul_apply_eq_comp]

@[simp] theorem assocDerivToLieDeriv_apply
    (D : TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K)) (x : ToeplitzAlgebra K) :
    assocDerivToLieDeriv K D x = (D : Module.End K (ToeplitzAlgebra K)) x := (rfl)

theorem assocDerivToLieDeriv_injective : Function.Injective (assocDerivToLieDeriv K) :=
  fun _ _ h ↦ derivationLieAlgebra.ext fun x ↦ by
    simpa only [assocDerivToLieDeriv_apply] using LieDerivation.congr_fun h x

/-- The inner Lie derivation `ad a : x ↦ ⁅a, x⁆` on `ToeplitzAlgebra K`. -/
noncomputable def innerLieDeriv (a : ToeplitzAlgebra K) :
    LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K) :=
  assocDerivToLieDeriv K (TauCeti.innerDerivation K a)

theorem innerLieDeriv_def (a : ToeplitzAlgebra K) :
    innerLieDeriv K a = assocDerivToLieDeriv K (TauCeti.innerDerivation K a) := by
  rw [innerLieDeriv]

@[simp] theorem innerLieDeriv_apply (a x : ToeplitzAlgebra K) :
    innerLieDeriv K a x = ⁅a, x⁆ := by
  rw [innerLieDeriv_def, assocDerivToLieDeriv_apply, TauCeti.coe_innerDerivation,
    LieAlgebra.ad_apply]

@[simp] theorem innerLieDeriv_zero : innerLieDeriv K 0 = 0 := by
  rw [innerLieDeriv_def, map_zero, map_zero]

@[simp] theorem innerLieDeriv_add (a b : ToeplitzAlgebra K) :
    innerLieDeriv K (a + b) = innerLieDeriv K a + innerLieDeriv K b := by
  rw [innerLieDeriv_def, innerLieDeriv_def, innerLieDeriv_def, map_add, map_add]

@[simp] theorem innerLieDeriv_smul (c : K) (a : ToeplitzAlgebra K) :
    innerLieDeriv K (c • a) = c • innerLieDeriv K a := by
  rw [innerLieDeriv_def, innerLieDeriv_def, map_smul, map_smul]

theorem innerLieDeriv_eq_zero_of_mem_center {a : ToeplitzAlgebra K}
    (ha : a ∈ centerLieIdeal K) : innerLieDeriv K a = 0 := by
  obtain ⟨c, rfl⟩ := (mem_centerLieIdeal_iff K).mp ha
  ext x
  rw [innerLieDeriv_apply, LieDerivation.zero_apply, smul_lie,
    LieRing.of_associative_ring_bracket, mul_one, one_mul, sub_self, smul_zero]

/-- The `K`-linear map `a ↦ innerLieDeriv K a`. -/
noncomputable def innerLieDerivLinear :
    ToeplitzAlgebra K →ₗ[K] LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K) where
  toFun := innerLieDeriv K
  map_add' := innerLieDeriv_add K
  map_smul' := innerLieDeriv_smul K

@[simp] theorem innerLieDerivLinear_apply (a : ToeplitzAlgebra K) :
    innerLieDerivLinear K a = innerLieDeriv K a := (rfl)

/-- The outer derivation `∂_r` viewed as a Lie derivation of `ToeplitzAlgebra K`. -/
noncomputable def partialLieDeriv (r : K[T;T⁻¹]) :
    LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K) :=
  assocDerivToLieDeriv K (partialDeriv K r)

theorem partialLieDeriv_def (r : K[T;T⁻¹]) :
    partialLieDeriv K r = assocDerivToLieDeriv K (partialDeriv K r) := by
  rw [partialLieDeriv]

@[simp] theorem partialLieDeriv_apply (r : K[T;T⁻¹]) (x : ToeplitzAlgebra K) :
    partialLieDeriv K r x = (partialDeriv K r : Module.End K (ToeplitzAlgebra K)) x := (rfl)

@[simp] theorem partialLieDeriv_zero : partialLieDeriv K 0 = 0 := by
  rw [partialLieDeriv_def, partialDeriv_zero, map_zero]

@[simp] theorem partialLieDeriv_add (r s : K[T;T⁻¹]) :
    partialLieDeriv K (r + s) = partialLieDeriv K r + partialLieDeriv K s := by
  rw [partialLieDeriv_def, partialLieDeriv_def, partialLieDeriv_def, partialDeriv_add, map_add]

@[simp] theorem partialLieDeriv_smul (c : K) (r : K[T;T⁻¹]) :
    partialLieDeriv K (c • r) = c • partialLieDeriv K r := by
  rw [partialLieDeriv_def, partialLieDeriv_def, partialDeriv_smul, map_smul]

theorem partialLieDeriv_YGen (r : K[T;T⁻¹]) :
    partialLieDeriv K r (YGen K) = tildeElement K r := by
  rw [partialLieDeriv_apply, partialDeriv_YGen]

theorem partialLieDeriv_XGen (r : K[T;T⁻¹]) :
    partialLieDeriv K r (XGen K) = -XGen K * tildeElement K r * XGen K := by
  rw [partialLieDeriv_apply, partialDeriv_XGen]

/-- The `K`-linear map `r ↦ partialLieDeriv K r`. -/
noncomputable def partialLieDerivLinear :
    K[T;T⁻¹] →ₗ[K] LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K) where
  toFun := partialLieDeriv K
  map_add' := partialLieDeriv_add K
  map_smul' := partialLieDeriv_smul K

@[simp] theorem partialLieDerivLinear_apply (r : K[T;T⁻¹]) :
    partialLieDerivLinear K r = partialLieDeriv K r := (rfl)

/-- The central Lie derivation `C_λ(x) = λ(ρ(x)) • 1` attached to a `K`-linear functional
`λ : K[T;T⁻¹] →ₗ[K] K`. -/
noncomputable def centralLieDeriv (lam : K[T;T⁻¹] →ₗ[K] K) :
    LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K) where
  toLinearMap :=
    { toFun := fun x ↦ lam (laurentHom K x) • (1 : ToeplitzAlgebra K)
      map_add' := fun x y ↦ by rw [map_add, map_add, add_smul]
      map_smul' := fun c x ↦ by
        rw [map_smul, map_smul, smul_eq_mul, mul_smul, RingHom.id_apply] }
  leibniz' := fun a b ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LieRing.of_associative_ring_bracket, map_sub,
      map_mul, mul_comm (laurentHom K a), sub_self, mul_smul_comm, smul_mul_assoc, mul_one,
      one_mul]

@[simp] theorem centralLieDeriv_apply (lam : K[T;T⁻¹] →ₗ[K] K) (x : ToeplitzAlgebra K) :
    centralLieDeriv K lam x = lam (laurentHom K x) • (1 : ToeplitzAlgebra K) := (rfl)

@[simp] theorem centralLieDeriv_zero : centralLieDeriv K 0 = 0 := by
  ext x; simp

@[simp] theorem centralLieDeriv_add (lam₁ lam₂ : K[T;T⁻¹] →ₗ[K] K) :
    centralLieDeriv K (lam₁ + lam₂) = centralLieDeriv K lam₁ + centralLieDeriv K lam₂ := by
  ext x; simp [add_smul]

@[simp] theorem centralLieDeriv_smul (c : K) (lam : K[T;T⁻¹] →ₗ[K] K) :
    centralLieDeriv K (c • lam) = c • centralLieDeriv K lam := by
  ext x; simp [smul_eq_mul, mul_smul]

/-- The `K`-linear map `λ ↦ centralLieDeriv K λ`. -/
noncomputable def centralLieDerivLinear :
    (K[T;T⁻¹] →ₗ[K] K) →ₗ[K] LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K) where
  toFun := centralLieDeriv K
  map_add' := centralLieDeriv_add K
  map_smul' := centralLieDeriv_smul K

@[simp] theorem centralLieDerivLinear_apply (lam : K[T;T⁻¹] →ₗ[K] K) :
    centralLieDerivLinear K lam = centralLieDeriv K lam := (rfl)

end AssocAndCentral

/-! ### 2. Classification of Lie derivations of `T_K^-` (`thm:lie-derivations-toeplitz`) -/

section LieDerivationsToeplitz

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type u) [Field K]

private theorem lieDeriv_mem_FLieIdeal
    (Δ : LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K))
    {f : ToeplitzAlgebra K} (hf : f ∈ FLieIdeal K) : Δ f ∈ FLieIdeal K := by
  rw [← derived_top_eq_FLieIdeal K, ← LieSubmodule.mem_toSubmodule,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hf
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact (FLieIdeal K).zero_mem)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact (FLieIdeal K).add_mem hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact (FLieIdeal K).smul_mem c hx) hf
  rintro _ ⟨x, _, y, _, rfl⟩
  rw [LieDerivation.apply_lie_eq_sub]
  have hmem : ∀ a b : ToeplitzAlgebra K, ⁅a, b⁆ ∈ FLieIdeal K := fun a b ↦ by
    rw [mem_FLieIdeal_iff, ← mem_ker_laurentHom_iff, LieRing.of_associative_ring_bracket,
      map_sub, map_mul, map_mul, mul_comm (laurentHom K a), sub_self]
  exact (FLieIdeal K).sub_mem (hmem x (Δ y)) (hmem y (Δ x))

private noncomputable def restrictToFLieIdeal
    (Δ : LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K)) :
    LieDerivation K ↥(FLieIdeal K) ↥(FLieIdeal K) where
  toLinearMap :=
    { toFun := fun f ↦ ⟨Δ f.1, lieDeriv_mem_FLieIdeal K Δ f.2⟩
      map_add' := fun f g ↦ Subtype.ext (map_add Δ f.1 g.1)
      map_smul' := fun c f ↦ Subtype.ext (map_smul Δ c f.1) }
  leibniz' := fun f g ↦ Subtype.ext (Δ.leibniz' f.1 g.1)

private theorem bracket_shiftRep_mem_range
    (Δ : LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K))
    (B : Matrix.RcfMatrix ℕ K)
    (hB : ∀ f : ↥(FLieIdeal K),
      shiftRep K (Δ f.1) = B * shiftRep K f.1 - shiftRep K f.1 * B)
    (u : ToeplitzAlgebra K) :
    ∃ v : ToeplitzAlgebra K,
      B * shiftRep K u - shiftRep K u * B = shiftRep K v := by
  have hcomm : ∀ f ∈ FSubmodule K,
      (B * shiftRep K u - shiftRep K u * B - shiftRep K (Δ u)) * shiftRep K f =
        shiftRep K f * (B * shiftRep K u - shiftRep K u * B - shiftRep K (Δ u)) := by
    intro f hf
    let f' : ↥(FLieIdeal K) := ⟨f, (mem_FLieIdeal_iff K).mpr hf⟩
    let uf : ↥(FLieIdeal K) := ⟨⁅u, f⁆, (FLieIdeal K).lie_mem f'.2⟩
    have h1 : shiftRep K (Δ ⁅u, f⁆) = ⁅B, ⁅shiftRep K u, shiftRep K f⁆⁆ := by
      have h := hB uf
      simpa only [uf, LieRing.of_associative_ring_bracket, map_sub, map_mul] using h
    have h2 : shiftRep K (Δ ⁅u, f⁆) =
        ⁅shiftRep K (Δ u), shiftRep K f⁆ + ⁅shiftRep K u, ⁅B, shiftRep K f⁆⁆ := by
      have hleib : Δ ⁅u, f⁆ = ⁅Δ u, f⁆ + ⁅u, Δ f⁆ := by
        rw [LieDerivation.apply_lie_eq_add, add_comm]
      have hf' := hB f'
      dsimp only [f'] at hf'
      rw [hleib, map_add, LieRing.of_associative_ring_bracket,
        LieRing.of_associative_ring_bracket, map_sub, map_sub, map_mul, map_mul, map_mul,
        map_mul, hf']
      simp only [LieRing.of_associative_ring_bracket]
    have hjac : ⁅B, ⁅shiftRep K u, shiftRep K f⁆⁆ =
        ⁅⁅B, shiftRep K u⁆, shiftRep K f⁆ + ⁅shiftRep K u, ⁅B, shiftRep K f⁆⁆ :=
      leibniz_lie B (shiftRep K u) (shiftRep K f)
    have hbr : ⁅⁅B, shiftRep K u⁆ - shiftRep K (Δ u), shiftRep K f⁆ = 0 := by
      rw [sub_lie]
      have hdiff : ⁅⁅B, shiftRep K u⁆, shiftRep K f⁆ = ⁅shiftRep K (Δ u), shiftRep K f⁆ := by
        have h12 := h1.symm.trans h2
        rw [hjac] at h12
        exact add_right_cancel h12
      rw [hdiff, sub_self]
    rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket] at hbr
    exact sub_eq_zero.mp hbr
  obtain ⟨c, hc⟩ := centralizer_FSubmodule_rcf K hcomm
  refine ⟨Δ u + c • (1 : ToeplitzAlgebra K), ?_⟩
  rw [map_add, map_smul, map_one, ← hc]
  abel

private noncomputable def assocDerivOfRcfMatrix
    (Δ : LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K))
    (B : Matrix.RcfMatrix ℕ K)
    (hB : ∀ f : ↥(FLieIdeal K),
      shiftRep K (Δ f.1) = B * shiftRep K f.1 - shiftRep K f.1 * B) :
    TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K) :=
  let f : ToeplitzAlgebra K → ToeplitzAlgebra K := fun u ↦
    Classical.choose (bracket_shiftRep_mem_range K Δ B hB u)
  have hf : ∀ u : ToeplitzAlgebra K,
      shiftRep K (f u) = B * shiftRep K u - shiftRep K u * B := fun u ↦
    (Classical.choose_spec (bracket_shiftRep_mem_range K Δ B hB u)).symm
  ⟨{ toFun := f
     map_add' := fun x y ↦ shiftRep_injective K <| by
       simp only [map_add, hf, mul_add, add_mul]; abel
     map_smul' := fun c x ↦ shiftRep_injective K <| by
       simp only [map_smul, hf, mul_smul_comm, smul_mul_assoc, smul_sub, RingHom.id_apply] },
   TauCeti.mem_derivationLieAlgebra.mpr fun x y ↦ shiftRep_injective K <| by
     simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, map_mul, hf (x * y), hf x, hf y]
     simp only [sub_mul, mul_sub, mul_assoc]
     abel⟩

private theorem assocDerivOfRcfMatrix_agree_F
    (Δ : LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K))
    (B : Matrix.RcfMatrix ℕ K)
    (hB : ∀ f : ↥(FLieIdeal K),
      shiftRep K (Δ f.1) = B * shiftRep K f.1 - shiftRep K f.1 * B)
    (f : ↥(FLieIdeal K)) :
    (assocDerivOfRcfMatrix K Δ B hB : Module.End K (ToeplitzAlgebra K)) f.1 = Δ f.1 := by
  refine shiftRep_injective K ?_
  have hf : shiftRep K
      ((assocDerivOfRcfMatrix K Δ B hB : Module.End K (ToeplitzAlgebra K)) f.1) =
      B * shiftRep K f.1 - shiftRep K f.1 * B :=
    (Classical.choose_spec (bracket_shiftRep_mem_range K Δ B hB f.1)).symm
  rw [hf, hB f]

/-- Every `K`-Lie derivation of `ToeplitzAlgebra K` decomposes as
`ad a + ∂_r + C_λ` (`thm:lie-derivations-toeplitz`). -/
theorem lieDerivation_decomp
    (Δ : LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K)) :
    ∃ (a : ToeplitzAlgebra K) (r : K[T;T⁻¹]) (lam : K[T;T⁻¹] →ₗ[K] K),
      Δ = innerLieDeriv K a + partialLieDeriv K r + centralLieDeriv K lam := by
  obtain ⟨B, hB, _⟩ := finitary_lie_derivation_eq_ad K (restrictToFLieIdeal K Δ)
  have hB' : ∀ f : ↥(FLieIdeal K),
      shiftRep K (Δ f.1) = B * shiftRep K f.1 - shiftRep K f.1 * B := hB
  let D_B := assocDerivOfRcfMatrix K Δ B hB'
  obtain ⟨a, r, hD_B⟩ := derivationLieAlgebra_decomp K D_B
  let Γ : LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K) :=
    Δ - assocDerivToLieDeriv K D_B
  have hΓ_F : ∀ f ∈ FSubmodule K, Γ f = 0 := fun f hf ↦ by
    dsimp only [Γ]
    rw [LieDerivation.sub_apply, assocDerivToLieDeriv_apply,
      assocDerivOfRcfMatrix_agree_F K Δ B hB' ⟨f, (mem_FLieIdeal_iff K).mpr hf⟩, sub_self]
  have hΓ_center : ∀ x : ToeplitzAlgebra K, ∃ c : K, Γ x = c • (1 : ToeplitzAlgebra K) := by
    intro x
    have hcomm : ∀ f ∈ FSubmodule K,
        shiftRep K (Γ x) * shiftRep K f = shiftRep K f * shiftRep K (Γ x) := by
      intro f hf
      have hxf : ⁅x, f⁆ ∈ FSubmodule K :=
        (mem_FLieIdeal_iff K).mp ((FLieIdeal K).lie_mem ((mem_FLieIdeal_iff K).mpr hf))
      have h0 : Γ ⁅x, f⁆ = 0 := hΓ_F _ hxf
      rw [LieDerivation.apply_lie_eq_sub, hΓ_F f hf, lie_zero, zero_sub, neg_eq_zero] at h0
      have hs := congrArg (shiftRep K) h0
      rw [LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul, map_zero] at hs
      exact (sub_eq_zero.mp hs).symm
    obtain ⟨c, hc⟩ := centralizer_FSubmodule_rcf K hcomm
    refine ⟨c, shiftRep_injective K ?_⟩
    simpa only [map_smul, map_one] using hc
  let φ : ToeplitzAlgebra K →ₗ[K] K :=
    { toFun := fun x ↦ (laurentHom K (Γ x)).coeff 0
      map_add' := fun x y ↦ by
        rw [map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      map_smul' := fun c x ↦ by
        rw [map_smul, map_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
          RingHom.id_apply] }
  have hΓ_eq_φ : ∀ x : ToeplitzAlgebra K, Γ x = φ x • (1 : ToeplitzAlgebra K) := by
    intro x
    obtain ⟨c, hc⟩ := hΓ_center x
    have hφ : φ x = c := by
      change (laurentHom K (Γ x)).coeff 0 = c
      rw [hc, map_smul, map_one, Algebra.smul_def, mul_one, ← C_eq_algebraMap, C_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [hφ, hc]
  let lam : K[T;T⁻¹] →ₗ[K] K :=
    { toFun := fun p ↦ φ (tildeElement K p)
      map_add' := fun p q ↦ by rw [tildeElement_add, map_add]
      map_smul' := fun c p ↦ by rw [tildeElement_smul, map_smul, RingHom.id_apply] }
  have hΓ_eq : Γ = centralLieDeriv K lam := by
    ext x
    rw [hΓ_eq_φ x, centralLieDeriv_apply]
    have hker : x - tildeElement K (laurentHom K x) ∈ FSubmodule K := by
      rw [← mem_ker_laurentHom_iff, map_sub, laurentHom_tildeElement, sub_self]
    have hΓdiff : Γ (x - tildeElement K (laurentHom K x)) = 0 := hΓ_F _ hker
    rw [map_sub, sub_eq_zero] at hΓdiff
    have hφeq : φ x = lam (laurentHom K x) := by
      change (laurentHom K (Γ x)).coeff 0 =
        (laurentHom K (Γ (tildeElement K (laurentHom K x)))).coeff 0
      rw [hΓdiff]
    rw [hφeq]
  refine ⟨a, r, lam, ?_⟩
  have hadd : Δ = assocDerivToLieDeriv K D_B + Γ := by dsimp only [Γ]; abel
  rw [hadd, hD_B, map_add, partialDerivLie_apply, ← innerLieDeriv_def,
    ← partialLieDeriv_def, hΓ_eq]

private theorem ringChar_ne_one : ringChar K ≠ 1 :=
  CharP.ringChar_ne_one

private theorem choose_N_cast_ne_zero :
    let N : ℕ := if ringChar K = 0 then 2 else ringChar K + 1
    (N : K) ≠ 0 := by
  intro N hN
  have hdvd : ringChar K ∣ N := (ringChar.spec K N).mp hN
  by_cases h0 : ringChar K = 0
  · simp only [N, h0, ↓reduceIte] at hdvd
    exact absurd (zero_dvd_iff.mp hdvd) (by decide)
  · have h1 : ringChar K ≠ 1 := ringChar_ne_one K
    simp only [N, h0, ↓reduceIte] at hdvd
    have hdvd1 : ringChar K ∣ 1 := (Nat.dvd_add_right (dvd_refl (ringChar K))).mp hdvd
    exact h1 (Nat.dvd_one.mp hdvd1)

/-- Directness (uniqueness) in `thm:lie-derivations-toeplitz`: if `ad a + ∂_r + C_λ = 0`, then
`r = 0`, `λ = 0`, and `a ∈ K · 1`. -/
theorem lieDerivation_decomp_unique {a : ToeplitzAlgebra K} {r : K[T;T⁻¹]}
    {lam : K[T;T⁻¹] →ₗ[K] K}
    (h : innerLieDeriv K a + partialLieDeriv K r + centralLieDeriv K lam = 0) :
    r = 0 ∧ lam = 0 ∧ ∃ c : K, a = c • (1 : ToeplitzAlgebra K) := by
  have hinner_rho : ∀ x : ToeplitzAlgebra K, laurentHom K (innerLieDeriv K a x) = 0 := fun x ↦ by
    rw [innerLieDeriv_apply, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul,
      mul_comm (laurentHom K a), sub_self]
  have hY : r + C (lam (T 1)) = 0 := by
    have hval := congrArg (fun Δ : LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K) ↦
      laurentHom K (Δ (YGen K))) h
    simp only [LieDerivation.add_apply, LieDerivation.zero_apply, map_add, map_zero,
      hinner_rho, zero_add, partialLieDeriv_YGen, laurentHom_tildeElement,
      centralLieDeriv_apply, laurentHom_YGen] at hval
    rw [map_smul, map_one, Algebra.smul_def, mul_one, ← C_eq_algebraMap] at hval
    exact hval
  let γ : K := -lam (T 1)
  have hr_eq : r = C γ := by
    dsimp only [γ]
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left hY
  let N : ℕ := if ringChar K = 0 then 2 else ringChar K + 1
  have hN_ge : 2 ≤ N := by
    dsimp only [N]
    split_ifs with h0
    · exact le_rfl
    · have h1 := ringChar_ne_one K; omega
  have hN_cast : (N : K) ≠ 0 := choose_N_cast_ne_zero K
  have hN_sub_ne : (N : ℤ) - 1 ≠ 0 := by omega
  have hYN : (N : K[T;T⁻¹]) * T ((N : ℤ) - 1) * C γ + C (lam (T (N : ℤ))) = 0 := by
    have hval := congrArg (fun Δ : LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K) ↦
      laurentHom K (Δ (YGen K ^ N))) h
    simp only [LieDerivation.add_apply, LieDerivation.zero_apply, map_add, map_zero,
      hinner_rho, zero_add, partialLieDeriv_apply, hr_eq, laurentHom_partialDeriv_YGen_pow,
      centralLieDeriv_apply, map_pow, laurentHom_YGen, T_pow, mul_one] at hval
    rw [map_smul, map_one, Algebra.smul_def, mul_one, ← C_eq_algebraMap] at hval
    exact hval
  have hcoeff := congrArg (fun p : K[T;T⁻¹] ↦ p.coeff ((N : ℤ) - 1)) hYN
  rw [AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    Finsupp.zero_apply, C_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hN_sub_ne),
    add_zero] at hcoeff
  have hterm : ((N : K[T;T⁻¹]) * T ((N : ℤ) - 1) * C γ).coeff ((N : ℤ) - 1) = (N : K) * γ := by
    have hnat : (N : K[T;T⁻¹]) = C (N : K) := by rw [C_eq_algebraMap, map_natCast]
    rw [hnat, mul_right_comm, ← map_mul, ← single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  rw [hterm, mul_eq_zero] at hcoeff
  have hγ : γ = 0 := hcoeff.resolve_left hN_cast
  have hr : r = 0 := by rw [hr_eq, hγ, map_zero]
  have hrem : innerLieDeriv K a + centralLieDeriv K lam = 0 := by
    rwa [hr, partialLieDeriv_zero, add_zero] at h
  have hlam : lam = 0 := by
    refine LinearMap.ext fun p ↦ ?_
    have hval := congrArg (fun Δ : LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K) ↦
      laurentHom K (Δ (tildeElement K p))) hrem
    simp only [LieDerivation.add_apply, LieDerivation.zero_apply, map_add, map_zero,
      hinner_rho, zero_add, centralLieDeriv_apply, laurentHom_tildeElement] at hval
    rw [map_smul, map_one, Algebra.smul_def, mul_one, ← C_eq_algebraMap] at hval
    have hc := congrArg (fun q : K[T;T⁻¹] ↦ q.coeff 0) hval
    simpa [C_apply] using hc
  have ha_zero : innerLieDeriv K a = 0 := by
    rwa [hlam, centralLieDeriv_zero, add_zero] at hrem
  have ha_center : a ∈ LieAlgebra.center K (ToeplitzAlgebra K) := by
    intro b
    have hb := LieDerivation.congr_fun ha_zero b
    rw [innerLieDeriv_apply, LieDerivation.zero_apply] at hb
    rw [← lie_skew, hb, neg_zero]
  exact ⟨hr, hlam, (mem_center_toeplitz_iff K).mp ha_center⟩

/-- The three direct summands of `LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K)` in
`thm:lie-derivations-toeplitz`. -/
inductive LieDerivSummand : Type
  | inner : LieDerivSummand
  | outer : LieDerivSummand
  | central : LieDerivSummand
  deriving DecidableEq

/-- The `K`-submodule of `LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K)` corresponding
to each summand in `thm:lie-derivations-toeplitz`. -/
noncomputable def lieDerivSummand :
    LieDerivSummand → Submodule K (LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K))
  | .inner => LinearMap.range (innerLieDerivLinear K)
  | .outer => LinearMap.range (partialLieDerivLinear K)
  | .central => LinearMap.range (centralLieDerivLinear K)

theorem lieDerivSummand_inner :
    lieDerivSummand K .inner = LinearMap.range (innerLieDerivLinear K) := by
  rw [lieDerivSummand]

theorem lieDerivSummand_outer :
    lieDerivSummand K .outer = LinearMap.range (partialLieDerivLinear K) := by
  rw [lieDerivSummand]

theorem lieDerivSummand_central :
    lieDerivSummand K .central = LinearMap.range (centralLieDerivLinear K) := by
  rw [lieDerivSummand]

/-- Three-summand direct sum decomposition of `LieDerivation K (ToeplitzAlgebra K)
(ToeplitzAlgebra K)` (`thm:lie-derivations-toeplitz`). -/
theorem isInternal_lieDerivSummand : DirectSum.IsInternal (lieDerivSummand K) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro s
    rw [Submodule.disjoint_def]
    intro Δ hΔ1 hΔ2
    cases s with
    | inner =>
      have hsup : (⨆ t ≠ .inner, lieDerivSummand K t) ≤
          lieDerivSummand K .outer ⊔ lieDerivSummand K .central := iSup₂_le fun t ht ↦ by
        cases t with
        | inner => exact (ht rfl).elim
        | outer => exact le_sup_left
        | central => exact le_sup_right
      obtain ⟨a, ha⟩ := (lieDerivSummand_inner K ▸ hΔ1)
      obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp (hsup hΔ2)
      obtain ⟨r, rfl⟩ := (lieDerivSummand_outer K ▸ hx)
      obtain ⟨lam, rfl⟩ := (lieDerivSummand_central K ▸ hy)
      have hsum : innerLieDeriv K (-a) + partialLieDeriv K r + centralLieDeriv K lam = 0 := by
        simp only [innerLieDerivLinear_apply, partialLieDerivLinear_apply,
          centralLieDerivLinear_apply] at ha hxy
        calc innerLieDeriv K (-a) + partialLieDeriv K r + centralLieDeriv K lam
            = -(innerLieDeriv K a) + (partialLieDeriv K r + centralLieDeriv K lam) := by
              rw [← innerLieDerivLinear_apply, map_neg, innerLieDerivLinear_apply, add_assoc]
          _ = -Δ + Δ := by rw [ha, hxy]
          _ = 0 := neg_add_cancel Δ
      obtain ⟨hr, hlam, _⟩ := lieDerivation_decomp_unique K hsum
      rw [← hxy, partialLieDerivLinear_apply, centralLieDerivLinear_apply, hr, hlam,
        partialLieDeriv_zero, centralLieDeriv_zero, add_zero]
    | outer =>
      have hsup : (⨆ t ≠ .outer, lieDerivSummand K t) ≤
          lieDerivSummand K .inner ⊔ lieDerivSummand K .central := iSup₂_le fun t ht ↦ by
        cases t with
        | inner => exact le_sup_left
        | outer => exact (ht rfl).elim
        | central => exact le_sup_right
      obtain ⟨r, hr⟩ := (lieDerivSummand_outer K ▸ hΔ1)
      obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp (hsup hΔ2)
      obtain ⟨a, rfl⟩ := (lieDerivSummand_inner K ▸ hx)
      obtain ⟨lam, rfl⟩ := (lieDerivSummand_central K ▸ hy)
      have hsum : innerLieDeriv K (-a) + partialLieDeriv K r + centralLieDeriv K (-lam) = 0 := by
        simp only [innerLieDerivLinear_apply, partialLieDerivLinear_apply,
          centralLieDerivLinear_apply] at hr hxy
        calc innerLieDeriv K (-a) + partialLieDeriv K r + centralLieDeriv K (-lam)
            = partialLieDeriv K r - (innerLieDeriv K a + centralLieDeriv K lam) := by
              rw [← innerLieDerivLinear_apply, map_neg, innerLieDerivLinear_apply,
                ← centralLieDerivLinear_apply, map_neg, centralLieDerivLinear_apply]
              abel
          _ = Δ - Δ := by rw [hr, hxy]
          _ = 0 := sub_self Δ
      obtain ⟨hr0, _, _⟩ := lieDerivation_decomp_unique K hsum
      rw [← hr, partialLieDerivLinear_apply, hr0, partialLieDeriv_zero]
    | central =>
      have hsup : (⨆ t ≠ .central, lieDerivSummand K t) ≤
          lieDerivSummand K .inner ⊔ lieDerivSummand K .outer := iSup₂_le fun t ht ↦ by
        cases t with
        | inner => exact le_sup_left
        | outer => exact le_sup_right
        | central => exact (ht rfl).elim
      obtain ⟨lam, hlam⟩ := (lieDerivSummand_central K ▸ hΔ1)
      obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp (hsup hΔ2)
      obtain ⟨a, rfl⟩ := (lieDerivSummand_inner K ▸ hx)
      obtain ⟨r, rfl⟩ := (lieDerivSummand_outer K ▸ hy)
      have hsum : innerLieDeriv K (-a) + partialLieDeriv K (-r) + centralLieDeriv K lam = 0 := by
        simp only [innerLieDerivLinear_apply, partialLieDerivLinear_apply,
          centralLieDerivLinear_apply] at hlam hxy
        calc innerLieDeriv K (-a) + partialLieDeriv K (-r) + centralLieDeriv K lam
            = centralLieDeriv K lam - (innerLieDeriv K a + partialLieDeriv K r) := by
              rw [← innerLieDerivLinear_apply, map_neg, innerLieDerivLinear_apply,
                ← partialLieDerivLinear_apply, map_neg, partialLieDerivLinear_apply]
              abel
          _ = Δ - Δ := by rw [hlam, hxy]
          _ = 0 := sub_self Δ
      obtain ⟨_, hlam0, _⟩ := lieDerivation_decomp_unique K hsum
      rw [← hlam, centralLieDerivLinear_apply, hlam0, centralLieDeriv_zero]
  · rw [eq_top_iff]
    intro Δ _
    obtain ⟨a, r, lam, rfl⟩ := lieDerivation_decomp K Δ
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.mem_iSup_of_mem .inner ⟨a, rfl⟩
    · exact Submodule.mem_iSup_of_mem .outer ⟨r, rfl⟩
    · exact Submodule.mem_iSup_of_mem .central ⟨lam, rfl⟩

private noncomputable def lieDerivReconstruct :
    ((ToeplitzAlgebra K ⧸ (centerLieIdeal K).toSubmodule) ×
        K[T;T⁻¹] × (K[T;T⁻¹] →ₗ[K] K)) →ₗ[K]
      LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K) :=
  let innerQ : (ToeplitzAlgebra K ⧸ (centerLieIdeal K).toSubmodule) →ₗ[K]
      LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K) :=
    (centerLieIdeal K).toSubmodule.liftQ (innerLieDerivLinear K) fun a ha ↦ by
      rw [LinearMap.mem_ker, innerLieDerivLinear_apply]
      exact innerLieDeriv_eq_zero_of_mem_center K ha
  innerQ.comp (LinearMap.fst K _ _) +
    (partialLieDerivLinear K).comp ((LinearMap.fst K _ _).comp (LinearMap.snd K _ _)) +
    (centralLieDerivLinear K).comp ((LinearMap.snd K _ _).comp (LinearMap.snd K _ _))

private theorem lieDerivReconstruct_mk (a : ToeplitzAlgebra K) (r : K[T;T⁻¹])
    (lam : K[T;T⁻¹] →ₗ[K] K) :
    lieDerivReconstruct K (Submodule.Quotient.mk a, r, lam) =
      innerLieDeriv K a + partialLieDeriv K r + centralLieDeriv K lam := by
  dsimp only [lieDerivReconstruct]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, Submodule.liftQ_apply, innerLieDerivLinear_apply,
    partialLieDerivLinear_apply, centralLieDerivLinear_apply]

private theorem lieDerivReconstruct_bijective :
    Function.Bijective (lieDerivReconstruct K) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨q, r, lam⟩ hq
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [lieDerivReconstruct_mk] at hq
    obtain ⟨hr, hlam, c, hc⟩ := lieDerivation_decomp_unique K hq
    have ha : Submodule.Quotient.mk (p := (centerLieIdeal K).toSubmodule) a = 0 := by
      rw [Submodule.Quotient.mk_eq_zero]
      exact (mem_centerLieIdeal_iff K).mpr ⟨c, hc⟩
    exact Prod.ext ha (Prod.ext hr hlam)
  · intro Δ
    obtain ⟨a, r, lam, rfl⟩ := lieDerivation_decomp K Δ
    exact ⟨(Submodule.Quotient.mk a, r, lam), lieDerivReconstruct_mk K a r lam⟩

/-- Vector-space isomorphism
`Der_Lie(T_K^-) ≃ (T_K / K1) × K[T;T⁻¹] × Hom_K(K[T;T⁻¹], K)` (`thm:lie-derivations-toeplitz`). -/
noncomputable def lieDerivationEquiv :
    LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K) ≃ₗ[K]
      (ToeplitzAlgebra K ⧸ (centerLieIdeal K).toSubmodule) ×
        K[T;T⁻¹] × (K[T;T⁻¹] →ₗ[K] K) :=
  (LinearEquiv.ofBijective (lieDerivReconstruct K) (lieDerivReconstruct_bijective K)).symm

@[simp] theorem lieDerivationEquiv_symm_mk (a : ToeplitzAlgebra K) (r : K[T;T⁻¹])
    (lam : K[T;T⁻¹] →ₗ[K] K) :
    (lieDerivationEquiv K).symm (Submodule.Quotient.mk a, r, lam) =
      innerLieDeriv K a + partialLieDeriv K r + centralLieDeriv K lam := by
  rw [lieDerivationEquiv, LinearEquiv.symm_symm]
  exact lieDerivReconstruct_mk K a r lam

theorem lieDerivationEquiv_apply_decomp (a : ToeplitzAlgebra K) (r : K[T;T⁻¹])
    (lam : K[T;T⁻¹] →ₗ[K] K) :
    lieDerivationEquiv K (innerLieDeriv K a + partialLieDeriv K r + centralLieDeriv K lam) =
      (Submodule.Quotient.mk a, r, lam) := by
  rw [← lieDerivationEquiv_symm_mk, LinearEquiv.apply_symm_apply]

end LieDerivationsToeplitz

/-! ### 3. Homogeneous associative and Lie derivations (`cor:homogeneous-derivations`) -/

section HomogeneousCommRing

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type u) [CommRing K]

/-- The `n`-th Laurent coefficient functional `ε_n : K[T;T⁻¹] →ₗ[K] K`, sending `p ↦ p.coeff n`
(in particular `ε_n(T^m) = δ_{m, n}`). -/
noncomputable def coeffFunctional (n : ℤ) : K[T;T⁻¹] →ₗ[K] K where
  toFun p := p.coeff n
  map_add' p q := by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_smul' c p := by
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, RingHom.id_apply]

@[simp] theorem coeffFunctional_apply (n : ℤ) (p : K[T;T⁻¹]) :
    coeffFunctional K n p = p.coeff n := (rfl)

theorem coeffFunctional_T (n m : ℤ) :
    coeffFunctional K n (LaurentPolynomial.T m) = if m = n then 1 else 0 := by
  rw [coeffFunctional_apply, T_apply]

private theorem eGen_pow_mem_grade (m : ℕ) :
    eGen K ^ m ∈ TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex (m : ℤ) := by
  induction m with
  | zero => simpa using TauCeti.LeavittPathAlgebra.one_mem_grade_zero K ToeplitzVertex
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    exact TauCeti.LeavittPathAlgebra.mul_mem_grade K ih
      (by rw [eGen_def]; exact TauCeti.LeavittPathAlgebra.ghostArrow_mem_grade_one K loopArrow)

private theorem eStar_pow_mem_grade (n : ℕ) :
    eStar K ^ n ∈ TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex (-(n : ℤ)) := by
  induction n with
  | zero => simpa using TauCeti.LeavittPathAlgebra.one_mem_grade_zero K ToeplitzVertex
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, neg_add]
    exact TauCeti.LeavittPathAlgebra.mul_mem_grade K ih
      (by
        rw [eStar_def]
        exact TauCeti.LeavittPathAlgebra.realArrow_mem_grade_neg_one K loopArrow)

private theorem unitalPathBasisElem_inl_mem_grade (m : ℤ) :
    unitalPathBasisElem K (.inl m) ∈ TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex m := by
  cases m with
  | ofNat k =>
    cases k with
    | zero =>
      rw [Int.ofNat_eq_natCast, Nat.cast_zero, unitalPathBasisElem_inl_zero]
      exact TauCeti.LeavittPathAlgebra.one_mem_grade_zero K ToeplitzVertex
    | succ k =>
      rw [Int.ofNat_eq_natCast, unitalPathBasisElem_inl_succ]
      exact eGen_pow_mem_grade K (k + 1)
  | negSucc n =>
    rw [unitalPathBasisElem_inl_negSucc, Int.negSucc_eq]
    exact eStar_pow_mem_grade K (n + 1)

private theorem tildeElement_T_mem_grade (m : ℤ) :
    tildeElement K (LaurentPolynomial.T m) ∈
      TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex m := by
  rw [tildeElement_T]
  exact unitalPathBasisElem_inl_mem_grade K m

private theorem XGen_mem_grade :
    XGen K ∈ TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex (-1) := by
  rw [XGen_def, eStar_def, fStar_def]
  exact Submodule.add_mem _ (TauCeti.LeavittPathAlgebra.realArrow_mem_grade_neg_one K loopArrow)
    (TauCeti.LeavittPathAlgebra.realArrow_mem_grade_neg_one K sinkArrow)

private theorem YGen_mem_grade :
    YGen K ∈ TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex 1 := by
  rw [YGen_def, eGen_def, fGen_def]
  exact Submodule.add_mem _ (TauCeti.LeavittPathAlgebra.ghostArrow_mem_grade_one K loopArrow)
    (TauCeti.LeavittPathAlgebra.ghostArrow_mem_grade_one K sinkArrow)

/-- Every inner associative derivation `ad a` with `a ∈ (T_K)_k` is homogeneous of degree `k`
(`cor:homogeneous-derivations`). -/
theorem isHomogeneous_innerAssocDeriv {k : ℤ} {a : ToeplitzAlgebra K}
    (ha : a ∈ TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex k) :
    TauCeti.LinearMap.IsHomogeneous
      (TauCeti.innerDerivation K a : Module.End K (ToeplitzAlgebra K))
      (TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex)
      (TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex) k := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro p x hx
  rw [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def]
  have hax : a * x ∈ TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex (p + k) := by
    rw [add_comm]
    exact TauCeti.LeavittPathAlgebra.mul_mem_grade K ha hx
  have hxa : x * a ∈ TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex (p + k) :=
    TauCeti.LeavittPathAlgebra.mul_mem_grade K hx ha
  exact Submodule.sub_mem _ hax hxa

theorem isHomogeneous_innerLieDeriv {k : ℤ} {a : ToeplitzAlgebra K}
    (ha : a ∈ TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex k) :
    TauCeti.LinearMap.IsHomogeneous
      (innerLieDeriv K a : ToeplitzAlgebra K →ₗ[K] ToeplitzAlgebra K)
      (TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex)
      (TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex) k := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro p x hx
  rw [LieDerivation.coeFn_coe, innerLieDeriv_def, assocDerivToLieDeriv_apply]
  exact (isHomogeneous_innerAssocDeriv K ha).map_mem hx

private theorem isHomogeneous_assocDeriv_of_XY
    (D : TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K)) (d : ℤ)
    (hX : (D : Module.End K (ToeplitzAlgebra K)) (XGen K) ∈
      TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex (-1 + d))
    (hY : (D : Module.End K (ToeplitzAlgebra K)) (YGen K) ∈
      TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex (1 + d)) :
    TauCeti.LinearMap.IsHomogeneous (D : Module.End K (ToeplitzAlgebra K))
      (TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex)
      (TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex) d := by
  classical
  let g := TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex
  let P : ToeplitzAlgebra K → Prop := fun y ↦
    ∀ p : ℤ, (D : Module.End K (ToeplitzAlgebra K))
      (DirectSum.decompose g y p : ToeplitzAlgebra K) ∈ g (p + d)
  have hP_hom : ∀ {q : ℤ} {y : ToeplitzAlgebra K}, y ∈ g q →
      (D : Module.End K (ToeplitzAlgebra K)) y ∈ g (q + d) → P y := by
    intro q y hy hDy p
    by_cases hpq : p = q
    · subst hpq; rwa [DirectSum.decompose_of_mem_same g hy]
    · rw [DirectSum.decompose_of_mem_ne g hy (Ne.symm hpq), map_zero]
      exact Submodule.zero_mem _
  have hP_all : ∀ y : ToeplitzAlgebra K, P y := by
    intro y
    have hy : y ∈ Algebra.adjoin K ({XGen K, YGen K} : Set (ToeplitzAlgebra K)) := by
      rw [adjoin_XGen_YGen K]; trivial
    refine Algebra.adjoin_induction (p := fun z _ ↦ P z) ?_ ?_ ?_ ?_ hy
    · rintro _ (rfl | rfl)
      · exact hP_hom (XGen_mem_grade K) hX
      · exact hP_hom (YGen_mem_grade K) hY
    · intro c
      refine hP_hom (q := 0) ?_ ?_
      · rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ c (TauCeti.LeavittPathAlgebra.one_mem_grade_zero K _)
      · rw [TauCeti.derivationLieAlgebra.map_algebraMap]
        exact Submodule.zero_mem _
    · intro u v _ _ hu hv p
      rw [DirectSum.decompose_add, DFinsupp.add_apply, AddMemClass.coe_add, map_add]
      exact Submodule.add_mem _ (hu p) (hv p)
    · intro u v _ _ hu hv p
      let du := DirectSum.decompose g u
      let dv := DirectSum.decompose g v
      have huv : u * v = ∑ i ∈ du.support, ∑ j ∈ dv.support,
          (du i : ToeplitzAlgebra K) * (dv j : ToeplitzAlgebra K) := by
        calc u * v
            = (∑ i ∈ du.support, (du i : ToeplitzAlgebra K)) *
                (∑ j ∈ dv.support, (dv j : ToeplitzAlgebra K)) := by
              rw [DirectSum.sum_support_decompose g u, DirectSum.sum_support_decompose g v]
        _ = ∑ i ∈ du.support, ∑ j ∈ dv.support,
              (du i : ToeplitzAlgebra K) * (dv j : ToeplitzAlgebra K) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      rw [huv, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum,
        map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum,
        map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      have hmul_mem : (du i : ToeplitzAlgebra K) * (dv j : ToeplitzAlgebra K) ∈ g (i + j) :=
        TauCeti.LeavittPathAlgebra.mul_mem_grade K (du i).2 (dv j).2
      by_cases hij : p = i + j
      · subst hij
        rw [DirectSum.decompose_of_mem_same g hmul_mem, derivationLieAlgebra.leibniz]
        have h1 : (D : Module.End K (ToeplitzAlgebra K)) (du i : ToeplitzAlgebra K) *
            (dv j : ToeplitzAlgebra K) ∈ g (i + j + d) := by
          rw [show i + j + d = (i + d) + j by abel]
          exact TauCeti.LeavittPathAlgebra.mul_mem_grade K (hu i) (dv j).2
        have h2 : (du i : ToeplitzAlgebra K) *
            (D : Module.End K (ToeplitzAlgebra K)) (dv j : ToeplitzAlgebra K) ∈
            g (i + j + d) := by
          rw [show i + j + d = i + (j + d) by abel]
          exact TauCeti.LeavittPathAlgebra.mul_mem_grade K (du i).2 (hv j)
        exact Submodule.add_mem _ h1 h2
      · rw [DirectSum.decompose_of_mem_ne g hmul_mem (Ne.symm hij), map_zero]
        exact Submodule.zero_mem _
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro p x hx
  have hPx := hP_all x p
  rwa [DirectSum.decompose_of_mem_same g hx] at hPx

/-- The outer derivation `∂_{t^m}` is homogeneous of degree `m - 1`
(`cor:homogeneous-derivations`). -/
theorem isHomogeneous_partialDeriv_T (m : ℤ) :
    TauCeti.LinearMap.IsHomogeneous
      (partialDeriv K (LaurentPolynomial.T m) : Module.End K (ToeplitzAlgebra K))
      (TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex)
      (TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex) (m - 1) := by
  refine isHomogeneous_assocDeriv_of_XY K (partialDeriv K (T m)) (m - 1) ?_ ?_
  · rw [partialDeriv_XGen, show (-1 + (m - 1) : ℤ) = (-1 + m) + (-1) by abel]
    have hX := XGen_mem_grade K
    have hm := tildeElement_T_mem_grade K m
    rw [neg_mul, neg_mul]
    exact Submodule.neg_mem _ (TauCeti.LeavittPathAlgebra.mul_mem_grade K
      (TauCeti.LeavittPathAlgebra.mul_mem_grade K hX hm) hX)
  · rw [partialDeriv_YGen, show (1 + (m - 1) : ℤ) = m by abel]
    exact tildeElement_T_mem_grade K m

theorem isHomogeneous_partialLieDeriv_T (m : ℤ) :
    TauCeti.LinearMap.IsHomogeneous
      (partialLieDeriv K (LaurentPolynomial.T m) : ToeplitzAlgebra K →ₗ[K] ToeplitzAlgebra K)
      (TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex)
      (TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex) (m - 1) := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro p x hx
  rw [LieDerivation.coeFn_coe, partialLieDeriv_apply]
  exact (isHomogeneous_partialDeriv_T K m).map_mem hx

private noncomputable def laurentSpanPiece (n : ℤ) : Submodule K K[T;T⁻¹] :=
  Submodule.span K {LaurentPolynomial.T n}

private instance instGradedMonoidLaurentSpan :
    SetLike.GradedMonoid (laurentSpanPiece K) where
  one_mem := by
    rw [laurentSpanPiece, ← T_zero]
    exact Submodule.subset_span rfl
  mul_mem {i j} x y hx hy := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [laurentSpanPiece, Submodule.mem_span_singleton]
    refine ⟨a * b, ?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, ← C_eq_algebraMap,
      ← C_eq_algebraMap, ← C_eq_algebraMap, map_mul, T_add]
    exact mul_mul_mul_comm (C a) (C b) (T i) (T j)

private theorem laurentHom_mem_span_T {p : ℤ} {x : ToeplitzAlgebra K}
    (hx : x ∈ TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex p) :
    laurentHom K x ∈ Submodule.span K {LaurentPolynomial.T p} := by
  let C_ρ := (TauCeti.LeavittPathAlgebra.canonicalCKFamily K ToeplitzVertex).map (laurentHom K)
  have hC : C_ρ.IsGraded (laurentSpanPiece K) := by
    rw [CuntzKriegerFamily.isGraded_iff]
    refine ⟨fun u ↦ ?_, fun {u v₁} a ↦ ?_, fun {u v₁} a ↦ ?_⟩
    · cases u
      · rw [CuntzKriegerFamily.map_vertex, TauCeti.LeavittPathAlgebra.canonicalCKFamily_vertex,
          ← vIdem_def, laurentHom_vIdem, laurentSpanPiece, ← T_zero]
        exact Submodule.subset_span rfl
      · rw [CuntzKriegerFamily.map_vertex, TauCeti.LeavittPathAlgebra.canonicalCKFamily_vertex,
          ← wIdem_def, laurentHom_wIdem]
        exact Submodule.zero_mem _
    · cases a
      · rw [CuntzKriegerFamily.map_realArrow,
          TauCeti.LeavittPathAlgebra.canonicalCKFamily_realArrow,
          show (ToeplitzArrow.loop : ToeplitzVertex.v ⟶ ToeplitzVertex.v) = loopArrow from rfl,
          ← eStar_def, laurentHom_eStar, laurentSpanPiece]
        exact Submodule.subset_span rfl
      · rw [CuntzKriegerFamily.map_realArrow,
          TauCeti.LeavittPathAlgebra.canonicalCKFamily_realArrow,
          show (ToeplitzArrow.sink : ToeplitzVertex.v ⟶ ToeplitzVertex.w) = sinkArrow from rfl,
          ← fStar_def, laurentHom_fStar]
        exact Submodule.zero_mem _
    · cases a
      · rw [CuntzKriegerFamily.map_ghostArrow,
          TauCeti.LeavittPathAlgebra.canonicalCKFamily_ghostArrow,
          show (ToeplitzArrow.loop : ToeplitzVertex.v ⟶ ToeplitzVertex.v) = loopArrow from rfl,
          ← eGen_def, laurentHom_eGen, laurentSpanPiece]
        exact Submodule.subset_span rfl
      · rw [CuntzKriegerFamily.map_ghostArrow,
          TauCeti.LeavittPathAlgebra.canonicalCKFamily_ghostArrow,
          show (ToeplitzArrow.sink : ToeplitzVertex.v ⟶ ToeplitzVertex.w) = sinkArrow from rfl,
          ← fGen_def, laurentHom_fGen]
        exact Submodule.zero_mem _
  have hlift := TauCeti.LeavittPathAlgebra.lift_mem_of_isGraded K hC hx
  rwa [TauCeti.LeavittPathAlgebra.map_canonicalCKFamily] at hlift

private theorem coeff_laurentHom_eq_zero_of_ne {p n : ℤ} {x : ToeplitzAlgebra K}
    (hx : x ∈ TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex p) (hpn : p ≠ n) :
    (laurentHom K x).coeff n = 0 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (laurentHom_mem_span_T K hx)
  rw [← hc, Algebra.smul_def, ← C_eq_algebraMap, ← single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hpn.symm]

/-- The central Lie derivation `C_{ε_n}` is homogeneous of degree `-n`
(`cor:homogeneous-derivations`). -/
theorem isHomogeneous_centralLieDeriv_coeffFunctional (n : ℤ) :
    TauCeti.LinearMap.IsHomogeneous
      (centralLieDeriv K (coeffFunctional K n) : ToeplitzAlgebra K →ₗ[K] ToeplitzAlgebra K)
      (TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex)
      (TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex) (-n) := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro p x hx
  rw [LieDerivation.coeFn_coe, centralLieDeriv_apply, coeffFunctional_apply]
  by_cases hpn : p = n
  · subst hpn
    rw [add_neg_cancel]
    exact Submodule.smul_mem _ _ (TauCeti.LeavittPathAlgebra.one_mem_grade_zero K ToeplitzVertex)
  · rw [coeff_laurentHom_eq_zero_of_ne K hx hpn, zero_smul]
    exact Submodule.zero_mem _

end HomogeneousCommRing

section HomogeneousField

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type u) [Field K]

private theorem innerDerivation_finset_sum_apply {ι : Type*} (S : Finset ι)
    (f : ι → ToeplitzAlgebra K) (x : ToeplitzAlgebra K) :
    (TauCeti.innerDerivation K (∑ i ∈ S, f i) : Module.End K (ToeplitzAlgebra K)) x =
      ∑ i ∈ S, (TauCeti.innerDerivation K (f i) : Module.End K (ToeplitzAlgebra K)) x := by
  simp only [TauCeti.coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]

private theorem partialDeriv_finset_sum_apply {ι : Type*} (S : Finset ι)
    (f : ι → K[T;T⁻¹]) (x : ToeplitzAlgebra K) :
    (partialDeriv K (∑ i ∈ S, f i) : Module.End K (ToeplitzAlgebra K)) x =
      ∑ i ∈ S, (partialDeriv K (f i) : Module.End K (ToeplitzAlgebra K)) x := by
  classical
  induction S using Finset.induction with
  | empty => simp [partialDeriv_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, partialDeriv_add, AddMemClass.coe_add, LinearMap.add_apply,
      ih, Finset.sum_insert ha]

private theorem assocDeriv_decomp_apply
    (a : ToeplitzAlgebra K) (r : K[T;T⁻¹]) (S : Finset ℤ)
    (da : DirectSum ℤ fun i ↦ ↥(TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex i))
    (ha_sum : a = ∑ k ∈ S, (da k : ToeplitzAlgebra K))
    (hr_sum : r = ∑ k ∈ S, r.coeff (k + 1) • LaurentPolynomial.T (k + 1))
    (x : ToeplitzAlgebra K) :
    ((TauCeti.innerDerivation K a + partialDerivLie K r :
        TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K)) :
          Module.End K (ToeplitzAlgebra K)) x =
      ∑ k ∈ S, ((TauCeti.innerDerivation K (da k : ToeplitzAlgebra K) +
          r.coeff (k + 1) • partialDeriv K (LaurentPolynomial.T (k + 1)) :
        TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K)) :
          Module.End K (ToeplitzAlgebra K)) x := by
  have h1 : (TauCeti.innerDerivation K a : Module.End K (ToeplitzAlgebra K)) x =
      ∑ k ∈ S, (TauCeti.innerDerivation K (da k : ToeplitzAlgebra K) :
        Module.End K (ToeplitzAlgebra K)) x := by
    rw [ha_sum, innerDerivation_finset_sum_apply]
  have h2 : (partialDerivLie K r : Module.End K (ToeplitzAlgebra K)) x =
      ∑ k ∈ S, ((r.coeff (k + 1) • partialDeriv K (LaurentPolynomial.T (k + 1)) :
          TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K)) :
        Module.End K (ToeplitzAlgebra K)) x := by
    conv_lhs => rw [partialDerivLie_apply, hr_sum]
    rw [partialDeriv_finset_sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [partialDeriv_smul]
  have h0 :
      ((TauCeti.innerDerivation K a + partialDerivLie K r :
          TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K)) :
            Module.End K (ToeplitzAlgebra K)) x =
        (TauCeti.innerDerivation K a : Module.End K (ToeplitzAlgebra K)) x +
          (partialDerivLie K r : Module.End K (ToeplitzAlgebra K)) x := by
    rw [AddMemClass.coe_add, LinearMap.add_apply]
  refine h0.trans ((congrArg₂ (· + ·) h1 h2).trans (Finset.sum_add_distrib.symm.trans ?_))
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [AddMemClass.coe_add, LinearMap.add_apply]

private theorem lieDeriv_finset_sum_apply {ι : Type*} (S : Finset ι)
    (f : ι → LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K))
    (x : ToeplitzAlgebra K) :
    (∑ i ∈ S, f i) x = ∑ i ∈ S, f i x := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, LieDerivation.add_apply, ih, Finset.sum_insert ha]

private theorem grade_decompose_eq_zero_of_sum_mem
    {ι_idx : Type*} (S : Finset ι_idx) (f : ι_idx → ℤ) (hf : Function.Injective f)
    (y : ι_idx → ToeplitzAlgebra K)
    (hy : ∀ i ∈ S, y i ∈ TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex (f i))
    {t : ℤ} (ht : (∑ i ∈ S, y i) ∈ TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex t)
    {k : ι_idx} (hk : k ∈ S) (hfk : f k ≠ t) : y k = 0 := by
  classical
  let g := TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex
  have hdec0 : (DirectSum.decompose g (∑ i ∈ S, y i) (f k) : ToeplitzAlgebra K) = 0 :=
    DirectSum.decompose_of_mem_ne g ht hfk.symm
  have hdecsum : (DirectSum.decompose g (∑ i ∈ S, y i) (f k) : ToeplitzAlgebra K) = y k := by
    rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
    rw [Finset.sum_eq_single k]
    · exact DirectSum.decompose_of_mem_same g (hy k hk)
    · intro j hj hjk
      exact DirectSum.decompose_of_mem_ne g (hy j hj) (fun h ↦ hjk (hf h))
    · intro hnot; exact (hnot hk).elim
  rw [hdecsum] at hdec0
  exact hdec0

private theorem laurent_sum_decomp (r : K[T;T⁻¹]) (S : Finset ℤ)
    (hS : ∀ m ∈ r.coeff.support, m - 1 ∈ S) :
    r = ∑ k ∈ S, r.coeff (k + 1) • (LaurentPolynomial.T (k + 1) : K[T;T⁻¹]) := by
  have hsupp : r = ∑ m ∈ r.coeff.support, r.coeff m • (LaurentPolynomial.T m : K[T;T⁻¹]) := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single r]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [single_eq_C_mul_T, C_eq_algebraMap, ← Algebra.smul_def]
  have hbij : ∑ m ∈ r.coeff.support, r.coeff m • (LaurentPolynomial.T m : K[T;T⁻¹]) =
      ∑ k ∈ r.coeff.support.image (fun m ↦ m - 1),
        r.coeff (k + 1) • (LaurentPolynomial.T (k + 1) : K[T;T⁻¹]) := by
    rw [Finset.sum_image
        (f := fun k : ℤ ↦ r.coeff (k + 1) • (LaurentPolynomial.T (k + 1) : K[T;T⁻¹]))]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [sub_add_cancel]
    · intro m₁ _ m₂ _ hm; exact sub_left_inj.mp hm
  have hsub : r.coeff.support.image (fun m ↦ m - 1) ⊆ S := fun k hk ↦ by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    exact hS m hm
  calc r
      = ∑ m ∈ r.coeff.support, r.coeff m • (LaurentPolynomial.T m : K[T;T⁻¹]) := hsupp
    _ = ∑ k ∈ r.coeff.support.image (fun m ↦ m - 1),
          r.coeff (k + 1) • (LaurentPolynomial.T (k + 1) : K[T;T⁻¹]) := hbij
    _ = ∑ k ∈ S, r.coeff (k + 1) • (LaurentPolynomial.T (k + 1) : K[T;T⁻¹]) := by
        refine Finset.sum_subset hsub fun k _ hk ↦ ?_
        have hnotin : k + 1 ∉ r.coeff.support := fun hmem ↦
          hk (Finset.mem_image.mpr ⟨k + 1, hmem, add_sub_cancel_right k 1⟩)
        have hzero : r.coeff (k + 1) = 0 := Finsupp.notMem_support_iff.mp hnotin
        rw [hzero]
        exact zero_smul K (LaurentPolynomial.T (k + 1) : K[T;T⁻¹])

private theorem isHomogeneous_assocDeriv_piece {k : ℤ} {a : ToeplitzAlgebra K}
    (ha : a ∈ TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex k) (c : K) :
    TauCeti.LinearMap.IsHomogeneous
      ((TauCeti.innerDerivation K a + c • partialDeriv K (LaurentPolynomial.T (k + 1)) :
        TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K)) : Module.End K (ToeplitzAlgebra K))
      (TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex)
      (TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex) k := by
  have h1 := isHomogeneous_innerAssocDeriv K ha
  have h2 := isHomogeneous_partialDeriv_T K (k + 1)
  rw [Int.add_sub_cancel] at h2
  rw [AddMemClass.coe_add, SetLike.val_smul]
  exact h1.add (h2.smul c)

private theorem isHomogeneous_lieDeriv_piece {k : ℤ} {a : ToeplitzAlgebra K}
    (ha : a ∈ TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex k) (c μ : K) :
    TauCeti.LinearMap.IsHomogeneous
      ((innerLieDeriv K a + c • partialLieDeriv K (LaurentPolynomial.T (k + 1)) +
        μ • centralLieDeriv K (coeffFunctional K (-k)) :
        LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K)) :
        ToeplitzAlgebra K →ₗ[K] ToeplitzAlgebra K)
      (TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex)
      (TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex) k := by
  have h1 := isHomogeneous_innerLieDeriv K ha
  have h2 := isHomogeneous_partialLieDeriv_T K (k + 1)
  rw [Int.add_sub_cancel] at h2
  have h3 := isHomogeneous_centralLieDeriv_coeffFunctional K (-k)
  rw [Int.neg_neg] at h3
  rw [LieDerivation.coe_add_linearMap, LieDerivation.coe_add_linearMap,
    LieDerivation.coe_smul_linearMap, LieDerivation.coe_smul_linearMap]
  exact (h1.add (h2.smul c)).add (h3.smul μ)

/-- Characterization of homogeneous associative derivations of degree `d`
(`cor:homogeneous-derivations`). -/
theorem homogeneous_assocDeriv_iff (d : ℤ)
    (D : TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K)) :
    TauCeti.LinearMap.IsHomogeneous (D : Module.End K (ToeplitzAlgebra K))
      (TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex)
      (TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex) d ↔
    ∃ a ∈ TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex d, ∃ lam : K,
      D = TauCeti.innerDerivation K a + lam • partialDeriv K (LaurentPolynomial.T (d + 1)) := by
  classical
  let g := TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex
  constructor
  · intro hD
    obtain ⟨a, r, hDar⟩ := derivationLieAlgebra_decomp K D
    let da := DirectSum.decompose g a
    let S : Finset ℤ := insert d (da.support ∪ r.coeff.support.image (fun m ↦ m - 1))
    have hdS : d ∈ S := Finset.mem_insert_self d _
    have ha_sum : a = ∑ k ∈ S, (da k : ToeplitzAlgebra K) := by
      have h0 : (∑ k ∈ da.support, (da k : ToeplitzAlgebra K)) = a :=
        DirectSum.sum_support_decompose g a
      have hsub : da.support ⊆ S := fun k hk ↦
        Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl hk))
      rw [← h0]
      exact Finset.sum_subset hsub fun k _ hk ↦ by
        rw [DFinsupp.notMem_support_iff.mp hk, ZeroMemClass.coe_zero]
    have hr_sum : r = ∑ k ∈ S, r.coeff (k + 1) • LaurentPolynomial.T (k + 1) :=
      laurent_sum_decomp K r S fun m hm ↦
        Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hm)))
    let D_k : ℤ → TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K) := fun k ↦
      TauCeti.innerDerivation K (da k : ToeplitzAlgebra K) +
        r.coeff (k + 1) • partialDeriv K (LaurentPolynomial.T (k + 1))
    have hD_apply : ∀ x : ToeplitzAlgebra K,
        (D : Module.End K (ToeplitzAlgebra K)) x =
          ∑ k ∈ S, (D_k k : Module.End K (ToeplitzAlgebra K)) x := fun x ↦
      (congrArg (fun E : TauCeti.derivationLieAlgebra K (ToeplitzAlgebra K) ↦
          (E : Module.End K (ToeplitzAlgebra K)) x) hDar).trans
        (assocDeriv_decomp_apply K a r S da ha_sum hr_sum x)
    have hDk_hom : ∀ k : ℤ,
        TauCeti.LinearMap.IsHomogeneous ((D_k k : Module.End K (ToeplitzAlgebra K))) g g k :=
      fun k ↦ isHomogeneous_assocDeriv_piece K (da k).2 (r.coeff (k + 1))
    have hDk_zero : ∀ k ∈ S, k ≠ d → D_k k = 0 := fun k hk hkd ↦ by
      refine derivationLieAlgebra.ext fun x ↦ ?_
      rw [ZeroMemClass.coe_zero, LinearMap.zero_apply]
      induction x using DirectSum.Decomposition.inductionOn (ℳ := g) with
      | zero => rw [map_zero]
      | @homogeneous n xm =>
        have hsum_val : (D : Module.End K (ToeplitzAlgebra K)) (xm : ToeplitzAlgebra K) =
            ∑ j ∈ S, (D_k j : Module.End K (ToeplitzAlgebra K)) (xm : ToeplitzAlgebra K) :=
          hD_apply (xm : ToeplitzAlgebra K)
        have hmem_deg : ∀ j ∈ S,
            (D_k j : Module.End K (ToeplitzAlgebra K)) (xm : ToeplitzAlgebra K) ∈ g (n + j) :=
          fun j _ ↦ (hDk_hom j).map_mem xm.2
        have hD_mem : (∑ j ∈ S,
            (D_k j : Module.End K (ToeplitzAlgebra K)) (xm : ToeplitzAlgebra K)) ∈ g (n + d) := by
          rw [← hsum_val]; exact hD.map_mem xm.2
        exact grade_decompose_eq_zero_of_sum_mem K S (fun j ↦ n + j)
          (fun i j hij ↦ add_left_cancel hij)
          (fun j ↦ (D_k j : Module.End K (ToeplitzAlgebra K)) (xm : ToeplitzAlgebra K))
          hmem_deg hD_mem hk (fun h ↦ hkd (add_left_cancel h))
      | add u v hu hv => rw [map_add, hu, hv, add_zero]
    have hD_eq : D = D_k d := by
      refine derivationLieAlgebra.ext fun x ↦ ?_
      rw [hD_apply x, Finset.sum_eq_single d]
      · intro k hk hkd
        rw [hDk_zero k hk hkd, ZeroMemClass.coe_zero, LinearMap.zero_apply]
      · intro h; exact (h hdS).elim
    exact ⟨(da d : ToeplitzAlgebra K), (da d).2, r.coeff (d + 1), hD_eq⟩
  · rintro ⟨a, ha, lam, rfl⟩
    exact isHomogeneous_assocDeriv_piece K ha lam

/-- Characterization of homogeneous Lie derivations of degree `d`
(`cor:homogeneous-derivations`). -/
theorem homogeneous_lieDeriv_iff (d : ℤ)
    (Δ : LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K)) :
    TauCeti.LinearMap.IsHomogeneous (Δ : ToeplitzAlgebra K →ₗ[K] ToeplitzAlgebra K)
      (TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex)
      (TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex) d ↔
    ∃ a ∈ TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex d, ∃ lam μ : K,
      Δ = innerLieDeriv K a + lam • partialLieDeriv K (LaurentPolynomial.T (d + 1)) +
        μ • centralLieDeriv K (coeffFunctional K (-d)) := by
  classical
  let g := TauCeti.LeavittPathAlgebra.grade K ToeplitzVertex
  constructor
  · intro hΔ
    obtain ⟨a, r, η, hΔ_eq⟩ := lieDerivation_decomp K Δ
    let da := DirectSum.decompose g a
    let S₀ : Finset ℤ := insert d (da.support ∪ r.coeff.support.image (fun m ↦ m - 1))
    have hdS₀ : d ∈ S₀ := Finset.mem_insert_self d _
    have ha_sum : ∀ S : Finset ℤ, da.support ⊆ S → a = ∑ k ∈ S, (da k : ToeplitzAlgebra K) :=
      fun S hS ↦ by
        have h0 : (∑ k ∈ da.support, (da k : ToeplitzAlgebra K)) = a :=
          DirectSum.sum_support_decompose g a
        rw [← h0]
        exact Finset.sum_subset hS fun k _ hk ↦ by
          rw [DFinsupp.notMem_support_iff.mp hk, ZeroMemClass.coe_zero]
    have hS₀_da : da.support ⊆ S₀ := fun k hk ↦
      Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl hk))
    have hS₀_r : ∀ m ∈ r.coeff.support, m - 1 ∈ S₀ := fun m hm ↦
      Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hm)))
    let Δ_k : ℤ → LieDerivation K (ToeplitzAlgebra K) (ToeplitzAlgebra K) := fun k ↦
      innerLieDeriv K (da k : ToeplitzAlgebra K) +
        r.coeff (k + 1) • partialLieDeriv K (LaurentPolynomial.T (k + 1)) +
        η (LaurentPolynomial.T (-k)) • centralLieDeriv K (coeffFunctional K (-k))
    have hΔk_hom : ∀ k : ℤ,
        TauCeti.LinearMap.IsHomogeneous (Δ_k k : ToeplitzAlgebra K →ₗ[K] ToeplitzAlgebra K)
          g g k :=
      fun k ↦ isHomogeneous_lieDeriv_piece K (da k).2 (r.coeff (k + 1))
        (η (LaurentPolynomial.T (-k)))
    have hΔ_central_on : ∀ (m : ℤ) (x : ToeplitzAlgebra K), x ∈ g m →
        centralLieDeriv K η x =
          (η (LaurentPolynomial.T m) • centralLieDeriv K (coeffFunctional K m)) x :=
      fun m x hx ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (laurentHom_mem_span_T K hx)
        rw [centralLieDeriv_apply, LieDerivation.smul_apply, centralLieDeriv_apply,
          coeffFunctional_apply, ← hc, map_smul, smul_eq_mul, AddMonoidAlgebra.coeff_smul,
          Finsupp.smul_apply, T_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          smul_eq_mul, mul_one, mul_comm, smul_smul]
    have hΔk_zero : ∀ k : ℤ, k ≠ d → Δ_k k = 0 := fun k hkd ↦ by
      refine LieDerivation.ext fun x ↦ ?_
      induction x using DirectSum.Decomposition.inductionOn (ℳ := g) with
      | zero => simp
      | @homogeneous m xm =>
        let S : Finset ℤ := insert k (insert (-m) S₀)
        have hS₀_sub : S₀ ⊆ S := fun j hj ↦
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj)
        have hkS : k ∈ S := Finset.mem_insert_self k _
        have hmS : -m ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self (-m) S₀)
        have hinner : innerLieDeriv K a (xm : ToeplitzAlgebra K) =
            ∑ j ∈ S, innerLieDeriv K (da j : ToeplitzAlgebra K) (xm : ToeplitzAlgebra K) := by
          conv_lhs => rw [ha_sum S (hS₀_da.trans hS₀_sub)]
          rw [← innerLieDerivLinear_apply, map_sum (innerLieDerivLinear K)]
          exact lieDeriv_finset_sum_apply K S _ _
        have hpart : partialLieDeriv K r (xm : ToeplitzAlgebra K) =
            ∑ j ∈ S, (r.coeff (j + 1) • partialLieDeriv K (LaurentPolynomial.T (j + 1)))
              (xm : ToeplitzAlgebra K) := by
          conv_lhs => rw [laurent_sum_decomp K r S fun m' hm' ↦ hS₀_sub (hS₀_r m' hm')]
          rw [← partialLieDerivLinear_apply, map_sum (partialLieDerivLinear K)]
          simp_rw [partialLieDerivLinear_apply, partialLieDeriv_smul]
          exact lieDeriv_finset_sum_apply K S _ _
        have hcent : centralLieDeriv K η (xm : ToeplitzAlgebra K) =
            ∑ j ∈ S, (η (LaurentPolynomial.T (-j)) •
              centralLieDeriv K (coeffFunctional K (-j))) (xm : ToeplitzAlgebra K) := by
          rw [hΔ_central_on m (xm : ToeplitzAlgebra K) xm.2]
          refine Eq.trans ?_ (Finset.sum_eq_single (-m) (fun j _ hjm ↦ ?_)
            (fun h ↦ (h hmS).elim)).symm
          · simp only [Int.neg_neg]
          · have h0 : (laurentHom K (xm : ToeplitzAlgebra K)).coeff (-j) = 0 :=
              coeff_laurentHom_eq_zero_of_ne K xm.2 fun h ↦ hjm (by omega)
            simp [LieDerivation.smul_apply, centralLieDeriv_apply, coeffFunctional_apply, h0]
        have hΔ_val : Δ (xm : ToeplitzAlgebra K) = ∑ j ∈ S, Δ_k j (xm : ToeplitzAlgebra K) := by
          rw [hΔ_eq, LieDerivation.add_apply, LieDerivation.add_apply, hinner, hpart, hcent,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          rfl
        have hΔ_mem : (∑ j ∈ S, Δ_k j (xm : ToeplitzAlgebra K)) ∈ g (m + d) := by
          rw [← hΔ_val]; exact hΔ.map_mem xm.2
        exact grade_decompose_eq_zero_of_sum_mem K S (fun j ↦ m + j)
          (fun i j hij ↦ add_left_cancel hij) (fun j ↦ Δ_k j (xm : ToeplitzAlgebra K))
          (fun j _ ↦ (hΔk_hom j).map_mem xm.2) hΔ_mem hkS (fun h ↦ hkd (add_left_cancel h))
      | add u v hu hv =>
        simp only [map_add, LieDerivation.zero_apply] at hu hv ⊢
        rw [hu, hv, add_zero]
    have hΔk_sum : ∀ k : ℤ, k ≠ d →
        innerLieDeriv K (da k : ToeplitzAlgebra K) +
          partialLieDeriv K (r.coeff (k + 1) • LaurentPolynomial.T (k + 1)) +
          centralLieDeriv K (η (LaurentPolynomial.T (-k)) • coeffFunctional K (-k)) = 0 :=
      fun k hkd ↦ by
        rw [partialLieDeriv_smul, centralLieDeriv_smul]
        exact hΔk_zero k hkd
    have hcoeff_r : ∀ k : ℤ, k ≠ d → r.coeff (k + 1) = 0 := fun k hkd ↦ by
      have huniq := lieDerivation_decomp_unique K (hΔk_sum k hkd)
      have hc := congrArg (fun p : K[T;T⁻¹] ↦ p.coeff (k + 1)) huniq.1
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, T_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, smul_eq_mul,
        mul_one, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      exact hc
    have hcoeff_η : ∀ k : ℤ, k ≠ d → η (LaurentPolynomial.T (-k)) = 0 := fun k hkd ↦ by
      have hc := LinearMap.congr_fun (lieDerivation_decomp_unique K (hΔk_sum k hkd)).2.1
        (LaurentPolynomial.T (-k))
      simp only [LinearMap.smul_apply, coeffFunctional_T, ↓reduceIte, smul_eq_mul, mul_one,
        LinearMap.zero_apply] at hc
      exact hc
    have ha_inner : ∀ k : ℤ, k ≠ d → innerLieDeriv K (da k : ToeplitzAlgebra K) = 0 :=
      fun k hkd ↦ by
        obtain ⟨_, _, c, hc⟩ := lieDerivation_decomp_unique K (hΔk_sum k hkd)
        rw [hc]
        exact innerLieDeriv_eq_zero_of_mem_center K ((mem_centerLieIdeal_iff K).mpr ⟨c, rfl⟩)
    have hinner_eq : innerLieDeriv K a = innerLieDeriv K (da d : ToeplitzAlgebra K) := by
      conv_lhs => rw [ha_sum S₀ hS₀_da]
      rw [← innerLieDerivLinear_apply, map_sum (innerLieDerivLinear K)]
      exact Finset.sum_eq_single d (fun k _ hkd ↦ ha_inner k hkd) (fun h ↦ (h hdS₀).elim)
    have hr_eq : r = r.coeff (d + 1) • LaurentPolynomial.T (d + 1) := by
      conv_lhs => rw [laurent_sum_decomp K r S₀ hS₀_r]
      exact Finset.sum_eq_single d (fun k _ hkd ↦ by
        rw [hcoeff_r k hkd]; exact zero_smul K _) (fun h ↦ (h hdS₀).elim)
    have hη_eq : centralLieDeriv K η =
        η (LaurentPolynomial.T (-d)) • centralLieDeriv K (coeffFunctional K (-d)) := by
      ext x
      induction x using DirectSum.Decomposition.inductionOn (ℳ := g) with
      | zero => simp
      | @homogeneous m xm =>
        rw [hΔ_central_on m (xm : ToeplitzAlgebra K) xm.2, LieDerivation.smul_apply,
          LieDerivation.smul_apply, centralLieDeriv_apply, centralLieDeriv_apply,
          coeffFunctional_apply, coeffFunctional_apply]
        by_cases hmd : m = -d
        · subst hmd; rfl
        · have hη0 : η (LaurentPolynomial.T m) = 0 := by
            have h := hcoeff_η (-m) (fun h ↦ hmd (by omega))
            rwa [Int.neg_neg] at h
          have hcen0 : (laurentHom K (xm : ToeplitzAlgebra K)).coeff (-d) = 0 :=
            coeff_laurentHom_eq_zero_of_ne K xm.2 hmd
          simp [hη0, hcen0]
      | add u v hu hv => simp only [map_add, LieDerivation.smul_apply] at hu hv ⊢; rw [hu, hv]
    have hr_part : partialLieDeriv K r =
        r.coeff (d + 1) • partialLieDeriv K (LaurentPolynomial.T (d + 1)) := by
      conv_lhs => rw [hr_eq]
      rw [partialLieDeriv_smul]
    refine ⟨(da d : ToeplitzAlgebra K), (da d).2, r.coeff (d + 1),
      η (LaurentPolynomial.T (-d)), ?_⟩
    rw [hΔ_eq, hinner_eq, hr_part, hη_eq]
  · rintro ⟨a, ha, lam, μ, rfl⟩
    exact isHomogeneous_lieDeriv_piece K ha lam μ

end HomogeneousField

end Papers.arxiv_2609_04745
