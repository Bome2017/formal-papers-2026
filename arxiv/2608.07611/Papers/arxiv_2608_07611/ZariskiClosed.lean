/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sheshadri, "Two-Cut Coherence of
   Quintic Forms: Lifting Separations and Second-Derivative Completeness", arXiv:2608.07611,
   https://arxiv.org/abs/2608.07611. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07611.Defs
public import Papers.arxiv_2608_07611.Prelims

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.AlgebraicGeometry.Grassmannian.IdealLocus
import TauCeti.AlgebraicGeometry.Grassmannian.Proper
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.RingTheory.Grassmannian.Basic

/-!
# Zariski Closedness of Slice-Rank and Rank-One Product Loci

This module proves the Zariski-closedness results needed in Sections 2, 4, and 5 of
*Two-Cut Coherence of Quintic Forms: Lifting Separations and Second-Derivative Completeness*
(`arXiv:2608.07611`):

1. **Proposition 2.3, Part 2 (`prop:slice-geometry`)**: For every `d ≥ 1` and `s : ℕ`, the cone
   `{g ∈ R_d | C_1(g) ≤ s}` and its projective locus `{[g] ∈ ℙ(R_d) | C_1(g) ≤ s}` are Zariski
   closed over an algebraically closed field of characteristic zero. As a consequence,
   `\underline{C}_1(g) = C_1(g)`.
2. **Rank-one product locus closedness** (used in Theorem 5.1): For `k ≤ d`, the locus
   `{g ∈ R_d | C_k(g) ≤ 1}` of reducible forms admitting a degree-`(k, d - k)` factorization is
   Zariski closed over an algebraically closed field. In particular, `C_k(g) ≥ 2` implies
   `\underline{C}_k(g) ≥ 2`.

Both theorems are proved via a single scheme-theoretic proper-projection lemma over the
Grassmannian scheme `Module.Grassmannian.scheme`: a family of multilinear vanishing conditions on
the tautological subbundle cuts out a closed subscheme of the Grassmannian (`schemeIdealLocus`),
whose projection to `Spec R` is proper (`isProper_toSpec`) and hence closed (`isClosedMap`); over
an algebraically closed field, its `F`-rational points coincide with the classical incidence
projection by `AlgebraicGeometry.Scheme.Hom.exists_comp_eq_iff_mem_range`.

## Main results

* `Papers.arxiv_2608_07611.isZariskiClosed_sliceRank_le`: affine Zariski closedness of
  `{g ∈ R_d | C_1(g) ≤ s}`.
* `Papers.arxiv_2608_07611.isProjZariskiClosed_sliceRank_le`: projective Zariski closedness of
  `{[g] ∈ ℙ(R_d) | C_1(g) ≤ s}` (Proposition 2.3, Part 2).
* `Papers.arxiv_2608_07611.borderOneCutComplexity_one_eq_oneCutComplexity`:
  `\underline{C}_1(g) = C_1(g)`.
* `Papers.arxiv_2608_07611.isZariskiClosed_oneCutComplexity_le_one`: Zariski closedness of
  `{g ∈ R_d | C_k(g) ≤ 1}`.
* `Papers.arxiv_2608_07611.two_le_borderOneCutComplexity_of_two_le`:
  `2 ≤ C_k(g) → 2 ≤ \underline{C}_k(g)`.
-/

public section

namespace Papers.arxiv_2608_07611

open MvPolynomial TensorProduct CategoryTheory AlgebraicGeometry
open scoped BigOperators

/-! ### Proper Grassmannian projection for multilinear vanishing loci -/

section MultilinearGrassmannian

universe u

variable {R : Type u} [CommRing R] {κ : Type u} [Fintype κ]

/-- Canonical `A`-linear isomorphism `A ⊗[R] (κ → R) ≃ₗ[A] (κ → A)` for a finite index type `κ`. -/
private noncomputable def tensorFunEquiv (A : Type u) [CommRing A] [Algebra R A] :
    (A ⊗[R] (κ → R)) ≃ₗ[A] (κ → A) := by
  classical
  let toF : (A ⊗[R] (κ → R)) →ₗ[A] (κ → A) :=
    AlgebraTensorModule.lift
      { toFun := fun a ↦
          { toFun := fun v x ↦ a * algebraMap R A (v x)
            map_add' := fun v w ↦ by ext x; simp [mul_add]
            map_smul' := fun r v ↦ by
              ext x
              simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply]
              rw [Algebra.smul_def]
              ring }
        map_add' := fun a b ↦ by ext v x; simp [add_mul]
        map_smul' := fun c a ↦ by
          apply LinearMap.ext; intro v; ext x
          change (c * a) * algebraMap R A (v x) = c * (a * algebraMap R A (v x))
          ring }
  let invF : (κ → A) →ₗ[A] (A ⊗[R] (κ → R)) :=
    { toFun := fun w ↦ ∑ x : κ, w x ⊗ₜ[R] Pi.single x (1 : R)
      map_add' := fun w₁ w₂ ↦ by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        simp [Finset.smul_sum, TensorProduct.smul_tmul'] }
  refine LinearEquiv.ofLinearMap toF invF ?_ ?_
  · ext w y
    simp only [LinearMap.comp_apply, LinearMap.id_apply, invF, toF, LinearMap.coe_mk,
      AddHom.coe_mk, map_sum, AlgebraTensorModule.lift_apply, TensorProduct.lift.tmul,
      Finset.sum_apply]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy
      simp [Pi.single_eq_of_ne (Ne.symm hxy)]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  · refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul a v =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toF, invF, LinearMap.coe_mk,
        AddHom.coe_mk, AlgebraTensorModule.lift_apply, TensorProduct.lift.tmul]
      calc
        ∑ x : κ, (a * algebraMap R A (v x)) ⊗ₜ[R] Pi.single x (1 : R)
          = ∑ x : κ, a ⊗ₜ[R] (v x • Pi.single x (1 : R)) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
        _ = a ⊗ₜ[R] (∑ x : κ, v x • Pi.single x (1 : R)) := (TensorProduct.tmul_sum _ _ _).symm
        _ = a ⊗ₜ[R] v := by
              congr 1
              ext y
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              rw [Finset.sum_eq_single y]
              · simp
              · intro x _ hxy
                simp [Pi.single_eq_of_ne (Ne.symm hxy)]
              · intro hy; exact absurd (Finset.mem_univ y) hy
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hz₁ hz₂ ⊢
      rw [map_add, map_add, hz₁, hz₂]

private lemma tensorFunEquiv_tmul (A : Type u) [CommRing A] [Algebra R A]
    (a : A) (v : κ → R) (x : κ) :
    tensorFunEquiv (R := R) (κ := κ) A (a ⊗ₜ[R] v) x = a * algebraMap R A (v x) := by
  classical
  simp [tensorFunEquiv]

private lemma tensorFunEquiv_rTensor {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (z : A ⊗[R] (κ → R)) (x : κ) :
    tensorFunEquiv (R := R) (κ := κ) B (f.toLinearMap.rTensor (κ → R) z) x =
      f (tensorFunEquiv (R := R) (κ := κ) A z x) := by
  induction z using TensorProduct.inductionOn with
  | tmul a v =>
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, tensorFunEquiv_tmul, map_mul,
      AlgHom.commutes]
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, Pi.add_apply, hz₁, hz₂]

/-- Evaluate an `R`-multilinear form on `κ → R` over any `R`-algebra `A` via its coefficients on
standard basis tuples. -/
private noncomputable def evalMultilinear [DecidableEq κ] (A : Type u) [CommRing A] [Algebra R A]
    {m : ℕ} (φ : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ (κ → R)) R) :
    MultilinearMap (RingHom.id A) (fun _ : Fin m ↦ (A ⊗[R] (κ → R))) A :=
  { toFun := fun v ↦
      ∑ α : Fin m → κ,
        algebraMap R A (φ (fun j ↦ Pi.single (α j) (1 : R))) *
          ∏ j : Fin m, tensorFunEquiv (R := R) (κ := κ) A (v j) (α j)
    map_update_add' := fun v i x y ↦ by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← mul_add]
      congr 1
      have hmem : i ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i
      rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem,
        ← Finset.mul_prod_erase _ _ hmem]
      have hp1 : ∏ j ∈ Finset.univ.erase i,
            tensorFunEquiv (R := R) (κ := κ) A (Function.update v i (x + y) j) (α j) =
          ∏ j ∈ Finset.univ.erase i, tensorFunEquiv (R := R) (κ := κ) A (v j) (α j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have hp2 : ∏ j ∈ Finset.univ.erase i,
            tensorFunEquiv (R := R) (κ := κ) A (Function.update v i x j) (α j) =
          ∏ j ∈ Finset.univ.erase i, tensorFunEquiv (R := R) (κ := κ) A (v j) (α j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have hp3 : ∏ j ∈ Finset.univ.erase i,
            tensorFunEquiv (R := R) (κ := κ) A (Function.update v i y j) (α j) =
          ∏ j ∈ Finset.univ.erase i, tensorFunEquiv (R := R) (κ := κ) A (v j) (α j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hp1, hp2, hp3, Function.update_self, Function.update_self, Function.update_self,
        map_add, Pi.add_apply, add_mul]
    map_update_smul' := fun v i c x ↦ by
      simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hmem : i ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i
      rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
      have hp1 : ∏ j ∈ Finset.univ.erase i,
            tensorFunEquiv (R := R) (κ := κ) A (Function.update v i (c • x) j) (α j) =
          ∏ j ∈ Finset.univ.erase i,
            tensorFunEquiv (R := R) (κ := κ) A (Function.update v i x j) (α j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1,
            Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hp1, Function.update_self, Function.update_self, map_smul, Pi.smul_apply, smul_eq_mul]
      ring }

private lemma evalMultilinear_rTensor [DecidableEq κ] {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] {m : ℕ} (f : A →ₐ[R] B)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ (κ → R)) R)
    (v : Fin m → (A ⊗[R] (κ → R))) :
    evalMultilinear B φ (fun j ↦ f.toLinearMap.rTensor (κ → R) (v j)) =
      f (evalMultilinear A φ v) := by
  simp only [evalMultilinear, MultilinearMap.coe_mk, map_sum, map_mul, map_prod,
    AlgHom.commutes, tensorFunEquiv_rTensor]

/-- Ideal of `A` generated by all values of a family of multilinear forms restricted to a point
`N ∈ G(c, A ⊗[R] (κ → R); A)` of the Grassmannian. -/
private noncomputable def multilinearLocus [DecidableEq κ] {τ : Type*} {m c : ℕ}
    (Φ : τ → MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ (κ → R)) R)
    {A : Type u} [CommRing A] [Algebra R A]
    (N : Module.Grassmannian A (A ⊗[R] (κ → R)) c) : Ideal A :=
  Ideal.span {a : A | ∃ (t : τ) (v : Fin m → (A ⊗[R] (κ → R))),
    (∀ j, v j ∈ N.toSubmodule) ∧ evalMultilinear A (Φ t) v = a}

private lemma multilinearLocus_map [DecidableEq κ] {τ : Type*} {m c : ℕ}
    (Φ : τ → MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ (κ → R)) R)
    {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (N : Module.Grassmannian A (A ⊗[R] (κ → R)) c) :
    multilinearLocus Φ (Module.Grassmannian.map f N) = Ideal.map f (multilinearLocus Φ N) := by
  apply le_antisymm
  · rw [multilinearLocus, Ideal.span_le]
    rintro _ ⟨t, v, hv, rfl⟩
    have hind : ∀ k : ℕ, k ≤ m → ∀ w : Fin m → (B ⊗[R] (κ → R)),
        (∀ j : Fin m, j.1 < k → w j ∈ (Module.Grassmannian.map f N).toSubmodule) →
        (∀ j : Fin m, k ≤ j.1 → w j ∈ f.toLinearMap.rTensor (κ → R) '' N.toSubmodule) →
        evalMultilinear B (Φ t) w ∈ Ideal.map f (multilinearLocus Φ N) := by
      intro k
      induction k with
      | zero =>
        intro _ w _ hw
        choose u hu huw using fun j ↦ hw j (Nat.zero_le _)
        have hw_eq : w = fun j ↦ f.toLinearMap.rTensor (κ → R) (u j) :=
          funext fun j ↦ (huw j).symm
        rw [hw_eq, evalMultilinear_rTensor]
        exact Ideal.mem_map_of_mem f (Ideal.subset_span ⟨t, u, hu, rfl⟩)
      | succ k ih =>
        intro hkm w hw_lt hw_ge
        let j0 : Fin m := ⟨k, by omega⟩
        have hj0_mem :
            w j0 ∈ Submodule.span B (f.toLinearMap.rTensor (κ → R) '' N.toSubmodule) := by
          rw [← Module.Grassmannian.map_toSubmodule_eq_span f N]
          exact hw_lt j0 (Nat.lt_succ_self k)
        have hstep : ∀ z ∈ Submodule.span B (f.toLinearMap.rTensor (κ → R) '' N.toSubmodule),
            evalMultilinear B (Φ t) (Function.update w j0 z) ∈
              Ideal.map f (multilinearLocus Φ N) := by
          intro z hz
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
          · intro y hy
            refine ih (by omega) (Function.update w j0 y) ?_ ?_
            · intro j hj
              have hjne : j ≠ j0 := by intro h; subst h; simp [j0] at hj
              rw [Function.update_of_ne hjne]
              exact hw_lt j (by omega)
            · intro j hj
              by_cases hjj : j = j0
              · subst hjj; simpa using hy
              · rw [Function.update_of_ne hjj]
                have hjk : k + 1 ≤ j.1 := by
                  have : j.1 ≠ k := fun h ↦ hjj (Fin.ext h)
                  omega
                exact hw_ge j hjk
          · rw [MultilinearMap.map_update_zero]
            exact Ideal.zero_mem _
          · intro x y _ _ hx hy
            rw [MultilinearMap.map_update_add]
            exact Ideal.add_mem _ hx hy
          · intro b x _ hx
            rw [MultilinearMap.map_update_smul]
            exact Ideal.mul_mem_left _ b hx
        simpa [Function.update_eq_self] using hstep (w j0) hj0_mem
    exact hind m le_rfl v (fun j _ ↦ hv j) (fun j hj ↦ absurd hj (Nat.not_le_of_lt j.2))
  · rw [Ideal.map_le_iff_le_comap, multilinearLocus, Ideal.span_le]
    rintro _ ⟨t, v, hv, rfl⟩
    change f (evalMultilinear A (Φ t) v) ∈ multilinearLocus Φ (Module.Grassmannian.map f N)
    rw [← evalMultilinear_rTensor f (Φ t) v]
    exact Ideal.subset_span ⟨t, fun j ↦ f.toLinearMap.rTensor (κ → R) (v j),
      fun j ↦ Module.Grassmannian.rTensor_mem_map f (hv j), rfl⟩

end MultilinearGrassmannian

/-- Master proper-projection theorem: the set of points `x : ι → F` over an algebraically closed
field `F` for which there exists a codimension-`c` subspace `W ≤ (κ → F)` killed by a family of
polynomial-coefficient multilinear forms `Φ` is the zero locus of an ideal in `MvPolynomial ι F`. -/
private theorem exists_ideal_zeroLocus_of_multilinearLocus.{u}
    {ι κ F : Type u} [Fintype κ] [DecidableEq κ] [Field F] [IsAlgClosed F]
    {τ : Type*} {m c : ℕ}
    (Φ : τ → MultilinearMap (RingHom.id (MvPolynomial ι F))
      (fun _ : Fin m ↦ (κ → MvPolynomial ι F)) (MvPolynomial ι F)) :
    ∃ J : Ideal (MvPolynomial ι F),
      MvPolynomial.zeroLocus F J =
        {x : ι → F | ∃ W : Submodule F (κ → F),
          Module.finrank F ((κ → F) ⧸ W) = c ∧
          ∀ (t : τ) (w : Fin m → (κ → F)), (∀ j, w j ∈ W) →
            ∑ α : Fin m → κ,
              aeval x (Φ t (fun j ↦ Pi.single (α j) (1 : MvPolynomial ι F))) *
                ∏ j : Fin m, w j (α j) = 0} := by
  let R := MvPolynomial ι F
  let M := κ → R
  let I : (Module.Grassmannian.scheme R M c).IdealSheafData :=
    Module.Grassmannian.schemeIdealLocus (R := R) (M := M) (k := c)
      (multilinearLocus Φ) (multilinearLocus_map Φ)
  let Z : Scheme.{u} := I.subscheme
  let π : Z ⟶ Spec (.of R) := I.subschemeι ≫ Module.Grassmannian.toSpec R M c
  have : IsProper (Module.Grassmannian.toSpec R M c) :=
    Module.Grassmannian.isProper_toSpec
  have : IsProper π := inferInstance
  have : UniversallyClosed π := inferInstance
  have : LocallyOfFiniteType π := inferInstance
  have hclosed_spec : IsClosed (Set.range π) := by
    simpa [Set.image_univ] using π.isClosedMap Set.univ isClosed_univ
  have hclosed : @IsClosed (PrimeSpectrum R) PrimeSpectrum.zariskiTopology (Set.range π) :=
    hclosed_spec
  obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal (R := R) _).mp hclosed
  refine ⟨J, ?_⟩
  ext x
  let : Algebra R F := (aeval x).toRingHom.toAlgebra
  have halg : ∀ r : R, algebraMap R F r = aeval x r := fun _ ↦ rfl
  let px : Spec (.of F) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R F))
  let ptR : PrimeSpectrum R := PrimeSpectrum.comap (algebraMap R F) (IsLocalRing.closedPoint F)
  have hpx_pt : (px (IsLocalRing.closedPoint F) : PrimeSpectrum R) = ptR := rfl
  have hmem_zero : x ∈ MvPolynomial.zeroLocus F J ↔ ptR ∈ PrimeSpectrum.zeroLocus (J : Set R) := by
    rw [MvPolynomial.mem_zeroLocus_iff, PrimeSpectrum.mem_zeroLocus]
    simp only [ptR, PrimeSpectrum.comap_asIdeal, SetLike.coe_subset_coe, IsLocalRing.closedPoint]
    constructor
    · intro hx r hr
      change algebraMap R F r ∈ IsLocalRing.maximalIdeal F
      rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, halg]
      exact hx r hr
    · intro hx r hr
      have hmem : r ∈ Ideal.comap (algebraMap R F) (IsLocalRing.maximalIdeal F) := hx hr
      change algebraMap R F r ∈ IsLocalRing.maximalIdeal F at hmem
      rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, halg] at hmem
      exact hmem
  have hrange : ptR ∈ (Set.range π : Set (PrimeSpectrum R)) ↔
      ∃ q : Spec (.of F) ⟶ Z, q ≫ π = px :=
    (Scheme.Hom.exists_comp_eq_iff_mem_range π px).symm
  rw [hmem_zero, ← hJ, hrange]
  constructor
  · rintro ⟨q, hq⟩
    let Npair := (Module.Grassmannian.schemeIdealLocusHomEquiv (R := R) (M := M) (k := c)
      (multilinearLocus Φ) (multilinearLocus_map Φ) F).symm ⟨q, hq⟩
    let eF : (F ⊗[R] M) ≃ₗ[F] (κ → F) := tensorFunEquiv (R := R) (κ := κ) F
    let W : Submodule F (κ → F) := Npair.1.toSubmodule.map eF.toLinearMap
    refine ⟨W, ?_, ?_⟩
    · have hquot : ((F ⊗[R] M) ⧸ Npair.1.toSubmodule) ≃ₗ[F] ((κ → F) ⧸ W) :=
        Submodule.Quotient.equiv Npair.1.toSubmodule W eF rfl
      have hrank := Npair.1.rankAtStalk_eq (IsLocalRing.closedPoint F)
      rw [Module.rankAtStalk_eq_finrank_of_free] at hrank
      rw [← hquot.finrank_eq]
      simpa using hrank
    · intro t w hw
      let v : Fin m → (F ⊗[R] M) := fun j ↦ eF.symm (w j)
      have hv : ∀ j, v j ∈ Npair.1.toSubmodule := by
        intro j
        rcases hw j with ⟨u, hu, huw⟩
        have : v j = u := by
          apply eF.injective
          dsimp only [v]
          rw [eF.apply_symm_apply]
          exact huw.symm
        rwa [this]
      have hzero : evalMultilinear F (Φ t) v = 0 := by
        have hmem : evalMultilinear F (Φ t) v ∈ multilinearLocus Φ Npair.1 :=
          Ideal.subset_span ⟨t, v, hv, rfl⟩
        rw [Npair.2, Ideal.mem_bot] at hmem
        exact hmem
      simp only [evalMultilinear, MultilinearMap.coe_mk, v, eF,
        LinearEquiv.apply_symm_apply] at hzero
      exact hzero
  · rintro ⟨W, hWdim, hWvan⟩
    let eF : (F ⊗[R] M) ≃ₗ[F] (κ → F) := tensorFunEquiv (R := R) (κ := κ) F
    let φ : (F ⊗[R] M) →ₗ[F] ((κ → F) ⧸ W) := W.mkQ.comp eF.toLinearMap
    have hφ_surj : Function.Surjective φ := W.mkQ_surjective.comp eF.surjective
    have hrank : ∀ p : PrimeSpectrum F, Module.rankAtStalk (R := F) ((κ → F) ⧸ W) p = c := by
      intro p
      rw [Module.rankAtStalk_eq_finrank_of_free]
      exact hWdim
    let N : Module.Grassmannian F (F ⊗[R] M) c :=
      Module.Grassmannian.ofSurjective φ hφ_surj hrank
    have hN_bot : multilinearLocus Φ N = ⊥ := by
      rw [multilinearLocus, Ideal.span_eq_bot]
      rintro a ⟨t, v, hv, rfl⟩
      have hw : ∀ j, eF (v j) ∈ W := by
        intro j
        have hkj := hv j
        rw [Module.Grassmannian.toSubmodule_ofSurjective, LinearMap.mem_ker] at hkj
        exact (Submodule.Quotient.mk_eq_zero W).mp hkj
      have h0 := hWvan t (fun j ↦ eF (v j)) hw
      simp only [evalMultilinear, MultilinearMap.coe_mk]
      exact h0
    let qpair := Module.Grassmannian.schemeIdealLocusHomEquiv (R := R) (M := M) (k := c)
      (multilinearLocus Φ) (multilinearLocus_map Φ) F ⟨N, hN_bot⟩
    exact ⟨qpair.1, qpair.2⟩

/-! ### Proposition 2.3 (Part 2): Zariski closedness of polynomial slice rank -/

section SliceRankClosedness

universe u

private lemma list_prod_flatMap_replicate {α R : Type*} [CommMonoid R]
    (l : List α) (n : α → ℕ) (w : α → R) :
    ((l.flatMap fun x ↦ List.replicate (n x) x).map w).prod =
      (l.map fun x ↦ w x ^ n x).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, List.map_cons, List.prod_cons, ih]

private lemma list_length_flatMap_replicate {α : Type*} (l : List α) (n : α → ℕ) :
    (l.flatMap fun x ↦ List.replicate (n x) x).length = (l.map n).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_replicate, List.map_cons,
      List.sum_cons, ih]

/-- Deterministically list the `d` variables (with multiplicity) occurring in a degree-`d`
monomial `μ : HomogMonomial σ d`. -/
private noncomputable def monomialVarTuple {σ : Type*} [Fintype σ] {d : ℕ}
    (μ : HomogMonomial σ d) : Fin d → σ := by
  classical
  let l : List σ := (Finset.univ : Finset σ).toList.flatMap fun x ↦ List.replicate (μ.1 x) x
  have hlen : l.length = d := by
    rw [list_length_flatMap_replicate]
    have hsum : ((Finset.univ : Finset σ).toList.map fun x ↦ μ.1 x).sum = ∑ x : σ, μ.1 x := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hsum]
    simpa [Finsupp.degree_apply] using
      (Finsupp.sum_fintype μ.1 (fun _ n ↦ n) (fun _ ↦ rfl)).symm.trans μ.2
  exact fun i ↦ l[i.1]'(by omega)

private lemma prod_monomialVarTuple {σ R : Type*} [Fintype σ] [CommSemiring R] {d : ℕ}
    (μ : HomogMonomial σ d) (w : σ → R) :
    ∏ i : Fin d, w (monomialVarTuple μ i) = ∏ x : σ, w x ^ μ.1 x := by
  classical
  let l : List σ := (Finset.univ : Finset σ).toList.flatMap fun x ↦ List.replicate (μ.1 x) x
  have hlen : l.length = d := by
    rw [list_length_flatMap_replicate]
    have hsum : ((Finset.univ : Finset σ).toList.map fun x ↦ μ.1 x).sum = ∑ x : σ, μ.1 x := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hsum]
    simpa [Finsupp.degree_apply] using
      (Finsupp.sum_fintype μ.1 (fun _ n ↦ n) (fun _ ↦ rfl)).symm.trans μ.2
  have hlhs : ∏ i : Fin d, w (monomialVarTuple μ i) = (l.map w).prod := by
    have h1 : ∏ i : Fin l.length, w l[i.1] = (l.map w).prod := by
      rw [← List.prod_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro n h1 h2; simp
    rw [← h1]
    refine Fintype.prod_equiv (finCongr hlen.symm) _ _ fun i ↦ ?_
    rfl
  rw [hlhs, list_prod_flatMap_replicate]
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- Same-universe version of Proposition 2.3 Part 2: over an algebraically closed field `F` of
characteristic zero, `{g ∈ R_d | C_1(g) ≤ s}` is Zariski closed. -/
private theorem isZariskiClosed_sliceRank_le_sameUniv {σ F : Type u} [Fintype σ] [Field F]
    [IsAlgClosed F] [CharZero F] {d : ℕ} (hd : 1 ≤ d) (s : ℕ) :
    IsZariskiClosed d
      {g : MvPolynomial.homogeneousSubmodule σ F d | oneCutComplexity 1 d g.1 ≤ s} := by
  classical
  by_cases hs : Fintype.card σ ≤ s
  · have heq : {g : MvPolynomial.homogeneousSubmodule σ F d | oneCutComplexity 1 d g.1 ≤ s} =
        Set.univ := by
      ext ⟨g, hg⟩
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (oneCutComplexity_one_le_card hg hd).trans hs
    rw [heq]
    exact isZariskiClosed_univ d
  push Not at hs
  let R := MvPolynomial (HomogMonomial σ d) F
  let Φ : Unit → MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ (σ → R)) R := fun _ ↦
    { toFun := fun v ↦
        ∑ μ : HomogMonomial σ d,
          X μ * ∑ π : Equiv.Perm (Fin d), ∏ i : Fin d, v (π i) (monomialVarTuple μ i)
      map_update_add' := fun v j x y ↦ by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        have hmem : π.symm j ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
        rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem,
          ← Finset.mul_prod_erase _ _ hmem]
        have hrest : ∀ i ∈ Finset.univ.erase (π.symm j),
            Function.update v j (x + y) (π i) (monomialVarTuple μ i) =
              v (π i) (monomialVarTuple μ i) ∧
            Function.update v j x (π i) (monomialVarTuple μ i) =
              v (π i) (monomialVarTuple μ i) ∧
            Function.update v j y (π i) (monomialVarTuple μ i) =
              v (π i) (monomialVarTuple μ i) := by
          intro i hi
          have hne : π i ≠ j := by
            intro h
            exact (Finset.mem_erase.mp hi).1 (by rw [← h, Equiv.symm_apply_apply])
          simp [Function.update_of_ne hne]
        have hp1 : ∏ i ∈ Finset.univ.erase (π.symm j),
              Function.update v j (x + y) (π i) (monomialVarTuple μ i) =
            ∏ i ∈ Finset.univ.erase (π.symm j), v (π i) (monomialVarTuple μ i) :=
          Finset.prod_congr rfl fun i hi ↦ (hrest i hi).1
        have hp2 : ∏ i ∈ Finset.univ.erase (π.symm j),
              Function.update v j x (π i) (monomialVarTuple μ i) =
            ∏ i ∈ Finset.univ.erase (π.symm j), v (π i) (monomialVarTuple μ i) :=
          Finset.prod_congr rfl fun i hi ↦ (hrest i hi).2.1
        have hp3 : ∏ i ∈ Finset.univ.erase (π.symm j),
              Function.update v j y (π i) (monomialVarTuple μ i) =
            ∏ i ∈ Finset.univ.erase (π.symm j), v (π i) (monomialVarTuple μ i) :=
          Finset.prod_congr rfl fun i hi ↦ (hrest i hi).2.2
        rw [hp1, hp2, hp3, Equiv.apply_symm_apply, Function.update_self, Function.update_self,
          Function.update_self, Pi.add_apply, add_mul]
      map_update_smul' := fun v j c x ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        have hmem : π.symm j ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
        rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem]
        have hp1 : ∏ i ∈ Finset.univ.erase (π.symm j),
              Function.update v j (c • x) (π i) (monomialVarTuple μ i) =
            ∏ i ∈ Finset.univ.erase (π.symm j),
              Function.update v j x (π i) (monomialVarTuple μ i) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hne : π i ≠ j := by
            intro h
            exact (Finset.mem_erase.mp hi).1 (by rw [← h, Equiv.symm_apply_apply])
          simp [Function.update_of_ne hne]
        rw [hp1, Equiv.apply_symm_apply, Function.update_self, Function.update_self,
          Pi.smul_apply, smul_eq_mul]
        ring }
  obtain ⟨J, hJ⟩ := exists_ideal_zeroLocus_of_multilinearLocus (ι := HomogMonomial σ d) (κ := σ)
    (F := F) (m := d) (c := s) Φ
  rw [isZariskiClosed_iff]
  refine ⟨J, ?_⟩
  ext v
  constructor
  · rintro ⟨⟨g, hg⟩, hle, rfl⟩
    rw [hJ]
    simp only [Set.mem_ofPred_eq]
    have hw : HasOneCutWidth 1 d g s := (hasOneCutWidth_oneCutComplexity hg hd).mono hle
    obtain ⟨W, hcodim, hWvan⟩ := (hasOneCutWidth_one_iff_exists_vanishingSubspace hg hd).mp hw
    have hdim_ge : Fintype.card σ - s ≤ Module.finrank F W := by
      rw [subspaceCodim_eq_card_sub] at hcodim
      have hle_card : Module.finrank F W ≤ Fintype.card σ := by
        simpa [Module.finrank_pi] using Submodule.finrank_le W
      omega
    let bW := Module.finBasis F W
    let W' : Submodule F (σ → F) :=
      Submodule.span F
        (Set.range fun i : Fin (Fintype.card σ - s) ↦ (bW ⟨i.1, by omega⟩ : σ → F))
    have hW'le : W' ≤ W := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact (bW ⟨i.1, by omega⟩).2
    have hW'dim : Module.finrank F W' = Fintype.card σ - s := by
      have hli : LinearIndependent F
          (fun i : Fin (Fintype.card σ - s) ↦ (bW ⟨i.1, by omega⟩ : σ → F)) := by
        have hliW : LinearIndependent F
            (fun i : Fin (Fintype.card σ - s) ↦ bW ⟨i.1, by omega⟩) :=
          bW.linearIndependent.comp (fun i : Fin (Fintype.card σ - s) ↦ ⟨i.1, by omega⟩)
            (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        exact hliW.map' W.subtype (Submodule.ker_subtype W)
      simpa [W', Fintype.card_fin] using finrank_span_eq_card hli
    refine ⟨W', ?_, ?_⟩
    · have hcard := Submodule.finrank_quotient_add_finrank W'
      rw [hW'dim, Module.finrank_pi] at hcard
      omega
    · intro _ w hw'
      have hvan' : ∀ u ∈ W', MvPolynomial.eval u g = 0 := fun u hu ↦ hWvan u (hW'le hu)
      have heval_form :
          ∑ α : Fin d → σ,
              aeval (homogCoords σ F d ⟨g, hg⟩)
                (Φ () (fun j ↦ Pi.single (α j) (1 : R))) * ∏ j : Fin d, w j (α j) =
            ∑ μ : HomogMonomial σ d,
              g.coeff μ.1 * ∑ π : Equiv.Perm (Fin d),
                ∏ i : Fin d, w (π i) (monomialVarTuple μ i) := by
        have hcoeff : ∀ α : Fin d → σ,
            aeval (homogCoords σ F d ⟨g, hg⟩)
                (Φ () (fun j ↦ Pi.single (α j) (1 : R))) =
              ∑ μ : HomogMonomial σ d, g.coeff μ.1 *
                ∑ π : Equiv.Perm (Fin d),
                  ∏ i : Fin d, (if α (π i) = monomialVarTuple μ i then (1 : F) else 0) := by
          intro α
          simp only [Φ, MultilinearMap.coe_mk, map_sum, map_mul, aeval_X, homogCoords_apply,
            map_prod]
          refine Finset.sum_congr rfl fun μ _ ↦ congrArg (g.coeff μ.1 * ·) ?_
          refine Finset.sum_congr rfl fun π _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
          by_cases h : monomialVarTuple μ i = α (π i)
          · rw [h]; simp
          · simp [Ne.symm h]
        simp_rw [hcoeff]
        calc
          ∑ α : Fin d → σ,
              (∑ μ : HomogMonomial σ d, g.coeff μ.1 *
                ∑ π : Equiv.Perm (Fin d),
                  ∏ i : Fin d, (if α (π i) = monomialVarTuple μ i then (1 : F) else 0)) *
                ∏ j : Fin d, w j (α j)
            = ∑ μ : HomogMonomial σ d, g.coeff μ.1 *
                ∑ π : Equiv.Perm (Fin d),
                  ∑ α : Fin d → σ,
                    (∏ i : Fin d, (if α (π i) = monomialVarTuple μ i then (1 : F) else 0)) *
                      ∏ j : Fin d, w j (α j) := by
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun μ _ ↦ ?_
                simp_rw [mul_assoc, ← Finset.mul_sum]
                congr 1
                simp_rw [Finset.sum_mul]
                exact Finset.sum_comm
          _ = ∑ μ : HomogMonomial σ d, g.coeff μ.1 *
                ∑ π : Equiv.Perm (Fin d), ∏ i : Fin d, w (π i) (monomialVarTuple μ i) := by
                refine Finset.sum_congr rfl fun μ _ ↦ congrArg (g.coeff μ.1 * ·) ?_
                refine Finset.sum_congr rfl fun π _ ↦ ?_
                let α0 : Fin d → σ := fun j ↦ monomialVarTuple μ (π.symm j)
                rw [Finset.sum_eq_single α0]
                · have h1 : ∏ i : Fin d,
                      (if α0 (π i) = monomialVarTuple μ i then (1 : F) else 0) = 1 :=
                    Finset.prod_eq_one fun i _ ↦ by simp [α0]
                  rw [h1, one_mul]
                  exact (Fintype.prod_equiv π _ _ fun i ↦ by simp [α0]).symm
                · intro α _ hne
                  have hex : ∃ i : Fin d, α (π i) ≠ monomialVarTuple μ i := by
                    by_contra hall
                    push Not at hall
                    apply hne
                    ext j
                    simpa [α0] using hall (π.symm j)
                  rcases hex with ⟨i, hi⟩
                  have h0 : ∏ k : Fin d,
                      (if α (π k) = monomialVarTuple μ k then (1 : F) else 0) = 0 :=
                    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
                  rw [h0, zero_mul]
                · intro h; exact absurd (Finset.mem_univ _) h
      rw [heval_form]
      let P : MvPolynomial (Fin d) F :=
        ∑ μ : HomogMonomial σ d,
          C (g.coeff μ.1) * ∏ i : Fin d, ∑ j : Fin d, C (w j (monomialVarTuple μ i)) * X j
      have hP_eval : ∀ t : Fin d → F, MvPolynomial.eval t P = 0 := by
        intro t
        have hlin : (∑ j : Fin d, t j • w j) ∈ W' :=
          Submodule.sum_mem W' fun j _ ↦ W'.smul_mem (t j) (hw' j)
        have hgeval : MvPolynomial.eval (∑ j : Fin d, t j • w j) g =
            ∑ μ : HomogMonomial σ d,
              g.coeff μ.1 * ∏ x : σ, (∑ j : Fin d, t j • w j) x ^ μ.1 x := by
          rw [MvPolynomial.eval_eq']
          have hsub : g.support ⊆ Finset.univ.image (fun μ : HomogMonomial σ d ↦ μ.1) := by
            intro m hm
            have hdeg : m.degree = d := by
              by_contra hne
              exact Finsupp.mem_support_iff.mp hm (hg.coeff_eq_zero hne)
            exact Finset.mem_image.mpr ⟨⟨m, hdeg⟩, Finset.mem_univ _, rfl⟩
          rw [Finset.sum_subset hsub (fun m _ hm ↦ by simp [Finsupp.notMem_support_iff.mp hm])]
          rw [Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]
        have hPeq : MvPolynomial.eval t P = MvPolynomial.eval (∑ j : Fin d, t j • w j) g := by
          rw [hgeval]
          simp only [P, map_sum, map_mul, eval_C, map_prod, eval_X]
          refine Finset.sum_congr rfl fun μ _ ↦ congrArg (g.coeff μ.1 * ·) ?_
          rw [← prod_monomialVarTuple]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        rw [hPeq]
        exact hvan' _ hlin
      have hP0 : P = 0 := MvPolynomial.funext fun t ↦ by rw [hP_eval t, map_zero]
      let m1 : Fin d →₀ ℕ := ∑ j : Fin d, Finsupp.single j 1
      have hcoeff0 : P.coeff m1 = 0 := by rw [hP0]; simp
      rw [← hcoeff0]
      simp only [P, coeff_sum, coeff_C_mul]
      refine Finset.sum_congr rfl fun μ _ ↦ congrArg (g.coeff μ.1 * ·) ?_
      rw [Fintype.prod_sum, coeff_sum]
      have hterm : ∀ f : Fin d → Fin d,
          (∏ i : Fin d, C (w (f i) (monomialVarTuple μ i)) * X (f i)).coeff m1 =
            if Function.Bijective f then ∏ i : Fin d, w (f i) (monomialVarTuple μ i) else 0 := by
        intro f
        rw [Finset.prod_mul_distrib, ← map_prod, coeff_C_mul]
        have hXprod : (∏ i : Fin d, (X (f i) : MvPolynomial (Fin d) F)) =
            monomial (∑ i : Fin d, Finsupp.single (f i) 1) 1 := by
          simp_rw [MvPolynomial.X]
          rw [MvPolynomial.monomial_sum_one]
        rw [hXprod, coeff_monomial]
        have hbij : ∑ i : Fin d, Finsupp.single (f i) 1 = m1 ↔ Function.Bijective f := by
          constructor
          · intro heq
            have hsurj : Function.Surjective f := by
              intro j
              have hj := congrArg (fun g : Fin d →₀ ℕ ↦ g j) heq
              have hval : ∀ (s : Finset (Fin d)) (g : Fin d → Fin d),
                  (∑ i ∈ s, Finsupp.single (g i) (1 : ℕ)) j =
                    ∑ i ∈ s, if g i = j then (1 : ℕ) else 0 := fun s g ↦ by
                induction s using Finset.induction_on with
                | empty => simp
                | insert a s ha ih =>
                  simp [Finset.sum_insert ha, Finsupp.single_apply]
              rw [hval Finset.univ f,
                show m1 j = ∑ x : Fin d, if x = j then (1 : ℕ) else 0 from
                  hval Finset.univ id] at hj
              have h1 : (∑ x : Fin d, if x = j then (1 : ℕ) else 0) = 1 := by simp
              rw [h1] at hj
              by_contra hnone
              push Not at hnone
              have h0 : (∑ i : Fin d, if f i = j then (1 : ℕ) else 0) = 0 :=
                Finset.sum_eq_zero fun i _ ↦ by simp [hnone i]
              omega
            exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
          · intro hbij
            exact Fintype.sum_equiv (Equiv.ofBijective f hbij) _ _ (fun _ ↦ rfl)
        by_cases hf : Function.Bijective f
        · simp only [hf, hbij.mpr hf, ↓reduceIte, mul_one]
        · have hne : ∑ i : Fin d, Finsupp.single (f i) 1 ≠ m1 := fun h ↦ hf (hbij.mp h)
          simp only [hf, hne, ↓reduceIte, mul_zero]
      simp_rw [hterm]
      symm
      rw [← Finset.sum_filter]
      let ePerm : Equiv.Perm (Fin d) ≃
          {f : Fin d → Fin d // f ∈ Finset.univ.filter Function.Bijective} :=
        { toFun := fun π ↦ ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.bijective⟩⟩
          invFun := fun f ↦ Equiv.ofBijective f.1 (Finset.mem_filter.mp f.2).2
          left_inv := fun π ↦ by ext i; rfl
          right_inv := fun f ↦ by ext i; rfl }
      rw [← Finset.sum_coe_sort]
      exact (Fintype.sum_equiv ePerm _ _ (fun _ ↦ rfl)).symm
  · intro hv
    rw [hJ] at hv
    rcases hv with ⟨W, hWdim, hWvan⟩
    let gsub : MvPolynomial.homogeneousSubmodule σ F d := (homogCoords σ F d).symm v
    have hv_eq : homogCoords σ F d gsub = v := (homogCoords σ F d).apply_symm_apply v
    refine ⟨gsub, ?_, hv_eq⟩
    have hWvan_eval : ∀ u ∈ W, MvPolynomial.eval u gsub.1 = 0 := by
      intro u hu
      have hdiag := hWvan () (fun _ ↦ u) (fun _ ↦ hu)
      rw [← hv_eq] at hdiag
      have hcoeff : ∀ α : Fin d → σ,
          aeval (homogCoords σ F d gsub)
              (Φ () (fun j ↦ Pi.single (α j) (1 : R))) =
            ∑ μ : HomogMonomial σ d, gsub.1.coeff μ.1 *
              ∑ π : Equiv.Perm (Fin d),
                ∏ i : Fin d, (if α (π i) = monomialVarTuple μ i then (1 : F) else 0) := by
        intro α
        simp only [Φ, MultilinearMap.coe_mk, map_sum, map_mul, aeval_X, homogCoords_apply,
          map_prod]
        refine Finset.sum_congr rfl fun μ _ ↦ congrArg (gsub.1.coeff μ.1 * ·) ?_
        refine Finset.sum_congr rfl fun π _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases h : monomialVarTuple μ i = α (π i)
        · rw [h]; simp
        · simp [Ne.symm h]
      have hdiag' :
          ∑ μ : HomogMonomial σ d,
              gsub.1.coeff μ.1 * ∑ π : Equiv.Perm (Fin d),
                ∏ i : Fin d, u (monomialVarTuple μ i) = 0 := by
        rw [← hdiag]
        simp_rw [hcoeff]
        symm
        calc
          ∑ α : Fin d → σ,
              (∑ μ : HomogMonomial σ d, gsub.1.coeff μ.1 *
                ∑ π : Equiv.Perm (Fin d),
                  ∏ i : Fin d, (if α (π i) = monomialVarTuple μ i then (1 : F) else 0)) *
                ∏ j : Fin d, u (α j)
            = ∑ μ : HomogMonomial σ d, gsub.1.coeff μ.1 *
                ∑ π : Equiv.Perm (Fin d),
                  ∑ α : Fin d → σ,
                    (∏ i : Fin d, (if α (π i) = monomialVarTuple μ i then (1 : F) else 0)) *
                      ∏ j : Fin d, u (α j) := by
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun μ _ ↦ ?_
                simp_rw [mul_assoc, ← Finset.mul_sum]
                congr 1
                simp_rw [Finset.sum_mul]
                exact Finset.sum_comm
          _ = ∑ μ : HomogMonomial σ d, gsub.1.coeff μ.1 *
                ∑ π : Equiv.Perm (Fin d), ∏ i : Fin d, u (monomialVarTuple μ i) := by
                refine Finset.sum_congr rfl fun μ _ ↦ congrArg (gsub.1.coeff μ.1 * ·) ?_
                refine Finset.sum_congr rfl fun π _ ↦ ?_
                let α0 : Fin d → σ := fun j ↦ monomialVarTuple μ (π.symm j)
                rw [Finset.sum_eq_single α0]
                · have h1 : ∏ i : Fin d,
                      (if α0 (π i) = monomialVarTuple μ i then (1 : F) else 0) = 1 :=
                    Finset.prod_eq_one fun i _ ↦ by simp [α0]
                  rw [h1, one_mul]
                  exact (Fintype.prod_equiv π _ _ fun i ↦ by simp [α0]).symm
                · intro α _ hne
                  have hex : ∃ i : Fin d, α (π i) ≠ monomialVarTuple μ i := by
                    by_contra hall
                    push Not at hall
                    apply hne
                    ext j
                    simpa [α0] using hall (π.symm j)
                  rcases hex with ⟨i, hi⟩
                  have h0 : ∏ k : Fin d,
                      (if α (π k) = monomialVarTuple μ k then (1 : F) else 0) = 0 :=
                    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
                  rw [h0, zero_mul]
                · intro h; exact absurd (Finset.mem_univ _) h
      have hfac :
          ∑ μ : HomogMonomial σ d,
              gsub.1.coeff μ.1 * ∑ π : Equiv.Perm (Fin d),
                ∏ i : Fin d, u (monomialVarTuple μ i) =
            (Nat.factorial d : F) * MvPolynomial.eval u gsub.1 := by
        have hgeval : MvPolynomial.eval u gsub.1 =
            ∑ μ : HomogMonomial σ d, gsub.1.coeff μ.1 * ∏ x : σ, u x ^ μ.1 x := by
          rw [MvPolynomial.eval_eq']
          have hsub : gsub.1.support ⊆ Finset.univ.image (fun μ : HomogMonomial σ d ↦ μ.1) := by
            intro m hm
            have hdeg : m.degree = d := by
              by_contra hne
              exact Finsupp.mem_support_iff.mp hm (gsub.2.coeff_eq_zero hne)
            exact Finset.mem_image.mpr ⟨⟨m, hdeg⟩, Finset.mem_univ _, rfl⟩
          rw [Finset.sum_subset hsub (fun m _ hm ↦ by simp [Finsupp.notMem_support_iff.mp hm])]
          rw [Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]
        rw [hgeval, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, prod_monomialVarTuple]
        ring
      rw [hfac] at hdiag'
      have hne0 : (Nat.factorial d : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      exact (mul_eq_zero.mp hdiag').resolve_left hne0
    have hcodim : subspaceCodim W = s := by
      have hcard := Submodule.finrank_quotient_add_finrank W
      rw [hWdim, Module.finrank_pi] at hcard
      rw [subspaceCodim_eq_card_sub]
      omega
    exact oneCutComplexity_le
      ((hasOneCutWidth_one_iff_exists_vanishingSubspace gsub.2 hd).mpr ⟨W, hcodim.le, hWvan_eval⟩)

/-- **Proposition 2.3, Part 2 (`prop:slice-geometry`, affine cone)**: Over an algebraically closed
field `F` of characteristic zero, the locus `{g ∈ R_d | C_1(g) ≤ s}` is Zariski closed in `R_d`. -/
theorem isZariskiClosed_sliceRank_le {σ : Type*} {F : Type u} [Fintype σ] [Field F]
    [IsAlgClosed F] [CharZero F] {d : ℕ} (hd : 1 ≤ d) (s : ℕ) :
    IsZariskiClosed d
      {g : MvPolynomial.homogeneousSubmodule σ F d | oneCutComplexity 1 d g.1 ≤ s} := by
  let e : σ ≃ ULift.{u} (Fin (Fintype.card σ)) :=
    (Fintype.equivFin σ).trans Equiv.ulift.symm
  let L : MvPolynomial.homogeneousSubmodule σ F d →ₗ[F]
      MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (Fintype.card σ))) F d :=
    { toFun := fun g ↦ ⟨MvPolynomial.rename e g.1, isHomogeneous_rename e g.2⟩
      map_add' := fun a b ↦ by ext; simp
      map_smul' := fun c a ↦ by ext; simp }
  have hbase := isZariskiClosed_sliceRank_le_sameUniv
    (σ := ULift.{u} (Fin (Fintype.card σ))) (F := F) hd s
  have hpre := isZariskiClosed_preimage_linearMap L hbase
  convert hpre using 1
  ext ⟨g, hg⟩
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  change oneCutComplexity 1 d g ≤ s ↔ oneCutComplexity 1 d (MvPolynomial.rename e g) ≤ s
  rw [oneCutComplexity_rename_equiv e]

/-- **Proposition 2.3, Part 2 (`prop:slice-geometry`, projective locus)**: Over an algebraically
closed field `F` of characteristic zero, the projective locus `{[g] ∈ ℙ(R_d) | C_1(g) ≤ s}` is
Zariski closed (`main.tex:264-275`). -/
theorem isProjZariskiClosed_sliceRank_le {σ F : Type*} [Fintype σ] [Field F]
    [IsAlgClosed F] [CharZero F] {d : ℕ} (hd : 1 ≤ d) (s : ℕ) :
    IsProjZariskiClosed d
      {p : Projectivization F (MvPolynomial.homogeneousSubmodule σ F d) |
        oneCutComplexity 1 d p.rep.1 ≤ s} := by
  refine isProjZariskiClosed_of_cone_isZariskiClosed ?_ (isZariskiClosed_sliceRank_le hd s)
  intro c g hc hle
  change oneCutComplexity 1 d (c • g.1) ≤ s
  rw [oneCutComplexity_smul hc]
  exact hle

/-- Because `{g ∈ R_d | C_1(g) ≤ s}` is Zariski closed, border slice rank equals exact slice rank:
`\underline{C}_1(g) = C_1(g)` (`main.tex:264-275`). -/
theorem borderOneCutComplexity_one_eq_oneCutComplexity {σ F : Type*} [Fintype σ] [Field F]
    [IsAlgClosed F] [CharZero F] {d : ℕ} (hd : 1 ≤ d) {g : MvPolynomial σ F}
    (hg : g.IsHomogeneous d) :
    borderOneCutComplexity 1 d g = oneCutComplexity 1 d g := by
  apply le_antisymm (borderOneCutComplexity_le_oneCutComplexity hg hd)
  set s := borderOneCutComplexity 1 d g
  have hs : HasBorderOneCutWidth 1 d g s :=
    hasBorderOneCutWidth_borderOneCutComplexity hg hd
  rw [hasBorderOneCutWidth_iff] at hs
  obtain ⟨_, hmem⟩ := hs
  have hcl : IsZariskiClosed d
      {f : MvPolynomial.homogeneousSubmodule σ F d | oneCutComplexity 1 d f.1 ≤ s} :=
    isZariskiClosed_sliceRank_le hd s
  have hsub : {f : MvPolynomial.homogeneousSubmodule σ F d | HasOneCutWidth 1 d f.1 s} ⊆
      {f : MvPolynomial.homogeneousSubmodule σ F d | oneCutComplexity 1 d f.1 ≤ s} :=
    fun _ hf ↦ oneCutComplexity_le hf
  exact zariskiClosure_minimal hsub hcl hmem

end SliceRankClosedness

/-! ### Zariski closedness of the rank-one product locus `{g ∈ R_d | C_k(g) ≤ 1}` -/

section RankOneClosedness

universe u

/-- If all `n × n` minors of an `ι × Fin n` matrix over a field vanish, then its columns are
linearly dependent. -/
private lemma exists_ne_zero_mulVec_eq_zero_of_forall_det_eq_zero
    {ι F : Type*} [Finite ι] [Field F] {n : ℕ}
    (M : Matrix ι (Fin n) F)
    (hdet : ∀ r : Fin n → ι, (M.submatrix r id).det = 0) :
    ∃ v : Fin n → F, v ≠ 0 ∧ M.mulVec v = 0 := by
  classical
  by_contra hno
  push Not at hno
  have hspan : Submodule.span F (Set.range fun a : ι ↦ M a) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ_ne, hφ_ker⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
    let v : Fin n → F := fun b ↦ φ (Pi.single b 1)
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hφ_ne
      apply LinearMap.ext
      intro w
      have hw : w = ∑ b : Fin n, w b • Pi.single b (1 : F) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hw, map_sum]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [map_smul, show φ (Pi.single b 1) = v b from rfl, hv0, Pi.zero_apply, smul_zero]
    have hMv : M.mulVec v = 0 := by
      ext a
      have ha : M a ∈ Submodule.span F (Set.range fun a : ι ↦ M a) :=
        Submodule.subset_span ⟨a, rfl⟩
      have h0 : φ (M a) = 0 := by
        have hmem : φ (M a) ∈ Submodule.map φ (Submodule.span F (Set.range fun a : ι ↦ M a)) :=
          Submodule.mem_map_of_mem ha
        rw [hφ_ker] at hmem
        exact hmem
      have hdecomp : M a = ∑ b : Fin n, M a b • Pi.single b (1 : F) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum] at h0
      simpa [Matrix.mulVec, dotProduct, v, map_smul, smul_eq_mul] using h0
    exact hno v hv_ne hMv
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent F (Set.range fun a : ι ↦ M a)
  have hspan_s : Submodule.span F s = ⊤ := hs_span.trans hspan
  let b : Module.Basis s F (Fin n → F) :=
    Module.Basis.mk hs_li (by rw [Subtype.range_coe]; exact hspan_s.ge)
  have hs_fin : s.Finite := (Set.finite_range fun a : ι ↦ M a).subset hs_sub
  have : Fintype s := hs_fin.fintype
  have hcard_s : Fintype.card s = n := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi, Fintype.card_fin] at h1
    exact h1.symm
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  choose r hr using fun j : Fin n ↦ hs_sub (e j).2
  let M' : Matrix (Fin n) (Fin n) F := M.submatrix r id
  have hrow_li : LinearIndependent F (fun j : Fin n ↦ M' j) := by
    have hfun : (fun j : Fin n ↦ M' j) = (fun j : Fin n ↦ (e j : Fin n → F)) := by
      ext j k
      exact congrFun (hr j) k
    rw [hfun]
    exact hs_li.comp e e.injective
  have hdet_ne : M'.det ≠ 0 := by
    intro h0
    obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    have hlin : ∑ j : Fin n, w j • M' j = 0 := by
      ext k
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congrFun hw0 k
    have hzero := (Fintype.linearIndependent_iff.mp hrow_li) w hlin
    exact hw_ne (funext hzero)
  exact hdet_ne (hdet r)

/-- Coefficient of degree-`d` monomial `μ` in `p * monomial ν 1` when `p` has coefficient vector
`v : HomogMonomial σ k → R`. -/
private noncomputable def mulMonomialCoeff {σ R : Type*} [Fintype σ] [CommRing R] {k d : ℕ}
    (μ : HomogMonomial σ d) (v : HomogMonomial σ k → R) (ν : HomogMonomial σ (d - k)) : R := by
  classical
  exact ∑ α : HomogMonomial σ k, if α.1 + ν.1 = μ.1 then v α else 0

private lemma mulMonomialCoeff_add {σ R : Type*} [Fintype σ] [CommRing R] {k d : ℕ}
    (μ : HomogMonomial σ d) (v w : HomogMonomial σ k → R) (ν : HomogMonomial σ (d - k)) :
    mulMonomialCoeff μ (v + w) ν = mulMonomialCoeff μ v ν + mulMonomialCoeff μ w ν := by
  classical
  simp only [mulMonomialCoeff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ by split_ifs <;> simp

private lemma mulMonomialCoeff_smul {σ R : Type*} [Fintype σ] [CommRing R] {k d : ℕ}
    (μ : HomogMonomial σ d) (c : R) (v : HomogMonomial σ k → R) (ν : HomogMonomial σ (d - k)) :
    mulMonomialCoeff μ (c • v) ν = c * mulMonomialCoeff μ v ν := by
  classical
  simp only [mulMonomialCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ by split_ifs <;> simp

private lemma mulMonomialCoeff_eq_coeff_mul {σ F : Type*} [Fintype σ] [Field F] {k d : ℕ}
    (hkd : k ≤ d) (p : MvPolynomial.homogeneousSubmodule σ F k)
    (ν : HomogMonomial σ (d - k)) (μ : HomogMonomial σ d) :
    mulMonomialCoeff μ (homogCoords σ F k p) ν =
      (p.1 * MvPolynomial.monomial ν.1 (1 : F)).coeff μ.1 := by
  classical
  rw [MvPolynomial.coeff_mul_monomial']
  simp only [mulMonomialCoeff, homogCoords_apply]
  by_cases hle : ν.1 ≤ μ.1
  · simp only [hle, ↓reduceIte]
    have hdeg : (μ.1 - ν.1).degree = k := by
      have hadd : (μ.1 - ν.1) + ν.1 = μ.1 := tsub_add_cancel_of_le hle
      have htot := congrArg Finsupp.degree hadd
      rw [map_add, μ.2, ν.2] at htot
      omega
    let α0 : HomogMonomial σ k := ⟨μ.1 - ν.1, hdeg⟩
    rw [Finset.sum_eq_single α0]
    · simp [α0, tsub_add_cancel_of_le hle]
    · intro α _ hne
      have hneq : α.1 + ν.1 ≠ μ.1 := by
        intro heq
        apply hne
        ext x
        have hx := congrArg (fun f : σ →₀ ℕ ↦ f x) heq
        simp only [Finsupp.add_apply, α0, Finsupp.tsub_apply] at hx ⊢
        omega
      simp [hneq]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hle, ↓reduceIte]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hneq : α.1 + ν.1 ≠ μ.1 := by
      intro heq
      apply hle
      rw [← heq]
      exact le_add_self
    simp [hneq]

/-- Same-universe Zariski closedness of `{g ∈ R_d | C_k(g) ≤ 1}` over an algebraically closed
field `F`. -/
private theorem isZariskiClosed_oneCutComplexity_le_one_sameUniv {σ F : Type u} [Fintype σ]
    [Field F] [IsAlgClosed F] {k d : ℕ} (hkd : k ≤ d) :
    IsZariskiClosed d
      {g : MvPolynomial.homogeneousSubmodule σ F d | oneCutComplexity k d g.1 ≤ 1} := by
  classical
  set n₁ := Fintype.card (HomogMonomial σ k)
  set n₂ := Fintype.card (HomogMonomial σ (d - k))
  by_cases hn₁ : n₁ = 0
  · have : IsEmpty (HomogMonomial σ k) := Fintype.card_eq_zero_iff.mp hn₁
    rw [isZariskiClosed_iff]
    refine ⟨Ideal.span (Set.range (X : HomogMonomial σ d → MvPolynomial (HomogMonomial σ d) F)), ?_⟩
    ext v
    simp only [MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq, Set.forall_mem_range, aeval_X]
    constructor
    · rintro ⟨⟨g, hg⟩, hle, rfl⟩ μ
      have hw := (hasOneCutWidth_oneCutComplexity hg hkd).mono hle
      rw [hasOneCutWidth_iff] at hw
      rcases hw with ⟨p, q, hp, _, rfl⟩
      have hp0 : ∀ i, p i = 0 := by
        intro i
        ext m
        by_cases hm : m.degree = k
        · exact isEmptyElim (⟨m, hm⟩ : HomogMonomial σ k)
        · exact (hp i).coeff_eq_zero hm
      simp [hp0]
    · intro h0
      refine ⟨0, ?_, ?_⟩
      · change oneCutComplexity k d (0 : MvPolynomial σ F) ≤ 1
        rw [oneCutComplexity_zero]
        exact Nat.zero_le 1
      · ext μ
        simp [homogCoords_apply, h0 μ]
  have hn₁_pos : 1 ≤ n₁ := Nat.pos_of_ne_zero hn₁
  let R := MvPolynomial (HomogMonomial σ d) F
  let κ := HomogMonomial σ k
  let e₂ : Fin n₂ ≃ HomogMonomial σ (d - k) := (Fintype.equivFin (HomogMonomial σ (d - k))).symm
  let matOf (r : Fin (n₂ + 1) → HomogMonomial σ d) (v : Fin n₂ → (κ → R)) :
      Matrix (Fin (n₂ + 1)) (Fin (n₂ + 1)) R :=
    Matrix.of fun a b ↦
      Fin.cases (X (r a)) (fun j ↦ mulMonomialCoeff (r a) (v j) (e₂ j)) b
  let Φ : (Fin (n₂ + 1) → HomogMonomial σ d) →
      MultilinearMap (RingHom.id R) (fun _ : Fin n₂ ↦ (κ → R)) R := fun r ↦
    { toFun := fun v ↦ (matOf r v).det
      map_update_add' := fun v j x y ↦ by
        have hcol : matOf r (Function.update v j (x + y)) =
            (matOf r v).updateCol j.succ
              ((fun a ↦ mulMonomialCoeff (r a) x (e₂ j)) +
                (fun a ↦ mulMonomialCoeff (r a) y (e₂ j))) := by
          apply Matrix.ext; intro a b
          refine Fin.cases ?_ ?_ b
          · simp [matOf, Matrix.updateCol_ne (Fin.succ_ne_zero j).symm]
          · intro j'
            by_cases hjj : j' = j
            · subst hjj
              simp only [matOf, Matrix.of_apply, Fin.cases_succ, Function.update_self,
                Matrix.updateCol_self, Pi.add_apply]
              exact mulMonomialCoeff_add (r a) x y (e₂ j')
            · have hne : j'.succ ≠ j.succ := fun h ↦ hjj (Fin.succ_inj.mp h)
              simp [matOf, Matrix.updateCol_ne hne, Function.update_of_ne hjj]
        have hx : matOf r (Function.update v j x) =
            (matOf r v).updateCol j.succ (fun a ↦ mulMonomialCoeff (r a) x (e₂ j)) := by
          apply Matrix.ext; intro a b
          refine Fin.cases ?_ ?_ b
          · simp [matOf, Matrix.updateCol_ne (Fin.succ_ne_zero j).symm]
          · intro j'
            by_cases hjj : j' = j
            · subst hjj; simp [matOf]
            · have hne : j'.succ ≠ j.succ := fun h ↦ hjj (Fin.succ_inj.mp h)
              simp [matOf, Matrix.updateCol_ne hne, Function.update_of_ne hjj]
        have hy : matOf r (Function.update v j y) =
            (matOf r v).updateCol j.succ (fun a ↦ mulMonomialCoeff (r a) y (e₂ j)) := by
          apply Matrix.ext; intro a b
          refine Fin.cases ?_ ?_ b
          · simp [matOf, Matrix.updateCol_ne (Fin.succ_ne_zero j).symm]
          · intro j'
            by_cases hjj : j' = j
            · subst hjj; simp [matOf]
            · have hne : j'.succ ≠ j.succ := fun h ↦ hjj (Fin.succ_inj.mp h)
              simp [matOf, Matrix.updateCol_ne hne, Function.update_of_ne hjj]
        rw [hcol, hx, hy, Matrix.det_updateCol_add]
      map_update_smul' := fun v j c x ↦ by
        have hcol : matOf r (Function.update v j (c • x)) =
            (matOf r v).updateCol j.succ (c • fun a ↦ mulMonomialCoeff (r a) x (e₂ j)) := by
          apply Matrix.ext; intro a b
          refine Fin.cases ?_ ?_ b
          · simp [matOf, Matrix.updateCol_ne (Fin.succ_ne_zero j).symm]
          · intro j'
            by_cases hjj : j' = j
            · subst hjj
              simp only [matOf, Matrix.of_apply, Fin.cases_succ, Function.update_self,
                Matrix.updateCol_self, Pi.smul_apply, smul_eq_mul]
              exact mulMonomialCoeff_smul (r a) c x (e₂ j')
            · have hne : j'.succ ≠ j.succ := fun h ↦ hjj (Fin.succ_inj.mp h)
              simp [matOf, Matrix.updateCol_ne hne, Function.update_of_ne hjj]
        have hx : matOf r (Function.update v j x) =
            (matOf r v).updateCol j.succ (fun a ↦ mulMonomialCoeff (r a) x (e₂ j)) := by
          apply Matrix.ext; intro a b
          refine Fin.cases ?_ ?_ b
          · simp [matOf, Matrix.updateCol_ne (Fin.succ_ne_zero j).symm]
          · intro j'
            by_cases hjj : j' = j
            · subst hjj; simp [matOf]
            · have hne : j'.succ ≠ j.succ := fun h ↦ hjj (Fin.succ_inj.mp h)
              simp [matOf, Matrix.updateCol_ne hne, Function.update_of_ne hjj]
        rw [hcol, hx, Matrix.det_updateCol_smul]
        rfl }
  obtain ⟨J, hJ⟩ := exists_ideal_zeroLocus_of_multilinearLocus (ι := HomogMonomial σ d) (κ := κ)
    (F := F) (m := n₂) (c := n₁ - 1) Φ
  rw [isZariskiClosed_iff]
  refine ⟨J, ?_⟩
  let matF (g : MvPolynomial σ F) (r : Fin (n₂ + 1) → HomogMonomial σ d) (w : Fin n₂ → (κ → F)) :
      Matrix (Fin (n₂ + 1)) (Fin (n₂ + 1)) F :=
    Matrix.of fun a b ↦
      Fin.cases (g.coeff (r a).1) (fun j ↦ mulMonomialCoeff (r a) (w j) (e₂ j)) b
  have heval_det : ∀ (g : MvPolynomial.homogeneousSubmodule σ F d)
      (r : Fin (n₂ + 1) → HomogMonomial σ d) (w : Fin n₂ → (κ → F)),
      ∑ α : Fin n₂ → κ,
          aeval (homogCoords σ F d g)
            (Φ r (fun j ↦ Pi.single (α j) (1 : R))) * ∏ j : Fin n₂, w j (α j) =
        (matF g.1 r w).det := by
    intro g r w
    let Ψ : MultilinearMap (RingHom.id F) (fun _ : Fin n₂ ↦ (κ → F)) F :=
      { toFun := fun u ↦ (matF g.1 r u).det
        map_update_add' := fun u j x y ↦ by
          have hcol : matF g.1 r (Function.update u j (x + y)) =
              (matF g.1 r u).updateCol j.succ
                ((fun a ↦ mulMonomialCoeff (r a) x (e₂ j)) +
                  (fun a ↦ mulMonomialCoeff (r a) y (e₂ j))) := by
            apply Matrix.ext; intro a b
            refine Fin.cases ?_ ?_ b
            · simp [matF, Matrix.updateCol_ne (Fin.succ_ne_zero j).symm]
            · intro j'
              by_cases hjj : j' = j
              · subst hjj
                simp only [matF, Matrix.of_apply, Fin.cases_succ, Function.update_self,
                  Matrix.updateCol_self, Pi.add_apply]
                exact mulMonomialCoeff_add (r a) x y (e₂ j')
              · have hne : j'.succ ≠ j.succ := fun h ↦ hjj (Fin.succ_inj.mp h)
                simp [matF, Matrix.updateCol_ne hne, Function.update_of_ne hjj]
          have hx : matF g.1 r (Function.update u j x) =
              (matF g.1 r u).updateCol j.succ (fun a ↦ mulMonomialCoeff (r a) x (e₂ j)) := by
            apply Matrix.ext; intro a b
            refine Fin.cases ?_ ?_ b
            · simp [matF, Matrix.updateCol_ne (Fin.succ_ne_zero j).symm]
            · intro j'
              by_cases hjj : j' = j
              · subst hjj; simp [matF]
              · have hne : j'.succ ≠ j.succ := fun h ↦ hjj (Fin.succ_inj.mp h)
                simp [matF, Matrix.updateCol_ne hne, Function.update_of_ne hjj]
          have hy : matF g.1 r (Function.update u j y) =
              (matF g.1 r u).updateCol j.succ (fun a ↦ mulMonomialCoeff (r a) y (e₂ j)) := by
            apply Matrix.ext; intro a b
            refine Fin.cases ?_ ?_ b
            · simp [matF, Matrix.updateCol_ne (Fin.succ_ne_zero j).symm]
            · intro j'
              by_cases hjj : j' = j
              · subst hjj; simp [matF]
              · have hne : j'.succ ≠ j.succ := fun h ↦ hjj (Fin.succ_inj.mp h)
                simp [matF, Matrix.updateCol_ne hne, Function.update_of_ne hjj]
          rw [hcol, hx, hy, Matrix.det_updateCol_add]
        map_update_smul' := fun u j c x ↦ by
          have hcol : matF g.1 r (Function.update u j (c • x)) =
              (matF g.1 r u).updateCol j.succ (c • fun a ↦ mulMonomialCoeff (r a) x (e₂ j)) := by
            apply Matrix.ext; intro a b
            refine Fin.cases ?_ ?_ b
            · simp [matF, Matrix.updateCol_ne (Fin.succ_ne_zero j).symm]
            · intro j'
              by_cases hjj : j' = j
              · subst hjj
                simp only [matF, Matrix.of_apply, Fin.cases_succ, Function.update_self,
                  Matrix.updateCol_self, Pi.smul_apply, smul_eq_mul]
                exact mulMonomialCoeff_smul (r a) c x (e₂ j')
              · have hne : j'.succ ≠ j.succ := fun h ↦ hjj (Fin.succ_inj.mp h)
                simp [matF, Matrix.updateCol_ne hne, Function.update_of_ne hjj]
          have hx : matF g.1 r (Function.update u j x) =
              (matF g.1 r u).updateCol j.succ (fun a ↦ mulMonomialCoeff (r a) x (e₂ j)) := by
            apply Matrix.ext; intro a b
            refine Fin.cases ?_ ?_ b
            · simp [matF, Matrix.updateCol_ne (Fin.succ_ne_zero j).symm]
            · intro j'
              by_cases hjj : j' = j
              · subst hjj; simp [matF]
              · have hne : j'.succ ≠ j.succ := fun h ↦ hjj (Fin.succ_inj.mp h)
                simp [matF, Matrix.updateCol_ne hne, Function.update_of_ne hjj]
          rw [hcol, hx, Matrix.det_updateCol_smul]
          rfl }
    have hw_decomp : w = fun j ↦ ∑ x : κ, w j x • Pi.single x (1 : F) := by
      ext j y
      simp [Finset.sum_apply, Pi.single_apply]
    have hexp : Ψ w =
        ∑ α : Fin n₂ → κ, (∏ j : Fin n₂, w j (α j)) * Ψ (fun j ↦ Pi.single (α j) (1 : F)) := by
      conv_lhs => rw [hw_decomp]
      rw [MultilinearMap.map_sum_finset]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [MultilinearMap.map_smul_univ]
      rfl
    rw [show (matF g.1 r w).det = Ψ w from rfl, hexp]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [mul_comm]
    congr 1
    change (aeval (homogCoords σ F d g)).toRingHom (matOf r (fun j ↦ Pi.single (α j) 1)).det =
      (matF g.1 r (fun j ↦ Pi.single (α j) 1)).det
    rw [RingHom.map_det]
    congr 1
    apply Matrix.ext; intro a b
    refine Fin.cases ?_ ?_ b
    · simp [matOf, matF, homogCoords_apply]
    · intro j
      simp only [matOf, matF, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Fin.cases_succ, mulMonomialCoeff]
      rw [map_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      split_ifs
      · by_cases hβα : β = α j
        · subst hβα; simp
        · simp [Pi.single_eq_of_ne hβα]
      · simp
  ext v
  constructor
  · rintro ⟨⟨g, hg⟩, hle, rfl⟩
    rw [hJ]
    simp only [Set.mem_ofPred_eq]
    have hw := (hasOneCutWidth_oneCutComplexity hg hkd).mono hle
    rw [hasOneCutWidth_iff] at hw
    rcases hw with ⟨p, q, hp, hq, hgeq⟩
    simp only [Fin.sum_univ_one] at hgeq
    obtain ⟨p₀, hp₀_hom, hp₀_ne, q₀, hq₀_hom, hg_eq⟩ :
        ∃ (p₀ : MvPolynomial σ F), p₀.IsHomogeneous k ∧ p₀ ≠ 0 ∧
          ∃ (q₀ : MvPolynomial σ F), q₀.IsHomogeneous (d - k) ∧ g = p₀ * q₀ := by
      by_cases hp0 : p 0 = 0
      · obtain ⟨α⟩ := Fintype.card_pos_iff.mp hn₁_pos
        refine ⟨MvPolynomial.monomial α.1 1, isHomogeneous_monomial 1 α.2, ?_,
          0, isHomogeneous_zero σ F (d - k), ?_⟩
        · intro h0
          have hc := congrArg (fun f : MvPolynomial σ F ↦ f.coeff α.1) h0
          simp at hc
        · simp [hgeq, hp0]
      · exact ⟨p 0, hp 0, hp0, q 0, hq 0, hgeq⟩
    let w₀ : κ → F := homogCoords σ F k ⟨p₀, hp₀_hom⟩
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0
      apply hp₀_ne
      have : (⟨p₀, hp₀_hom⟩ : homogeneousSubmodule σ F k) = 0 :=
        (homogCoords σ F k).injective (by simpa [w₀] using h0)
      exact congrArg Subtype.val this
    let W : Submodule F (κ → F) := Submodule.span F {w₀}
    refine ⟨W, ?_, ?_⟩
    · have hdimW : Module.finrank F W = 1 := finrank_span_singleton hw₀_ne
      have hcard := Submodule.finrank_quotient_add_finrank W
      rw [hdimW, Module.finrank_pi] at hcard
      have hcard_eq : Fintype.card κ = n₁ := rfl
      omega
    · intro r w hw
      rw [heval_det ⟨g, hg⟩ r w]
      have hc : ∀ j : Fin n₂, ∃ c : F, w j = c • w₀ := fun j ↦ by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hw j)
        exact ⟨c, hc.symm⟩
      choose c hc using hc
      by_cases hex0 : ∃ j : Fin n₂, c j = 0
      · rcases hex0 with ⟨j, hj⟩
        refine Matrix.det_eq_zero_of_column_eq_zero j.succ fun a ↦ ?_
        simp [matF, hc j, hj, mulMonomialCoeff]
      · push Not at hex0
        let uvec : Fin (n₂ + 1) → F :=
          Fin.cases (-1) (fun j ↦ (c j)⁻¹ * q₀.coeff (e₂ j).1)
        have hu_ne : uvec ≠ 0 := by
          intro hu0
          have := congrFun hu0 0
          simp [uvec] at this
        refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨uvec, hu_ne, ?_⟩
        ext a
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, matF, Matrix.of_apply,
          Fin.cases_zero, Fin.cases_succ, Pi.zero_apply, uvec]
        have hsum_q :
            ∑ j : Fin n₂, mulMonomialCoeff (r a) (w j) (e₂ j) * ((c j)⁻¹ * q₀.coeff (e₂ j).1) =
              g.coeff (r a).1 := by
          have hterm : ∀ j : Fin n₂,
              mulMonomialCoeff (r a) (w j) (e₂ j) * ((c j)⁻¹ * q₀.coeff (e₂ j).1) =
                (p₀ * (C (q₀.coeff (e₂ j).1) * MvPolynomial.monomial (e₂ j).1 1)).coeff
                  (r a).1 := by
            intro j
            have hp0_mem : p₀ ∈ homogeneousSubmodule σ F k := hp₀_hom
            rw [hc j, mulMonomialCoeff_smul,
              mulMonomialCoeff_eq_coeff_mul hkd ⟨p₀, hp0_mem⟩ (e₂ j) (r a)]
            rw [show p₀ * (C (q₀.coeff (e₂ j).1) * MvPolynomial.monomial (e₂ j).1 1) =
              C (q₀.coeff (e₂ j).1) * (p₀ * MvPolynomial.monomial (e₂ j).1 1) by ring,
              coeff_C_mul]
            change c j * (p₀ * MvPolynomial.monomial (e₂ j).1 1).coeff (r a).1 *
              ((c j)⁻¹ * q₀.coeff (e₂ j).1) =
              q₀.coeff (e₂ j).1 * (p₀ * MvPolynomial.monomial (e₂ j).1 1).coeff (r a).1
            field_simp [hex0 j]
          simp_rw [hterm]
          rw [← coeff_sum, ← Finset.mul_sum, hg_eq]
          refine congrArg (fun f : MvPolynomial σ F ↦ (p₀ * f).coeff (r a).1) ?_
          calc
            ∑ j : Fin n₂, C (q₀.coeff (e₂ j).1) * MvPolynomial.monomial (e₂ j).1 (1 : F)
              = ∑ ν : HomogMonomial σ (d - k), MvPolynomial.monomial ν.1 (q₀.coeff ν.1) := by
                  refine Fintype.sum_equiv e₂ _ _ fun j ↦ ?_
                  rw [C_mul_monomial, mul_one]
            _ = ∑ m ∈ Finset.univ.image (fun ν : HomogMonomial σ (d - k) ↦ ν.1),
                  MvPolynomial.monomial m (q₀.coeff m) := by
                  rw [Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]
            _ = ∑ m ∈ q₀.support, MvPolynomial.monomial m (q₀.coeff m) := by
                  symm
                  refine Finset.sum_subset ?_ (fun m _ hm ↦ by
                    simp [Finsupp.notMem_support_iff.mp hm])
                  intro m hm
                  have hdeg : m.degree = d - k := by
                    by_contra hne
                    exact Finsupp.mem_support_iff.mp hm (hq₀_hom.coeff_eq_zero hne)
                  exact Finset.mem_image.mpr ⟨⟨m, hdeg⟩, Finset.mem_univ _, rfl⟩
            _ = q₀ := q₀.as_sum.symm
        rw [hsum_q]
        ring
  · intro hv
    rw [hJ] at hv
    rcases hv with ⟨W, hWdim, hWvan⟩
    let gsub : MvPolynomial.homogeneousSubmodule σ F d := (homogCoords σ F d).symm v
    have hv_eq : homogCoords σ F d gsub = v := (homogCoords σ F d).apply_symm_apply v
    refine ⟨gsub, ?_, hv_eq⟩
    have hfinW : Module.finrank F W = 1 := by
      have hcard := Submodule.finrank_quotient_add_finrank W
      rw [hWdim, Module.finrank_pi] at hcard
      have hcard_eq : Fintype.card κ = n₁ := rfl
      omega
    have hWne : W ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hfinW
      omega
    obtain ⟨w₀, hw₀W, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
    let p : MvPolynomial.homogeneousSubmodule σ F k := (homogCoords σ F k).symm w₀
    have hp_ne : p.1 ≠ 0 := by
      intro hp0
      apply hw₀_ne
      have : p = 0 := Subtype.ext hp0
      simpa [p] using congrArg (homogCoords σ F k) this
    let M_full : Matrix (HomogMonomial σ d) (Fin (n₂ + 1)) F :=
      Matrix.of fun μ b ↦
        Fin.cases (gsub.1.coeff μ.1) (fun j ↦ mulMonomialCoeff μ w₀ (e₂ j)) b
    have hdet0 : ∀ r : Fin (n₂ + 1) → HomogMonomial σ d, (M_full.submatrix r id).det = 0 := by
      intro r
      have h0 := hWvan r (fun _ ↦ w₀) (fun _ ↦ hw₀W)
      rw [← hv_eq, heval_det gsub r (fun _ ↦ w₀)] at h0
      exact h0
    obtain ⟨uvec, hu_ne, hu0⟩ := exists_ne_zero_mulVec_eq_zero_of_forall_det_eq_zero M_full hdet0
    let q_poly : MvPolynomial σ F :=
      ∑ j : Fin n₂, C (uvec j.succ) * MvPolynomial.monomial (e₂ j).1 (1 : F)
    have hq_hom : q_poly.IsHomogeneous (d - k) := by
      refine IsHomogeneous.sum _ _ (d - k) fun j _ ↦ ?_
      rw [C_mul_monomial, mul_one]
      exact isHomogeneous_monomial _ (e₂ j).2
    have hlin : C (uvec 0) * gsub.1 + p.1 * q_poly = 0 := by
      have h1 : (C (uvec 0) * gsub.1).IsHomogeneous d := by
        simpa using (isHomogeneous_C σ (uvec 0)).mul gsub.2
      have h2 : (p.1 * q_poly).IsHomogeneous d := by
        have hmul := p.2.mul hq_hom
        rwa [show k + (d - k) = d by omega] at hmul
      have hdeg_lhs : (C (uvec 0) * gsub.1 + p.1 * q_poly).IsHomogeneous d := h1.add h2
      apply MvPolynomial.ext
      intro m
      by_cases hm : m.degree = d
      · let μ : HomogMonomial σ d := ⟨m, hm⟩
        have hrow := congrFun hu0 μ
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_succ, M_full,
          Matrix.of_apply, Fin.cases_zero, Fin.cases_succ] at hrow
        rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.add_apply,
          Finsupp.zero_apply, coeff_C_mul]
        have hw₀_eq : w₀ = homogCoords σ F k p := by simp [p]
        have hsum_eq :
            (p.1 * q_poly).coeff m =
              ∑ j : Fin n₂, mulMonomialCoeff μ w₀ (e₂ j) * uvec j.succ := by
          simp only [q_poly, Finset.mul_sum, coeff_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show p.1 * (C (uvec j.succ) * MvPolynomial.monomial (e₂ j).1 (1 : F)) =
            C (uvec j.succ) * (p.1 * MvPolynomial.monomial (e₂ j).1 1) by ring,
            coeff_C_mul, hw₀_eq, mulMonomialCoeff_eq_coeff_mul hkd p (e₂ j) μ, mul_comm]
        rw [hsum_eq, mul_comm (uvec 0)]
        exact hrow
      · rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        exact hdeg_lhs.coeff_eq_zero hm
    have hu0_ne : uvec 0 ≠ 0 := by
      intro hu0_zero
      rw [hu0_zero, map_zero, zero_mul, zero_add] at hlin
      have hq0 : q_poly = 0 := (mul_eq_zero.mp hlin).resolve_left hp_ne
      apply hu_ne
      ext b
      refine Fin.cases hu0_zero (fun j ↦ ?_) b
      have hcj := congrArg (fun f : MvPolynomial σ F ↦ f.coeff (e₂ j).1) hq0
      simp only [q_poly, AddMonoidAlgebra.coeff_zero, coeff_sum, coeff_C_mul, coeff_monomial] at hcj
      rw [Finset.sum_eq_single j] at hcj
      · simpa using hcj
      · intro j' _ hj'
        have hneq : (e₂ j').1 ≠ (e₂ j).1 := fun h ↦ hj' (e₂.injective (Subtype.ext h))
        simp [hneq]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hg_eq : gsub.1 = p.1 * (-(uvec 0)⁻¹ • q_poly) := by
      have h1 : C (uvec 0) * gsub.1 = -(p.1 * q_poly) := eq_neg_of_add_eq_zero_left hlin
      have h2 := congrArg (fun x ↦ C (uvec 0)⁻¹ * x) h1
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu0_ne, map_one, one_mul] at h2
      rw [h2, smul_eq_C_mul, map_neg]
      ring
    exact oneCutComplexity_le (hasOneCutWidth_iff.mpr
      ⟨fun _ ↦ p.1, fun _ ↦ -(uvec 0)⁻¹ • q_poly, fun _ ↦ p.2,
        fun _ ↦ isHomogeneous_smul hq_hom (-(uvec 0)⁻¹), by simpa using hg_eq⟩)

/-- Over an algebraically closed field `F`, the rank-one product locus `{g ∈ R_d | C_k(g) ≤ 1}`
is Zariski closed in `R_d` (used in Theorem 5.1, `main.tex:466`). -/
theorem isZariskiClosed_oneCutComplexity_le_one {σ : Type*} {F : Type u} [Fintype σ] [Field F]
    [IsAlgClosed F] {k d : ℕ} (hkd : k ≤ d) :
    IsZariskiClosed d
      {g : MvPolynomial.homogeneousSubmodule σ F d | oneCutComplexity k d g.1 ≤ 1} := by
  let e : σ ≃ ULift.{u} (Fin (Fintype.card σ)) :=
    (Fintype.equivFin σ).trans Equiv.ulift.symm
  let L : MvPolynomial.homogeneousSubmodule σ F d →ₗ[F]
      MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (Fintype.card σ))) F d :=
    { toFun := fun g ↦ ⟨MvPolynomial.rename e g.1, isHomogeneous_rename e g.2⟩
      map_add' := fun a b ↦ by ext; simp
      map_smul' := fun c a ↦ by ext; simp }
  have hbase := isZariskiClosed_oneCutComplexity_le_one_sameUniv
    (σ := ULift.{u} (Fin (Fintype.card σ))) (F := F) hkd
  have hpre := isZariskiClosed_preimage_linearMap L hbase
  convert hpre using 1
  ext ⟨g, hg⟩
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  change oneCutComplexity k d g ≤ 1 ↔ oneCutComplexity k d (MvPolynomial.rename e g) ≤ 1
  rw [oneCutComplexity_rename_equiv e]

/-- If `C_k(g) ≥ 2` over an algebraically closed field, then `\underline{C}_k(g) ≥ 2` (since the
rank-one locus `{C_k ≤ 1}` is Zariski closed). -/
theorem two_le_borderOneCutComplexity_of_two_le {σ F : Type*} [Fintype σ] [Field F]
    [IsAlgClosed F] {k d : ℕ} (hkd : k ≤ d) {g : MvPolynomial σ F} (hg : g.IsHomogeneous d)
    (h2 : 2 ≤ oneCutComplexity k d g) :
    2 ≤ borderOneCutComplexity k d g := by
  by_contra hlt
  have hle1 : borderOneCutComplexity k d g ≤ 1 := by omega
  have hb : HasBorderOneCutWidth k d g 1 :=
    (hasBorderOneCutWidth_borderOneCutComplexity hg hkd).mono hle1
  rw [hasBorderOneCutWidth_iff] at hb
  obtain ⟨_, hmem⟩ := hb
  have hcl := isZariskiClosed_oneCutComplexity_le_one (σ := σ) (F := F) hkd
  have hsub : {f : MvPolynomial.homogeneousSubmodule σ F d | HasOneCutWidth k d f.1 1} ⊆
      {f : MvPolynomial.homogeneousSubmodule σ F d | oneCutComplexity k d f.1 ≤ 1} :=
    fun _ hf ↦ oneCutComplexity_le hf
  have hle : oneCutComplexity k d g ≤ 1 := zariskiClosure_minimal hsub hcl hmem
  omega

end RankOneClosedness

end Papers.arxiv_2608_07611
