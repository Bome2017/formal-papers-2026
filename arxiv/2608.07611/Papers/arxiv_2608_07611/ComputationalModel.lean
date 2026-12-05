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

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2608_07611.Prelims

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Computational Model, Multiplication-Fiber Tensor Trains, ABPs, and Three-Factor Strength

This module formalizes §3 and §8.2 of Karthik Sheshadri, *Two-Cut Coherence of Quintic Forms:
Lifting Separations and Second-Derivative Completeness* (`arXiv:2608.07611`):

## Main definitions

* `Papers.arxiv_2608_07611.CompressedTransferNetwork`: three-block homogeneous compressed
  transfer network (`Definition 3.1`, `def:ctn`, `main.tex:295-302`).
* `Papers.arxiv_2608_07611.threeFactorMult`, `leftFlatteningRank`, `rightFlatteningRank`:
  commutative multiplication `μ : R_k ⊗ R_{ℓ-k} ⊗ R_{d-ℓ} → R_d` and order-three tensor-train
  endpoint flattening ranks `ρ_U(T)` and `ρ_Z(T)` (`main.tex:318-326`).
* `Papers.arxiv_2608_07611.HomogeneousABP`, `minABPWidth`: homogeneous layered commutative
  algebraic branching programs (`main.tex:352-373`).
* `Papers.arxiv_2608_07611.threeFactorProductRank`: three-factor product rank `S_λ(f)`
  (`main.tex:705-712`).

## Main results

* `Papers.arxiv_2608_07611.twoCutComplexity_eq_min_ctn_width`: exact compressed-network
  interpretation (`Theorem 3.2`, `thm:ctn-equivalence`, `main.tex:304-314`).
* `Papers.arxiv_2608_07611.twoCutComplexity_eq_min_fiber_ttRank`: multiplication-fiber
  tensor-train characterization (`Theorem 3.3`, `thm:fiber-tt`, `eq:fiber-tt`, `main.tex:328-346`).
* `Papers.arxiv_2608_07611.twoCutComplexity_le_max_abp_layer_widths`,
  `twoCutComplexity_le_minABPWidth`: ABP lower-bound direction (`Theorem 3.4`, `thm:abp-lower`,
  `main.tex:354-364`).
* `Papers.arxiv_2608_07611.quintic_abp_compilation`: quintic compilation
  `C_{1,3}(f) ≤ w_ABP(f) ≤ N · C_{1,3}(f)^2` (`Proposition 3.5`, `prop:quintic-compile`,
  `eq:abp-poly`, `main.tex:368-381`).
* `Papers.arxiv_2608_07611.twoCutComplexity_le_threeFactorProductRank_le_sq`: comparison with
  three-factor product rank `C_{k,ℓ}(f) ≤ S_λ(f) ≤ C_{k,ℓ}(f)^2` (`Proposition 8.1`,
  `prop:lambda-strength`, `eq:lambda-strength`, `main.tex:707-716`).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_07611

open MvPolynomial
open scoped TensorProduct

/-! ### Section 3.1: Compressed transfer networks -/

section CompressedTransferNetwork

/-- A three-block homogeneous compressed transfer network of degree profile `(k, l - k, d - l)`
(`Definition 3.1`, `def:ctn`, `main.tex:295-302`). -/
structure CompressedTransferNetwork (σ F : Type*) [CommSemiring F] (k l d : ℕ) where
  /-- Number of left-interface nodes `r_L`. -/
  leftWidth : ℕ
  /-- Number of right-interface nodes `r_R`. -/
  rightWidth : ℕ
  /-- Left-interface homogeneous forms `p_i ∈ R_k`. -/
  leftLabels : Fin leftWidth → MvPolynomial σ F
  /-- Middle transfer forms `m_{ij} ∈ R_{l - k}`. -/
  transferLabels : Fin leftWidth → Fin rightWidth → MvPolynomial σ F
  /-- Right-interface homogeneous forms `q_j ∈ R_{d - l}`. -/
  rightLabels : Fin rightWidth → MvPolynomial σ F
  /-- Each left label is homogeneous of degree `k`. -/
  left_hom : ∀ i, (leftLabels i).IsHomogeneous k
  /-- Each transfer label is homogeneous of degree `l - k`. -/
  transfer_hom : ∀ i j, (transferLabels i j).IsHomogeneous (l - k)
  /-- Each right label is homogeneous of degree `d - l`. -/
  right_hom : ∀ j, (rightLabels j).IsHomogeneous (d - l)

namespace CompressedTransferNetwork

variable {σ F : Type*} [CommSemiring F] {k l d : ℕ}

/-- The polynomial computed by a compressed transfer network:
`∑_{i=1}^{r_L} ∑_{j=1}^{r_R} p_i m_{ij} q_j`. -/
def compute (N : CompressedTransferNetwork σ F k l d) : MvPolynomial σ F :=
  ∑ i, ∑ j, N.leftLabels i * N.transferLabels i j * N.rightLabels j

/-- The interface width `max(r_L, r_R)` of a compressed transfer network. -/
def interfaceWidth (N : CompressedTransferNetwork σ F k l d) : ℕ :=
  max N.leftWidth N.rightWidth

end CompressedTransferNetwork

/-- **Theorem 3.2 (`thm:ctn-equivalence`)**: `C_{k,ℓ}(f)` equals the minimum interface width of a
three-block compressed transfer network computing `f` (`main.tex:304-314`). -/
theorem twoCutComplexity_eq_min_ctn_width {σ F : Type*} [CommSemiring F]
    {k l d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hkl : k ≤ l) (hld : l ≤ d) :
    twoCutComplexity k l d f =
      sInf {w : ℕ | ∃ N : CompressedTransferNetwork σ F k l d,
        N.compute = f ∧ N.interfaceWidth = w} := by
  apply le_antisymm
  · refine le_csInf ?_ ?_
    · obtain ⟨r, hr⟩ := exists_hasTwoCutWidth hf hkl hld
      rw [hasTwoCutWidth_iff] at hr
      obtain ⟨p, m, q, hp, hm, hq, hfeq⟩ := hr
      exact ⟨r, ⟨r, r, p, m, q, hp, hm, hq⟩, hfeq.symm, max_self r⟩
    · rintro w ⟨N, rfl, rfl⟩
      exact twoCutComplexity_le
        (hasTwoCutWidth_of_rect N.leftLabels N.transferLabels N.rightLabels
          N.left_hom N.transfer_hom N.right_hom)
  · have hw := hasTwoCutWidth_twoCutComplexity hf hkl hld
    rw [hasTwoCutWidth_iff] at hw
    obtain ⟨p, m, q, hp, hm, hq, hfeq⟩ := hw
    let N : CompressedTransferNetwork σ F k l d :=
      ⟨twoCutComplexity k l d f, twoCutComplexity k l d f, p, m, q, hp, hm, hq⟩
    have hmem : N.interfaceWidth ∈
        {w : ℕ | ∃ N : CompressedTransferNetwork σ F k l d,
          N.compute = f ∧ N.interfaceWidth = w} :=
      ⟨N, hfeq.symm, rfl⟩
    simpa [N, CompressedTransferNetwork.interfaceWidth] using Nat.sInf_le hmem

end CompressedTransferNetwork

/-! ### Section 3.2: Minimum tensor-train rank in a multiplication fiber -/

section MultiplicationFiberTT

/-- Commutative multiplication `μ : R_k ⊗ (R_{l - k} ⊗ R_{d - l}) →ₗ[F] R_d` (`main.tex:324`). -/
def threeFactorMult (σ F : Type*) [Field F] (k l d : ℕ) (hkl : k ≤ l) (hld : l ≤ d) :
    (MvPolynomial.homogeneousSubmodule σ F k ⊗[F]
      (MvPolynomial.homogeneousSubmodule σ F (l - k) ⊗[F]
        MvPolynomial.homogeneousSubmodule σ F (d - l))) →ₗ[F]
      MvPolynomial.homogeneousSubmodule σ F d :=
  TensorProduct.lift
    { toFun := fun p ↦ TensorProduct.lift
        { toFun := fun m ↦
            { toFun := fun q ↦ ⟨p.1 * m.1 * q.1, by
                have h : (p.1 * m.1 * q.1).IsHomogeneous (k + (l - k) + (d - l)) :=
                  (p.2.mul m.2).mul q.2
                rwa [show k + (l - k) + (d - l) = d by omega] at h⟩
              map_add' := fun q₁ q₂ ↦ by ext; simp [mul_add]
              map_smul' := fun c q ↦ by ext; simp }
          map_add' := fun m₁ m₂ ↦ by ext q; simp [mul_add, add_mul]
          map_smul' := fun c m ↦ by ext q; simp }
      map_add' := fun p₁ p₂ ↦ by
        apply TensorProduct.ext'
        intro m q
        ext
        simp [add_mul]
      map_smul' := fun c p ↦ by
        apply TensorProduct.ext'
        intro m q
        ext
        simp }

variable {σ F : Type*} [Field F]

@[simp]
theorem threeFactorMult_tmul {k l d : ℕ} (hkl : k ≤ l) (hld : l ≤ d)
    (p : MvPolynomial.homogeneousSubmodule σ F k)
    (m : MvPolynomial.homogeneousSubmodule σ F (l - k))
    (q : MvPolynomial.homogeneousSubmodule σ F (d - l)) :
    (threeFactorMult σ F k l d hkl hld (p ⊗ₜ[F] (m ⊗ₜ[F] q))).1 = p.1 * m.1 * q.1 := by
  rfl

/-- Left endpoint flattening `T ↦ (φ ↦ (id_U ⊗ φ)(T)) : (W ⊗ Z)^* →ₗ[F] U` of an order-three
tensor `T ∈ U ⊗ (W ⊗ Z)`. -/
def leftFlattening {U W Z : Type*} [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    (T : U ⊗[F] (W ⊗[F] Z)) : Module.Dual F (W ⊗[F] Z) →ₗ[F] U where
  toFun φ := (TensorProduct.rid F U) ((LinearMap.lTensor U φ) T)
  map_add' φ₁ φ₂ := by
    change (TensorProduct.rid F U) (((LinearMap.lTensor U (φ₁ + φ₂)) T)) = _
    rw [LinearMap.lTensor_add, LinearMap.add_apply, map_add]
  map_smul' c φ := by
    change (TensorProduct.rid F U) ((LinearMap.lTensor U (c • φ)) T) = _
    rw [LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul]
    rfl

@[simp]
theorem leftFlattening_tmul {U W Z : Type*} [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    (u : U) (wz : W ⊗[F] Z) (φ : Module.Dual F (W ⊗[F] Z)) :
    leftFlattening (u ⊗ₜ[F] wz) φ = φ wz • u := by
  change (TensorProduct.rid F U) (u ⊗ₜ[F] φ wz) = φ wz • u
  simp

/-- Right endpoint flattening `T ↦ (ψ ↦ (ψ ⊗ id_Z)(T)) : (U ⊗ W)^* →ₗ[F] Z` of an order-three
tensor `T ∈ U ⊗ (W ⊗ Z)`. -/
def rightFlattening {U W Z : Type*} [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    (T : U ⊗[F] (W ⊗[F] Z)) : Module.Dual F (U ⊗[F] W) →ₗ[F] Z where
  toFun ψ :=
    (TensorProduct.lid F Z) ((LinearMap.rTensor Z ψ) ((TensorProduct.assoc F U W Z).symm T))
  map_add' ψ₁ ψ₂ := by
    change (TensorProduct.lid F Z) ((LinearMap.rTensor Z (ψ₁ + ψ₂)) _) = _
    rw [LinearMap.rTensor_add, LinearMap.add_apply, map_add]
  map_smul' c ψ := by
    change (TensorProduct.lid F Z) ((LinearMap.rTensor Z (c • ψ)) _) = _
    rw [LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul]
    rfl

@[simp]
theorem rightFlattening_tmul {U W Z : Type*} [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    (u : U) (w : W) (z : Z) (ψ : Module.Dual F (U ⊗[F] W)) :
    rightFlattening (u ⊗ₜ[F] (w ⊗ₜ[F] z)) ψ = ψ (u ⊗ₜ[F] w) • z := by
  change (TensorProduct.lid F Z) (ψ (u ⊗ₜ[F] w) ⊗ₜ[F] z) = ψ (u ⊗ₜ[F] w) • z
  simp

/-- Left endpoint bond rank `ρ_U(T) = rank(leftFlattening T)`. -/
def leftFlatteningRank {U W Z : Type*} [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    (T : U ⊗[F] (W ⊗[F] Z)) : ℕ :=
  Module.finrank F (LinearMap.range (leftFlattening (F := F) T))

/-- Right endpoint bond rank `ρ_Z(T) = rank(rightFlattening T)`. -/
def rightFlatteningRank {U W Z : Type*} [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    (T : U ⊗[F] (W ⊗[F] Z)) : ℕ :=
  Module.finrank F (LinearMap.range (rightFlattening (F := F) T))

private lemma leftFlattening_add {U W Z : Type*} [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    (T₁ T₂ : U ⊗[F] (W ⊗[F] Z)) (φ : Module.Dual F (W ⊗[F] Z)) :
    leftFlattening (T₁ + T₂) φ = leftFlattening T₁ φ + leftFlattening T₂ φ := by
  change (TensorProduct.rid F U) ((LinearMap.lTensor U φ) (T₁ + T₂)) = _
  rw [map_add, map_add]
  rfl

private lemma leftFlattening_sum {ι U W Z : Type*} [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    (s : Finset ι) (T : ι → U ⊗[F] (W ⊗[F] Z)) (φ : Module.Dual F (W ⊗[F] Z)) :
    leftFlattening (∑ i ∈ s, T i) φ = ∑ i ∈ s, leftFlattening (T i) φ := by
  change (TensorProduct.rid F U) ((LinearMap.lTensor U φ) (∑ i ∈ s, T i)) = _
  rw [map_sum, map_sum]
  rfl

private lemma rightFlattening_add {U W Z : Type*} [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    (T₁ T₂ : U ⊗[F] (W ⊗[F] Z)) (ψ : Module.Dual F (U ⊗[F] W)) :
    rightFlattening (T₁ + T₂) ψ = rightFlattening T₁ ψ + rightFlattening T₂ ψ := by
  change (TensorProduct.lid F Z)
    ((LinearMap.rTensor Z ψ) ((TensorProduct.assoc F U W Z).symm (T₁ + T₂))) = _
  rw [map_add, map_add, map_add]
  rfl

private lemma rightFlattening_sum {ι U W Z : Type*} [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]
    (s : Finset ι) (T : ι → U ⊗[F] (W ⊗[F] Z)) (ψ : Module.Dual F (U ⊗[F] W)) :
    rightFlattening (∑ i ∈ s, T i) ψ = ∑ i ∈ s, rightFlattening (T i) ψ := by
  change (TensorProduct.lid F Z)
    ((LinearMap.rTensor Z ψ) ((TensorProduct.assoc F U W Z).symm (∑ i ∈ s, T i))) = _
  rw [map_sum, map_sum, map_sum]
  rfl

private lemma mem_twoCutEndpointSpan_of_flattening {k l d : ℕ} (hkl : k ≤ l) (hld : l ≤ d)
    [Finite σ]
    (T : MvPolynomial.homogeneousSubmodule σ F k ⊗[F]
      (MvPolynomial.homogeneousSubmodule σ F (l - k) ⊗[F]
        MvPolynomial.homogeneousSubmodule σ F (d - l))) :
    (threeFactorMult σ F k l d hkl hld T).1 ∈
      twoCutEndpointSpan k l d
        (LinearMap.range (leftFlattening (F := F) T))
        (LinearMap.range (rightFlattening (F := F) T)) := by
  classical
  have := finiteDimensional_homogeneousSubmodule σ F k
  have := finiteDimensional_homogeneousSubmodule σ F (l - k)
  have := finiteDimensional_homogeneousSubmodule σ F (d - l)
  let U := MvPolynomial.homogeneousSubmodule σ F k
  let W := MvPolynomial.homogeneousSubmodule σ F (l - k)
  let Z := MvPolynomial.homogeneousSubmodule σ F (d - l)
  let bU := Module.finBasis F U
  let bW := Module.finBasis F W
  let bZ := Module.finBasis F Z
  let bWZ := bW.tensorProduct bZ
  let bUW := bU.tensorProduct bW
  let bUWZ := bU.tensorProduct bWZ
  let P : Submodule F U := LinearMap.range (leftFlattening (F := F) T)
  let Q : Submodule F Z := LinearMap.range (rightFlattening (F := F) T)
  obtain ⟨P', hP'⟩ := Submodule.exists_isCompl P
  obtain ⟨Q', hQ'⟩ := Submodule.exists_isCompl Q
  let πU : U →ₗ[F] U := P.subtype.comp (Submodule.projectionOnto P P' hP')
  let πZ : Z →ₗ[F] Z := Q.subtype.comp (Submodule.projectionOnto Q Q' hQ')
  have hπU_id : ∀ u ∈ P, πU u = u := fun u hu ↦ by
    change ((Submodule.projectionOnto P P' hP') u : U) = u
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hP' ⟨u, hu⟩)
  have hπZ_id : ∀ z ∈ Q, πZ z = z := fun z hz ↦ by
    change ((Submodule.projectionOnto Q Q' hQ') z : Z) = z
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hQ' ⟨z, hz⟩)
  have hfixU : LinearMap.rTensor (W ⊗[F] Z) πU T = T := by
    have hcoeff : ∀ (i : Fin (Module.finrank F U))
        (jm : Fin (Module.finrank F W) × Fin (Module.finrank F Z)),
        bUWZ.repr (LinearMap.rTensor (W ⊗[F] Z) πU T) (i, jm) = bUWZ.repr T (i, jm) := by
      intro i jm
      let φ : Module.Dual F (W ⊗[F] Z) := bWZ.coord jm
      have hL : ∀ X : U ⊗[F] (W ⊗[F] Z),
          bU.repr (leftFlattening X φ) i = bUWZ.repr X (i, jm) := by
        intro X
        induction X using TensorProduct.inductionOn with
        | tmul u wz =>
          rw [leftFlattening_tmul, map_smul, Finsupp.smul_apply, smul_eq_mul]
          have h1 : bUWZ.repr (u ⊗ₜ[F] wz) (i, jm) = bU.repr u i * bWZ.repr wz jm := by
            rw [Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
          rw [h1, mul_comm]
          rfl
        | add x y hx hy =>
          rw [leftFlattening_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy]
      rw [← hL, ← hL]
      have hcomm : ∀ X : U ⊗[F] (W ⊗[F] Z),
          leftFlattening (LinearMap.rTensor (W ⊗[F] Z) πU X) φ = πU (leftFlattening X φ) := by
        intro X
        induction X using TensorProduct.inductionOn with
        | tmul u wz => simp [leftFlattening_tmul]
        | add x y hx hy =>
          rw [map_add, leftFlattening_add, leftFlattening_add, map_add, hx, hy]
      rw [hcomm T, hπU_id _ ⟨φ, rfl⟩]
    exact bUWZ.repr.injective (Finsupp.ext fun ⟨i, jm⟩ ↦ hcoeff i jm)
  have hfixZ : LinearMap.lTensor U (LinearMap.lTensor W πZ) T = T := by
    let bUW_Z := bUW.tensorProduct bZ
    have hcoeff : ∀ (ij : Fin (Module.finrank F U) × Fin (Module.finrank F W))
        (m : Fin (Module.finrank F Z)),
        bUW_Z.repr ((TensorProduct.assoc F U W Z).symm
          (LinearMap.lTensor U (LinearMap.lTensor W πZ) T)) (ij, m) =
        bUW_Z.repr ((TensorProduct.assoc F U W Z).symm T) (ij, m) := by
      intro ij m
      let ψ : Module.Dual F (U ⊗[F] W) := bUW.coord ij
      have hR : ∀ X : U ⊗[F] (W ⊗[F] Z),
          bZ.repr (rightFlattening X ψ) m =
            bUW_Z.repr ((TensorProduct.assoc F U W Z).symm X) (ij, m) := by
        intro X
        induction X using TensorProduct.inductionOn with
        | tmul u wz =>
          induction wz using TensorProduct.inductionOn with
          | tmul w z =>
            rw [rightFlattening_tmul, map_smul, Finsupp.smul_apply, smul_eq_mul]
            change bUW.repr (u ⊗ₜ[F] w) ij * bZ.repr z m =
              bUW_Z.repr ((u ⊗ₜ[F] w) ⊗ₜ[F] z) (ij, m)
            symm
            rw [Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
          | add x y hx hy =>
            rw [TensorProduct.tmul_add, rightFlattening_add, map_add, map_add, map_add,
              Finsupp.add_apply, Finsupp.add_apply, hx, hy]
        | add x y hx hy =>
          rw [rightFlattening_add, map_add, map_add, map_add, Finsupp.add_apply,
            Finsupp.add_apply, hx, hy]
      rw [← hR, ← hR]
      have hcomm : ∀ X : U ⊗[F] (W ⊗[F] Z),
          rightFlattening (LinearMap.lTensor U (LinearMap.lTensor W πZ) X) ψ =
            πZ (rightFlattening X ψ) := by
        intro X
        induction X using TensorProduct.inductionOn with
        | tmul u wz =>
          induction wz using TensorProduct.inductionOn with
          | tmul w z => simp [rightFlattening_tmul]
          | add x y hx hy =>
            rw [TensorProduct.tmul_add, map_add, rightFlattening_add, rightFlattening_add,
              map_add, hx, hy]
        | add x y hx hy =>
          rw [map_add, rightFlattening_add, rightFlattening_add, map_add, hx, hy]
      rw [hcomm T, hπZ_id _ ⟨ψ, rfl⟩]
    exact (TensorProduct.assoc F U W Z).symm.injective
      (bUW_Z.repr.injective (Finsupp.ext fun ⟨ij, m⟩ ↦ hcoeff ij m))
  have hfix : LinearMap.rTensor (W ⊗[F] Z) πU
      (LinearMap.lTensor U (LinearMap.lTensor W πZ) T) = T := by
    rw [hfixZ, hfixU]
  have hmem_all : ∀ X : U ⊗[F] (W ⊗[F] Z),
      (threeFactorMult σ F k l d hkl hld
        (LinearMap.rTensor (W ⊗[F] Z) πU
          (LinearMap.lTensor U (LinearMap.lTensor W πZ) X))).1 ∈
      twoCutEndpointSpan k l d P Q := by
    intro X
    induction X using TensorProduct.inductionOn with
    | tmul u wz =>
      induction wz using TensorProduct.inductionOn with
      | tmul w z =>
        simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
        rw [threeFactorMult_tmul]
        exact mul_mem_twoCutEndpointSpan
          (Submodule.projectionOnto P P' hP' u).2 w
          (Submodule.projectionOnto Q Q' hQ' z).2
      | add x y hx hy =>
        rw [TensorProduct.tmul_add, map_add, map_add, map_add, Submodule.coe_add]
        exact Submodule.add_mem _ hx hy
    | add x y hx hy =>
      rw [map_add, map_add, map_add, Submodule.coe_add]
      exact Submodule.add_mem _ hx hy
  simpa only [hfix] using hmem_all T

/-- **Theorem 3.3 (`thm:fiber-tt`, `eq:fiber-tt`)**: `C_{k,ℓ}(f)` equals the minimum over all
tensor lifts `T ∈ μ⁻¹(f)` of `max(ρ_U(T), ρ_Z(T))` (`main.tex:328-346`). -/
theorem twoCutComplexity_eq_min_fiber_ttRank [Finite σ] {k l d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hkl : k ≤ l) (hld : l ≤ d) :
    twoCutComplexity k l d f =
      sInf {r : ℕ | ∃ T : MvPolynomial.homogeneousSubmodule σ F k ⊗[F]
          (MvPolynomial.homogeneousSubmodule σ F (l - k) ⊗[F]
            MvPolynomial.homogeneousSubmodule σ F (d - l)),
        (threeFactorMult σ F k l d hkl hld T).1 = f ∧
        max (leftFlatteningRank (F := F) T) (rightFlatteningRank (F := F) T) = r} := by
  have := finiteDimensional_homogeneousSubmodule σ F k
  have := finiteDimensional_homogeneousSubmodule σ F (d - l)
  apply le_antisymm
  · refine le_csInf ?_ ?_
    · obtain ⟨r, hr⟩ := exists_hasTwoCutWidth hf hkl hld
      rw [hasTwoCutWidth_iff] at hr
      obtain ⟨p, m, q, hp, hm, hq, hfeq⟩ := hr
      let T : MvPolynomial.homogeneousSubmodule σ F k ⊗[F]
          (MvPolynomial.homogeneousSubmodule σ F (l - k) ⊗[F]
            MvPolynomial.homogeneousSubmodule σ F (d - l)) :=
        ∑ i : Fin r, ∑ j : Fin r,
          (⟨p i, hp i⟩ : homogeneousSubmodule σ F k) ⊗ₜ[F]
            ((⟨m i j, hm i j⟩ : homogeneousSubmodule σ F (l - k)) ⊗ₜ[F]
              (⟨q j, hq j⟩ : homogeneousSubmodule σ F (d - l)))
      refine ⟨max (leftFlatteningRank (F := F) T) (rightFlatteningRank (F := F) T), T, ?_, rfl⟩
      simp [T, map_sum, threeFactorMult_tmul, hfeq]
    · rintro r ⟨T, hTf, rfl⟩
      have hmem := mem_twoCutEndpointSpan_of_flattening (F := F) hkl hld T
      rw [hTf] at hmem
      exact twoCutComplexity_le
        (hasTwoCutWidth_iff_exists_subspaces.mpr ⟨_, _, le_rfl, hmem⟩)
  · set r := twoCutComplexity k l d f
    have hw : HasTwoCutWidth k l d f r := hasTwoCutWidth_twoCutComplexity hf hkl hld
    rw [hasTwoCutWidth_iff] at hw
    obtain ⟨p, m, q, hp, hm, hq, hfeq⟩ := hw
    let T : MvPolynomial.homogeneousSubmodule σ F k ⊗[F]
        (MvPolynomial.homogeneousSubmodule σ F (l - k) ⊗[F]
          MvPolynomial.homogeneousSubmodule σ F (d - l)) :=
      ∑ i : Fin r, ∑ j : Fin r,
        (⟨p i, hp i⟩ : homogeneousSubmodule σ F k) ⊗ₜ[F]
          ((⟨m i j, hm i j⟩ : homogeneousSubmodule σ F (l - k)) ⊗ₜ[F]
            (⟨q j, hq j⟩ : homogeneousSubmodule σ F (d - l)))
    have hTf : (threeFactorMult σ F k l d hkl hld T).1 = f := by
      simp [T, map_sum, threeFactorMult_tmul, hfeq]
    have hU_le : leftFlatteningRank (F := F) T ≤ r := by
      classical
      let P : Submodule F (homogeneousSubmodule σ F k) :=
        Submodule.span F (Set.range fun i : Fin r ↦ (⟨p i, hp i⟩ : homogeneousSubmodule σ F k))
      have hsub : LinearMap.range (leftFlattening (F := F) T) ≤ P := by
        rintro _ ⟨φ, rfl⟩
        simp only [T, leftFlattening_sum, leftFlattening_tmul]
        refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      calc
        leftFlatteningRank (F := F) T ≤ Module.finrank F P := Submodule.finrank_mono hsub
        _ ≤ (Set.range fun i : Fin r ↦
              (⟨p i, hp i⟩ : homogeneousSubmodule σ F k)).toFinset.card := finrank_span_le_card _
        _ ≤ Fintype.card (Fin r) := by
            rw [Set.toFinset_range]
            exact Finset.card_image_le.trans (by simp)
        _ = r := Fintype.card_fin r
    have hZ_le : rightFlatteningRank (F := F) T ≤ r := by
      classical
      let Q : Submodule F (homogeneousSubmodule σ F (d - l)) :=
        Submodule.span F
          (Set.range fun j : Fin r ↦ (⟨q j, hq j⟩ : homogeneousSubmodule σ F (d - l)))
      have hsub : LinearMap.range (rightFlattening (F := F) T) ≤ Q := by
        rintro _ ⟨ψ, rfl⟩
        simp only [T, rightFlattening_sum, rightFlattening_tmul]
        refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      calc
        rightFlatteningRank (F := F) T ≤ Module.finrank F Q := Submodule.finrank_mono hsub
        _ ≤ (Set.range fun j : Fin r ↦
              (⟨q j, hq j⟩ : homogeneousSubmodule σ F (d - l))).toFinset.card :=
            finrank_span_le_card _
        _ ≤ Fintype.card (Fin r) := by
            rw [Set.toFinset_range]
            exact Finset.card_image_le.trans (by simp)
        _ = r := Fintype.card_fin r
    have hmem : max (leftFlatteningRank (F := F) T) (rightFlatteningRank (F := F) T) ∈
        {r : ℕ | ∃ T : MvPolynomial.homogeneousSubmodule σ F k ⊗[F]
            (MvPolynomial.homogeneousSubmodule σ F (l - k) ⊗[F]
              MvPolynomial.homogeneousSubmodule σ F (d - l)),
          (threeFactorMult σ F k l d hkl hld T).1 = f ∧
          max (leftFlatteningRank (F := F) T) (rightFlatteningRank (F := F) T) = r} :=
      ⟨T, hTf, rfl⟩
    exact (Nat.sInf_le hmem).trans (max_le hU_le hZ_le)

end MultiplicationFiberTT

/-! ### Section 3.3: Homogeneous algebraic branching programs -/

section HomogeneousABP

/-- A homogeneous layered single-source/single-sink algebraic branching program (ABP) of degree
`d` over variables `σ` and ring `F` (`main.tex:352-355`). -/
structure HomogeneousABP (F : Type*) [CommSemiring F] (σ : Type*) (d : ℕ) where
  /-- Number of vertices `w_k` in layer `k`. -/
  width : ℕ → ℕ
  /-- Single source at layer `0`. -/
  width_zero : width 0 = 1
  /-- Single sink at layer `d`. -/
  width_deg : width d = 1
  /-- Linear edge weights: `weight k x i j` is the coefficient of `X x` on the edge from vertex `i`
  of layer `k` to vertex `j` of layer `k + 1`. -/
  weight : (k : ℕ) → σ → Matrix (Fin (width k)) (Fin (width (k + 1))) F

namespace HomogeneousABP

variable {F σ : Type*} [CommSemiring F] [Fintype σ] {d : ℕ} (A : HomogeneousABP F σ d)

/-- The homogeneous linear form labelling the edge from layer `k` vertex `i` to layer `k + 1`
vertex `j`. -/
def edge (k : ℕ) (i : Fin (A.width k)) (j : Fin (A.width (k + 1))) : MvPolynomial σ F :=
  ∑ x : σ, C (A.weight k x i j) * X x

/-- Every edge label of a homogeneous ABP is homogeneous of degree `1`. -/
theorem isHomogeneous_edge (k : ℕ) (i : Fin (A.width k)) (j : Fin (A.width (k + 1))) :
    (A.edge k i j).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ 1 fun x _ ↦ isHomogeneous_C_mul_X _ x

/-- Sum over all length-`m` paths from vertex `i` of layer `a` to vertex `j` of layer `a + m`. -/
def pathPoly (a : ℕ) : (m : ℕ) → Fin (A.width a) → Fin (A.width (a + m)) → MvPolynomial σ F
  | 0, i, j => by
    classical
    exact if i = j then 1 else 0
  | m + 1, i, j => ∑ u : Fin (A.width (a + m)), pathPoly a m i u * A.edge (a + m) u j

/-- `pathPoly a m i j` is homogeneous of degree `m`. -/
theorem isHomogeneous_pathPoly (a m : ℕ) (i : Fin (A.width a)) (j : Fin (A.width (a + m))) :
    (A.pathPoly a m i j).IsHomogeneous m := by
  induction m with
  | zero =>
    simp only [pathPoly]
    split_ifs
    · exact isHomogeneous_one σ F
    · exact isHomogeneous_zero σ F 0
  | succ m ih =>
    simp only [pathPoly]
    refine IsHomogeneous.sum _ _ (m + 1) fun u _ ↦ (ih u).mul (A.isHomogeneous_edge (a + m) u j)

private lemma pathPoly_congr {a a' m m' : ℕ} (ha : a = a') (hm : m = m')
    (i : Fin (A.width a)) (j : Fin (A.width (a + m))) :
    A.pathPoly a m i j =
      A.pathPoly a' m' (Fin.cast (congrArg A.width ha) i)
        (Fin.cast (congrArg A.width (by omega)) j) := by
  subst ha; subst hm; rfl

/-- Path concatenation across an intermediate layer: paths from `a` to `a + m + n` factor through
layer `a + m`. -/
theorem pathPoly_add (a m n : ℕ) (i : Fin (A.width a)) (j : Fin (A.width (a + (m + n)))) :
    A.pathPoly a (m + n) i j =
      ∑ u : Fin (A.width (a + m)),
        A.pathPoly a m i u *
          A.pathPoly (a + m) n u (Fin.cast (congrArg A.width (Nat.add_assoc a m n).symm) j) := by
  induction n with
  | zero =>
    classical
    simp only [Nat.add_zero, pathPoly]
    symm
    let j' : Fin (A.width (a + m)) :=
      Fin.cast (congrArg A.width (Nat.add_assoc a m 0).symm) j
    have hj : Fin.cast (congrArg A.width (Nat.add_assoc a m 0).symm) j = j' := rfl
    rw [Finset.sum_eq_single j']
    · simp only [hj, ↓reduceIte, mul_one]
      rfl
    · intro u _ hu
      rw [hj]
      simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ n ih =>
    simp only [Nat.add_succ, pathPoly]
    have h1 : ∀ u : Fin (A.width (a + m)),
        A.pathPoly a m i u *
            ∑ v : Fin (A.width (a + m + n)),
              A.pathPoly (a + m) n u v *
                A.edge (a + m + n) v
                  (Fin.cast (congrArg A.width (by omega : a + (m + n) + 1 = a + m + n + 1)) j) =
          ∑ v : Fin (A.width (a + m + n)),
            (A.pathPoly a m i u * A.pathPoly (a + m) n u v) *
              A.edge (a + m + n) v
                (Fin.cast (congrArg A.width (by omega : a + (m + n) + 1 = a + m + n + 1)) j) := by
      intro u
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have heq : a + (m + n) = a + m + n := (Nat.add_assoc a m n).symm
    refine Fintype.sum_equiv (finCongr (congrArg A.width heq)) _ _ fun v ↦ ?_
    change A.pathPoly a (m + n) i v * A.edge (a + (m + n)) v j = _
    rw [ih v, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    refine congrArg₂ (· * ·)
      (congrArg₂ (· * ·) rfl (congrArg (A.pathPoly (a + m) n u) (Fin.ext rfl))) ?_
    have hed : ∀ {p q : ℕ} (hpq : p = q) (x : Fin (A.width p)) (y : Fin (A.width (p + 1))),
        A.edge p x y = A.edge q (Fin.cast (congrArg A.width hpq) x)
          (Fin.cast (congrArg A.width (by omega)) y) := by
      intro p q hpq x y; subst hpq; rfl
    simpa using hed heq v j

/-- The polynomial computed by a homogeneous ABP (sum over source and sink, each unique). -/
def polynomial : MvPolynomial σ F :=
  ∑ i : Fin (A.width 0), ∑ j : Fin (A.width d), A.pathPoly 0 d i (Fin.cast (by simp) j)

/-- The computed polynomial is homogeneous of degree `d`. -/
theorem isHomogeneous_polynomial : A.polynomial.IsHomogeneous d :=
  IsHomogeneous.sum _ _ d fun i _ ↦
    IsHomogeneous.sum _ _ d fun _ _ ↦ A.isHomogeneous_pathPoly 0 d i _

/-- Internal layer width `max_{1 ≤ k ≤ d - 1} width k` of a homogeneous ABP
(returning `0` when `d ≤ 1`). -/
def internalWidth : ℕ :=
  (Finset.Ioo 0 d).sup A.width

/-- Full layer width `max_{0 ≤ k ≤ d} width k` of a homogeneous ABP. -/
def fullWidth : ℕ :=
  (Finset.range (d + 1)).sup A.width

omit [Fintype σ] in
/-- Every internal layer width `k` (`0 < k < d`) is bounded by `A.internalWidth`. -/
theorem width_le_internalWidth {k : ℕ} (hk0 : 0 < k) (hkd : k < d) :
    A.width k ≤ A.internalWidth :=
  Finset.le_sup (f := A.width) (Finset.mem_Ioo.mpr ⟨hk0, hkd⟩)

omit [Fintype σ] in
/-- Every layer width `k ≤ d` is bounded by `A.fullWidth`. -/
theorem width_le_fullWidth {k : ℕ} (hkd : k ≤ d) :
    A.width k ≤ A.fullWidth :=
  Finset.le_sup (f := A.width) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkd))

end HomogeneousABP

/-- Minimum homogeneous ABP width `w_ABP(f)` of a degree-`d` polynomial `f`
(`main.tex:359, 369`). -/
def minABPWidth {F σ : Type*} [CommSemiring F] [Fintype σ] (d : ℕ)
    (f : MvPolynomial σ F) : ℕ :=
  sInf {w : ℕ | ∃ A : HomogeneousABP F σ d, A.polynomial = f ∧ A.internalWidth = w}

/-- Minimum homogeneous ABP full width (including source and sink layers `0` and `d`). -/
def minABPFullWidth {F σ : Type*} [CommSemiring F] [Fintype σ] (d : ℕ)
    (f : MvPolynomial σ F) : ℕ :=
  sInf {w : ℕ | ∃ A : HomogeneousABP F σ d, A.polynomial = f ∧ A.fullWidth = w}

/-- **Theorem 3.4 (`thm:abp-lower`, layer-width form)**: If a homogeneous ABP `A` computes `f`
with widths `w_k` and `w_ℓ` at layers `k` and `ℓ` (`k ≤ ℓ ≤ d`), then
`C_{k,ℓ}(f) ≤ max(w_k, w_ℓ)` (`main.tex:354-364`). -/
theorem twoCutComplexity_le_max_abp_layer_widths {F σ : Type*} [CommSemiring F] [Fintype σ]
    {k l d : ℕ} (hkl : k ≤ l) (hld : l ≤ d) (A : HomogeneousABP F σ d) :
    twoCutComplexity k l d A.polynomial ≤ max (A.width k) (A.width l) := by
  have hk_add : k + (l - k) = l := by omega
  have hl_add : l + (d - l) = d := by omega
  let p : Fin (A.width k) → MvPolynomial σ F := fun u ↦
    ∑ i : Fin (A.width 0), A.pathPoly 0 k i (Fin.cast (congrArg A.width (Nat.zero_add k).symm) u)
  let m : Fin (A.width k) → Fin (A.width l) → MvPolynomial σ F := fun u v ↦
    A.pathPoly k (l - k) u (Fin.cast (congrArg A.width hk_add.symm) v)
  let q : Fin (A.width l) → MvPolynomial σ F := fun v ↦
    ∑ j : Fin (A.width d), A.pathPoly l (d - l) v (Fin.cast (congrArg A.width hl_add.symm) j)
  have hp : ∀ u, (p u).IsHomogeneous k := fun u ↦
    IsHomogeneous.sum _ _ k fun i _ ↦ A.isHomogeneous_pathPoly 0 k i _
  have hm : ∀ u v, (m u v).IsHomogeneous (l - k) := fun u v ↦
    A.isHomogeneous_pathPoly k (l - k) u _
  have hq : ∀ v, (q v).IsHomogeneous (d - l) := fun v ↦
    IsHomogeneous.sum _ _ (d - l) fun j _ ↦ A.isHomogeneous_pathPoly l (d - l) v _
  have hpoly : A.polynomial = ∑ u, ∑ v, p u * m u v * q v := by
    have hsplit : ∀ (i : Fin (A.width 0)) (j : Fin (A.width d)),
        A.pathPoly 0 d i (Fin.cast (congrArg A.width (Nat.zero_add d).symm) j) =
          ∑ u : Fin (A.width k), ∑ v : Fin (A.width l),
            A.pathPoly 0 k i (Fin.cast (congrArg A.width (Nat.zero_add k).symm) u) *
              A.pathPoly k (l - k) u (Fin.cast (congrArg A.width hk_add.symm) v) *
              A.pathPoly l (d - l) v (Fin.cast (congrArg A.width hl_add.symm) j) := by
      intro i j
      have h1 : d = k + ((l - k) + (d - l)) := by omega
      have hstep1 := A.pathPoly_add 0 k ((l - k) + (d - l)) i
        (Fin.cast (congrArg A.width (by omega : d = 0 + (k + (l - k + (d - l))))) j)
      have hlhs : A.pathPoly 0 d i (Fin.cast (congrArg A.width (Nat.zero_add d).symm) j) =
          A.pathPoly 0 (k + ((l - k) + (d - l))) i
            (Fin.cast (congrArg A.width (by omega : d = 0 + (k + (l - k + (d - l))))) j) := by
        simpa using A.pathPoly_congr rfl h1 i (Fin.cast (congrArg A.width (Nat.zero_add d).symm) j)
      rw [hlhs, hstep1]
      have h2 : ∀ u : Fin (A.width (0 + k)),
          A.pathPoly (0 + k) ((l - k) + (d - l)) u
              (Fin.cast (congrArg A.width (by omega : d = 0 + k + (l - k + (d - l)))) j) =
            ∑ v : Fin (A.width (0 + k + (l - k))),
              A.pathPoly (0 + k) (l - k) u v *
                A.pathPoly (0 + k + (l - k)) (d - l) v
                  (Fin.cast (congrArg A.width (by omega : d = 0 + k + (l - k) + (d - l))) j) := by
        intro u
        exact A.pathPoly_add (0 + k) (l - k) (d - l) u
          (Fin.cast (congrArg A.width (by omega : d = 0 + k + (l - k + (d - l)))) j)
      refine (Fintype.sum_equiv (finCongr (congrArg A.width (Nat.zero_add k))) _ _ fun u ↦ ?_)
      have h2' := h2 u
      have hcast_eq :
          Fin.cast (congrArg A.width (Nat.add_assoc 0 k (l - k + (d - l))).symm)
            (Fin.cast (congrArg A.width (by omega : d = 0 + (k + (l - k + (d - l))))) j) =
          Fin.cast (congrArg A.width (by omega : d = 0 + k + (l - k + (d - l)))) j := by
        ext; rfl
      rw [hcast_eq, h2', Finset.mul_sum]
      refine Fintype.sum_equiv (finCongr (congrArg A.width (by omega : 0 + k + (l - k) = l)))
        _ _ fun v ↦ ?_
      rw [← mul_assoc]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
      · exact congrArg (A.pathPoly 0 k i) (Fin.ext rfl)
      · simpa using A.pathPoly_congr (Nat.zero_add k) rfl u v
      · simpa using A.pathPoly_congr (by omega : 0 + k + (l - k) = l) rfl v
          (Fin.cast (congrArg A.width (by omega : d = 0 + k + (l - k) + (d - l))) j)
    unfold HomogeneousABP.polynomial
    simp_rw [show ∀ j : Fin (A.width d),
        Fin.cast (by simp : A.width d = A.width (0 + d)) j =
        Fin.cast (congrArg A.width (Nat.zero_add d).symm) j from fun _ ↦ by ext; rfl]
    simp_rw [hsplit]
    calc
      ∑ i : Fin (A.width 0), ∑ j : Fin (A.width d),
          ∑ u : Fin (A.width k), ∑ v : Fin (A.width l),
            A.pathPoly 0 k i (Fin.cast (congrArg A.width (Nat.zero_add k).symm) u) * m u v *
              A.pathPoly l (d - l) v (Fin.cast (congrArg A.width hl_add.symm) j)
        = ∑ u : Fin (A.width k), ∑ v : Fin (A.width l),
            ∑ i : Fin (A.width 0), ∑ j : Fin (A.width d),
              A.pathPoly 0 k i (Fin.cast (congrArg A.width (Nat.zero_add k).symm) u) * m u v *
                A.pathPoly l (d - l) v (Fin.cast (congrArg A.width hl_add.symm) j) := by
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext j
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext j
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ u : Fin (A.width k), ∑ v : Fin (A.width l), p u * m u v * q v := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          simp only [p, q, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
  rw [hpoly]
  exact twoCutComplexity_le (hasTwoCutWidth_of_rect p m q hp hm hq)

/-- **Theorem 3.4 (`thm:abp-lower`, minimum-width form)**: `C_{k,ℓ}(f)` lower-bounds the minimum
homogeneous ABP width `w_ABP(f)` when `0 < k < ℓ < d` (`main.tex:359`). -/
theorem twoCutComplexity_le_minABPWidth {F σ : Type*} [CommSemiring F] [Fintype σ]
    {k l d : ℕ} (hk0 : 0 < k) (hkl : k ≤ l) (hld : l < d) {f : MvPolynomial σ F}
    (hne : ∃ A : HomogeneousABP F σ d, A.polynomial = f) :
    twoCutComplexity k l d f ≤ minABPWidth d f := by
  refine le_csInf ?_ ?_
  · obtain ⟨A, hA⟩ := hne
    exact ⟨A.internalWidth, A, hA, rfl⟩
  · rintro w ⟨A, rfl, rfl⟩
    exact (twoCutComplexity_le_max_abp_layer_widths hkl hld.le A).trans
      (max_le (A.width_le_internalWidth hk0 (hkl.trans_lt hld))
        (A.width_le_internalWidth (hk0.trans_le hkl) hld))

/-- Every homogeneous quadratic polynomial `Q` over `σ` can be written as `∑ s : σ, X s * L s`
with each `L s` homogeneous of degree `1`. -/
private lemma exists_quadratic_linear_decomp {F σ : Type*} [CommSemiring F] [Fintype σ]
    {Q : MvPolynomial σ F} (hQ : Q.IsHomogeneous 2) :
    ∃ L : σ → MvPolynomial σ F, (∀ s, (L s).IsHomogeneous 1) ∧ Q = ∑ s : σ, X s * L s := by
  classical
  have h1 := hasOneCutWidth_one_card hQ (by omega : 1 ≤ 2)
  -- Directly split each degree-2 monomial by a variable in its support.
  by_cases hne : IsEmpty σ
  · have hQ0 : Q = 0 := by
      have h0 := isHomogeneous_of_isEmpty σ F Q
      by_contra hQn
      have := hQ.inj_right h0 hQn
      omega
    exact ⟨fun _ ↦ 0, fun _ ↦ isHomogeneous_zero σ F 1, by simp [hQ0]⟩
  · rw [not_isEmpty_iff] at hne
    have hpick : ∀ m ∈ Q.support, ∃ s : σ, 1 ≤ m s := by
      intro m hm
      have hdeg : m.degree = 2 := by
        by_contra hne'
        exact Finsupp.mem_support_iff.mp hm (hQ.coeff_eq_zero hne')
      have hms : m.support.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [Finsupp.degree_apply, h, Finset.sum_empty] at hdeg
        omega
      obtain ⟨s, hs⟩ := hms
      exact ⟨s, Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hs)⟩
    let pick : (σ →₀ ℕ) → σ := fun m ↦
      if hm : m ∈ Q.support then (hpick m hm).choose else Classical.arbitrary σ
    let L : σ → MvPolynomial σ F := fun s ↦
      ∑ m ∈ Q.support.filter (fun m ↦ pick m = s),
        monomial (m - Finsupp.single s 1) (Q.coeff m)
    refine ⟨L, ?_, ?_⟩
    · intro s
      refine IsHomogeneous.sum _ _ 1 fun m hm ↦ ?_
      obtain ⟨hmQ, hpm⟩ := Finset.mem_filter.mp hm
      have h1s : 1 ≤ m s := by
        rw [← hpm]
        simp only [pick, hmQ, ↓reduceDIte]
        exact (hpick m hmQ).choose_spec
      have hadd : (m - Finsupp.single s 1) + Finsupp.single s 1 = m := by
        ext y
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hy
        · subst hy; omega
        · simp
      have hdeg : (m - Finsupp.single s 1).degree = 1 := by
        have htot : ((m - Finsupp.single s 1) + Finsupp.single s 1).degree =
            (m - Finsupp.single s 1).degree + (Finsupp.single s 1).degree :=
          map_add Finsupp.degree _ _
        have hm2 : m.degree = 2 := by
          by_contra hne'
          exact Finsupp.mem_support_iff.mp hmQ (hQ.coeff_eq_zero hne')
        rw [hadd, hm2, Finsupp.degree_single] at htot
        omega
      exact isHomogeneous_monomial (Q.coeff m) hdeg
    · calc
        Q = ∑ m ∈ Q.support, monomial m (Q.coeff m) := Q.as_sum
        _ = ∑ s : σ, ∑ m ∈ Q.support.filter (fun m ↦ pick m = s), monomial m (Q.coeff m) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := pick) (fun _ _ ↦ Finset.mem_univ _)]
        _ = ∑ s : σ, X s * L s := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp only [L, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            obtain ⟨hmQ, hpm⟩ := Finset.mem_filter.mp hm
            have h1s : 1 ≤ m s := by
              rw [← hpm]
              simp only [pick, hmQ, ↓reduceDIte]
              exact (hpick m hmQ).choose_spec
            have hadd : Finsupp.single s 1 + (m - Finsupp.single s 1) = m := by
              ext y
              simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              split_ifs with hy
              · subst hy; omega
              · simp
            rw [X, monomial_mul_monomial, one_mul, hadd]

private lemma eq_sum_coeff_single_mul_X {F σ : Type*} [CommSemiring F] [Fintype σ]
    {ℓ : MvPolynomial σ F} (hℓ : ℓ.IsHomogeneous 1) :
    ℓ = ∑ x : σ, C (ℓ.coeff (Finsupp.single x 1)) * X x := by
  classical
  ext m
  simp only [coeff_sum, coeff_C_mul, coeff_X]
  by_cases hdeg : m.degree = 1
  · have hne : m.support.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [Finsupp.degree_apply, h, Finset.sum_empty] at hdeg
      omega
    obtain ⟨x, hx⟩ := hne
    have hmx : m = Finsupp.single x 1 := by
      ext y
      by_cases hyx : y = x
      · subst hyx
        have h1 : 1 ≤ m y := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx)
        have hle : m y ≤ ∑ k ∈ m.support, m k :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx
        rw [Finsupp.single_eq_same]
        have : m y ≤ 1 := hle.trans_eq (by rw [← Finsupp.degree_apply]; exact hdeg)
        omega
      · simp only [Finsupp.single_apply, Ne.symm hyx, ↓reduceIte]
        by_contra hne0
        have hy : y ∈ m.support := Finsupp.mem_support_iff.mpr hne0
        have h1x : 1 ≤ m x := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx)
        have h1y : 1 ≤ m y := Nat.one_le_iff_ne_zero.mpr hne0
        have hle : m x + m y ≤ ∑ k ∈ m.support, m k := by
          rw [← Finset.sum_pair (Ne.symm hyx)]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> assumption
        have : m x + m y ≤ 1 := hle.trans_eq (by rw [← Finsupp.degree_apply]; exact hdeg)
        omega
    rw [hmx, Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      have hne' : Finsupp.single y 1 ≠ Finsupp.single x 1 := by
        intro heq
        have := congrArg (fun f : σ →₀ ℕ ↦ f y) heq
        simp [hyx] at this
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ x) h
  · rw [hℓ.coeff_eq_zero hdeg]
    symm
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hne' : Finsupp.single x 1 ≠ m := by
      intro heq
      apply hdeg
      rw [← heq, Finsupp.degree_single]
    simp [hne']

/-- Compilation of any quintic width-`r` two-cut representation into a homogeneous degree-`5` ABP
whose layer widths are `(1, r, N * r^2, r, N * r, 1)` where `N = Fintype.card σ`. -/
theorem exists_abp_of_hasTwoCutWidth_quintic {F σ : Type*} [CommSemiring F] [Fintype σ]
    {f : MvPolynomial σ F} {r : ℕ} (h : HasTwoCutWidth 1 3 5 f r) :
    ∃ A : HomogeneousABP F σ 5,
      A.polynomial = f ∧
      A.width 1 = r ∧ A.width 2 = Fintype.card σ * r ^ 2 ∧
      A.width 3 = r ∧ A.width 4 = Fintype.card σ * r := by
  classical
  rw [hasTwoCutWidth_iff] at h
  obtain ⟨p, m, q, hp, hm, hq, hfeq⟩ := h
  set N := Fintype.card σ
  let eσ : σ ≃ Fin N := Fintype.equivFin σ
  let e2 : Fin r × Fin r × σ ≃ Fin (N * r ^ 2) :=
    Fintype.equivFinOfCardEq (by simp [N, pow_two]; ring)
  let e4 : Fin r × σ ≃ Fin (N * r) :=
    Fintype.equivFinOfCardEq (by simp [N]; ring)
  -- Decompose every quadratic `m i j` and `q j`.
  let L : Fin r → Fin r → σ → MvPolynomial σ F := fun i j ↦
    (exists_quadratic_linear_decomp (hm i j)).choose
  have hL_hom : ∀ i j s, (L i j s).IsHomogeneous 1 := fun i j ↦
    (exists_quadratic_linear_decomp (hm i j)).choose_spec.1
  have hL_eq : ∀ i j, m i j = ∑ s : σ, X s * L i j s := fun i j ↦
    (exists_quadratic_linear_decomp (hm i j)).choose_spec.2
  let K : Fin r → σ → MvPolynomial σ F := fun j ↦
    (exists_quadratic_linear_decomp (hq j)).choose
  have hK_hom : ∀ j s, (K j s).IsHomogeneous 1 := fun j ↦
    (exists_quadratic_linear_decomp (hq j)).choose_spec.1
  have hK_eq : ∀ j, q j = ∑ s : σ, X s * K j s := fun j ↦
    (exists_quadratic_linear_decomp (hq j)).choose_spec.2
  -- Define the layer widths `1, r, N*r^2, r, N*r, 1`.
  let w : ℕ → ℕ
    | 0 => 1
    | 1 => r
    | 2 => N * r ^ 2
    | 3 => r
    | 4 => N * r
    | _ => 1
  -- Define edge weights layer by layer.
  let wt : (k : ℕ) → σ → Matrix (Fin (w k)) (Fin (w (k + 1))) F
    | 0, x => Matrix.of fun _ i ↦ (p i).coeff (Finsupp.single x 1)
    | 1, x => Matrix.of fun i idx ↦
        let (i', _, s) := e2.symm idx
        if i = i' ∧ x = s then 1 else 0
    | 2, x => Matrix.of fun idx j ↦
        let (i', j', s) := e2.symm idx
        if j = j' then (L i' j' s).coeff (Finsupp.single x 1) else 0
    | 3, x => Matrix.of fun j idx ↦
        let (j', s) := e4.symm idx
        if j = j' ∧ x = s then 1 else 0
    | 4, x => Matrix.of fun idx _ ↦
        let (j', s) := e4.symm idx
        (K j' s).coeff (Finsupp.single x 1)
    | _ + 5, _ => Matrix.of fun _ _ ↦ 0
  let A : HomogeneousABP F σ 5 := ⟨w, rfl, rfl, wt⟩
  -- Compute each layer's edges cleanly.
  have hedge0 : ∀ (u : Fin 1) (i : Fin r), A.edge 0 u i = p i := fun u i ↦ by
    simpa [A, HomogeneousABP.edge, wt] using (eq_sum_coeff_single_mul_X (hp i)).symm
  have hedge1 : ∀ (i : Fin r) (idx : Fin (N * r ^ 2)),
      A.edge 1 i idx = if i = (e2.symm idx).1 then X (e2.symm idx).2.2 else 0 := by
    intro i idx
    rcases hidx : e2.symm idx with ⟨i', j', s⟩
    simp only [A, HomogeneousABP.edge, wt, Matrix.of_apply, hidx]
    by_cases hii : i = i'
    · subst hii
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single s]
      · simp
      · intro x _ hxs; simp [hxs]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    · simp only [hii, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ by simp
  have hedge2 : ∀ (idx : Fin (N * r ^ 2)) (j : Fin r),
      A.edge 2 idx j =
        if j = (e2.symm idx).2.1 then
          L (e2.symm idx).1 (e2.symm idx).2.1 (e2.symm idx).2.2 else 0 := by
    intro idx j
    rcases hidx : e2.symm idx with ⟨i', j', s⟩
    simp only [A, HomogeneousABP.edge, wt, Matrix.of_apply, hidx]
    by_cases hjj : j = j'
    · subst hjj
      simpa using (eq_sum_coeff_single_mul_X (hL_hom i' j s)).symm
    · simp [hjj]
  have hedge3 : ∀ (j : Fin r) (idx : Fin (N * r)),
      A.edge 3 j idx = if j = (e4.symm idx).1 then X (e4.symm idx).2 else 0 := by
    intro j idx
    rcases hidx : e4.symm idx with ⟨j', s⟩
    simp only [A, HomogeneousABP.edge, wt, Matrix.of_apply, hidx]
    by_cases hjj : j = j'
    · subst hjj
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single s]
      · simp
      · intro x _ hxs; simp [hxs]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    · simp only [hjj, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ by simp
  have hedge4 : ∀ (idx : Fin (N * r)) (v : Fin 1),
      A.edge 4 idx v = K (e4.symm idx).1 (e4.symm idx).2 := by
    intro idx v
    rcases hidx : e4.symm idx with ⟨j', s⟩
    simpa [A, HomogeneousABP.edge, wt, Matrix.of_apply, hidx] using
      (eq_sum_coeff_single_mul_X (hK_hom j' s)).symm
  -- Evaluate `A.pathPoly 0 1`, `A.pathPoly 0 2`, ..., `A.pathPoly 0 5`.
  have hpath1 : ∀ i : Fin r, A.pathPoly 0 1 0 i = p i := by
    intro i
    simp [HomogeneousABP.pathPoly, hedge0]
  have hpath2 : ∀ idx : Fin (N * r ^ 2),
      A.pathPoly 0 2 0 idx = p (e2.symm idx).1 * X (e2.symm idx).2.2 := by
    intro idx
    change ∑ i : Fin r, A.pathPoly 0 1 0 i * A.edge 1 i idx = _
    simp only [hpath1, hedge1]
    rw [Finset.sum_eq_single (e2.symm idx).1]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpath3 : ∀ j : Fin r, A.pathPoly 0 3 0 j = ∑ i : Fin r, p i * m i j := by
    intro j
    change ∑ idx : Fin (N * r ^ 2), A.pathPoly 0 2 0 idx * A.edge 2 idx j = _
    simp only [hpath2, hedge2]
    calc
      ∑ idx : Fin (N * r ^ 2),
          p (e2.symm idx).1 * X (e2.symm idx).2.2 *
            (if j = (e2.symm idx).2.1 then
              L (e2.symm idx).1 (e2.symm idx).2.1 (e2.symm idx).2.2 else 0)
        = ∑ x : Fin r × Fin r × σ,
            p x.1 * X x.2.2 * (if j = x.2.1 then L x.1 x.2.1 x.2.2 else 0) :=
          Fintype.sum_equiv e2.symm _ _ (fun _ ↦ rfl)
      _ = ∑ i : Fin r, ∑ j' : Fin r, ∑ s : σ,
            p i * X s * (if j = j' then L i j' s else 0) := by
          simp [Fintype.sum_prod_type]
      _ = ∑ i : Fin r, ∑ s : σ, p i * X s * L i j s := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'; simp [Ne.symm hj']
          · intro h; exact absurd (Finset.mem_univ j) h
      _ = ∑ i : Fin r, p i * m i j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hL_eq i j, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hpath4 : ∀ idx : Fin (N * r),
      A.pathPoly 0 4 0 idx = (∑ i : Fin r, p i * m i (e4.symm idx).1) * X (e4.symm idx).2 := by
    intro idx
    change ∑ j : Fin r, A.pathPoly 0 3 0 j * A.edge 3 j idx = _
    simp only [hpath3, hedge3]
    rw [Finset.sum_eq_single (e4.symm idx).1]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpath5 : A.pathPoly 0 5 0 0 = f := by
    change ∑ idx : Fin (N * r), A.pathPoly 0 4 0 idx * A.edge 4 idx 0 = _
    simp only [hpath4, hedge4]
    calc
      ∑ idx : Fin (N * r),
          (∑ i : Fin r, p i * m i (e4.symm idx).1) * X (e4.symm idx).2 *
            K (e4.symm idx).1 (e4.symm idx).2
        = ∑ x : Fin r × σ, (∑ i : Fin r, p i * m i x.1) * X x.2 * K x.1 x.2 :=
          Fintype.sum_equiv e4.symm _ _ (fun _ ↦ rfl)
      _ = ∑ j : Fin r, ∑ s : σ, (∑ i : Fin r, p i * m i j) * X s * K j s := by
          simp [Fintype.sum_prod_type]
      _ = ∑ j : Fin r, (∑ i : Fin r, p i * m i j) * q j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hK_eq j, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ = ∑ i : Fin r, ∑ j : Fin r, p i * m i j * q j := by
          simp_rw [Finset.sum_mul]
          exact Finset.sum_comm
      _ = f := hfeq.symm
  refine ⟨A, ?_, rfl, rfl, rfl, rfl⟩
  change ∑ i : Fin 1, ∑ j : Fin 1, A.pathPoly 0 5 i j = f
  simp [hpath5]

/-- **Proposition 3.5 (`prop:quintic-compile`, `eq:abp-poly`)**: For any quintic `f` in
`N = Fintype.card σ` variables, `C_{1,3}(f) ≤ w_ABP(f) ≤ N · C_{1,3}(f)^2` (`main.tex:368-381`). -/
theorem quintic_abp_compilation {F σ : Type*} [CommSemiring F] [Fintype σ]
    {f : MvPolynomial σ F} (hf : f.IsHomogeneous 5) :
    twoCutComplexity 1 3 5 f ≤ minABPWidth 5 f ∧
      minABPWidth 5 f ≤ Fintype.card σ * (twoCutComplexity 1 3 5 f) ^ 2 := by
  set r := twoCutComplexity 1 3 5 f with hr_def
  obtain ⟨A, hAf, hw1, hw2, hw3, hw4⟩ :=
    exists_abp_of_hasTwoCutWidth_quintic (hasTwoCutWidth_twoCutComplexity hf (by omega) (by omega))
  rw [← hr_def] at hw1 hw2 hw3 hw4
  refine ⟨twoCutComplexity_le_minABPWidth (by omega) (by omega) (by omega) ⟨A, hAf⟩, ?_⟩
  have hle : A.internalWidth ≤ Fintype.card σ * r ^ 2 := by
    unfold HomogeneousABP.internalWidth
    refine Finset.sup_le fun k hk ↦ ?_
    have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
      have := Finset.mem_Ioo.mp hk
      omega
    by_cases hr0 : r = 0
    · rcases hk' with rfl | rfl | rfl | rfl
      · simp [hw1, hr0]
      · simp [hw2, hr0]
      · simp [hw3, hr0]
      · simp [hw4, hr0]
    · have hN : 1 ≤ Fintype.card σ := by
        by_contra hN0
        have : IsEmpty σ := Fintype.card_eq_zero_iff.mp (by omega)
        have h0 := isHomogeneous_of_isEmpty σ F f
        have hf0 : f = 0 := by
          by_contra hfn
          have := hf.inj_right h0 hfn
          omega
        subst hf0
        exact hr0 (twoCutComplexity_zero 1 3 5)
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      rcases hk' with rfl | rfl | rfl | rfl
      · rw [hw1]; nlinarith
      · rw [hw2]
      · rw [hw3]; nlinarith
      · rw [hw4]; nlinarith
  have hmem : A.internalWidth ∈
      {w : ℕ | ∃ B : HomogeneousABP F σ 5, B.polynomial = f ∧ B.internalWidth = w} :=
    ⟨A, hAf, rfl⟩
  exact (Nat.sInf_le hmem).trans hle

/-- Full-width version of Proposition 3.5 for any nonzero quintic `f`:
`C_{1,3}(f) ≤ minABPFullWidth 5 f ≤ N · C_{1,3}(f)^2`. -/
theorem quintic_abp_compilation_fullWidth {F σ : Type*} [CommSemiring F] [Fintype σ]
    {f : MvPolynomial σ F} (hf : f.IsHomogeneous 5) (hne : f ≠ 0) :
    twoCutComplexity 1 3 5 f ≤ minABPFullWidth 5 f ∧
      minABPFullWidth 5 f ≤ Fintype.card σ * (twoCutComplexity 1 3 5 f) ^ 2 := by
  set r := twoCutComplexity 1 3 5 f with hr_def
  obtain ⟨A, hAf, hw1, hw2, hw3, hw4⟩ :=
    exists_abp_of_hasTwoCutWidth_quintic (hasTwoCutWidth_twoCutComplexity hf (by omega) (by omega))
  rw [← hr_def] at hw1 hw2 hw3 hw4
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have hw : HasTwoCutWidth 1 3 5 f r := hasTwoCutWidth_twoCutComplexity hf (by omega) (by omega)
    rw [hr0, hasTwoCutWidth_iff] at hw
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hw
    exact hne (by simp)
  have hN : 1 ≤ Fintype.card σ := by
    by_contra hN0
    have : IsEmpty σ := Fintype.card_eq_zero_iff.mp (by omega)
    have h0 := isHomogeneous_of_isEmpty σ F f
    exact hne (by
      by_contra hfn
      have := hf.inj_right h0 hfn
      omega)
  refine ⟨?_, ?_⟩
  · refine le_csInf ⟨A.fullWidth, A, hAf, rfl⟩ ?_
    rintro w ⟨B, rfl, rfl⟩
    exact (twoCutComplexity_le_max_abp_layer_widths (by omega) (by omega) B).trans
      (max_le (B.width_le_fullWidth (by omega)) (B.width_le_fullWidth (by omega)))
  · have hle : A.fullWidth ≤ Fintype.card σ * r ^ 2 := by
      unfold HomogeneousABP.fullWidth
      refine Finset.sup_le fun k hk ↦ ?_
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
        have := Finset.mem_range.mp hk
        omega
      rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [A.width_zero]; nlinarith
      · rw [hw1]; nlinarith
      · rw [hw2]
      · rw [hw3]; nlinarith
      · rw [hw4]; nlinarith
      · rw [A.width_deg]; nlinarith
    have hmem : A.fullWidth ∈
        {w : ℕ | ∃ B : HomogeneousABP F σ 5, B.polynomial = f ∧ B.fullWidth = w} :=
      ⟨A, hAf, rfl⟩
    exact (Nat.sInf_le hmem).trans hle

end HomogeneousABP

/-! ### Section 8.2: Three-factor product rank -/

section ThreeFactorProductRank

variable {σ F : Type*} [CommSemiring F]

/-- Existence of a three-factor product decomposition `f = ∑_{i=1}^s p_i m_i q_i` of degree
profile `λ = (k, l - k, d - l)`. -/
def HasThreeFactorWidth (k l d : ℕ) (f : MvPolynomial σ F) (s : ℕ) : Prop :=
  ∃ (p m q : Fin s → MvPolynomial σ F),
    (∀ i, (p i).IsHomogeneous k) ∧
    (∀ i, (m i).IsHomogeneous (l - k)) ∧
    (∀ i, (q i).IsHomogeneous (d - l)) ∧
    f = ∑ i, p i * m i * q i

/-- The three-factor product rank `S_λ(f)` for `λ = (k, l - k, d - l)` (`main.tex:705-712`). -/
def threeFactorProductRank (k l d : ℕ) (f : MvPolynomial σ F) : ℕ :=
  sInf {s : ℕ | HasThreeFactorWidth k l d f s}

/-- **Proposition 8.1 (`prop:lambda-strength`, `eq:lambda-strength`)**:
`C_{k,ℓ}(f) ≤ S_λ(f) ≤ C_{k,ℓ}(f)^2` (`main.tex:707-716`). -/
theorem twoCutComplexity_le_threeFactorProductRank_le_sq {k l d : ℕ} {f : MvPolynomial σ F}
    (hf : f.IsHomogeneous d) (hkl : k ≤ l) (hld : l ≤ d) :
    twoCutComplexity k l d f ≤ threeFactorProductRank k l d f ∧
      threeFactorProductRank k l d f ≤ (twoCutComplexity k l d f) ^ 2 := by
  classical
  set r := twoCutComplexity k l d f
  have h : HasTwoCutWidth k l d f r := hasTwoCutWidth_twoCutComplexity hf hkl hld
  rw [hasTwoCutWidth_iff] at h
  obtain ⟨p, m, q, hp, hm, hq, hfeq⟩ := h
  let e : Fin r × Fin r ≃ Fin (r ^ 2) :=
    Fintype.equivFinOfCardEq (by simp [pow_two])
  have hsq : HasThreeFactorWidth k l d f (r ^ 2) := by
    refine ⟨fun t ↦ p (e.symm t).1, fun t ↦ m (e.symm t).1 (e.symm t).2,
      fun t ↦ q (e.symm t).2, fun t ↦ hp _, fun t ↦ hm _ _, fun t ↦ hq _, ?_⟩
    rw [hfeq]
    calc
      ∑ i : Fin r, ∑ j : Fin r, p i * m i j * q j
        = ∑ x : Fin r × Fin r, p x.1 * m x.1 x.2 * q x.2 :=
          (Fintype.sum_prod_type (fun x : Fin r × Fin r ↦ p x.1 * m x.1 x.2 * q x.2)).symm
      _ = ∑ t : Fin (r ^ 2), p (e.symm t).1 * m (e.symm t).1 (e.symm t).2 * q (e.symm t).2 :=
          (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
  refine ⟨?_, Nat.sInf_le hsq⟩
  refine le_csInf ⟨r ^ 2, hsq⟩ ?_
  rintro s ⟨p', m', q', hp', hm', hq', rfl⟩
  refine twoCutComplexity_le (hasTwoCutWidth_iff.mpr
    ⟨p', fun i j ↦ if i = j then m' i else 0, q', hp', ?_, hq', ?_⟩)
  · intro i j
    dsimp only
    split_ifs
    · exact hm' i
    · exact isHomogeneous_zero σ F (l - k)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h

end ThreeFactorProductRank

end Papers.arxiv_2608_07611
