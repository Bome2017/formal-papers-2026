module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19158.QuantumQuery
public import Papers.arxiv_2608_19158.QuantumRestrictions

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Parallel Amplification of Quantum Query Algorithms

This module constructs the `k`-copy parallel amplification `amplifyAlg` (`get-rid-of-n.tex:68-82`)
of any `d`-round `t`-parallel quantum query algorithm `A` using the complementary POVM element
`M_1 = √(I - M_0† M_0)` (`CFC.sqrt`) and `k`-fold tensor product unitaries, proving under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that:

* its acceptance probability equals `binomTail k ℓ (A.acceptProb x) = Pr_{Z ~ Bin(k, f(x))}[Z ≥ ℓ]`,
* each query weight increases by at most a factor of `k`, and
* `η`-regularity scales by at most `k`.

## Main definitions

* `Papers.arxiv_2608_19158.binomTail`: exact binomial tail `Pr_{Z ~ Bin(k, p)}[Z ≥ ℓ]`.
* `Papers.arxiv_2608_19158.ParallelQuantumAlg.amplifyAlg`: `k`-copy `ℓ`-threshold amplification.

## Main results

* `Papers.arxiv_2608_19158.ParallelQuantumAlg.amplifyAlg_acceptProb`
* `Papers.arxiv_2608_19158.ParallelQuantumAlg.amplifyAlg_roundIndexWeight_le`
* `Papers.arxiv_2608_19158.ParallelQuantumAlg.amplifyAlg_totalIndexWeight_le`
* `Papers.arxiv_2608_19158.ParallelQuantumAlg.amplifyAlg_isRegular`
-/

public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder
open Finset

namespace Papers.arxiv_2608_19158

/-- Exact binomial tail probability `Pr_{Z ~ Bin(k, p)}[Z ≥ ℓ]`. -/
def binomTail (k ℓ : ℕ) (p : ℝ) : ℝ :=
  ∑ c : Fin k → Bool,
    if ℓ ≤ (Finset.univ.filter fun j : Fin k ↦ c j = true).card then
      ∏ j : Fin k, if c j = true then p else 1 - p
    else 0

/-- Unfolding identity for `binomTail`. -/
theorem binomTail_eq_sum (k ℓ : ℕ) (p : ℝ) :
    binomTail k ℓ p = ∑ c : Fin k → Bool,
      if ℓ ≤ (Finset.univ.filter fun j : Fin k ↦ c j = true).card then
        ∏ j : Fin k, if c j = true then p else 1 - p
      else 0 := by rfl

private lemma ofLp_finset_sum {α ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℂ α) (p : α) :
    (∑ x ∈ s, f x).ofLp p = ∑ x ∈ s, (f x).ofLp p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).ofLp p + ·) ih

private lemma decomp_single {α : Type*} [Fintype α] [DecidableEq α]
    (ψ : EuclideanSpace ℂ α) :
    ψ = ∑ q : α, ψ.ofLp q • EuclideanSpace.single q (1 : ℂ) := by
  ext p
  rw [ofLp_finset_sum]
  rw [Finset.sum_eq_single p]
  · simp [EuclideanSpace.single]
  · intro q _ hq
    simp [EuclideanSpace.single, Ne.symm hq]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Matrix entry `u p q = (U |q⟩)_p` of a linear map `U` on `EuclideanSpace ℂ α`. -/
private noncomputable def linMat {α : Type*}
    (U : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α) (p q : α) : ℂ :=
  let : DecidableEq α := Classical.decEq α
  (U (EuclideanSpace.single q 1)).ofLp p

private lemma linMat_apply {α : Type*} [Fintype α]
    (U : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α) (ψ : EuclideanSpace ℂ α) (p : α) :
    (U ψ).ofLp p = ∑ q : α, linMat U p q * ψ.ofLp q := by
  let : DecidableEq α := Classical.decEq α
  conv_lhs => rw [decomp_single ψ, map_sum]
  rw [ofLp_finset_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, linMat, mul_comm]

/-- Given a contractive linear operator `M₀` on finite-dimensional `EuclideanSpace ℂ α`, construct
a complementary linear operator `M₁` such that `‖M₀ ψ‖^2 + ‖M₁ ψ‖^2 = ‖ψ‖^2` for all `ψ`
(via the positive semidefinite matrix square root `CFC.sqrt (1 - M₀† M₀)`). -/
private lemma exists_complementary_measOp {α : Type*} [Fintype α]
    (M₀ : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α)
    (hM₀ : ∀ ψ, ‖M₀ ψ‖ ≤ ‖ψ‖) :
    ∃ M₁ : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α,
      ∀ ψ : EuclideanSpace ℂ α, ‖M₀ ψ‖ ^ 2 + ‖M₁ ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  classical
  let A : Matrix α α ℂ := fun p q ↦ linMat M₀ p q
  have hM₀_vec : ∀ v : α → ℂ, (A *ᵥ v) = (M₀ (WithLp.toLp 2 v)).ofLp := fun v ↦ by
    funext p
    rw [linMat_apply]
    rfl
  let B : Matrix α α ℂ := 1 - Aᴴ * A
  have hB_herm : B.IsHermitian := by
    change (1 - Aᴴ * A)ᴴ = 1 - Aᴴ * A
    simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  have hB_psd : B.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hB_herm, fun v ↦ ?_⟩
    have hdot : star v ⬝ᵥ B *ᵥ v =
        ((‖WithLp.toLp 2 v‖ ^ 2 - ‖M₀ (WithLp.toLp 2 v)‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : star v ⬝ᵥ (1 : Matrix α α ℂ) *ᵥ v = ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
        simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [RCLike.star_def, Complex.conj_mul']
      have h2 : star v ⬝ᵥ (Aᴴ * A) *ᵥ v = ((‖M₀ (WithLp.toLp 2 v)‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
          star_star, hM₀_vec, EuclideanSpace.norm_sq_eq]
        simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [RCLike.star_def, Complex.conj_mul']
      simp only [B, Matrix.sub_mulVec, dotProduct_sub, h1, h2, Complex.ofReal_sub]
    rw [hdot, Complex.le_def]
    refine ⟨?_, by rw [Complex.zero_im, Complex.ofReal_im]⟩
    simp only [Complex.zero_re, Complex.ofReal_re]
    have hle := hM₀ (WithLp.toLp 2 v)
    nlinarith [norm_nonneg (M₀ (WithLp.toLp 2 v)), norm_nonneg (WithLp.toLp 2 v)]
  let C : Matrix α α ℂ := CFC.sqrt B
  have hC_psd : C.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hC_sq : Cᴴ * C = B := by
    rw [hC_psd.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self B (Matrix.nonneg_iff_posSemidef.mpr hB_psd)
  let M₁ : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (C *ᵥ ψ.ofLp)
      map_add' := fun ψ₁ ψ₂ ↦ by ext p; simp [Matrix.mulVec_add]
      map_smul' := fun c ψ ↦ by ext p; simp [Matrix.mulVec_smul] }
  refine ⟨M₁, fun ψ ↦ ?_⟩
  have hcomplex : ((‖M₀ ψ‖ ^ 2 + ‖M₁ ψ‖ ^ 2 : ℝ) : ℂ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    have h0 : ((‖M₀ ψ‖ ^ 2 : ℝ) : ℂ) = star ψ.ofLp ⬝ᵥ (Aᴴ * A) *ᵥ ψ.ofLp := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star, hM₀_vec, WithLp.toLp_ofLp, EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [RCLike.star_def, Complex.conj_mul']
    have h1 : ((‖M₁ ψ‖ ^ 2 : ℝ) : ℂ) = star ψ.ofLp ⬝ᵥ (Cᴴ * C) *ᵥ ψ.ofLp := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star, EuclideanSpace.norm_sq_eq]
      simp only [M₁, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Pi.star_apply,
        Complex.ofReal_sum, Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [RCLike.star_def, Complex.conj_mul']
    have h2 : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = star ψ.ofLp ⬝ᵥ (1 : Matrix α α ℂ) *ᵥ ψ.ofLp := by
      rw [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [RCLike.star_def, Complex.conj_mul']
    rw [Complex.ofReal_add, h0, h1, hC_sq, ← dotProduct_add, ← Matrix.add_mulVec,
      show Aᴴ * A + B = (1 : Matrix α α ℂ) by simp [B], h2]
  exact Complex.ofReal_injective hcomplex

private lemma isometry_linMat_col_inner {α : Type*} [Fintype α]
    (U : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α) (q₁ q₂ : α) :
    let : DecidableEq α := Classical.decEq α
    ∑ p : α, star (linMat U.toLinearMap p q₁) * linMat U.toLinearMap p q₂ =
      if q₁ = q₂ then 1 else 0 := by
  let : DecidableEq α := Classical.decEq α
  have hinner : inner ℂ (U (EuclideanSpace.single q₁ 1)) (U (EuclideanSpace.single q₂ 1)) =
      inner ℂ (EuclideanSpace.single q₁ (1 : ℂ)) (EuclideanSpace.single q₂ (1 : ℂ)) :=
    U.inner_map_map _ _
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hinner
  simp only [dotProduct, Pi.star_apply, linMat, LinearIsometry.coe_toLinearMap] at hinner ⊢
  have hL : ∑ p : α, star ((U (EuclideanSpace.single q₁ 1)).ofLp p) *
        (U (EuclideanSpace.single q₂ 1)).ofLp p =
      ∑ p : α, (U (EuclideanSpace.single q₂ 1)).ofLp p *
        star ((U (EuclideanSpace.single q₁ 1)).ofLp p) :=
    Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  rw [hL, hinner]
  rw [Finset.sum_eq_single q₁]
  · by_cases h : q₁ = q₂
    · subst h; simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, h]
  · intro p _ hp; simp [EuclideanSpace.single, hp]
  · intro h; exact absurd (Finset.mem_univ _) h

private noncomputable def tensorLin {α : Type*} [Fintype α] {k : ℕ}
    (L : Fin k → (EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α)) :
    EuclideanSpace ℂ (Fin k → α) →ₗ[ℂ] EuclideanSpace ℂ (Fin k → α) where
  toFun := fun Φ ↦ WithLp.toLp 2 fun f ↦
    ∑ g : Fin k → α, (∏ j : Fin k, linMat (L j) (f j) (g j)) * Φ.ofLp g
  map_add' := fun Φ₁ Φ₂ ↦ by
    ext f; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := fun c Φ ↦ by
    ext f
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ by ring

private lemma tensorLin_prodState {α : Type*} [Fintype α] {k : ℕ}
    (L : Fin k → (EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α))
    (ψ : Fin k → EuclideanSpace ℂ α) :
    tensorLin L (WithLp.toLp 2 fun f ↦ ∏ j : Fin k, (ψ j).ofLp (f j)) =
      WithLp.toLp 2 fun f ↦ ∏ j : Fin k, (L j (ψ j)).ofLp (f j) := by
  ext f
  change ∑ g : Fin k → α, (∏ j : Fin k, linMat (L j) (f j) (g j)) *
      (∏ j : Fin k, (ψ j).ofLp (g j)) = _
  have hmul : ∀ g : Fin k → α,
      (∏ j : Fin k, linMat (L j) (f j) (g j)) * (∏ j : Fin k, (ψ j).ofLp (g j)) =
        ∏ j : Fin k, (linMat (L j) (f j) (g j) * (ψ j).ofLp (g j)) := fun g ↦
    (Finset.prod_mul_distrib).symm
  simp_rw [hmul]
  rw [← Fintype.prod_sum (fun j a ↦ linMat (L j) (f j) a * (ψ j).ofLp a)]
  refine Finset.prod_congr rfl fun j _ ↦ (linMat_apply (L j) (ψ j) (f j)).symm

private noncomputable def tensorIsometry {α : Type*} [Fintype α] (k : ℕ)
    (U : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ (Fin k → α) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin k → α) where
  toLinearMap := tensorLin fun _ : Fin k ↦ U.toLinearMap
  norm_map' := fun Φ ↦ by
    let : DecidableEq α := Classical.decEq α
    have hcomplex : ((‖tensorLin (fun _ : Fin k ↦ U.toLinearMap) Φ‖ ^ 2 : ℝ) : ℂ) =
        ((‖Φ‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Complex.ofReal_sum, Complex.ofReal_pow]
      have hterm : ∀ f : Fin k → α,
          ((‖(tensorLin (fun _ : Fin k ↦ U.toLinearMap) Φ).ofLp f‖ : ℂ) ^ 2) =
          ∑ g₁ : Fin k → α, ∑ g₂ : Fin k → α,
            (∏ j : Fin k, star (linMat U.toLinearMap (f j) (g₁ j)) *
              linMat U.toLinearMap (f j) (g₂ j)) * (star (Φ.ofLp g₁) * Φ.ofLp g₂) := fun f ↦ by
        change ((‖∑ g : Fin k → α,
          (∏ j : Fin k, linMat U.toLinearMap (f j) (g j)) * Φ.ofLp g‖ : ℂ) ^ 2) = _
        rw [← Complex.conj_mul', ← RCLike.star_def, star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦ ?_
        rw [star_mul', star_prod, Finset.prod_mul_distrib]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext g₁; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
      have hinner : ∑ g₂ : Fin k → α, ∑ f : Fin k → α,
          (∏ j : Fin k, star (linMat U.toLinearMap (f j) (g₁ j)) *
            linMat U.toLinearMap (f j) (g₂ j)) * (star (Φ.ofLp g₁) * Φ.ofLp g₂) =
          star (Φ.ofLp g₁) * Φ.ofLp g₁ := by
        have hstep : ∀ g₂ : Fin k → α,
            ∑ f : Fin k → α,
              (∏ j : Fin k, star (linMat U.toLinearMap (f j) (g₁ j)) *
                linMat U.toLinearMap (f j) (g₂ j)) * (star (Φ.ofLp g₁) * Φ.ofLp g₂) =
              if g₁ = g₂ then star (Φ.ofLp g₁) * Φ.ofLp g₂ else 0 := fun g₂ ↦ by
          rw [← Finset.sum_mul,
            ← Fintype.prod_sum (fun j p ↦ star (linMat U.toLinearMap p (g₁ j)) *
              linMat U.toLinearMap p (g₂ j))]
          have hprod : ∏ j : Fin k,
              ∑ p : α, star (linMat U.toLinearMap p (g₁ j)) * linMat U.toLinearMap p (g₂ j) =
              if g₁ = g₂ then 1 else 0 := by
            simp_rw [isometry_linMat_col_inner]
            by_cases heq : g₁ = g₂
            · subst heq; simp
            · simp only [heq, ↓reduceIte]
              have hex : ∃ j : Fin k, g₁ j ≠ g₂ j := by
                by_contra hall; push Not at hall; exact heq (funext hall)
              obtain ⟨j₀, hj₀⟩ := hex
              exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
          rw [hprod]
          split_ifs <;> simp
        simp_rw [hstep]
        rw [Finset.sum_eq_single g₁]
        · simp
        · intro g₂ _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hinner, RCLike.star_def, Complex.conj_mul']
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective hcomplex)

private def ampEquiv (N t k : ℕ) (W : Type*) :
    QueryTuple N (k * t) × ((Fin k → W) × (Fin k → Bool)) ≃
      (Fin k → QueryTuple N t × W) × (Fin k → Bool) where
  toFun := fun ⟨q, w, c⟩ ↦
    (fun j ↦ (fun s ↦ q (finProdFinEquiv (j, s)), w j), c)
  invFun := fun ⟨f, c⟩ ↦
    (fun idx ↦ (f (finProdFinEquiv.symm idx).1).1 (finProdFinEquiv.symm idx).2,
      (fun j ↦ (f j).2, c))
  left_inv := fun ⟨q, w, c⟩ ↦ by
    refine Prod.ext (funext fun idx ↦ ?_) rfl
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv := fun ⟨f, c⟩ ↦ by
    refine Prod.ext (funext fun j ↦ Prod.ext (funext fun s ↦ ?_) rfl) rfl
    simp only [Equiv.symm_apply_apply]

private noncomputable def reindexIsometry {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ β where
  toLinearMap :=
    { toFun := fun ψ ↦ WithLp.toLp 2 fun b ↦ ψ.ofLp (e.symm b)
      map_add' := fun _ _ ↦ by ext b; rfl
      map_smul' := fun _ _ ↦ by ext b; rfl }
  norm_map' := fun ψ ↦ by
    have hsq : ‖WithLp.toLp 2 (fun b : β ↦ ψ.ofLp (e.symm b))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp e.symm fun a ↦ ‖ψ.ofLp a‖ ^ 2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma reindexIsometry_apply {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (ψ : EuclideanSpace ℂ α) (b : β) :
    (reindexIsometry e ψ).ofLp b = ψ.ofLp (e.symm b) := by rfl

private lemma reindexIsometry_comp_symm {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (ψ : EuclideanSpace ℂ α) :
    reindexIsometry e.symm (reindexIsometry e ψ) = ψ := by
  ext a; simp [reindexIsometry_apply]

private lemma reindexIsometry_symm_comp {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (ψ : EuclideanSpace ℂ β) :
    reindexIsometry e (reindexIsometry e.symm ψ) = ψ := by
  ext b; simp [reindexIsometry_apply]

private lemma parallelPhase_ampEquiv {N t k : ℕ} {W : Type*}
    (x : Fin N → Bool) (f : Fin k → QueryTuple N t × W) (c : Fin k → Bool) :
    parallelPhase x ((ampEquiv N t k W).symm (f, c)).1 =
      ∏ j : Fin k, parallelPhase x (f j).1 := by
  rw [parallelPhase_eq_prod]
  simp_rw [parallelPhase_eq_prod]
  rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun s _ ↦ ?_
  change (match ((f (finProdFinEquiv.symm (finProdFinEquiv (j, s))).1).1
      (finProdFinEquiv.symm (finProdFinEquiv (j, s))).2).1 with
    | none => (1 : ℂ)
    | some i => if ((f (finProdFinEquiv.symm (finProdFinEquiv (j, s))).1).1
      (finProdFinEquiv.symm (finProdFinEquiv (j, s))).2).2 && x i then (-1 : ℂ) else 1) = _
  simp only [Equiv.symm_apply_apply]
  rfl

private lemma mem_queriedSet_ampEquiv {N t k : ℕ} {W : Type*}
    (f : Fin k → QueryTuple N t × W) (c : Fin k → Bool) (i : Fin N) :
    i ∈ queriedSet ((ampEquiv N t k W).symm (f, c)).1 ↔ ∃ j : Fin k, i ∈ queriedSet (f j).1 := by
  rw [mem_queriedSet]
  constructor
  · rintro ⟨idx, hidx⟩
    change ((f (finProdFinEquiv.symm idx).1).1 (finProdFinEquiv.symm idx).2).1 = some i at hidx
    exact ⟨(finProdFinEquiv.symm idx).1, mem_queriedSet.mpr ⟨(finProdFinEquiv.symm idx).2, hidx⟩⟩
  · rintro ⟨j, hj⟩
    obtain ⟨s, hs⟩ := mem_queriedSet.mp hj
    refine ⟨finProdFinEquiv (j, s), ?_⟩
    change ((f (finProdFinEquiv.symm (finProdFinEquiv (j, s))).1).1
      (finProdFinEquiv.symm (finProdFinEquiv (j, s))).2).1 = some i
    simpa only [Equiv.symm_apply_apply] using hs

private lemma sum_norm_sq_tensorLin_compl {α : Type*} [Fintype α] {k : ℕ}
    (M₀ M₁ : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α)
    (hcompl : ∀ ψ : EuclideanSpace ℂ α, ‖M₀ ψ‖ ^ 2 + ‖M₁ ψ‖ ^ 2 = ‖ψ‖ ^ 2)
    (Φ : EuclideanSpace ℂ (Fin k → α)) :
    ∑ c : Fin k → Bool,
      ‖tensorLin (fun j ↦ if c j = true then M₀ else M₁) Φ‖ ^ 2 = ‖Φ‖ ^ 2 := by
  let : DecidableEq α := Classical.decEq α
  have hinner_compl : ∀ q₁ q₂ : α,
      (∑ p : α, star (linMat M₀ p q₁) * linMat M₀ p q₂) +
        (∑ p : α, star (linMat M₁ p q₁) * linMat M₁ p q₂) =
        if q₁ = q₂ then 1 else 0 := by
    intro q₁ q₂
    have hpol : ∀ ψ φ : EuclideanSpace ℂ α,
        inner ℂ (M₀ ψ) (M₀ φ) + inner ℂ (M₁ ψ) (M₁ φ) = inner ℂ ψ φ := by
      intro ψ φ
      have hsq : ∀ v : EuclideanSpace ℂ α,
          ((‖M₀ v‖ : ℂ) ^ 2) + ((‖M₁ v‖ : ℂ) ^ 2) = ((‖v‖ : ℂ) ^ 2) := fun v ↦ by
        exact_mod_cast hcompl v
      have h1 := hsq (ψ + φ)
      have h2 := hsq (ψ - φ)
      have h3 := hsq (ψ + Complex.I • φ)
      have h4 := hsq (ψ - Complex.I • φ)
      have hpol_id : ∀ (T : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α),
          inner ℂ (T ψ) (T φ) =
            ((‖T (ψ + φ)‖ : ℂ) ^ 2 - (‖T (ψ - φ)‖ : ℂ) ^ 2 -
              Complex.I * (‖T (ψ + Complex.I • φ)‖ : ℂ) ^ 2 +
              Complex.I * (‖T (ψ - Complex.I • φ)‖ : ℂ) ^ 2) / 4 := fun T ↦ by
        have hp := @inner_eq_sum_norm_sq_div_four ℂ _ _ _ _ (T ψ) (T φ)
        simp only [RCLike.I_to_complex, RCLike.ofReal_eq_complex_ofReal, map_add, map_sub,
          map_smul] at hp ⊢
        rw [hp]
        ring
      have hid : inner ℂ ψ φ =
          ((‖ψ + φ‖ : ℂ) ^ 2 - (‖ψ - φ‖ : ℂ) ^ 2 -
            Complex.I * (‖ψ + Complex.I • φ‖ : ℂ) ^ 2 +
            Complex.I * (‖ψ - Complex.I • φ‖ : ℂ) ^ 2) / 4 := by
        simpa using hpol_id LinearMap.id
      rw [hpol_id M₀, hpol_id M₁, hid]
      linear_combination (h1 - h2 - Complex.I * h3 + Complex.I * h4) / 4
    have hspec := hpol (EuclideanSpace.single q₁ 1) (EuclideanSpace.single q₂ 1)
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct] at hspec
    simp only [dotProduct, Pi.star_apply, linMat] at hspec ⊢
    have hswap : ∀ (T : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α),
        ∑ p : α, star ((T (EuclideanSpace.single q₁ 1)).ofLp p) *
          (T (EuclideanSpace.single q₂ 1)).ofLp p =
        ∑ p : α, (T (EuclideanSpace.single q₂ 1)).ofLp p *
          star ((T (EuclideanSpace.single q₁ 1)).ofLp p) := fun T ↦
      Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
    rw [hswap M₀, hswap M₁, hspec]
    rw [Finset.sum_eq_single q₁]
    · by_cases h : q₁ = q₂
      · subst h; simp [EuclideanSpace.single]
      · simp [EuclideanSpace.single, h]
    · intro p _ hp; simp [EuclideanSpace.single, hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcomplex : ((∑ c : Fin k → Bool,
      ‖tensorLin (fun j ↦ if c j = true then M₀ else M₁) Φ‖ ^ 2 : ℝ) : ℂ) =
      ((‖Φ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, EuclideanSpace.norm_sq_eq, Complex.ofReal_pow]
    have hterm : ∀ (c : Fin k → Bool) (f : Fin k → α),
        ((‖(tensorLin (fun j ↦ if c j = true then M₀ else M₁) Φ).ofLp f‖ : ℂ) ^ 2) =
        ∑ g₁ : Fin k → α, ∑ g₂ : Fin k → α,
          (∏ j : Fin k, star (linMat (if c j = true then M₀ else M₁) (f j) (g₁ j)) *
            linMat (if c j = true then M₀ else M₁) (f j) (g₂ j)) *
            (star (Φ.ofLp g₁) * Φ.ofLp g₂) := fun c f ↦ by
      change ((‖∑ g : Fin k → α,
        (∏ j : Fin k, linMat (if c j = true then M₀ else M₁) (f j) (g j)) * Φ.ofLp g‖ : ℂ) ^ 2) = _
      rw [← Complex.conj_mul', ← RCLike.star_def, star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦ ?_
      rw [star_mul', star_prod, Finset.prod_mul_distrib]
      ring
    simp_rw [hterm]
    have hreord : ∀ c : Fin k → Bool,
        ∑ f : Fin k → α, ∑ g₁ : Fin k → α, ∑ g₂ : Fin k → α,
          (∏ j : Fin k, star (linMat (if c j = true then M₀ else M₁) (f j) (g₁ j)) *
            linMat (if c j = true then M₀ else M₁) (f j) (g₂ j)) *
            (star (Φ.ofLp g₁) * Φ.ofLp g₂) =
        ∑ g₁ : Fin k → α, ∑ g₂ : Fin k → α,
          (∏ j : Fin k, ∑ p : α,
            star (linMat (if c j = true then M₀ else M₁) p (g₁ j)) *
              linMat (if c j = true then M₀ else M₁) p (g₂ j)) *
            (star (Φ.ofLp g₁) * Φ.ofLp g₂) := fun c ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
      rw [← Finset.sum_mul,
        ← Fintype.prod_sum (fun j p ↦ star (linMat (if c j = true then M₀ else M₁) p (g₁ j)) *
          linMat (if c j = true then M₀ else M₁) p (g₂ j))]
    simp_rw [hreord]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
    rw [Finset.sum_comm]
    have hinner : ∑ g₂ : Fin k → α, ∑ c : Fin k → Bool,
        (∏ j : Fin k, ∑ p : α,
          star (linMat (if c j = true then M₀ else M₁) p (g₁ j)) *
            linMat (if c j = true then M₀ else M₁) p (g₂ j)) *
          (star (Φ.ofLp g₁) * Φ.ofLp g₂) =
        star (Φ.ofLp g₁) * Φ.ofLp g₁ := by
      have hstep : ∀ g₂ : Fin k → α,
          ∑ c : Fin k → Bool,
            (∏ j : Fin k, ∑ p : α,
              star (linMat (if c j = true then M₀ else M₁) p (g₁ j)) *
                linMat (if c j = true then M₀ else M₁) p (g₂ j)) *
              (star (Φ.ofLp g₁) * Φ.ofLp g₂) =
            if g₁ = g₂ then star (Φ.ofLp g₁) * Φ.ofLp g₂ else 0 := fun g₂ ↦ by
        rw [← Finset.sum_mul,
          ← Fintype.prod_sum (fun j b ↦ ∑ p : α,
            star (linMat (if b = true then M₀ else M₁) p (g₁ j)) *
              linMat (if b = true then M₀ else M₁) p (g₂ j))]
        have hbool : ∀ j : Fin k,
            ∑ b : Bool, ∑ p : α,
              star (linMat (if b = true then M₀ else M₁) p (g₁ j)) *
                linMat (if b = true then M₀ else M₁) p (g₂ j) =
              if g₁ j = g₂ j then 1 else 0 := fun j ↦ by
          rw [Fintype.sum_bool]
          simpa using hinner_compl (g₁ j) (g₂ j)
        simp_rw [hbool]
        have hprod : ∏ j : Fin k, (if g₁ j = g₂ j then (1 : ℂ) else 0) =
            if g₁ = g₂ then 1 else 0 := by
          by_cases heq : g₁ = g₂
          · subst heq; simp
          · simp only [heq, ↓reduceIte]
            have hex : ∃ j : Fin k, g₁ j ≠ g₂ j := by
              by_contra hall; push Not at hall; exact heq (funext hall)
            obtain ⟨j₀, hj₀⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
        rw [hprod]
        split_ifs <;> simp
      simp_rw [hstep]
      rw [Finset.sum_eq_single g₁]
      · simp
      · intro g₂ _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hinner, RCLike.star_def, Complex.conj_mul']
  exact Complex.ofReal_injective hcomplex

namespace ParallelQuantumAlg

/-- `k`-copy parallel amplification with acceptance threshold `ℓ` (`get-rid-of-n.tex:68-82`):
a `d`-round `(k * t)`-parallel quantum query algorithm whose acceptance probability is
`binomTail k ℓ (A.acceptProb x)` and whose query weights are at most `k` times those of `A`. -/
noncomputable def amplifyAlg {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (k ℓ : ℕ) :
    ParallelQuantumAlg N (k * t) d ((Fin k → W) × (Fin k → Bool)) :=
  let M₁ : ParallelState N t W →ₗ[ℂ] ParallelState N t W :=
    (exists_complementary_measOp A.measOp A.measOp_contractive).choose
  let hM₁ : ∀ ψ, ‖A.measOp ψ‖ ^ 2 + ‖M₁ ψ‖ ^ 2 = ‖ψ‖ ^ 2 :=
    (exists_complementary_measOp A.measOp A.measOp_contractive).choose_spec
  let e := ampEquiv N t k W
  let U_amp : Fin d →
      (ParallelState N (k * t) ((Fin k → W) × (Fin k → Bool)) →ₗᵢ[ℂ]
        ParallelState N (k * t) ((Fin k → W) × (Fin k → Bool))) := fun r ↦
    let tensor_blk :
        EuclideanSpace ℂ ((Fin k → QueryTuple N t × W) × (Fin k → Bool)) →ₗᵢ[ℂ]
          EuclideanSpace ℂ ((Fin k → QueryTuple N t × W) × (Fin k → Bool)) :=
      (reindexIsometry (Equiv.prodComm _ _)).comp
        ((blockDiagIsometry (tensorIsometry k (A.unitary r))).comp
          (reindexIsometry (Equiv.prodComm _ _)))
    (reindexIsometry e.symm).comp (tensor_blk.comp (reindexIsometry e))
  let init_amp : ParallelState N (k * t) ((Fin k → W) × (Fin k → Bool)) :=
    reindexIsometry e.symm <| WithLp.toLp 2 fun p ↦
      if p.2 = fun _ ↦ false then ∏ j : Fin k, A.initState.ofLp (p.1 j) else 0
  let meas_amp : ParallelState N (k * t) ((Fin k → W) × (Fin k → Bool)) →ₗ[ℂ]
      ParallelState N (k * t) ((Fin k → W) × (Fin k → Bool)) :=
    let slice0 : ParallelState N (k * t) ((Fin k → W) × (Fin k → Bool)) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin k → QueryTuple N t × W) :=
      { toFun := fun Ψ ↦ WithLp.toLp 2 fun f ↦ (reindexIsometry e Ψ).ofLp (f, fun _ ↦ false)
        map_add' := fun _ _ ↦ by ext f; simp
        map_smul' := fun _ _ ↦ by ext f; simp }
    let core : EuclideanSpace ℂ (Fin k → QueryTuple N t × W) →ₗ[ℂ]
        EuclideanSpace ℂ ((Fin k → QueryTuple N t × W) × (Fin k → Bool)) :=
      { toFun := fun Φ ↦ WithLp.toLp 2 fun p ↦
          if ℓ ≤ (Finset.univ.filter fun j : Fin k ↦ p.2 j = true).card then
            (tensorLin (fun j ↦ if p.2 j = true then A.measOp else M₁) Φ).ofLp p.1
          else 0
        map_add' := fun Φ₁ Φ₂ ↦ by
          ext p; simp only [PiLp.add_apply, map_add]; split_ifs <;> simp
        map_smul' := fun c Φ ↦ by
          ext p
          simp only [PiLp.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> simp }
    (reindexIsometry e.symm).toLinearMap.comp (core.comp slice0)
  { unitary := U_amp
    initState := init_amp
    norm_initState := by
      simp only [init_amp, LinearIsometry.norm_map]
      have hsq : ‖WithLp.toLp 2 (fun p : (Fin k → QueryTuple N t × W) × (Fin k → Bool) ↦
          if p.2 = fun _ ↦ false then ∏ j : Fin k, A.initState.ofLp (p.1 j) else 0)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        have hinner : ∀ f : Fin k → QueryTuple N t × W,
            ∑ c : Fin k → Bool,
              ‖if c = fun _ ↦ false then ∏ j : Fin k, A.initState.ofLp (f j) else 0‖ ^ 2 =
            ∏ j : Fin k, ‖A.initState.ofLp (f j)‖ ^ 2 := fun f ↦ by
          rw [Finset.sum_eq_single (fun _ : Fin k ↦ false)]
          · simp [norm_prod, Finset.prod_pow]
          · intro c _ hc; simp [hc]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner]
        rw [← Fintype.prod_sum (fun (_ : Fin k) (a : QueryTuple N t × W) ↦
          ‖A.initState.ofLp a‖ ^ 2)]
        simp_rw [← EuclideanSpace.norm_sq_eq, A.norm_initState, one_pow, Finset.prod_const_one]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    measOp := meas_amp
    measOp_contractive := fun Ψ ↦ by
      simp only [meas_amp, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
        LinearIsometry.norm_map]
      set Φ : EuclideanSpace ℂ (Fin k → QueryTuple N t × W) :=
        WithLp.toLp 2 fun f ↦ (reindexIsometry e Ψ).ofLp (f, fun _ ↦ false)
      have hΦ_le : ‖Φ‖ ^ 2 ≤ ‖Ψ‖ ^ 2 := by
        rw [← (reindexIsometry e).norm_map Ψ, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fintype.sum_prod_type]
        refine Finset.sum_le_sum fun f _ ↦ ?_
        exact Finset.single_le_sum
          (f := fun c : Fin k → Bool ↦ ‖(reindexIsometry e Ψ).ofLp (f, c)‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (fun _ ↦ false))
      have hcore_le : ‖WithLp.toLp 2 (fun p : (Fin k → QueryTuple N t × W) × (Fin k → Bool) ↦
          if ℓ ≤ (Finset.univ.filter fun j : Fin k ↦ p.2 j = true).card then
            (tensorLin (fun j ↦ if p.2 j = true then A.measOp else M₁) Φ).ofLp p.1
          else 0)‖ ^ 2 ≤ ‖Φ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
        calc ∑ c : Fin k → Bool, ∑ f : Fin k → QueryTuple N t × W,
              ‖if ℓ ≤ (Finset.univ.filter fun j : Fin k ↦ c j = true).card then
                (tensorLin (fun j ↦ if c j = true then A.measOp else M₁) Φ).ofLp f
              else 0‖ ^ 2
            ≤ ∑ c : Fin k → Bool, ∑ f : Fin k → QueryTuple N t × W,
                ‖(tensorLin (fun j ↦ if c j = true then A.measOp else M₁) Φ).ofLp f‖ ^ 2 := by
              refine Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun f _ ↦ ?_
              split_ifs <;> simp
          _ = ∑ c : Fin k → Bool,
                ‖tensorLin (fun j ↦ if c j = true then A.measOp else M₁) Φ‖ ^ 2 :=
              Finset.sum_congr rfl fun c _ ↦ (EuclideanSpace.norm_sq_eq _).symm
          _ = ‖Φ‖ ^ 2 := sum_norm_sq_tensorLin_compl A.measOp M₁ hM₁ Φ
      have hsq : ‖WithLp.toLp 2 (fun p : (Fin k → QueryTuple N t × W) × (Fin k → Bool) ↦
          if ℓ ≤ (Finset.univ.filter fun j : Fin k ↦ p.2 j = true).card then
            (tensorLin (fun j ↦ if p.2 j = true then A.measOp else M₁) Φ).ofLp p.1
          else 0)‖ ^ 2 ≤ ‖Ψ‖ ^ 2 := hcore_le.trans hΦ_le
      change ‖WithLp.toLp 2 (fun p : (Fin k → QueryTuple N t × W) × (Fin k → Bool) ↦
          if ℓ ≤ (Finset.univ.filter fun j : Fin k ↦ p.2 j = true).card then
            (tensorLin (fun j ↦ if p.2 j = true then A.measOp else M₁) Φ).ofLp p.1
          else 0)‖ ≤ ‖Ψ‖
      nlinarith [norm_nonneg Ψ, norm_nonneg (WithLp.toLp 2
        (fun p : (Fin k → QueryTuple N t × W) × (Fin k → Bool) ↦
          if ℓ ≤ (Finset.univ.filter fun j : Fin k ↦ p.2 j = true).card then
            (tensorLin (fun j ↦ if p.2 j = true then A.measOp else M₁) Φ).ofLp p.1
          else 0))] }

private lemma amplifyAlg_unitary_prod {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (k ℓ : ℕ) (r : Fin d) (ψ : ParallelState N t W) :
    (A.amplifyAlg k ℓ).unitary r
      (reindexIsometry (ampEquiv N t k W).symm (WithLp.toLp 2 fun p ↦
        if p.2 = fun _ ↦ false then ∏ j : Fin k, ψ.ofLp (p.1 j) else 0)) =
    reindexIsometry (ampEquiv N t k W).symm (WithLp.toLp 2 fun p ↦
      if p.2 = fun _ ↦ false then ∏ j : Fin k, (A.unitary r ψ).ofLp (p.1 j) else 0) := by
  change reindexIsometry (ampEquiv N t k W).symm
    (reindexIsometry (Equiv.prodComm _ _)
      (blockDiagIsometry (tensorIsometry k (A.unitary r))
        (reindexIsometry (Equiv.prodComm _ _)
          (reindexIsometry (ampEquiv N t k W)
            (reindexIsometry (ampEquiv N t k W).symm (WithLp.toLp 2 fun p ↦
              if p.2 = fun _ ↦ false then ∏ j : Fin k, ψ.ofLp (p.1 j) else 0)))))) = _
  rw [reindexIsometry_symm_comp]
  congr 1
  ext ⟨f, c⟩
  rw [reindexIsometry_apply, blockDiagIsometry_apply]
  have hinner : (WithLp.toLp 2 fun a : Fin k → QueryTuple N t × W ↦
      (reindexIsometry (Equiv.prodComm _ _)
        (WithLp.toLp 2 fun p : (Fin k → QueryTuple N t × W) × (Fin k → Bool) ↦
          if p.2 = fun _ ↦ false then ∏ j : Fin k, ψ.ofLp (p.1 j) else 0)).ofLp (c, a)) =
      WithLp.toLp 2 fun a : Fin k → QueryTuple N t × W ↦
        if c = fun _ ↦ false then ∏ j : Fin k, ψ.ofLp (a j) else 0 := by
    ext a; rfl
  change (tensorIsometry k (A.unitary r) (WithLp.toLp 2 fun a ↦
    (reindexIsometry (Equiv.prodComm _ _) _).ofLp (c, a))).ofLp f = _
  rw [hinner]
  by_cases hc : c = fun _ ↦ false
  · subst hc
    simp only [↓reduceIte]
    have hprod := tensorLin_prodState (fun _ : Fin k ↦ (A.unitary r).toLinearMap)
      (fun _ : Fin k ↦ ψ)
    exact congrArg (fun v : EuclideanSpace ℂ (Fin k → QueryTuple N t × W) ↦ v.ofLp f) hprod
  · simp only [hc, ↓reduceIte]
    have hzero : (WithLp.toLp 2 fun _ : Fin k → QueryTuple N t × W ↦ (0 : ℂ)) = 0 := rfl
    rw [hzero, map_zero]
    rfl

private lemma amplifyAlg_stateAfterRounds {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (k ℓ : ℕ) (x : Fin N → Bool) (r : ℕ) (hr : r ≤ d) :
    (A.amplifyAlg k ℓ).stateAfterRounds x r hr =
      reindexIsometry (ampEquiv N t k W).symm (WithLp.toLp 2 fun p ↦
        if p.2 = fun _ ↦ false then
          ∏ j : Fin k, (A.stateAfterRounds x r hr).ofLp (p.1 j)
        else 0) := by
  induction r with
  | zero =>
    rw [stateAfterRounds_zero, stateAfterRounds_zero]
    rfl
  | succ r ih =>
    have hprev := ih (Nat.le_of_succ_le hr)
    rw [stateAfterRounds_succ, hprev, amplifyAlg_unitary_prod]
    ext p
    obtain ⟨⟨f, c⟩, rfl⟩ := (ampEquiv N t k W).symm.surjective p
    rw [parallelPhaseOracle_apply, reindexIsometry_apply, reindexIsometry_apply]
    simp only [Equiv.symm_symm, Equiv.apply_symm_apply]
    rw [parallelPhase_ampEquiv]
    by_cases hc : c = fun _ ↦ false
    · subst hc
      simp only [↓reduceIte, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [stateAfterRounds_succ, parallelPhaseOracle_apply]
    · simp [hc]

private lemma amplifyAlg_preQueryState {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (k ℓ : ℕ) (x : Fin N → Bool) (r : Fin d) :
    (A.amplifyAlg k ℓ).preQueryState x r =
      reindexIsometry (ampEquiv N t k W).symm (WithLp.toLp 2 fun p ↦
        if p.2 = fun _ ↦ false then
          ∏ j : Fin k, (A.preQueryState x r).ofLp (p.1 j)
        else 0) := by
  rw [preQueryState_eq, amplifyAlg_stateAfterRounds, amplifyAlg_unitary_prod]
  simp_rw [preQueryState_eq]

/-- Exact acceptance probability of `amplifyAlg`: equals `binomTail k ℓ (A.acceptProb x)`
(`get-rid-of-n.tex:76`). -/
theorem amplifyAlg_acceptProb {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (k ℓ : ℕ) (x : Fin N → Bool) :
    (A.amplifyAlg k ℓ).acceptProb x = binomTail k ℓ (A.acceptProb x) := by
  let M₁ : ParallelState N t W →ₗ[ℂ] ParallelState N t W :=
    (exists_complementary_measOp A.measOp A.measOp_contractive).choose
  have hM₁ : ∀ ψ, ‖A.measOp ψ‖ ^ 2 + ‖M₁ ψ‖ ^ 2 = ‖ψ‖ ^ 2 :=
    (exists_complementary_measOp A.measOp A.measOp_contractive).choose_spec
  rw [acceptProb_eq, finalState_eq, amplifyAlg_stateAfterRounds]
  simp only [amplifyAlg, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
    LinearIsometry.norm_map, LinearMap.coe_mk, AddHom.coe_mk, reindexIsometry_symm_comp]
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  unfold binomTail
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hcnt : ℓ ≤ (Finset.univ.filter fun j : Fin k ↦ c j = true).card
  · simp only [hcnt, ↓reduceIte]
    change ∑ f : Fin k → QueryTuple N t × W,
        ‖(tensorLin (fun j ↦ if c j = true then A.measOp else M₁)
          (WithLp.toLp 2 fun f ↦ ∏ j : Fin k, (A.stateAfterRounds x d le_rfl).ofLp (f j))).ofLp
          f‖ ^ 2 = _
    simp_rw [← finalState_eq]
    rw [tensorLin_prodState]
    have hprod_norm : ∀ f : Fin k → QueryTuple N t × W,
        ‖∏ j : Fin k, ((if c j = true then A.measOp else M₁) (A.finalState x)).ofLp (f j)‖ ^ 2 =
        ∏ j : Fin k, ‖((if c j = true then A.measOp else M₁) (A.finalState x)).ofLp (f j)‖ ^ 2 := by
      intro f; rw [norm_prod, Finset.prod_pow]
    simp_rw [hprod_norm]
    rw [← Fintype.prod_sum (fun j a ↦
      ‖((if c j = true then A.measOp else M₁) (A.finalState x)).ofLp a‖ ^ 2)]
    simp_rw [← EuclideanSpace.norm_sq_eq]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hcj : c j = true
    · simp only [hcj, ↓reduceIte, acceptProb_eq]
    · simp only [hcj, Bool.false_eq_true, ↓reduceIte, acceptProb_eq]
      have hcomp := hM₁ (A.finalState x)
      rw [A.norm_finalState x, one_pow] at hcomp
      linarith
  · simp [hcnt]

/-- Each round index query weight of `amplifyAlg` is at most `k` times that of `A`. -/
theorem amplifyAlg_roundIndexWeight_le {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (k ℓ : ℕ) (x : Fin N → Bool)
    (r : Fin d) (i : Fin N) :
    (A.amplifyAlg k ℓ).roundIndexWeight x r i ≤ (k : ℝ) * A.roundIndexWeight x r i := by
  classical
  rw [roundIndexWeight_eq_sum, amplifyAlg_preQueryState, ← Equiv.sum_comp (ampEquiv N t k W).symm,
    Fintype.sum_prod_type]
  have hterm : ∀ f : Fin k → QueryTuple N t × W,
      ∑ c : Fin k → Bool,
        (if i ∈ queriedSet ((ampEquiv N t k W).symm (f, c)).1 then
          ‖(reindexIsometry (ampEquiv N t k W).symm (WithLp.toLp 2 fun p ↦
            if p.2 = fun _ ↦ false then
              ∏ j : Fin k, (A.preQueryState x r).ofLp (p.1 j)
            else 0)).ofLp ((ampEquiv N t k W).symm (f, c))‖ ^ 2
        else 0) =
      if ∃ j : Fin k, i ∈ queriedSet (f j).1 then
        ∏ j : Fin k, ‖(A.preQueryState x r).ofLp (f j)‖ ^ 2
      else 0 := fun f ↦ by
    simp_rw [mem_queriedSet_ampEquiv, reindexIsometry_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single (fun _ : Fin k ↦ false)]
    · simp [norm_prod, Finset.prod_pow]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  have hind_le : ∀ f : Fin k → QueryTuple N t × W,
      (if ∃ j : Fin k, i ∈ queriedSet (f j).1 then
        ∏ m : Fin k, ‖(A.preQueryState x r).ofLp (f m)‖ ^ 2
      else 0) ≤
      ∑ j : Fin k,
        ∏ m : Fin k,
          (if m = j then
            if i ∈ queriedSet (f m).1 then ‖(A.preQueryState x r).ofLp (f m)‖ ^ 2 else 0
          else ‖(A.preQueryState x r).ofLp (f m)‖ ^ 2) := fun f ↦ by
    by_cases hex : ∃ j : Fin k, i ∈ queriedSet (f j).1
    · rcases hex with ⟨j₀, hj₀⟩
      rw [ite_eq_left ⟨j₀, hj₀⟩]
      have hterm_j0 : ∏ m : Fin k, ‖(A.preQueryState x r).ofLp (f m)‖ ^ 2 =
          ∏ m : Fin k,
            (if m = j₀ then
              if i ∈ queriedSet (f m).1 then ‖(A.preQueryState x r).ofLp (f m)‖ ^ 2 else 0
            else ‖(A.preQueryState x r).ofLp (f m)‖ ^ 2) := by
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        by_cases hm : m = j₀
        · subst hm; simp [hj₀]
        · simp [hm]
      rw [hterm_j0]
      exact Finset.single_le_sum
        (f := fun j : Fin k ↦ ∏ m : Fin k,
          if m = j then
            if i ∈ queriedSet (f m).1 then ‖(A.preQueryState x r).ofLp (f m)‖ ^ 2 else 0
          else ‖(A.preQueryState x r).ofLp (f m)‖ ^ 2)
        (fun j _ ↦ Finset.prod_nonneg fun m _ ↦ by split_ifs <;> positivity) (Finset.mem_univ j₀)
    · simp only [hex, ↓reduceIte]
      exact Finset.sum_nonneg fun j _ ↦ Finset.prod_nonneg fun m _ ↦ by split_ifs <;> positivity
  calc ∑ f : Fin k → QueryTuple N t × W,
        (if ∃ j : Fin k, i ∈ queriedSet (f j).1 then
          ∏ m : Fin k, ‖(A.preQueryState x r).ofLp (f m)‖ ^ 2
        else 0)
      ≤ ∑ f : Fin k → QueryTuple N t × W, ∑ j : Fin k,
          ∏ m : Fin k,
            (if m = j then
              if i ∈ queriedSet (f m).1 then ‖(A.preQueryState x r).ofLp (f m)‖ ^ 2 else 0
            else ‖(A.preQueryState x r).ofLp (f m)‖ ^ 2) :=
        Finset.sum_le_sum fun f _ ↦ hind_le f
    _ = ∑ j : Fin k, ∏ m : Fin k,
          ∑ a : QueryTuple N t × W,
            (if m = j then
              if i ∈ queriedSet a.1 then ‖(A.preQueryState x r).ofLp a‖ ^ 2 else 0
            else ‖(A.preQueryState x r).ofLp a‖ ^ 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦
          (Fintype.prod_sum (fun m a ↦
            if m = j then
              if i ∈ queriedSet a.1 then ‖(A.preQueryState x r).ofLp a‖ ^ 2 else 0
            else ‖(A.preQueryState x r).ofLp a‖ ^ 2)).symm
    _ = ∑ _j : Fin k, A.roundIndexWeight x r i := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.prod_eq_single j]
        · simp only [↓reduceIte, roundIndexWeight_eq_sum]
        · intro m _ hm
          simp only [hm, ↓reduceIte, ← EuclideanSpace.norm_sq_eq, A.norm_preQueryState x r, one_pow]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = (k : ℝ) * A.roundIndexWeight x r i := by simp

/-- Total index query weight of `amplifyAlg` is at most `k` times that of `A`
(`get-rid-of-n.tex:82`). -/
theorem amplifyAlg_totalIndexWeight_le {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (k ℓ : ℕ) (x : Fin N → Bool) (i : Fin N) :
    (A.amplifyAlg k ℓ).totalIndexWeight x i ≤ (k : ℝ) * A.totalIndexWeight x i := by
  rw [totalIndexWeight_eq_sum, totalIndexWeight_eq_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ ↦ A.amplifyAlg_roundIndexWeight_le k ℓ x r i

/-- `amplifyAlg` scales regularity by at most `k`. -/
theorem amplifyAlg_isRegular {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (k ℓ : ℕ) {η : ℝ} (hreg : A.IsRegular η) :
    (A.amplifyAlg k ℓ).IsRegular ((k : ℝ) * η) := by
  rw [isRegular_iff]
  intro i
  calc 𝔼 x : Fin N → Bool, (A.amplifyAlg k ℓ).totalIndexWeight x i
      ≤ 𝔼 x : Fin N → Bool, ((k : ℝ) * A.totalIndexWeight x i) :=
        Finset.expect_le_expect fun x _ ↦ A.amplifyAlg_totalIndexWeight_le k ℓ x i
    _ = (k : ℝ) * 𝔼 x : Fin N → Bool, A.totalIndexWeight x i := (Finset.mul_expect _ _ _).symm
    _ ≤ (k : ℝ) * η := mul_le_mul_of_nonneg_left (hreg.le i) (Nat.cast_nonneg k)

end ParallelQuantumAlg

end Papers.arxiv_2608_19158
