module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Dannemüller, Tim Netzer, "Operator
   Systems in Duality", arXiv:2608.16395, https://arxiv.org/abs/2608.16395. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16395.OrderUnitAndOperatorSystem
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fintype.Prod

/-!
# Tensor Products and Finite-Level Maximality vs. Minimality

Formalization of Section 3.5 (`\label{lem:psd}`, Theorem 3.9,
lines 685–823) and Section 4.1 (Remark 4.1, Theorem 4.2, Corollary 4.3, lines 898–1016)
from Markus Dannemüller and Tim Netzer, *Operator Systems in Duality* (`arXiv:2608.16395`):
- Algebraic tensor product dual pairs `tensorDualPairing` and `isDualPair_tensorDualPairing`.
- Lemma 3.7 (`\label{lem:psd}`, `kronecker_pairing_posSemidef`): positive semidefiniteness of the
  Kronecker sum `∑ i, ∑ j, ⟨v_i, w_j⟩ • (a_i ⊗ b_j^T)` via vectorization `vec(y)`.
- Minimal and maximal tensor products `minTensorOpSys` and `maxTensorOpSys` of operator systems in
  duality, Proposition 3.8 (`\label{lem:minmax}`, `minTensorCone_le_maxTensorCone`), and
  Theorem 3.9 (`operatorSystemDuality_minTensor_maxTensor`).
- `d`-maximality (`IsDMaximal`) and `d`-minimality (`IsDMinimal`), the morphism-theoretic
  characterizations of Remark 4.1 (`isDMaximal_implies_isCompletelyPositive_of_isMPositive` and
  `isDMinimal_implies_isCompletelyPositive_of_weak_continuous_isMPositive`), Theorem 4.2
  (`isDMaximal_iff_isDMinimal`), and Corollary 4.3 (`isDMaximal_iff_isDMinimal_selfDual`).

## Main declarations

- `Papers.arxiv_2608_16395.tensorDualPairing`,
  `Papers.arxiv_2608_16395.isDualPair_tensorDualPairing`: tensor product of dual pairs.
- `Papers.arxiv_2608_16395.kronecker_pairing_posSemidef`: Lemma 3.7.
- `Papers.arxiv_2608_16395.minTensorCone`, `Papers.arxiv_2608_16395.maxTensorCone`,
  `Papers.arxiv_2608_16395.minTensorCone_le_maxTensorCone`: Proposition 3.8.
- `Papers.arxiv_2608_16395.minTensorOpSys`, `Papers.arxiv_2608_16395.maxTensorOpSys`,
  `Papers.arxiv_2608_16395.operatorSystemDuality_minTensor_maxTensor`: Theorem 3.9.
- `Papers.arxiv_2608_16395.IsDMaximal`, `Papers.arxiv_2608_16395.IsDMinimal`: `d`-maximal
  and `d`-minimal operator systems.
- `Papers.arxiv_2608_16395.isDMaximal_implies_isCompletelyPositive_of_isMPositive`,
  `Papers.arxiv_2608_16395.isDMinimal_implies_isCompletelyPositive_of_weak_continuous_isMPositive`
  (Remark 4.1 morphism characterizations).
- `Papers.arxiv_2608_16395.isDMaximal_iff_isDMinimal`,
  `Papers.arxiv_2608_16395.isDMaximal_iff_isDMinimal_selfDual`: Theorem 4.2 and Corollary 4.3.

## Source correspondence

- `duality.tex`, Section 3.5 (lines 685–823) and Section 4.1
  (lines 898–1016).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Filter Function Matrix Set TensorProduct Topology

namespace Papers.arxiv_2608_16395

open scoped NNReal Kronecker ComplexOrder MatrixOrder

section TensorDualPairs

variable {V W X Y : Type*}
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Tensor product bilinear pairing `⟨v ⊗ x, w ⊗ y⟩ = B₁ v w * B₂ x y` on `(V ⊗[ℝ] X) × (W ⊗[ℝ] Y)`
(Section 3.5, lines 728–733). -/
def tensorDualPairing (B₁ : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (B₂ : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) :
    (V ⊗[ℝ] X) →ₗ[ℝ] (W ⊗[ℝ] Y) →ₗ[ℝ] ℝ :=
  TensorProduct.lift
    { toFun := fun v ↦
        { toFun := fun x ↦
            TensorProduct.lift
              { toFun := fun w ↦
                  { toFun := fun y ↦ B₁ v w * B₂ x y
                    map_add' := fun y₁ y₂ ↦ by simp [map_add, mul_add]
                    map_smul' := fun r y ↦ by simp [map_smul]; ring }
                map_add' := fun w₁ w₂ ↦ LinearMap.ext fun y ↦ by simp [map_add, add_mul]
                map_smul' := fun r w ↦ LinearMap.ext fun y ↦ by simp [map_smul]; ring }
          map_add' := fun x₁ x₂ ↦ TensorProduct.ext' fun w y ↦ by simp [map_add, mul_add]
          map_smul' := fun r x ↦ TensorProduct.ext' fun w y ↦ by simp [map_smul]; ring }
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun x ↦ TensorProduct.ext' fun w y ↦ by
        simp [map_add, add_mul]
      map_smul' := fun r v ↦ LinearMap.ext fun x ↦ TensorProduct.ext' fun w y ↦ by
        simp [map_smul]; ring }

@[simp, grind =] theorem tensorDualPairing_tmul
    (B₁ : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (B₂ : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (v : V) (x : X) (w : W) (y : Y) :
    tensorDualPairing B₁ B₂ (v ⊗ₜ[ℝ] x) (w ⊗ₜ[ℝ] y) = B₁ v w * B₂ x y := rfl

theorem tensorDualPairing_flip (B₁ : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (B₂ : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) :
    (tensorDualPairing B₁ B₂).flip = tensorDualPairing B₁.flip B₂.flip := by
  refine LinearMap.ext fun u ↦ LinearMap.ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul v x =>
    induction u using TensorProduct.inductionOn with
    | tmul w y => simp
    | add u₁ u₂ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, hu₁, hu₂]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]

private theorem tensorDualPairing_separatingLeft
    {B₁ : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} {B₂ : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    (hB₁ : IsDualPair B₁) (hB₂ : IsDualPair B₂) :
    (tensorDualPairing B₁ B₂).SeparatingLeft := by
  intro z hz
  let b := Module.Basis.ofVectorSpace ℝ X
  have hexp : ∀ t : V ⊗[ℝ] X,
      ∃ (s : Finset (Module.Basis.ofVectorSpaceIndex ℝ X))
        (f : Module.Basis.ofVectorSpaceIndex ℝ X → V),
        t = ∑ i ∈ s, f i ⊗ₜ[ℝ] b i := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul u x =>
      refine ⟨(b.repr x).support, fun i ↦ b.repr x i • u, ?_⟩
      have hx : x = ∑ i ∈ (b.repr x).support, b.repr x i • b i := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr x).symm
      conv_lhs => rw [hx, TensorProduct.tmul_sum (s := (b.repr x).support)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TensorProduct.smul_tmul]
    | add t₁ t₂ ih₁ ih₂ =>
      obtain ⟨s₁, f₁, rfl⟩ := ih₁
      obtain ⟨s₂, f₂, rfl⟩ := ih₂
      classical
      refine ⟨s₁ ∪ s₂, fun i ↦ (if i ∈ s₁ then f₁ i else 0) + (if i ∈ s₂ then f₂ i else 0), ?_⟩
      simp_rw [TensorProduct.add_tmul]
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_subset Finset.subset_union_left]
        · refine Finset.sum_congr rfl fun i hi ↦ by simp [hi]
        · intro i _ hi; simp [hi]
      · rw [← Finset.sum_subset Finset.subset_union_right]
        · refine Finset.sum_congr rfl fun i hi ↦ by simp [hi]
        · intro i _ hi; simp [hi]
  obtain ⟨s, f, rfl⟩ := hexp z
  have hcoeff : ∀ i ∈ s, f i = 0 := fun i hi ↦ hB₁.1 (f i) fun w ↦ by
    have hlin : ∑ j ∈ s, B₁ (f j) w • b j = 0 := hB₂.1 _ fun y ↦ by
      have h0 := hz (w ⊗ₜ[ℝ] y)
      simp only [map_sum, LinearMap.sum_apply, tensorDualPairing_tmul, map_smul] at h0 ⊢
      exact h0
    have hcoord := congrArg (b.coord i) hlin
    rw [map_sum, map_zero] at hcoord
    have hsum : ∑ j ∈ s, b.coord i (B₁ (f j) w • b j) = B₁ (f i) w := by
      rw [Finset.sum_eq_single i]
      · rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, mul_one]
      · intro j _ hji
        rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne (Ne.symm hji), smul_eq_mul, mul_zero]
      · intro hnot; exact absurd hi hnot
    rwa [hsum] at hcoord
  exact Finset.sum_eq_zero fun i hi ↦ by rw [hcoeff i hi, TensorProduct.zero_tmul]

/-- If `(V, W, B₁)` and `(X, Y, B₂)` are dual pairs, then
`(V ⊗[ℝ] X, W ⊗[ℝ] Y, tensorDualPairing B₁ B₂)` is a dual pair (Section 3.5, line 728). -/
theorem isDualPair_tensorDualPairing {B₁ : V →ₗ[ℝ] W →ₗ[ℝ] ℝ} {B₂ : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    (hB₁ : IsDualPair B₁) (hB₂ : IsDualPair B₂) :
    IsDualPair (tensorDualPairing B₁ B₂) := by
  refine ⟨tensorDualPairing_separatingLeft hB₁ hB₂, fun u hu ↦
    tensorDualPairing_separatingLeft hB₁.symm hB₂.symm u fun z ↦ ?_⟩
  have hflip := LinearMap.congr_fun (tensorDualPairing_flip B₁ B₂) u
  have hflip' := LinearMap.congr_fun hflip z
  simpa using (hflip'.symm.trans (hu z))

end TensorDualPairs

section KroneckerPosSemidef

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Vectorization trace identity (Section 3.5, lines 704–707):
`vec(y)^* (A ⊗ B^T) vec(y) = Tr(y^* A y B)`. -/
private theorem star_dotProduct_kronecker_transpose_mulVec (m n : ℕ)
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin m × Fin n → ℂ) :
    star x ⬝ᵥ ((A ⊗ₖ Bᵀ) *ᵥ x) =
      Matrix.trace ((Matrix.of fun p q ↦ x (p, q))ᴴ * A *
        (Matrix.of fun p q ↦ x (p, q)) * B) := by
  let Y : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun p q ↦ x (p, q)
  have hlhs : star x ⬝ᵥ ((A ⊗ₖ Bᵀ) *ᵥ x) =
      ∑ p : (Fin m × Fin n) × (Fin m × Fin n),
        star (x p.1) * (A p.1.1 p.2.1 * B p.2.2 p.1.2 * x p.2) := by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, kronecker_apply,
      Matrix.transpose_apply, Fintype.sum_prod_type]
  have hrhs : Matrix.trace (Yᴴ * A * Y * B) =
      ∑ p : (Fin m × Fin n) × (Fin m × Fin n),
        star (x p.1) * (A p.1.1 p.2.1 * B p.2.2 p.1.2 * x p.2) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Y,
      Matrix.of_apply, Finset.sum_mul]
    let e : (Fin n × Fin n) × (Fin m × Fin m) ≃ (Fin m × Fin n) × (Fin m × Fin n) :=
      { toFun := fun q ↦ ((q.2.2, q.1.1), (q.2.1, q.1.2))
        invFun := fun p ↦ ((p.1.2, p.2.2), (p.2.1, p.1.1))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    have hsum :
        (∑ q : (Fin n × Fin n) × (Fin m × Fin m),
          star (x (q.2.2, q.1.1)) * A q.2.2 q.2.1 * x (q.2.1, q.1.2) * B q.1.2 q.1.1) =
        ∑ p : (Fin m × Fin n) × (Fin m × Fin n),
          star (x p.1) * (A p.1.1 p.2.1 * B p.2.2 p.1.2 * x p.2) := by
      refine Fintype.sum_equiv e _ _ fun ⟨⟨j₁, j₂⟩, ⟨i₂, i₁⟩⟩ ↦ ?_
      dsimp [e]
      ring
    simpa only [Fintype.sum_prod_type] using hsum
  exact hlhs.trans hrhs.symm

private theorem isHermitian_kronecker_transpose {m n : ℕ} (A : HerMat m) (B : HerMat n) :
    ((A : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (B : Matrix (Fin n) (Fin n) ℂ)ᵀ).IsHermitian := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  have hAstar : (A : Matrix (Fin m) (Fin m) ℂ)ᴴ = A := by
    rw [← Matrix.star_eq_conjTranspose]; exact A.2.star_eq
  have hBstar : (B : Matrix (Fin n) (Fin n) ℂ)ᴴ = B := by
    rw [← Matrix.star_eq_conjTranspose]; exact B.2.star_eq
  have hA := congrFun (congrFun hAstar i₁) i₂
  have hB := congrFun (congrFun hBstar j₂) j₁
  simp only [conjTranspose_apply, kronecker_apply, Matrix.transpose_apply] at hA hB ⊢
  rw [star_mul, hA, hB, mul_comm]

/-- **Lemma 3.7**: if `C` and `D` are operator systems in duality, and
`c = ∑ i ∈ s, a_i ⊗ v_i ∈ C_m` and `d = ∑ j ∈ t, b_j ⊗ w_j ∈ D_n`, then the Kronecker sum matrix
`∑ i ∈ s, ∑ j ∈ t, ⟨v_i, w_j⟩ • (a_i ⊗ b_j^T)` in `Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ`
is positive semidefinite. -/
theorem kronecker_pairing_posSemidef {C : OperatorSystem V} {D : OperatorSystem W}
    (hCD : OperatorSystemDuality C D) {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    {m n : ℕ} (a : ι → HerMat m) (v : ι → V) (b : κ → HerMat n) (w : κ → W)
    (hc : (∑ i ∈ s, a i ⊗ₜ[ℝ] v i) ∈ C.cone m)
    (hd : (∑ j ∈ t, b j ⊗ₜ[ℝ] w j) ∈ D.cone n) :
    (∑ i ∈ s, ∑ j ∈ t,
      (hCD.pairing (v i) (w j) : ℂ) •
        ((a i : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (b j : Matrix (Fin n) (Fin n) ℂ)ᵀ)).PosSemidef := by
  let M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
    ∑ i ∈ s, ∑ j ∈ t,
      (hCD.pairing (v i) (w j) : ℂ) •
        ((a i : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (b j : Matrix (Fin n) (Fin n) ℂ)ᵀ)
  have hM_herm : M.IsHermitian := by
    refine isSelfAdjoint_sum s fun i _ ↦ isSelfAdjoint_sum t fun j _ ↦ ?_
    exact IsSelfAdjoint.smul (isSelfAdjoint_iff.mpr (Complex.conj_ofReal _))
      (isHermitian_kronecker_transpose (a i) (b j))
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM_herm, fun x ↦ ?_⟩
  let Y : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun p q ↦ x (p, q)
  have hconj_c : conjHerSpace V Y (∑ i ∈ s, a i ⊗ₜ[ℝ] v i) ∈ C.cone n := C.conj_mem Y hc
  have hpair_nonneg : 0 ≤ matrixDualPairing hCD.pairing n
      (conjHerSpace V Y (∑ i ∈ s, a i ⊗ₜ[ℝ] v i)) (∑ j ∈ t, b j ⊗ₜ[ℝ] w j) := by
    have hd' := hd
    rw [(hCD.levelwise_conic n).1] at hd'
    exact hd' hconj_c
  have hquad_eq : star x ⬝ᵥ (M *ᵥ x) =
      ∑ i ∈ s, ∑ j ∈ t,
        (hCD.pairing (v i) (w j) : ℂ) *
          Matrix.trace (Yᴴ * (a i : Matrix (Fin m) (Fin m) ℂ) * Y *
            (b j : Matrix (Fin n) (Fin n) ℂ)) := by
    simp only [M, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul,
      star_dotProduct_kronecker_transpose_mulVec, Y]
  have hpair_eq : matrixDualPairing hCD.pairing n
      (conjHerSpace V Y (∑ i ∈ s, a i ⊗ₜ[ℝ] v i)) (∑ j ∈ t, b j ⊗ₜ[ℝ] w j) =
      (star x ⬝ᵥ (M *ᵥ x)).re := by
    simp only [map_sum, LinearMap.sum_apply, conjHerSpace_tmul, matrixDualPairing_tmul,
      herTracePairing_apply, coe_conjHerMat, hquad_eq]
    have hre1 : ∀ i ∈ s,
        (∑ j ∈ t, ((hCD.pairing (v i) (w j) : ℂ) *
          Matrix.trace (Yᴴ * (a i : Matrix (Fin m) (Fin m) ℂ) * Y *
            (b j : Matrix (Fin n) (Fin n) ℂ))).re) =
        (∑ j ∈ t, (hCD.pairing (v i) (w j) : ℂ) *
          Matrix.trace (Yᴴ * (a i : Matrix (Fin m) (Fin m) ℂ) * Y *
            (b j : Matrix (Fin n) (Fin n) ℂ))).re := fun i _ ↦
      (Complex.re_sum (s := t) (f := fun j ↦ (hCD.pairing (v i) (w j) : ℂ) *
        Matrix.trace (Yᴴ * (a i : Matrix (Fin m) (Fin m) ℂ) * Y *
          (b j : Matrix (Fin n) (Fin n) ℂ)))).symm
    have hre2 :
        (∑ i ∈ s, (∑ j ∈ t, (hCD.pairing (v i) (w j) : ℂ) *
          Matrix.trace (Yᴴ * (a i : Matrix (Fin m) (Fin m) ℂ) * Y *
            (b j : Matrix (Fin n) (Fin n) ℂ))).re) =
        (∑ i ∈ s, ∑ j ∈ t, (hCD.pairing (v i) (w j) : ℂ) *
          Matrix.trace (Yᴴ * (a i : Matrix (Fin m) (Fin m) ℂ) * Y *
            (b j : Matrix (Fin n) (Fin n) ℂ))).re :=
      (Complex.re_sum (s := s) (f := fun i ↦ ∑ j ∈ t, (hCD.pairing (v i) (w j) : ℂ) *
        Matrix.trace (Yᴴ * (a i : Matrix (Fin m) (Fin m) ℂ) * Y *
          (b j : Matrix (Fin n) (Fin n) ℂ)))).symm
    rw [Finset.sum_comm (s := t) (t := s), ← hre2]
    refine Finset.sum_congr (M := ℝ) rfl fun i hi ↦ ?_
    rw [← hre1 i hi]
    refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_comm _ _
  have him_zero : (star x ⬝ᵥ (M *ᵥ x)).im = 0 := by
    have hstar : star (star x ⬝ᵥ (M *ᵥ x)) = star x ⬝ᵥ (M *ᵥ x) := by
      calc star (star x ⬝ᵥ (M *ᵥ x))
          = star (M *ᵥ x) ⬝ᵥ x := (star_dotProduct _ _).symm
        _ = (star x ᵥ* Mᴴ) ⬝ᵥ x := by rw [star_mulVec]
        _ = star x ⬝ᵥ (Mᴴ *ᵥ x) := (dotProduct_mulVec _ _ _).symm
        _ = star x ⬝ᵥ (M *ᵥ x) := by rw [hM_herm.eq]
    exact Complex.conj_eq_iff_im.mp (by rw [starRingEnd_apply]; exact hstar)
  have hre_nonneg : 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re := hpair_eq ▸ hpair_nonneg
  rw [Complex.le_def]
  exact ⟨hre_nonneg, him_zero.symm⟩

end KroneckerPosSemidef

section TensorProductsOfOperatorSystems

variable {V W X Y : Type*}
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

private theorem conjHerMat_one {m : ℕ} (A : HerMat m) :
    conjHerMat (1 : Matrix (Fin m) (Fin m) ℂ) A = A := by
  ext i j
  simp [coe_conjHerMat]

private theorem conjHerSpace_one (U : Type*) [AddCommGroup U] [Module ℝ U] {m : ℕ}
    (a : HerSpace m U) :
    conjHerSpace U (1 : Matrix (Fin m) (Fin m) ℂ) a = a := by
  induction a using TensorProduct.inductionOn with
  | tmul A u => simp [conjHerSpace_tmul, conjHerMat_one]
  | add a₁ a₂ ha₁ ha₂ => simp only [map_add, ha₁, ha₂]

private theorem conjHerMat_mul {m n k : ℕ} (x : Matrix (Fin m) (Fin n) ℂ)
    (y : Matrix (Fin n) (Fin k) ℂ) (A : HerMat m) :
    conjHerMat y (conjHerMat x A) = conjHerMat (x * y) A := by
  ext i j
  simp only [coe_conjHerMat, conjTranspose_mul, Matrix.mul_assoc]

private theorem conjHerSpace_mul (U : Type*) [AddCommGroup U] [Module ℝ U] {m n k : ℕ}
    (x : Matrix (Fin m) (Fin n) ℂ) (y : Matrix (Fin n) (Fin k) ℂ) (a : HerSpace m U) :
    conjHerSpace U y (conjHerSpace U x a) = conjHerSpace U (x * y) a := by
  induction a using TensorProduct.inductionOn with
  | tmul A u => simp [conjHerSpace_tmul, conjHerMat_mul]
  | add a₁ a₂ ha₁ ha₂ => simp only [map_add, ha₁, ha₂]

private theorem exists_fin_sum_tmul {U Z : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup Z] [Module ℝ Z] (t : U ⊗[ℝ] Z) :
    ∃ (n : ℕ) (a : Fin n → U) (v : Fin n → Z), t = ∑ i : Fin n, a i ⊗ₜ[ℝ] v i := by
  induction t using TensorProduct.inductionOn with
  | tmul u z => exact ⟨1, fun _ ↦ u, fun _ ↦ z, by simp⟩
  | add t₁ t₂ ih₁ ih₂ =>
    obtain ⟨n₁, a₁, v₁, rfl⟩ := ih₁
    obtain ⟨n₂, a₂, v₂, rfl⟩ := ih₂
    refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append v₁ v₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Fin.append_right]

theorem archimedean_of_eq_dual {U Z : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    (B : U →ₗ[ℝ] Z →ₗ[ℝ] ℝ) (C : PointedCone ℝ U) (D : PointedCone ℝ Z)
    (hC : C = PointedCone.dual B.flip (D : Set Z)) (e : U) (v : U)
    (hv : ∀ ε : ℝ, 0 < ε → ε • e + v ∈ C) : v ∈ C := by
  rw [hC]
  intro z hz
  have hlim : ∀ ε : ℝ, 0 < ε → 0 ≤ B (ε • e + v) z := fun ε hε ↦ by
    have hmem := hv ε hε
    rw [hC] at hmem
    exact hmem hz
  by_contra hneg
  push Not at hneg
  have hpos_val : 0 < -B v z := neg_pos.mpr hneg
  rcases le_or_gt (B e z) 0 with hle | hgt
  · have h1 := hlim 1 zero_lt_one
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, one_smul] at h1
    linarith
  · let ε := (-B v z) / (2 * B e z)
    have hε : 0 < ε := div_pos hpos_val (mul_pos two_pos hgt)
    have h1 := hlim ε hε
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    have hmul : ε * B e z = (-B v z) / 2 := by
      dsimp [ε]
      rw [div_mul_eq_mul_div, mul_comm 2, ← div_div, mul_div_cancel_right₀ _ hgt.ne']
    linarith

/-- Kronecker product of Hermitian matrices reindexed along `finProdFinEquiv : Fin s × Fin t ≃
Fin (s * t)`. -/
def kroneckerHerMat {s t : ℕ} (A : HerMat s) (C : HerMat t) : HerMat (s * t) :=
  ⟨((A : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ (C : Matrix (Fin t) (Fin t) ℂ)).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    ext i j
    have hAstar : (A : Matrix (Fin s) (Fin s) ℂ)ᴴ = A := by
      rw [← Matrix.star_eq_conjTranspose]; exact A.2.star_eq
    have hCstar : (C : Matrix (Fin t) (Fin t) ℂ)ᴴ = C := by
      rw [← Matrix.star_eq_conjTranspose]; exact C.2.star_eq
    have hA := congrFun (congrFun hAstar (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm j).1
    have hC := congrFun (congrFun hCstar (finProdFinEquiv.symm i).2) (finProdFinEquiv.symm j).2
    simp only [conjTranspose_apply, submatrix_apply, kroneckerMap_apply] at hA hC ⊢
    rw [star_mul, hA, hC, mul_comm]⟩

@[simp, grind =] theorem coe_kroneckerHerMat {s t : ℕ} (A : HerMat s) (C : HerMat t) :
    ((kroneckerHerMat A C : HerMat (s * t)) : Matrix (Fin (s * t)) (Fin (s * t)) ℂ) =
      ((A : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ (C : Matrix (Fin t) (Fin t) ℂ)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := rfl

private theorem kroneckerHerMat_one_one (s t : ℕ) :
    kroneckerHerMat (1 : HerMat s) (1 : HerMat t) = (1 : HerMat (s * t)) := by
  ext i j
  simp only [coe_kroneckerHerMat, submatrix_apply, selfAdjoint.val_one, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, ← ite_and, ← Prod.ext_iff,
    EmbeddingLike.apply_eq_iff_eq]

/-- Bilinear Kronecker product `Her_s(V) →ₗ[ℝ] Her_t(X) →ₗ[ℝ] Her_{s*t}(V ⊗_ℝ X)` acting by
`kroneckerHerMat` on matrix factors and tensor product on space factors. -/
def kroneckerHerSpace {s t : ℕ} :
    HerSpace s V →ₗ[ℝ] HerSpace t X →ₗ[ℝ] HerSpace (s * t) (V ⊗[ℝ] X) :=
  TensorProduct.lift
    { toFun := fun A ↦
        { toFun := fun v ↦
            TensorProduct.lift
              { toFun := fun C ↦
                  { toFun := fun x ↦ kroneckerHerMat A C ⊗ₜ[ℝ] (v ⊗ₜ[ℝ] x)
                    map_add' := fun x₁ x₂ ↦ by rw [TensorProduct.tmul_add, TensorProduct.tmul_add]
                    map_smul' := fun r x ↦ by
                      rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, RingHom.id_apply] }
                map_add' := fun C₁ C₂ ↦ LinearMap.ext fun x ↦ by
                  have hC : kroneckerHerMat A (C₁ + C₂) =
                      kroneckerHerMat A C₁ + kroneckerHerMat A C₂ := by
                    ext i j
                    simp only [coe_kroneckerHerMat, submatrix_apply, kroneckerMap_apply,
                      AddSubgroup.coe_add, Matrix.add_apply, mul_add]
                  change kroneckerHerMat A (C₁ + C₂) ⊗ₜ[ℝ] (v ⊗ₜ[ℝ] x) =
                    kroneckerHerMat A C₁ ⊗ₜ[ℝ] (v ⊗ₜ[ℝ] x) +
                      kroneckerHerMat A C₂ ⊗ₜ[ℝ] (v ⊗ₜ[ℝ] x)
                  rw [hC, TensorProduct.add_tmul]
                map_smul' := fun r C ↦ LinearMap.ext fun x ↦ by
                  have hC : kroneckerHerMat A (r • C) = r • kroneckerHerMat A C := by
                    ext i j
                    simp only [coe_kroneckerHerMat, submatrix_apply, kroneckerMap_apply,
                      selfAdjoint.val_smul, Matrix.smul_apply, Complex.real_smul, mul_left_comm]
                  change kroneckerHerMat A (r • C) ⊗ₜ[ℝ] (v ⊗ₜ[ℝ] x) =
                    r • (kroneckerHerMat A C ⊗ₜ[ℝ] (v ⊗ₜ[ℝ] x))
                  rw [hC, TensorProduct.smul_tmul'] }
          map_add' := fun v₁ v₂ ↦ TensorProduct.ext' fun C x ↦ by
            simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.coe_mk,
              AddHom.coe_mk, TensorProduct.add_tmul, TensorProduct.tmul_add]
          map_smul' := fun r v ↦ TensorProduct.ext' fun C x ↦ by
            simp only [LinearMap.smul_apply, RingHom.id_apply, TensorProduct.lift.tmul,
              LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.smul_tmul, TensorProduct.smul_tmul'] }
      map_add' := fun A₁ A₂ ↦ LinearMap.ext fun v ↦ TensorProduct.ext' fun C x ↦ by
        have hA : kroneckerHerMat (A₁ + A₂) C =
            kroneckerHerMat A₁ C + kroneckerHerMat A₂ C := by
          ext i j
          simp only [coe_kroneckerHerMat, submatrix_apply, kroneckerMap_apply,
            AddSubgroup.coe_add, Matrix.add_apply, add_mul]
        change kroneckerHerMat (A₁ + A₂) C ⊗ₜ[ℝ] (v ⊗ₜ[ℝ] x) =
          kroneckerHerMat A₁ C ⊗ₜ[ℝ] (v ⊗ₜ[ℝ] x) +
            kroneckerHerMat A₂ C ⊗ₜ[ℝ] (v ⊗ₜ[ℝ] x)
        rw [hA, TensorProduct.add_tmul]
      map_smul' := fun r A ↦ LinearMap.ext fun v ↦ TensorProduct.ext' fun C x ↦ by
        have hA : kroneckerHerMat (r • A) C = r • kroneckerHerMat A C := by
          ext i j
          simp only [coe_kroneckerHerMat, submatrix_apply, kroneckerMap_apply,
            selfAdjoint.val_smul, Matrix.smul_apply, Complex.real_smul, mul_assoc]
        change kroneckerHerMat (r • A) C ⊗ₜ[ℝ] (v ⊗ₜ[ℝ] x) =
          r • (kroneckerHerMat A C ⊗ₜ[ℝ] (v ⊗ₜ[ℝ] x))
        rw [hA, TensorProduct.smul_tmul'] }

@[simp, grind =] theorem kroneckerHerSpace_tmul {s t : ℕ} (A : HerMat s) (v : V)
    (C : HerMat t) (x : X) :
    kroneckerHerSpace (A ⊗ₜ[ℝ] v) (C ⊗ₜ[ℝ] x) = kroneckerHerMat A C ⊗ₜ[ℝ] (v ⊗ₜ[ℝ] x) := rfl

private theorem kroneckerHerSpace_herUnit (s t : ℕ) (e_V : V) (e_X : X) :
    kroneckerHerSpace (herUnit s e_V) (herUnit t e_X) = herUnit (s * t) (e_V ⊗ₜ[ℝ] e_X) := by
  simp [herUnit_def, kroneckerHerSpace_tmul, kroneckerHerMat_one_one]

/-- Spanning generators `x^* (c ⊗ e) x` at level `m` for the minimal tensor product cone
(Section 3.5, lines 764–768). -/
def minTensorGenerators (C : OperatorSystem V) (E : OperatorSystem X) (m : ℕ) :
    Set (HerSpace m (V ⊗[ℝ] X)) :=
  {z : HerSpace m (V ⊗[ℝ] X) |
    ∃ (s t : ℕ) (c : HerSpace s V) (e : HerSpace t X)
      (x : Matrix (Fin (s * t)) (Fin m) ℂ),
      c ∈ C.cone s ∧ e ∈ E.cone t ∧
      z = conjHerSpace (V ⊗[ℝ] X) x (kroneckerHerSpace c e)}

/-- **Minimal tensor product cone** `\mathcal{C} \tilde{\otimes}_{\min} \mathcal{E}` at level `m`
(Section 3.5, lines 764–768): weak closure of the cone generated by `x^* (c ⊗ e) x` for
`c ∈ C_s`, `e ∈ E_t`, and `x : Matrix (Fin (s * t)) (Fin m) ℂ`. -/
def minTensorCone {C : OperatorSystem V} {D : OperatorSystem W}
    {E : OperatorSystem X} {F : OperatorSystem Y}
    (hCD : OperatorSystemDuality C D) (hEF : OperatorSystemDuality E F) (m : ℕ) :
    PointedCone ℝ (HerSpace m (V ⊗[ℝ] X)) :=
  let Bm := matrixDualPairing (tensorDualPairing hCD.pairing hEF.pairing) m
  (PointedCone.closure
    (Submodule.span (ℝ≥0) ((toWeakBilin Bm) '' minTensorGenerators C E m))).comap
    (toWeakBilin Bm).toLinearMap

/-- **Maximal tensor product cone** `\mathcal{D} \tilde{\otimes}_{\max} \mathcal{F}` at level `m`
(Section 3.5, line 770): levelwise dual cone of `minTensorCone hCD hEF m`. -/
def maxTensorCone {C : OperatorSystem V} {D : OperatorSystem W}
    {E : OperatorSystem X} {F : OperatorSystem Y}
    (hCD : OperatorSystemDuality C D) (hEF : OperatorSystemDuality E F) (m : ℕ) :
    PointedCone ℝ (HerSpace m (W ⊗[ℝ] Y)) :=
  PointedCone.dual (matrixDualPairing (tensorDualPairing hCD.pairing hEF.pairing) m)
    (minTensorCone hCD hEF m : Set (HerSpace m (V ⊗[ℝ] X)))

private theorem isClosed_minTensorCone {C : OperatorSystem V} {D : OperatorSystem W}
    {E : OperatorSystem X} {F : OperatorSystem Y}
    (hCD : OperatorSystemDuality C D) (hEF : OperatorSystemDuality E F) (m : ℕ) :
    IsClosed (X := WeakBilin (matrixDualPairing (tensorDualPairing hCD.pairing hEF.pairing) m))
      ((toWeakBilin (matrixDualPairing (tensorDualPairing hCD.pairing hEF.pairing) m)) ''
        (minTensorCone hCD hEF m : Set (HerSpace m (V ⊗[ℝ] X)))) := by
  let Bm := matrixDualPairing (tensorDualPairing hCD.pairing hEF.pairing) m
  have himg : (toWeakBilin Bm) '' (minTensorCone hCD hEF m : Set (HerSpace m (V ⊗[ℝ] X))) =
      (PointedCone.closure
        (Submodule.span (ℝ≥0) ((toWeakBilin Bm) '' minTensorGenerators C E m)) :
        Set (WeakBilin Bm)) := by
    ext q
    simp only [minTensorCone, mem_image, SetLike.mem_coe, PointedCone.mem_comap]
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hq ↦ ⟨(toWeakBilin Bm).symm q, hq, rfl⟩⟩
  rw [himg]
  exact isClosed_closure

/-- Levelwise conic pairing between `minTensorCone hCD hEF m` and `maxTensorCone hCD hEF m`. -/
theorem isConicPairing_minTensorCone_maxTensorCone
    {C : OperatorSystem V} {D : OperatorSystem W}
    {E : OperatorSystem X} {F : OperatorSystem Y}
    (hCD : OperatorSystemDuality C D) (hEF : OperatorSystemDuality E F) (m : ℕ) :
    IsConicPairing (matrixDualPairing (tensorDualPairing hCD.pairing hEF.pairing) m)
      (minTensorCone hCD hEF m) (maxTensorCone hCD hEF m) :=
  (isConicPairing_iff_isClosed
    (isDualPair_matrixDualPairing
      (isDualPair_tensorDualPairing hCD.isDualPair hEF.isDualPair) m)
    (minTensorCone hCD hEF m) (maxTensorCone hCD hEF m)).mpr
    ⟨rfl, isClosed_minTensorCone hCD hEF m⟩

private theorem mem_minTensorCone_of_mem_generators
    {C : OperatorSystem V} {D : OperatorSystem W}
    {E : OperatorSystem X} {F : OperatorSystem Y}
    (hCD : OperatorSystemDuality C D) (hEF : OperatorSystemDuality E F) {m : ℕ}
    {z : HerSpace m (V ⊗[ℝ] X)} (hz : z ∈ minTensorGenerators C E m) :
    z ∈ minTensorCone hCD hEF m := by
  let Bm := matrixDualPairing (tensorDualPairing hCD.pairing hEF.pairing) m
  change toWeakBilin Bm z ∈ PointedCone.closure
    (Submodule.span (ℝ≥0) ((toWeakBilin Bm) '' minTensorGenerators C E m))
  exact subset_closure (Submodule.subset_span ⟨z, hz, rfl⟩)

/-- Single-term vectorization trace identity for `((a ⊗ b^T) ⊗ (c' ⊗ d'^T))`. -/
private theorem kronecker_pairing_single_term
    {s t p q : ℕ} (a : HerMat s) (c' : HerMat t) (b : HerMat p) (d' : HerMat q)
    (z : Matrix (Fin (p * q)) (Fin (s * t)) ℂ) :
    let u : (Fin s × Fin p) × (Fin t × Fin q) → ℂ := fun α ↦
      star (z (finProdFinEquiv (α.1.2, α.2.2)) (finProdFinEquiv (α.1.1, α.2.1)))
    star u ⬝ᵥ
      ((((a : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ (b : Matrix (Fin p) (Fin p) ℂ)ᵀ) ⊗ₖ
        ((c' : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ (d' : Matrix (Fin q) (Fin q) ℂ)ᵀ)) *ᵥ u) =
    Matrix.trace
      (((kroneckerHerMat a c' : HerMat (s * t)) : Matrix (Fin (s * t)) (Fin (s * t)) ℂ) *
        (zᴴ * ((kroneckerHerMat b d' : HerMat (p * q)) :
          Matrix (Fin (p * q)) (Fin (p * q)) ℂ) * z)) := by
  intro u
  have hlhs :
      star u ⬝ᵥ
        ((((a : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ (b : Matrix (Fin p) (Fin p) ℂ)ᵀ) ⊗ₖ
          ((c' : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ (d' : Matrix (Fin q) (Fin q) ℂ)ᵀ)) *ᵥ u) =
      ∑ r : ((Fin s × Fin p) × (Fin t × Fin q)) × ((Fin s × Fin p) × (Fin t × Fin q)),
        star (u r.1) *
          (((a : Matrix (Fin s) (Fin s) ℂ) r.1.1.1 r.2.1.1 *
            (b : Matrix (Fin p) (Fin p) ℂ) r.2.1.2 r.1.1.2) *
           ((c' : Matrix (Fin t) (Fin t) ℂ) r.1.2.1 r.2.2.1 *
            (d' : Matrix (Fin q) (Fin q) ℂ) r.2.2.2 r.1.2.2)) * u r.2 := by
    simp only [dotProduct, mulVec, Pi.star_apply, kronecker_apply, Matrix.transpose_apply,
      Finset.mul_sum, Fintype.sum_prod_type, mul_assoc]
  have hrhs :
      Matrix.trace
        (((kroneckerHerMat a c' : HerMat (s * t)) : Matrix (Fin (s * t)) (Fin (s * t)) ℂ) *
          (zᴴ * ((kroneckerHerMat b d' : HerMat (p * q)) :
            Matrix (Fin (p * q)) (Fin (p * q)) ℂ) * z)) =
      ∑ r : (Fin (s * t) × Fin (s * t)) × (Fin (p * q) × Fin (p * q)),
        (a : Matrix (Fin s) (Fin s) ℂ) (finProdFinEquiv.symm r.1.1).1
            (finProdFinEquiv.symm r.1.2).1 *
          ((c' : Matrix (Fin t) (Fin t) ℂ) (finProdFinEquiv.symm r.1.1).2
              (finProdFinEquiv.symm r.1.2).2 *
            (star (z r.2.1 r.1.2) *
              ((b : Matrix (Fin p) (Fin p) ℂ) (finProdFinEquiv.symm r.2.1).1
                  (finProdFinEquiv.symm r.2.2).1 *
                ((d' : Matrix (Fin q) (Fin q) ℂ) (finProdFinEquiv.symm r.2.1).2
                    (finProdFinEquiv.symm r.2.2).2 * z r.2.2 r.1.1)))) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
      coe_kroneckerHerMat, submatrix_apply, kroneckerMap, Matrix.of_apply, Finset.sum_mul,
      Finset.mul_sum, Fintype.sum_prod_type, mul_assoc]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
  let eIdx :
      ((Fin s × Fin p) × (Fin t × Fin q)) × ((Fin s × Fin p) × (Fin t × Fin q)) ≃
      (Fin (s * t) × Fin (s * t)) × (Fin (p * q) × Fin (p * q)) :=
    { toFun := fun q ↦
        ((finProdFinEquiv (q.1.1.1, q.1.2.1), finProdFinEquiv (q.2.1.1, q.2.2.1)),
         (finProdFinEquiv (q.2.1.2, q.2.2.2), finProdFinEquiv (q.1.1.2, q.1.2.2)))
      invFun := fun p ↦
        ((((finProdFinEquiv.symm p.1.1).1, (finProdFinEquiv.symm p.2.2).1),
          ((finProdFinEquiv.symm p.1.1).2, (finProdFinEquiv.symm p.2.2).2)),
         (((finProdFinEquiv.symm p.1.2).1, (finProdFinEquiv.symm p.2.1).1),
          ((finProdFinEquiv.symm p.1.2).2, (finProdFinEquiv.symm p.2.1).2)))
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ ↦ by simp only [Equiv.symm_apply_apply]
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by
        simp only [Prod.mk.eta, Equiv.apply_symm_apply] }
  rw [hlhs, hrhs]
  refine Fintype.sum_equiv eIdx _ _ fun ⟨⟨⟨i₁, j₁⟩, ⟨k₁, l₁⟩⟩, ⟨⟨i₂, j₂⟩, ⟨k₂, l₂⟩⟩⟩ ↦ ?_
  dsimp [eIdx, u]
  simp only [Equiv.symm_apply_apply, starRingEnd_self_apply]
  ring

/-- Key positivity pairing `⟨c ⊗ e, z^* (d ⊗ f) z⟩ ≥ 0` in the proof of Proposition 3.8
(Section 3.5, lines 779–813). -/
private theorem kronecker_pairing_herSpace_nonneg
    {C : OperatorSystem V} {D : OperatorSystem W}
    {E : OperatorSystem X} {F : OperatorSystem Y}
    (hCD : OperatorSystemDuality C D) (hEF : OperatorSystemDuality E F)
    {s t p q : ℕ} {c : HerSpace s V} {e : HerSpace t X}
    {d : HerSpace p W} {f : HerSpace q Y}
    (hc : c ∈ C.cone s) (he : e ∈ E.cone t) (hd : d ∈ D.cone p) (hf : f ∈ F.cone q)
    (z : Matrix (Fin (p * q)) (Fin (s * t)) ℂ) :
    0 ≤ matrixDualPairing (tensorDualPairing hCD.pairing hEF.pairing) (s * t)
      (kroneckerHerSpace c e) (conjHerSpace (W ⊗[ℝ] Y) z (kroneckerHerSpace d f)) := by
  obtain ⟨n₁, a, v, rfl⟩ := exists_fin_sum_tmul c
  obtain ⟨n₂, b, w, rfl⟩ := exists_fin_sum_tmul d
  obtain ⟨n₃, c', x, rfl⟩ := exists_fin_sum_tmul e
  obtain ⟨n₄, d', y, rfl⟩ := exists_fin_sum_tmul f
  let A_mat : Matrix (Fin s × Fin p) (Fin s × Fin p) ℂ :=
    ∑ i : Fin n₁, ∑ j : Fin n₂,
      (hCD.pairing (v i) (w j) : ℂ) •
        ((a i : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ (b j : Matrix (Fin p) (Fin p) ℂ)ᵀ)
  let B_mat : Matrix (Fin t × Fin q) (Fin t × Fin q) ℂ :=
    ∑ k : Fin n₃, ∑ l : Fin n₄,
      (hEF.pairing (x k) (y l) : ℂ) •
        ((c' k : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ (d' l : Matrix (Fin q) (Fin q) ℂ)ᵀ)
  have hA_psd : A_mat.PosSemidef :=
    kronecker_pairing_posSemidef hCD Finset.univ Finset.univ a v b w hc hd
  have hB_psd : B_mat.PosSemidef :=
    kronecker_pairing_posSemidef hEF Finset.univ Finset.univ c' x d' y he hf
  have hAB_psd : (A_mat ⊗ₖ B_mat).PosSemidef := hA_psd.kronecker hB_psd
  let u : (Fin s × Fin p) × (Fin t × Fin q) → ℂ := fun α ↦
    star (z (finProdFinEquiv (α.1.2, α.2.2)) (finProdFinEquiv (α.1.1, α.2.1)))
  have hquad_nonneg : 0 ≤ (star u ⬝ᵥ ((A_mat ⊗ₖ B_mat) *ᵥ u)).re :=
    hAB_psd.re_dotProduct_nonneg u
  have hquad_eq : star u ⬝ᵥ ((A_mat ⊗ₖ B_mat) *ᵥ u) =
      ∑ i : Fin n₁, ∑ j : Fin n₂, ∑ k : Fin n₃, ∑ l : Fin n₄,
        (hCD.pairing (v i) (w j) : ℂ) * (hEF.pairing (x k) (y l) : ℂ) *
          Matrix.trace
            (((kroneckerHerMat (a i) (c' k) : HerMat (s * t)) :
              Matrix (Fin (s * t)) (Fin (s * t)) ℂ) *
              (zᴴ * ((kroneckerHerMat (b j) (d' l) : HerMat (p * q)) :
                Matrix (Fin (p * q)) (Fin (p * q)) ℂ) * z)) := by
    have hAB_sum : A_mat ⊗ₖ B_mat =
        ∑ i : Fin n₁, ∑ j : Fin n₂, ∑ k : Fin n₃, ∑ l : Fin n₄,
          ((hCD.pairing (v i) (w j) : ℂ) * (hEF.pairing (x k) (y l) : ℂ)) •
            (((a i : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ (b j : Matrix (Fin p) (Fin p) ℂ)ᵀ) ⊗ₖ
              ((c' k : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ (d' l : Matrix (Fin q) (Fin q) ℂ)ᵀ)) := by
      ext ⟨i₀, j₀⟩ ⟨k₀, l₀⟩
      simp only [A_mat, B_mat, kronecker_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n₃)))
        (t := (Finset.univ : Finset (Fin n₂)))]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hAB_sum]
    simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [kronecker_pairing_single_term (a i) (c' k) (b j) (d' l) z]
  have hpair_eq : matrixDualPairing (tensorDualPairing hCD.pairing hEF.pairing) (s * t)
      (kroneckerHerSpace (∑ i : Fin n₁, a i ⊗ₜ[ℝ] v i) (∑ k : Fin n₃, c' k ⊗ₜ[ℝ] x k))
      (conjHerSpace (W ⊗[ℝ] Y) z
        (kroneckerHerSpace (∑ j : Fin n₂, b j ⊗ₜ[ℝ] w j) (∑ l : Fin n₄, d' l ⊗ₜ[ℝ] y l))) =
      (star u ⬝ᵥ ((A_mat ⊗ₖ B_mat) *ᵥ u)).re := by
    rw [hquad_eq]
    simp only [map_sum, LinearMap.sum_apply, kroneckerHerSpace_tmul, conjHerSpace_tmul,
      matrixDualPairing_tmul, tensorDualPairing_tmul, herTracePairing_apply, coe_conjHerMat]
    simp_rw [Complex.re_sum]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      mul_zero, add_zero, sub_zero]
    conv_lhs => enter [2, x₁, 2, x₂]; rw [Finset.sum_comm]
    conv_lhs => enter [2, x₁]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    conv_lhs => enter [2, i, 2, j]; rw [Finset.sum_comm]
    congr 1; funext i
    congr 1; funext j
    congr 1; funext k
    congr 1; funext l
    ring
  rw [hpair_eq]
  exact hquad_nonneg

/-- **Proposition 3.8**: at every matrix level `m`, the minimal tensor
product cone is contained in the maximal tensor product cone:
`\mathcal{C} \tilde{\otimes}_{\min} \mathcal{E} \subseteq
\mathcal{C} \tilde{\otimes}_{\max} \mathcal{E}`. -/
theorem minTensorCone_le_maxTensorCone
    {C : OperatorSystem V} {D : OperatorSystem W}
    {E : OperatorSystem X} {F : OperatorSystem Y}
    (hCD : OperatorSystemDuality C D) (hEF : OperatorSystemDuality E F) (m : ℕ) :
    minTensorCone hCD hEF m ≤ maxTensorCone hCD.symm hEF.symm m := by
  let B := tensorDualPairing hCD.pairing hEF.pairing
  let Bm := matrixDualPairing B m
  let B' := tensorDualPairing hCD.pairing.flip hEF.pairing.flip
  let Bm' := matrixDualPairing B' m
  have hgen : ∀ z ∈ minTensorGenerators C E m, z ∈ maxTensorCone hCD.symm hEF.symm m := by
    rintro _ ⟨s, t, c, e, x, hc, he, rfl⟩
    change ∀ q ∈ minTensorCone hCD.symm hEF.symm m,
      0 ≤ Bm' q (conjHerSpace (V ⊗[ℝ] X) x (kroneckerHerSpace c e))
    let K : PointedCone ℝ (HerSpace m (W ⊗[ℝ] Y)) :=
      { carrier := {q : HerSpace m (W ⊗[ℝ] Y) |
          0 ≤ Bm' q (conjHerSpace (V ⊗[ℝ] X) x (kroneckerHerSpace c e))}
        zero_mem' := by simp
        add_mem' := fun {q₁ q₂} hq₁ hq₂ ↦ by
          change 0 ≤ Bm' (q₁ + q₂) _
          rw [map_add, LinearMap.add_apply]
          exact add_nonneg hq₁ hq₂
        smul_mem' := fun c₀ {q} hq ↦ by
          change 0 ≤ Bm' ((c₀ : ℝ) • q) _
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
          exact mul_nonneg c₀.2 hq }
    have hK_closed : IsClosed (X := WeakBilin Bm')
        ((toWeakBilin Bm') '' (K : Set (HerSpace m (W ⊗[ℝ] Y)))) := by
      have himg : ((toWeakBilin Bm') '' (K : Set (HerSpace m (W ⊗[ℝ] Y)))) =
          {q : WeakBilin Bm' | 0 ≤ Bm' ((toWeakBilin Bm').symm q)
            (conjHerSpace (V ⊗[ℝ] X) x (kroneckerHerSpace c e))} := by
        ext q
        simp only [K, mem_image, SetLike.mem_coe, mem_ofPred_eq]
        exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hq ↦ ⟨(toWeakBilin Bm').symm q, hq, rfl⟩⟩
      rw [himg]
      exact isClosed_Ici.preimage
        (WeakBilin.eval_continuous Bm' (conjHerSpace (V ⊗[ℝ] X) x (kroneckerHerSpace c e)))
    have hsub : (Submodule.span (ℝ≥0)
        ((toWeakBilin Bm') '' minTensorGenerators D F m) : Set (WeakBilin Bm')) ⊆
        ((toWeakBilin Bm') '' (K : Set (HerSpace m (W ⊗[ℝ] Y)))) := by
      intro qw hqw
      induction hqw using Submodule.span_induction with
      | mem g hg =>
        rcases hg with ⟨q, ⟨p, q', d, f, y, hd, hf, rfl⟩, rfl⟩
        refine ⟨conjHerSpace (W ⊗[ℝ] Y) y (kroneckerHerSpace d f), ?_, rfl⟩
        change 0 ≤ matrixDualPairing (tensorDualPairing hCD.pairing.flip hEF.pairing.flip) m
          (conjHerSpace (W ⊗[ℝ] Y) y (kroneckerHerSpace d f))
          (conjHerSpace (V ⊗[ℝ] X) x (kroneckerHerSpace c e))
        rw [matrixDualPairing_conjHerSpace, conjHerSpace_mul, ← tensorDualPairing_flip,
          ← matrixDualPairing_flip, LinearMap.flip_apply, matrixDualPairing_conjHerSpace]
        exact kronecker_pairing_herSpace_nonneg hCD hEF hc he hd hf (x * yᴴ)ᴴ
      | zero => exact ⟨0, K.zero_mem, map_zero _⟩
      | add qw₁ qw₂ _ _ hq₁ hq₂ =>
        rcases hq₁ with ⟨q₁, hq₁, rfl⟩
        rcases hq₂ with ⟨q₂, hq₂, rfl⟩
        exact ⟨q₁ + q₂, K.add_mem hq₁ hq₂, map_add _ _ _⟩
      | smul r qw₁ _ hq₁ =>
        rcases hq₁ with ⟨q₁, hq₁, rfl⟩
        exact ⟨(r : ℝ) • q₁, K.smul_mem r.2 hq₁, map_smul _ _ _⟩
    intro q hq
    have hmem : toWeakBilin Bm' q ∈
        ((toWeakBilin Bm') '' (K : Set (HerSpace m (W ⊗[ℝ] Y)))) :=
      closure_minimal hsub hK_closed hq
    rcases hmem with ⟨q₀, hq₀, hqq₀⟩
    exact (toWeakBilin Bm').injective hqq₀ ▸ hq₀
  have hsub_min : (Submodule.span (ℝ≥0)
      ((toWeakBilin Bm) '' minTensorGenerators C E m) : Set (WeakBilin Bm)) ⊆
      ((toWeakBilin Bm) '' (maxTensorCone hCD.symm hEF.symm m : Set (HerSpace m (V ⊗[ℝ] X)))) := by
    intro zw hzw
    induction hzw using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨z, hz, rfl⟩
      exact ⟨z, hgen z hz, rfl⟩
    | zero => exact ⟨0, (maxTensorCone hCD.symm hEF.symm m).zero_mem, map_zero _⟩
    | add zw₁ zw₂ _ _ hz₁ hz₂ =>
      rcases hz₁ with ⟨z₁, hz₁, rfl⟩
      rcases hz₂ with ⟨z₂, hz₂, rfl⟩
      exact ⟨z₁ + z₂, (maxTensorCone hCD.symm hEF.symm m).add_mem hz₁ hz₂, map_add _ _ _⟩
    | smul r zw₁ _ hz₁ =>
      rcases hz₁ with ⟨z₁, hz₁, rfl⟩
      exact ⟨(r : ℝ) • z₁, (maxTensorCone hCD.symm hEF.symm m).smul_mem r.2 hz₁, map_smul _ _ _⟩
  have hB_eq :
      (matrixDualPairing (tensorDualPairing hCD.symm.pairing hEF.symm.pairing) m).flip = Bm := by
    simp only [Bm, B, OperatorSystemDuality.symm_pairing, matrixDualPairing_flip,
      tensorDualPairing_flip, LinearMap.flip_flip]
  have hcl_max : IsClosed (X := WeakBilin Bm)
      ((toWeakBilin Bm) '' (maxTensorCone hCD.symm hEF.symm m : Set (HerSpace m (V ⊗[ℝ] X)))) := by
    have hcl :=
      (isConicPairing_minTensorCone_maxTensorCone hCD.symm hEF.symm m).symm.isClosed_left
    rwa [hB_eq] at hcl
  intro z hz
  have hmem : toWeakBilin Bm z ∈
      ((toWeakBilin Bm) '' (maxTensorCone hCD.symm hEF.symm m : Set (HerSpace m (V ⊗[ℝ] X)))) :=
    closure_minimal hsub_min hcl_max hz
  rcases hmem with ⟨z₀, hz₀, hzz₀⟩
  exact (toWeakBilin Bm).injective hzz₀ ▸ hz₀

/-- Canonical embedding `x : Mat_{m*1, m}(ℂ)` satisfying `x^* (I_m ⊗ I_1) x = I_m` and
`x^* (A ⊗ I_1) x = A`. -/
private def embedOneMatrix (m : ℕ) : Matrix (Fin (m * 1)) (Fin m) ℂ :=
  Matrix.of fun p i ↦ if p = finProdFinEquiv (i, 0) then 1 else 0

private theorem conjHerMat_embedOneMatrix_one (m : ℕ) :
    conjHerMat (embedOneMatrix m) (1 : HerMat (m * 1)) = (1 : HerMat m) := by
  have hstar : ∀ (p : Prop) [Decidable p],
      star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := fun p _ ↦ by
    split_ifs <;> simp
  ext i j
  simp only [coe_conjHerMat, conjTranspose_apply, Matrix.mul_apply, embedOneMatrix,
    Matrix.of_apply, selfAdjoint.val_one, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hstar]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

private theorem conjHerMat_embedOneMatrix_kronecker (m : ℕ) (A : HerMat m) :
    conjHerMat (embedOneMatrix m) (kroneckerHerMat A (1 : HerMat 1)) = A := by
  have hstar : ∀ (p : Prop) [Decidable p],
      star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := fun p _ ↦ by
    split_ifs <;> simp
  ext i j
  have hstep :
      ((conjHerMat (embedOneMatrix m) (kroneckerHerMat A (1 : HerMat 1)) : HerMat m) :
        Matrix (Fin m) (Fin m) ℂ) i j =
      ((kroneckerHerMat A (1 : HerMat 1) : HerMat (m * 1)) :
        Matrix (Fin (m * 1)) (Fin (m * 1)) ℂ)
        (finProdFinEquiv (i, 0)) (finProdFinEquiv (j, 0)) := by
    simp only [coe_conjHerMat, conjTranspose_apply, Matrix.mul_apply, embedOneMatrix,
      Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, hstar, ite_mul, one_mul, zero_mul]
  rw [hstep, coe_kroneckerHerMat, submatrix_apply, kroneckerMap_apply]
  simp only [Equiv.symm_apply_apply]
  exact mul_one _

/-- The identity `e_V ⊗ e_X` belongs to the minimal tensor product cone at every level. -/
theorem herUnit_mem_minTensorCone
    {C : OperatorSystem V} {D : OperatorSystem W}
    {E : OperatorSystem X} {F : OperatorSystem Y}
    (hCD : OperatorSystemDuality C D) (hEF : OperatorSystemDuality E F) (m : ℕ) :
    herUnit m (C.unit ⊗ₜ[ℝ] E.unit) ∈ minTensorCone hCD hEF m := by
  have heq : herUnit m (C.unit ⊗ₜ[ℝ] E.unit) =
      conjHerSpace (V ⊗[ℝ] X) (embedOneMatrix m)
        (kroneckerHerSpace (herUnit m C.unit) (herUnit 1 E.unit)) := by
    rw [kroneckerHerSpace_herUnit, herUnit_def, herUnit_def, conjHerSpace_tmul,
      conjHerMat_embedOneMatrix_one]
  rw [heq]
  refine mem_minTensorCone_of_mem_generators hCD hEF
    ⟨m, 1, herUnit m C.unit, herUnit 1 E.unit, embedOneMatrix m, ?_, ?_, rfl⟩
  · rw [← C.aous_unit, ← C.aous_cone]; exact (C.aous m).unit_mem
  · rw [← E.aous_unit, ← E.aous_cone]; exact (E.aous 1).unit_mem

/-- `e_V ⊗ e_X` is an order unit for `minTensorCone hCD hEF m` via the polarization identity
`2 (r t e + A ⊗ v ⊗ u) = (r e_V + A ⊗ v) ⊗ (t e_X + 1 ⊗ u) + (r e_V - A ⊗ v) ⊗ (t e_X - 1 ⊗ u)`. -/
theorem isOrderUnit_minTensorCone
    {C : OperatorSystem V} {D : OperatorSystem W}
    {E : OperatorSystem X} {F : OperatorSystem Y}
    (hCD : OperatorSystemDuality C D) (hEF : OperatorSystemDuality E F) (m : ℕ) :
    IsOrderUnit (minTensorCone hCD hEF m) (herUnit m (C.unit ⊗ₜ[ℝ] E.unit)) := by
  refine ⟨herUnit_mem_minTensorCone hCD hEF m, fun z ↦ ?_⟩
  let K := minTensorCone hCD hEF m
  let e := herUnit m (C.unit ⊗ₜ[ℝ] E.unit)
  have he : e ∈ K := herUnit_mem_minTensorCone hCD hEF m
  have htmul : ∀ (A : HerMat m) (v : V) (u : X),
      ∃ r : ℝ, 0 < r ∧ r • e + A ⊗ₜ[ℝ] (v ⊗ₜ[ℝ] u) ∈ K := by
    intro A v u
    obtain ⟨r, hr, hradd, hrsub⟩ := (C.aous m).exists_pos_smul_unit_add_sub_mem (A ⊗ₜ[ℝ] v)
    obtain ⟨t, ht, htadd, htsub⟩ :=
      (E.aous 1).exists_pos_smul_unit_add_sub_mem ((1 : HerMat 1) ⊗ₜ[ℝ] u)
    rw [C.aous_cone, C.aous_unit] at hradd hrsub
    rw [E.aous_cone, E.aous_unit] at htadd htsub
    let x := embedOneMatrix m
    let g₁ := conjHerSpace (V ⊗[ℝ] X) x
      (kroneckerHerSpace (r • herUnit m C.unit + A ⊗ₜ[ℝ] v)
        (t • herUnit 1 E.unit + (1 : HerMat 1) ⊗ₜ[ℝ] u))
    let g₂ := conjHerSpace (V ⊗[ℝ] X) x
      (kroneckerHerSpace (r • herUnit m C.unit - A ⊗ₜ[ℝ] v)
        (t • herUnit 1 E.unit - (1 : HerMat 1) ⊗ₜ[ℝ] u))
    have hg₁ : g₁ ∈ K :=
      mem_minTensorCone_of_mem_generators hCD hEF ⟨m, 1, _, _, x, hradd, htadd, rfl⟩
    have hg₂ : g₂ ∈ K :=
      mem_minTensorCone_of_mem_generators hCD hEF ⟨m, 1, _, _, x, hrsub, htsub, rfl⟩
    have hpol : (1 / 2 : ℝ) • g₁ + (1 / 2 : ℝ) • g₂ =
        (r * t) • e + A ⊗ₜ[ℝ] (v ⊗ₜ[ℝ] u) := by
      have hlin : g₁ + g₂ =
          (2 : ℝ) • ((r * t) • e + A ⊗ₜ[ℝ] (v ⊗ₜ[ℝ] u)) := by
        simp only [g₁, g₂, x, herUnit_def, e, sub_eq_add_neg, map_add, LinearMap.add_apply, map_neg,
          LinearMap.neg_apply, map_smul, LinearMap.smul_apply, kroneckerHerSpace_tmul,
          kroneckerHerMat_one_one, conjHerSpace_tmul, conjHerMat_embedOneMatrix_one,
          conjHerMat_embedOneMatrix_kronecker, smul_add, smul_neg, neg_add, neg_neg,
          smul_smul, mul_comm t r, two_smul ℝ]
        simp only [← smul_smul]
        abel
      rw [← smul_add, hlin, smul_smul]
      norm_num
    refine ⟨r * t, mul_pos hr ht, ?_⟩
    rw [← hpol]
    exact K.add_mem (K.smul_mem (by norm_num) hg₁) (K.smul_mem (by norm_num) hg₂)
  induction z using TensorProduct.inductionOn with
  | tmul A w =>
    induction w using TensorProduct.inductionOn with
    | tmul v u => exact htmul A v u
    | add w₁ w₂ ih₁ ih₂ =>
      obtain ⟨r₁, hr₁, h₁⟩ := ih₁
      obtain ⟨r₂, hr₂, h₂⟩ := ih₂
      refine ⟨r₁ + r₂, add_pos hr₁ hr₂, ?_⟩
      have heq : (r₁ + r₂) • e + A ⊗ₜ[ℝ] (w₁ + w₂) =
          (r₁ • e + A ⊗ₜ[ℝ] w₁) + (r₂ • e + A ⊗ₜ[ℝ] w₂) := by
        rw [TensorProduct.tmul_add, add_smul]; abel
      rw [heq]
      exact K.add_mem h₁ h₂
  | add z₁ z₂ ih₁ ih₂ =>
    obtain ⟨r₁, hr₁, h₁⟩ := ih₁
    obtain ⟨r₂, hr₂, h₂⟩ := ih₂
    refine ⟨r₁ + r₂, add_pos hr₁ hr₂, ?_⟩
    have heq : (r₁ + r₂) • e + (z₁ + z₂) = (r₁ • e + z₁) + (r₂ • e + z₂) := by
      rw [add_smul]; abel
    rw [heq]
    exact K.add_mem h₁ h₂

/-- Invariance of `minTensorCone` under scalar matrix conjugation `a ↦ y^* a y`. -/
theorem conj_mem_minTensorCone
    {C : OperatorSystem V} {D : OperatorSystem W}
    {E : OperatorSystem X} {F : OperatorSystem Y}
    (hCD : OperatorSystemDuality C D) (hEF : OperatorSystemDuality E F)
    {m n : ℕ} (y : Matrix (Fin m) (Fin n) ℂ) {z : HerSpace m (V ⊗[ℝ] X)}
    (hz : z ∈ minTensorCone hCD hEF m) :
    conjHerSpace (V ⊗[ℝ] X) y z ∈ minTensorCone hCD hEF n := by
  let B := tensorDualPairing hCD.pairing hEF.pairing
  let Bm := matrixDualPairing B m
  let Bn := matrixDualPairing B n
  have hsub : (Submodule.span (ℝ≥0)
      ((toWeakBilin Bm) '' minTensorGenerators C E m) : Set (WeakBilin Bm)) ⊆
      (toWeakBilin Bn ∘ conjHerSpace (V ⊗[ℝ] X) y ∘ (toWeakBilin Bm).symm) ⁻¹'
        ((toWeakBilin Bn) '' (minTensorCone hCD hEF n : Set (HerSpace n (V ⊗[ℝ] X)))) := by
    intro zw hzw
    induction hzw using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨q, ⟨s, t, c, e, x, hc, he, rfl⟩, rfl⟩
      refine ⟨conjHerSpace (V ⊗[ℝ] X) y (conjHerSpace (V ⊗[ℝ] X) x (kroneckerHerSpace c e)),
        ?_, rfl⟩
      rw [conjHerSpace_mul]
      exact mem_minTensorCone_of_mem_generators hCD hEF ⟨s, t, c, e, x * y, hc, he, rfl⟩
    | zero => exact ⟨0, (minTensorCone hCD hEF n).zero_mem, by simp⟩
    | add zw₁ zw₂ _ _ hq₁ hq₂ =>
      rcases hq₁ with ⟨q₁, hq₁, hq₁'⟩
      rcases hq₂ with ⟨q₂, hq₂, hq₂'⟩
      have h1 := (toWeakBilin Bn).injective hq₁'
      have h2 := (toWeakBilin Bn).injective hq₂'
      refine ⟨q₁ + q₂, (minTensorCone hCD hEF n).add_mem hq₁ hq₂, ?_⟩
      simp only [Function.comp_apply] at h1 h2 ⊢
      rw [h1, h2, ← map_add, ← map_add]
    | smul r zw₁ _ hq₁ =>
      rcases hq₁ with ⟨q₁, hq₁, hq₁'⟩
      have h1 := (toWeakBilin Bn).injective hq₁'
      refine ⟨(r : ℝ) • q₁, (minTensorCone hCD hEF n).smul_mem r.2 hq₁, ?_⟩
      simp only [Function.comp_apply] at h1 ⊢
      rw [h1, ← map_smul, ← map_smul]
      rfl
  have hcl : IsClosed (X := WeakBilin Bm)
      ((toWeakBilin Bn ∘ conjHerSpace (V ⊗[ℝ] X) y ∘ (toWeakBilin Bm).symm) ⁻¹'
        ((toWeakBilin Bn) '' (minTensorCone hCD hEF n : Set (HerSpace n (V ⊗[ℝ] X))))) :=
    (isClosed_minTensorCone hCD hEF n).preimage (continuous_conjHerSpace B y)
  have hmem := closure_minimal hsub hcl hz
  rcases hmem with ⟨w, hw, hweq⟩
  change (toWeakBilin Bn) w = (toWeakBilin Bn) (conjHerSpace (V ⊗[ℝ] X) y z) at hweq
  exact ((toWeakBilin Bn).injective hweq).symm ▸ hw

/-- The minimal tensor product operator system `\mathcal{C} \tilde{\otimes}_{\min} \mathcal{E}`
on `V ⊗[ℝ] X` (Section 3.5, Theorem 3.9, lines 816–822). -/
def minTensorOpSys {C : OperatorSystem V} {D : OperatorSystem W}
    {E : OperatorSystem X} {F : OperatorSystem Y}
    (hCD : OperatorSystemDuality C D) (hEF : OperatorSystemDuality E F) :
    OperatorSystem (V ⊗[ℝ] X) where
  cone := minTensorCone hCD hEF
  unit := C.unit ⊗ₜ[ℝ] E.unit
  aous m :=
    { cone := minTensorCone hCD hEF m
      unit := herUnit m (C.unit ⊗ₜ[ℝ] E.unit)
      unit_mem := herUnit_mem_minTensorCone hCD hEF m
      salient := fun z hz hnegz ↦ by
        have hsal_max : IsSalientCone (maxTensorCone hCD.symm hEF.symm m) :=
          salient_of_isConicPairing_of_orderUnit
            (isDualPair_matrixDualPairing
              (isDualPair_tensorDualPairing hCD.isDualPair.symm hEF.isDualPair.symm) m)
            (isConicPairing_minTensorCone_maxTensorCone hCD.symm hEF.symm m)
            (isOrderUnit_minTensorCone hCD.symm hEF.symm m)
        exact hsal_max z (minTensorCone_le_maxTensorCone hCD hEF m hz)
          (minTensorCone_le_maxTensorCone hCD hEF m hnegz)
      orderUnit := (isOrderUnit_minTensorCone hCD hEF m).2
      archimedean := archimedean_of_eq_dual
        (matrixDualPairing (tensorDualPairing hCD.pairing hEF.pairing) m)
        (minTensorCone hCD hEF m) (maxTensorCone hCD hEF m)
        (isConicPairing_minTensorCone_maxTensorCone hCD hEF m).2
        (herUnit m (C.unit ⊗ₜ[ℝ] E.unit)) }
  aous_cone _ := rfl
  aous_unit _ := rfl
  conj_mem := conj_mem_minTensorCone hCD hEF

/-- The maximal tensor product operator system `\mathcal{D} \tilde{\otimes}_{\max} \mathcal{F}`
on `W ⊗[ℝ] Y` (Section 3.5, Theorem 3.9, lines 816–822). -/
def maxTensorOpSys {C : OperatorSystem V} {D : OperatorSystem W}
    {E : OperatorSystem X} {F : OperatorSystem Y}
    (hCD : OperatorSystemDuality C D) (hEF : OperatorSystemDuality E F) :
    OperatorSystem (W ⊗[ℝ] Y) where
  cone := maxTensorCone hCD hEF
  unit := D.unit ⊗ₜ[ℝ] F.unit
  aous m :=
    let hou_min := isOrderUnit_minTensorCone hCD.symm hEF.symm m
    have hle := minTensorCone_le_maxTensorCone hCD.symm hEF.symm m
    { cone := maxTensorCone hCD hEF m
      unit := herUnit m (D.unit ⊗ₜ[ℝ] F.unit)
      unit_mem := hle hou_min.1
      salient := salient_of_isConicPairing_of_orderUnit
        (isDualPair_matrixDualPairing
          (isDualPair_tensorDualPairing hCD.isDualPair hEF.isDualPair) m)
        (isConicPairing_minTensorCone_maxTensorCone hCD hEF m)
        (isOrderUnit_minTensorCone hCD hEF m)
      orderUnit := fun z ↦ by
        obtain ⟨r, hr, hrz⟩ := hou_min.2 z
        exact ⟨r, hr, hle hrz⟩
      archimedean := archimedean_of_eq_dual
        (matrixDualPairing (tensorDualPairing hCD.pairing hEF.pairing) m).flip
        (maxTensorCone hCD hEF m) (minTensorCone hCD hEF m) rfl
        (herUnit m (D.unit ⊗ₜ[ℝ] F.unit)) }
  aous_cone _ := rfl
  aous_unit _ := rfl
  conj_mem := fun {m n} x {b} hb ↦
    dual_cone_conj_closed (tensorDualPairing hCD.pairing hEF.pairing)
      (minTensorCone hCD hEF) (fun {_ _} y {_} hc ↦ conj_mem_minTensorCone hCD hEF y hc) x hb

/-- **Theorem 3.9**: for operator systems `(C, D)` and `(E, F)` in duality, the minimal tensor
product `minTensorOpSys hCD hEF` and the maximal tensor product `maxTensorOpSys hCD hEF` are
operator systems in duality under `tensorDualPairing hCD.pairing hEF.pairing`
(Section 3.5, lines 816–822). -/
def operatorSystemDuality_minTensor_maxTensor
    {C : OperatorSystem V} {D : OperatorSystem W}
    {E : OperatorSystem X} {F : OperatorSystem Y}
    (hCD : OperatorSystemDuality C D) (hEF : OperatorSystemDuality E F) :
    OperatorSystemDuality (minTensorOpSys hCD hEF) (maxTensorOpSys hCD hEF) where
  pairing := tensorDualPairing hCD.pairing hEF.pairing
  isDualPair := isDualPair_tensorDualPairing hCD.isDualPair hEF.isDualPair
  levelwise_conic m := by
    exact isConicPairing_minTensorCone_maxTensorCone hCD hEF m

end TensorProductsOfOperatorSystems

section MaximalityAndMinimality

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- **Definition of `d`-maximality** (Section 4.1, lines 900–906): an operator system `C` on `V`
is `d`-maximal if at every matrix level `m`, an element `a : HerSpace m V` belongs to `C.cone m`
if and only if `x^* a x ∈ C.cone d` for all `x : Matrix (Fin m) (Fin d) ℂ`. -/
def IsDMaximal (C : OperatorSystem V) (d : ℕ) : Prop :=
  ∀ (m : ℕ) (a : HerSpace m V),
    a ∈ C.cone m ↔ ∀ x : Matrix (Fin m) (Fin d) ℂ, conjHerSpace V x a ∈ C.cone d

/-- Definitional unfolding of `IsDMaximal`. -/
theorem isDMaximal_def (C : OperatorSystem V) (d : ℕ) :
    IsDMaximal C d =
      (∀ (m : ℕ) (a : HerSpace m V),
        a ∈ C.cone m ↔ ∀ x : Matrix (Fin m) (Fin d) ℂ, conjHerSpace V x a ∈ C.cone d) := rfl

@[simp, grind =] theorem isDMaximal_iff {C : OperatorSystem V} {d : ℕ} :
    IsDMaximal C d ↔
      ∀ (m : ℕ) (a : HerSpace m V),
        a ∈ C.cone m ↔ ∀ x : Matrix (Fin m) (Fin d) ℂ, conjHerSpace V x a ∈ C.cone d :=
  Iff.rfl

/-- Generators `x b x^*` at level `m` for the `d`-minimal cone of `D` (Section 4.1,
lines 908–913). -/
def dMinimalGenerators (D : OperatorSystem W) (d m : ℕ) : Set (HerSpace m W) :=
  {z : HerSpace m W |
    ∃ (b : HerSpace d W) (x : Matrix (Fin m) (Fin d) ℂ),
      b ∈ D.cone d ∧ z = conjHerSpace W xᴴ b}

/-- The weakly closed cone at level `m` generated by `{x b x^* | b ∈ D_d, x ∈ Mat_{m,d}(ℂ)}` in
`WeakBilin (matrixDualPairing hCD.pairing m).flip` (Section 4.1, lines 908–913, 965–967). -/
def dMinimalCone {C : OperatorSystem V} {D : OperatorSystem W}
    (hCD : OperatorSystemDuality C D) (d m : ℕ) :
    PointedCone ℝ (HerSpace m W) :=
  let Bm' := (matrixDualPairing hCD.pairing m).flip
  (PointedCone.closure
    (Submodule.span (ℝ≥0) ((toWeakBilin Bm') '' dMinimalGenerators D d m))).comap
    (toWeakBilin Bm').toLinearMap

/-- **Definition of `d`-minimality** (Section 4.1, lines 907–913): for operator systems `(C, D)`
in duality, `D` is `d`-minimal if at every matrix level `m`, `D.cone m` equals the weak closure
of the cone generated by `{x b x^* | b ∈ D_d, x ∈ Mat_{m,d}(ℂ)}`. -/
def IsDMinimal {C : OperatorSystem V} {D : OperatorSystem W}
    (hCD : OperatorSystemDuality C D) (d : ℕ) : Prop :=
  ∀ m : ℕ, D.cone m = dMinimalCone hCD d m

/-- Definitional unfolding of `IsDMinimal`. -/
theorem isDMinimal_def {C : OperatorSystem V} {D : OperatorSystem W}
    (hCD : OperatorSystemDuality C D) (d : ℕ) :
    IsDMinimal hCD d = (∀ m : ℕ, D.cone m = dMinimalCone hCD d m) := rfl

@[simp, grind =] theorem isDMinimal_iff {C : OperatorSystem V} {D : OperatorSystem W}
    (hCD : OperatorSystemDuality C D) (d : ℕ) :
    IsDMinimal hCD d ↔ ∀ m : ℕ, D.cone m = dMinimalCone hCD d m :=
  Iff.rfl

private theorem isClosed_dMinimalCone {C : OperatorSystem V} {D : OperatorSystem W}
    (hCD : OperatorSystemDuality C D) (d m : ℕ) :
    IsClosed (X := WeakBilin (matrixDualPairing hCD.pairing m).flip)
      ((toWeakBilin (matrixDualPairing hCD.pairing m).flip) ''
        (dMinimalCone hCD d m : Set (HerSpace m W))) := by
  let Bm' := (matrixDualPairing hCD.pairing m).flip
  have himg : (toWeakBilin Bm') '' (dMinimalCone hCD d m : Set (HerSpace m W)) =
      (PointedCone.closure
        (Submodule.span (ℝ≥0) ((toWeakBilin Bm') '' dMinimalGenerators D d m)) :
        Set (WeakBilin Bm')) := by
    ext q
    simp only [dMinimalCone, mem_image, SetLike.mem_coe, PointedCone.mem_comap]
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz, fun hq ↦ ⟨(toWeakBilin Bm').symm q, hq, rfl⟩⟩
  rw [himg]
  exact isClosed_closure

private theorem mem_dual_dMinimalCone_iff {C : OperatorSystem V} {D : OperatorSystem W}
    (hCD : OperatorSystemDuality C D) (d m : ℕ) (a : HerSpace m V) :
    a ∈ PointedCone.dual (matrixDualPairing hCD.pairing m).flip
        (dMinimalCone hCD d m : Set (HerSpace m W)) ↔
      ∀ x : Matrix (Fin m) (Fin d) ℂ, conjHerSpace V x a ∈ C.cone d := by
  let Bm := matrixDualPairing hCD.pairing m
  let Bm' := Bm.flip
  constructor
  · intro ha x
    rw [(hCD.levelwise_conic d).2]
    intro b hb
    change 0 ≤ matrixDualPairing hCD.pairing d (conjHerSpace V x a) b
    rw [matrixDualPairing_conjHerSpace]
    have hmem : conjHerSpace W xᴴ b ∈ dMinimalCone hCD d m := by
      change toWeakBilin Bm' (conjHerSpace W xᴴ b) ∈
        PointedCone.closure (Submodule.span (ℝ≥0) ((toWeakBilin Bm') '' dMinimalGenerators D d m))
      exact subset_closure (Submodule.subset_span ⟨conjHerSpace W xᴴ b, ⟨b, x, hb, rfl⟩, rfl⟩)
    exact ha hmem
  · intro hconj z hz
    change 0 ≤ Bm' z a
    have hcl : IsClosed (X := WeakBilin Bm')
        {qw : WeakBilin Bm' | 0 ≤ Bm' ((toWeakBilin Bm').symm qw) a} :=
      isClosed_Ici.preimage (WeakBilin.eval_continuous Bm' a)
    have hsub : (Submodule.span (ℝ≥0)
        ((toWeakBilin Bm') '' dMinimalGenerators D d m) : Set (WeakBilin Bm')) ⊆
        {qw : WeakBilin Bm' | 0 ≤ Bm' ((toWeakBilin Bm').symm qw) a} := by
      intro qw hqw
      induction hqw using Submodule.span_induction with
      | mem g hg =>
        rcases hg with ⟨q, ⟨b, x, hb, rfl⟩, rfl⟩
        change 0 ≤ matrixDualPairing hCD.pairing m a (conjHerSpace W xᴴ b)
        rw [← matrixDualPairing_conjHerSpace]
        have hcd := hconj x
        rw [(hCD.levelwise_conic d).1] at hb
        exact hb hcd
      | zero => simp [mem_ofPred_eq]
      | add qw₁ qw₂ _ _ hq₁ hq₂ =>
        change 0 ≤ Bm' (((toWeakBilin Bm').symm qw₁) + ((toWeakBilin Bm').symm qw₂)) a
        rw [map_add, LinearMap.add_apply]
        exact add_nonneg hq₁ hq₂
      | smul r qw₁ _ hq₁ =>
        change 0 ≤ Bm' ((r : ℝ) • ((toWeakBilin Bm').symm qw₁)) a
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        exact mul_nonneg r.2 hq₁
    exact closure_minimal hsub hcl hz

/-- **Remark 4.1 (maximality morphism characterization)** (Section 4.1, lines 917–926): if `C₂`
is `d`-maximal, then every `d`-positive linear map `ψ : V₁ →ₗ[ℝ] V₂` from any operator system `C₁`
into `C₂` is completely positive. -/
theorem isDMaximal_implies_isCompletelyPositive_of_isMPositive
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    {C₁ : OperatorSystem V₁} {C₂ : OperatorSystem V₂} {d : ℕ}
    (hmax : IsDMaximal C₂ d) {ψ : V₁ →ₗ[ℝ] V₂} (hpos : C₁.IsMPositive C₂ d ψ) :
    C₁.IsCompletelyPositive C₂ ψ := by
  intro m
  rintro _ ⟨a, ha, rfl⟩
  change ampMap m ψ a ∈ C₂.cone m
  rw [hmax m (ampMap m ψ a)]
  intro x
  rw [← ampMap_conjHerSpace]
  exact hpos ⟨conjHerSpace V₁ x a, C₁.conj_mem x ha, rfl⟩

/-- **Remark 4.1 (minimality morphism characterization)** (Section 4.1, lines 928–932): if `D₁`
is `d`-minimal (in duality with `C₁`) and `D₂` admits a dual operator system `C₂`, then every
weakly continuous `d`-positive linear map `φ : W₁ →ₗ[ℝ] W₂` from `D₁` into `D₂` is completely
positive. -/
theorem isDMinimal_implies_isCompletelyPositive_of_weak_continuous_isMPositive
    {V₁ W₁ V₂ W₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    {C₁ : OperatorSystem V₁} {D₁ : OperatorSystem W₁} (hCD₁ : OperatorSystemDuality C₁ D₁)
    {C₂ : OperatorSystem V₂} {D₂ : OperatorSystem W₂} (hCD₂ : OperatorSystemDuality C₂ D₂)
    {d : ℕ} (hmin : IsDMinimal hCD₁ d) {φ : W₁ →ₗ[ℝ] W₂}
    (hφ : Continuous (toWeakBilin hCD₂.pairing.flip ∘ φ ∘ (toWeakBilin hCD₁.pairing.flip).symm))
    (hpos : D₁.IsMPositive D₂ d φ) :
    D₁.IsCompletelyPositive D₂ φ := by
  intro m
  let Bm₁' := matrixDualPairing hCD₁.pairing.flip m
  let Bm₂' := matrixDualPairing hCD₂.pairing.flip m
  have hflip₁ : (matrixDualPairing hCD₁.pairing m).flip = Bm₁' :=
    matrixDualPairing_flip hCD₁.pairing m
  have hcont_m : Continuous (toWeakBilin Bm₂' ∘ ampMap m φ ∘ (toWeakBilin Bm₁').symm) :=
    continuous_ampMap hCD₁.isDualPair.symm φ hφ m
  have hcl_target : IsClosed (X := WeakBilin Bm₂')
      ((toWeakBilin Bm₂') '' (D₂.cone m : Set (HerSpace m W₂))) :=
    (hCD₂.symm.levelwise_conic m).isClosed_left
  have hsub : (Submodule.span (ℝ≥0)
      ((toWeakBilin Bm₁') '' dMinimalGenerators D₁ d m) : Set (WeakBilin Bm₁')) ⊆
      (toWeakBilin Bm₂' ∘ ampMap m φ ∘ (toWeakBilin Bm₁').symm) ⁻¹'
        ((toWeakBilin Bm₂') '' (D₂.cone m : Set (HerSpace m W₂))) := by
    intro qw hqw
    induction hqw using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨z, ⟨b, x, hb, rfl⟩, rfl⟩
      refine ⟨conjHerSpace W₂ xᴴ (ampMap d φ b),
        D₂.conj_mem xᴴ (hpos ⟨b, hb, rfl⟩), ?_⟩
      change (toWeakBilin Bm₂') (conjHerSpace W₂ xᴴ (ampMap d φ b)) =
        (toWeakBilin Bm₂') (ampMap m φ (conjHerSpace W₁ xᴴ b))
      rw [ampMap_conjHerSpace]
    | zero =>
      refine ⟨0, (D₂.cone m).zero_mem, ?_⟩
      change (toWeakBilin Bm₂') 0 = (toWeakBilin Bm₂') (ampMap m φ 0)
      rw [map_zero]
      rfl
    | add qw₁ qw₂ _ _ hq₁ hq₂ =>
      rcases hq₁ with ⟨q₁, hq₁, hq₁'⟩
      rcases hq₂ with ⟨q₂, hq₂, hq₂'⟩
      have h1 := (toWeakBilin Bm₂').injective hq₁'
      have h2 := (toWeakBilin Bm₂').injective hq₂'
      simp only [Function.comp_apply] at h1 h2
      refine ⟨q₁ + q₂, (D₂.cone m).add_mem hq₁ hq₂, ?_⟩
      change (toWeakBilin Bm₂') (q₁ + q₂) =
        (toWeakBilin Bm₂') (ampMap m φ ((toWeakBilin Bm₁').symm (qw₁ + qw₂)))
      rw [h1, h2, ← map_add (ampMap m φ), ← map_add (toWeakBilin Bm₁').symm]
    | smul r qw₁ _ hq₁ =>
      rcases hq₁ with ⟨q₁, hq₁, hq₁'⟩
      have h1 := (toWeakBilin Bm₂').injective hq₁'
      simp only [Function.comp_apply] at h1
      refine ⟨(r : ℝ) • q₁, (D₂.cone m).smul_mem r.2 hq₁, ?_⟩
      change (toWeakBilin Bm₂') ((r : ℝ) • q₁) =
        (toWeakBilin Bm₂') (ampMap m φ ((toWeakBilin Bm₁').symm ((r : ℝ) • qw₁)))
      rw [h1, ← map_smul (ampMap m φ), ← map_smul (toWeakBilin Bm₁').symm]
  have hcl : IsClosed (X := WeakBilin Bm₁')
      ((toWeakBilin Bm₂' ∘ ampMap m φ ∘ (toWeakBilin Bm₁').symm) ⁻¹'
        ((toWeakBilin Bm₂') '' (D₂.cone m : Set (HerSpace m W₂)))) :=
    hcl_target.preimage hcont_m
  rintro _ ⟨z, hz, rfl⟩
  change ampMap m φ z ∈ D₂.cone m
  rw [hmin m] at hz
  change toWeakBilin (matrixDualPairing hCD₁.pairing m).flip z ∈
    PointedCone.closure (Submodule.span (ℝ≥0)
      ((toWeakBilin (matrixDualPairing hCD₁.pairing m).flip) '' dMinimalGenerators D₁ d m)) at hz
  rw [hflip₁] at hz
  have hmem := closure_minimal hsub hcl hz
  rcases hmem with ⟨w, hw, hweq⟩
  change (toWeakBilin Bm₂') w = (toWeakBilin Bm₂') (ampMap m φ z) at hweq
  exact ((toWeakBilin Bm₂').injective hweq).symm ▸ hw

/-- **Theorem 4.2** (Section 4.1, lines 961–963): if `C` and `D` are operator systems in duality,
then `C` is `d`-maximal if and only if `D` is `d`-minimal. -/
theorem isDMaximal_iff_isDMinimal
    {C : OperatorSystem V} {D : OperatorSystem W}
    (hCD : OperatorSystemDuality C D) (d : ℕ) :
    IsDMaximal C d ↔ IsDMinimal hCD d := by
  constructor
  · intro hmax m
    let Bm := matrixDualPairing hCD.pairing m
    let Bm' := Bm.flip
    have hdual_eq :
        PointedCone.dual Bm' (dMinimalCone hCD d m : Set (HerSpace m W)) = C.cone m := by
      ext a
      exact (mem_dual_dMinimalCone_iff hCD d m a).trans (hmax m a).symm
    have hbipolar := dual_dual_flip_eq_closure
      (isDualPair_matrixDualPairing hCD.isDualPair m).symm (dMinimalCone hCD d m)
    have hclosed := isClosed_dMinimalCone hCD d m
    have hmem_iff : ∀ z : HerSpace m W,
        z ∈ PointedCone.dual (matrixDualPairing hCD.pairing m).flip.flip
            (PointedCone.dual (matrixDualPairing hCD.pairing m).flip
              (dMinimalCone hCD d m : Set (HerSpace m W)) : Set (HerSpace m V)) ↔
          z ∈ (dMinimalCone hCD d m : Set (HerSpace m W)) := by
      intro z
      change z ∈ (PointedCone.dual (matrixDualPairing hCD.pairing m).flip.flip
        (PointedCone.dual (matrixDualPairing hCD.pairing m).flip
          (dMinimalCone hCD d m : Set (HerSpace m W)) : Set (HerSpace m V)) :
        Set (HerSpace m W)) ↔ z ∈ (dMinimalCone hCD d m : Set (HerSpace m W))
      rw [hbipolar, mem_preimage, hclosed.closure_eq]
      exact ⟨by rintro ⟨w, hw, hzw⟩; exact (toWeakBilin Bm').injective hzw ▸ hw,
        fun hz ↦ ⟨z, hz, rfl⟩⟩
    ext z
    change z ∈ D.cone m ↔ z ∈ (dMinimalCone hCD d m : Set (HerSpace m W))
    rw [(hCD.levelwise_conic m).1, ← hdual_eq]
    simpa only [Bm', Bm, LinearMap.flip_flip] using hmem_iff z
  · intro hmin m a
    rw [(hCD.levelwise_conic m).2, hmin m]
    exact mem_dual_dMinimalCone_iff hCD d m a

/-- **Corollary 4.3** (Section 4.1, lines 1014–1016): for any self-dual operator system
`(C, C)` (such as `B(H)` on a separable Hilbert space or a unital `C^*`-algebra with a faithful
tracial state), `d`-maximality and `d`-minimality are equivalent. -/
theorem isDMaximal_iff_isDMinimal_selfDual
    {C : OperatorSystem V} (hCC : OperatorSystemDuality C C) (d : ℕ) :
    IsDMaximal C d ↔ IsDMinimal hCC d :=
  isDMaximal_iff_isDMinimal hCC d

end MaximalityAndMinimality

end Papers.arxiv_2608_16395
