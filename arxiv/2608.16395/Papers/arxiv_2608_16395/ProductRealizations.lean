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

public import Papers.arxiv_2608_16395.Realizations

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Weakly Continuous Matrix Realizations of Operator Systems in Duality

Formalization of Proposition 4.5 (`\label{thm:productreal}`, `duality.tex` lines 1105–1130) from
Markus Dannemüller and Tim Netzer, *Operator Systems in Duality* (`arXiv:2608.16395`):
any operator system `C` on `V` admitting a dual operator system `D` on `W` embeds via a unital
complete order embedding `ρ : V →ₗ[ℝ] lp (fun i : I ↦ HerMat (m i)) ⊤` that is continuous from
`WeakBilin hCD.pairing` to the product topology on `I → HerMat (m i)`.

## Main declarations

- `Papers.arxiv_2608_16395.functionalToHerMat`, `Papers.arxiv_2608_16395.dualElemToHerMat`:
  matrix-valued dual-element functional maps `ψ_d : V →ₗ[ℝ] HerMat k`.
- `Papers.arxiv_2608_16395.exists_weak_continuous_ellInfty_matrix_realization`: Proposition 4.5.

## Source correspondence

- `duality.tex`, Section 4.3 (lines 1105–1130).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Filter Function Matrix Set TensorProduct Topology
open scoped ENNReal InnerProduct InnerProductSpace Kronecker MatrixOrder NNReal lp

namespace Papers.arxiv_2608_16395

universe u v

section ChoiEffrosMatrixRealization

open scoped ComplexOrder Matrix.Norms.L2Operator

variable {V : Type u} {W : Type v} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

private def herMatSubtypeLm (k : ℕ) : HerMat k →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finiteDim_herMat (k : ℕ) : FiniteDimensional ℝ (HerMat k) := by
  let e : Matrix (Fin k) (Fin k) ℂ ≃ₗ[ℝ] (Fin k → Fin k → ℝ × ℝ) :=
    LinearEquiv.piCongrRight fun _ ↦ LinearEquiv.piCongrRight fun _ ↦ Complex.equivRealProdLm
  have : FiniteDimensional ℝ (Matrix (Fin k) (Fin k) ℂ) := e.symm.finiteDimensional
  exact FiniteDimensional.of_injective (herMatSubtypeLm k) Subtype.val_injective

/-- Identify a real linear functional on `HerMat k` with an element of `HerMat k` via
`herTracePairing k`. -/
def functionalToHerMat (k : ℕ) (f : HerMat k →ₗ[ℝ] ℝ) : HerMat k :=
  have : FiniteDimensional ℝ (HerMat k) := finiteDim_herMat k
  (dualEquiv_of_isDualPair (isDualPair_herTracePairing k)).symm f

theorem herTracePairing_functionalToHerMat (k : ℕ) (f : HerMat k →ₗ[ℝ] ℝ) (A : HerMat k) :
    herTracePairing k A (functionalToHerMat k f) = f A := by
  have : FiniteDimensional ℝ (HerMat k) := finiteDim_herMat k
  rw [functionalToHerMat, ← dualEquiv_of_isDualPair_apply (isDualPair_herTracePairing k),
    LinearEquiv.apply_symm_apply]

/-- Entrywise transpose of a Hermitian matrix (`(Aᵀ)ᴴ = (Aᴴ)ᵀ = Aᵀ`). -/
def transposeHerMat {k : ℕ} (A : HerMat k) : HerMat k :=
  ⟨(A : Matrix (Fin k) (Fin k) ℂ)ᵀ,
    show star ((A : Matrix (Fin k) (Fin k) ℂ)ᵀ) = (A : Matrix (Fin k) (Fin k) ℂ)ᵀ by
      ext i j
      exact congrFun (congrFun A.2 j) i⟩

@[simp] theorem coe_transposeHerMat {k : ℕ} (A : HerMat k) :
    (transposeHerMat A : Matrix (Fin k) (Fin k) ℂ) = (A : Matrix (Fin k) (Fin k) ℂ)ᵀ := rfl

theorem transposeHerMat_add {k : ℕ} (A B : HerMat k) :
    transposeHerMat (A + B) = transposeHerMat A + transposeHerMat B :=
  Subtype.ext (Matrix.transpose_add _ _)

theorem transposeHerMat_smul {k : ℕ} (r : ℝ) (A : HerMat k) :
    transposeHerMat (r • A) = r • transposeHerMat A :=
  Subtype.ext (Matrix.transpose_smul _ _)

@[simp] theorem transposeHerMat_transposeHerMat {k : ℕ} (A : HerMat k) :
    transposeHerMat (transposeHerMat A) = A :=
  Subtype.ext (Matrix.transpose_transpose _)

theorem herTracePairing_transposeHerMat {k : ℕ} (A B : HerMat k) :
    herTracePairing k (transposeHerMat A) B = herTracePairing k A (transposeHerMat B) := by
  rw [herTracePairing_apply, herTracePairing_apply, coe_transposeHerMat, coe_transposeHerMat,
    ← Matrix.trace_transpose ((A : Matrix (Fin k) (Fin k) ℂ) * (B : Matrix (Fin k) (Fin k) ℂ)ᵀ),
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm]

/-- Linear map `ψ_d : V →ₗ[ℝ] HerMat k` representing `d : HerSpace k W` under the trace-coupled
pairing `matrixDualPairing B k` (transposed so `ψ_d` is completely positive). -/
def dualElemToHerMat (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (k : ℕ) (d : HerSpace k W) :
    V →ₗ[ℝ] HerMat k where
  toFun v := transposeHerMat <| functionalToHerMat k
    { toFun := fun A ↦ matrixDualPairing B k (A ⊗ₜ[ℝ] v) d
      map_add' := fun A₁ A₂ ↦ by simp [TensorProduct.add_tmul, map_add]
      map_smul' := fun r A ↦ by simp [TensorProduct.smul_tmul, map_smul] }
  map_add' v₁ v₂ := by
    rw [← transposeHerMat_add]
    congr 1
    apply sub_eq_zero.mp
    refine (isDualPair_herTracePairing k).2 _ fun A ↦ ?_
    rw [map_sub, map_add, herTracePairing_functionalToHerMat, herTracePairing_functionalToHerMat,
      herTracePairing_functionalToHerMat]
    simp [TensorProduct.tmul_add, map_add]
  map_smul' r v := by
    rw [RingHom.id_apply, ← transposeHerMat_smul]
    congr 1
    apply sub_eq_zero.mp
    refine (isDualPair_herTracePairing k).2 _ fun A ↦ ?_
    rw [map_sub, map_smul, herTracePairing_functionalToHerMat, herTracePairing_functionalToHerMat]
    simp [TensorProduct.tmul_smul, map_smul]

theorem herTracePairing_dualElemToHerMat (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (k : ℕ)
    (d : HerSpace k W) (A : HerMat k) (v : V) :
    herTracePairing k A (transposeHerMat (dualElemToHerMat B k d v)) =
      matrixDualPairing B k (A ⊗ₜ[ℝ] v) d := by
  change herTracePairing k A (transposeHerMat (transposeHerMat (functionalToHerMat k _))) = _
  rw [transposeHerMat_transposeHerMat, herTracePairing_functionalToHerMat]
  rfl

/-- Quadratic-form identity relating `ampMap n (dualElemToHerMat B k d) a` to scalar matrix
conjugation `conjHerSpace V y a`. -/
theorem quadForm_kronToMatrix_ampMap_dualElemToHerMat (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (n k : ℕ)
    (d : HerSpace k W) (a : HerSpace n V) (y : Matrix (Fin n) (Fin k) ℂ) :
    (star (fun pq : Fin n × Fin k ↦ y pq.1 pq.2) ⬝ᵥ
      (kronToMatrix n k (ampMap n (dualElemToHerMat B k d) a) *ᵥ
        (fun pq : Fin n × Fin k ↦ y pq.1 pq.2))).re =
      matrixDualPairing B k (conjHerSpace V y a) d := by
  induction a using TensorProduct.inductionOn with
  | tmul A v =>
    rw [ampMap_tmul, kronToMatrix_tmul, conjHerSpace_tmul,
      ← herTracePairing_dualElemToHerMat B k d (conjHerMat y A) v, herTracePairing_apply,
      coe_conjHerMat, coe_transposeHerMat]
    apply congrArg Complex.re
    let A' : Fin n → Fin n → ℂ := fun p₁ p₂ ↦ (A : Matrix (Fin n) (Fin n) ℂ) p₁ p₂
    let M : Fin k → Fin k → ℂ :=
      fun q₁ q₂ ↦ (dualElemToHerMat B k d v : Matrix (Fin k) (Fin k) ℂ) q₁ q₂
    let y' : Fin n → Fin k → ℂ := fun p q ↦ y p q
    change ∑ pq : Fin n × Fin k, star (y' pq.1 pq.2) *
        ∑ pq' : Fin n × Fin k, A' pq.1 pq'.1 * M pq.2 pq'.2 * y' pq'.1 pq'.2 =
      ∑ q₁ : Fin k, ∑ q₂ : Fin k,
        (∑ p₂ : Fin n, (∑ p₁ : Fin n, star (y' p₁ q₁) * A' p₁ p₂) * y' p₂ q₂) * M q₁ q₂
    simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    conv_rhs =>
      arg 2; ext p₁
      rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
    ring
  | add a₁ a₂ ha₁ ha₂ =>
    rw [(ampMap n (dualElemToHerMat B k d)).map_add, (kronToMatrix n k).map_add,
      Matrix.add_mulVec, dotProduct_add, Complex.add_re, ha₁, ha₂, (conjHerSpace V y).map_add,
      (matrixDualPairing B k).map_add, LinearMap.add_apply]

/-- Every `d ∈ D.cone k` induces a completely positive map `V →ₗ[ℝ] HerMat k`. -/
theorem dualElemToHerMat_isCompletelyPositive {C : OperatorSystem V} {D : OperatorSystem W}
    (hCD : OperatorSystemDuality C D) {k : ℕ} {d : HerSpace k W} (hd : d ∈ D.cone k) :
    C.IsCompletelyPositive (herMatOperatorSystem k) (dualElemToHerMat hCD.pairing k d) := by
  intro n
  rintro _ ⟨a, ha, rfl⟩
  change (kronToMatrix n k (ampMap n (dualElemToHerMat hCD.pairing k d) a)).PosSemidef
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨kronToMatrix_isHermitian n k _, fun ξ ↦ ?_⟩
  let y : Matrix (Fin n) (Fin k) ℂ := Matrix.of fun p q ↦ ξ (p, q)
  have hre : (star ξ ⬝ᵥ
      (kronToMatrix n k (ampMap n (dualElemToHerMat hCD.pairing k d) a) *ᵥ ξ)).re =
      matrixDualPairing hCD.pairing k (conjHerSpace V y a) d :=
    quadForm_kronToMatrix_ampMap_dualElemToHerMat hCD.pairing n k d a y
  have him : (star ξ ⬝ᵥ
      (kronToMatrix n k (ampMap n (dualElemToHerMat hCD.pairing k d) a) *ᵥ ξ)).im = 0 := by
    have hh := kronToMatrix_isHermitian n k (ampMap n (dualElemToHerMat hCD.pairing k d) a)
    rw [← Complex.conj_eq_iff_im, ← RCLike.star_def]
    conv_rhs => rw [star_dotProduct, star_mulVec, ← dotProduct_mulVec, hh.eq]
  rw [Complex.nonneg_iff]
  refine ⟨?_, him.symm⟩
  rw [(hCD.levelwise_conic k).1] at hd
  rw [hre]
  exact hd (C.conj_mem y ha)

/-- Each `dualElemToHerMat B k d` is continuous from `WeakBilin B` to `HerMat k`. -/
theorem dualElemToHerMat_weakContinuous (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (k : ℕ) (d : HerSpace k W) :
    Continuous (dualElemToHerMat B k d ∘ (toWeakBilin B).symm) := by
  have : FiniteDimensional ℝ (HerMat k) := finiteDim_herMat k
  let b := Module.finBasis ℝ (HerMat k)
  let r := Module.finrank ℝ (HerMat k)
  let bDual : Fin r → HerMat k := fun j ↦ functionalToHerMat k (b.coord j)
  let Φ : HerMat k ≃ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun M j ↦ herTracePairing k (bDual j) M
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _
      invFun := fun f ↦ ∑ j : Fin r, f j • b j
      left_inv := fun M ↦ by
        have hcoord : ∀ j : Fin r, herTracePairing k (bDual j) M = b.repr M j := fun j ↦ by
          rw [herTracePairing_symm, herTracePairing_functionalToHerMat, Module.Basis.coord_apply]
        simp_rw [hcoord]
        exact b.sum_repr M
      right_inv := fun f ↦ funext fun j ↦ by
        simp only [map_sum, map_smul, smul_eq_mul]
        have hortho : ∀ i : Fin r, herTracePairing k (bDual j) (b i) = if i = j then 1 else 0 := by
          intro i
          rw [herTracePairing_symm, herTracePairing_functionalToHerMat, Module.Basis.coord_apply,
            Module.Basis.repr_self]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Finsupp.single_eq_of_ne (Ne.symm hij)]
        simp_rw [hortho, mul_ite, mul_one, mul_zero]
        simp }
  let eCLM : HerMat k ≃L[ℝ] (Fin r → ℝ) := Φ.toContinuousLinearEquiv
  rw [← eCLM.toHomeomorph.comp_continuous_iff]
  simp only [ContinuousLinearEquiv.coe_toHomeomorph]
  refine continuous_pi fun j ↦ ?_
  have heq : (fun v : WeakBilin B ↦
      (eCLM (dualElemToHerMat B k d ((toWeakBilin B).symm v))) j) =
      fun v : WeakBilin B ↦
        matrixDualPairing B k (transposeHerMat (bDual j) ⊗ₜ[ℝ] ((toWeakBilin B).symm v)) d :=
    funext fun v ↦ by
      change herTracePairing k (bDual j) (dualElemToHerMat B k d ((toWeakBilin B).symm v)) = _
      rw [← transposeHerMat_transposeHerMat (dualElemToHerMat B k d ((toWeakBilin B).symm v)),
        ← herTracePairing_transposeHerMat]
      exact herTracePairing_dualElemToHerMat B k d (transposeHerMat (bDual j))
        ((toWeakBilin B).symm v)
  simp only [Function.comp_apply]
  rw [heq]
  clear heq
  induction d using TensorProduct.inductionOn with
  | tmul C w =>
    have h1 : (fun v : WeakBilin B ↦
        matrixDualPairing B k
          (transposeHerMat (bDual j) ⊗ₜ[ℝ] ((toWeakBilin B).symm v)) (C ⊗ₜ[ℝ] w)) =
        fun v : WeakBilin B ↦
          herTracePairing k (transposeHerMat (bDual j)) C * B ((toWeakBilin B).symm v) w :=
      funext fun _ ↦ rfl
    rw [h1]
    exact continuous_const.mul (WeakBilin.eval_continuous B w)
  | add d₁ d₂ hd₁ hd₂ =>
    have h1 : (fun v : WeakBilin B ↦
        matrixDualPairing B k
          (transposeHerMat (bDual j) ⊗ₜ[ℝ] ((toWeakBilin B).symm v)) (d₁ + d₂)) =
        fun v : WeakBilin B ↦
          matrixDualPairing B k
            (transposeHerMat (bDual j) ⊗ₜ[ℝ] ((toWeakBilin B).symm v)) d₁ +
          matrixDualPairing B k
            (transposeHerMat (bDual j) ⊗ₜ[ℝ] ((toWeakBilin B).symm v)) d₂ :=
      funext fun _ ↦ map_add _ _ _
    rw [h1]
    exact hd₁.add hd₂

private abbrev herMatIsHermitian {k : ℕ} (M₀ : HerMat k) :
    (M₀ : Matrix (Fin k) (Fin k) ℂ).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr M₀.2

private def supportEigenIdx {k : ℕ} (M₀ : HerMat k) : Type :=
  {j : Fin k // 0 < (herMatIsHermitian M₀).eigenvalues j}

private noncomputable instance {k : ℕ} (M₀ : HerMat k) : Fintype (supportEigenIdx M₀) :=
  Subtype.fintype _

private def supportCompressMat {k : ℕ} (M₀ : HerMat k) :
    Matrix (Fin k) (Fin (Fintype.card (supportEigenIdx M₀))) ℂ :=
  let eJ := (Fintype.equivFin (supportEigenIdx M₀)).symm
  let U : Matrix (Fin k) (Fin k) ℂ :=
    ((herMatIsHermitian M₀).eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)
  let ι : Matrix (Fin k) (Fin (Fintype.card (supportEigenIdx M₀))) ℂ :=
    Matrix.of fun i p ↦
      if i = (eJ p).1 then
        (((Real.sqrt ((herMatIsHermitian M₀).eigenvalues (eJ p).1))⁻¹ : ℝ) : ℂ)
      else 0
  U * ι

private def conjHerMatLinear {k r : ℕ} (S : Matrix (Fin k) (Fin r) ℂ) :
    HerMat k →ₗ[ℝ] HerMat r where
  toFun A := conjHerMat S A
  map_add' _ _ := Subtype.ext <| by simp [coe_conjHerMat, AddSubgroup.coe_add]
  map_smul' _ _ := Subtype.ext <| by simp [coe_conjHerMat, selfAdjoint.val_smul]

private theorem kronToMatrix_ampMap_conjHerMatLinear {n k r : ℕ}
    (S : Matrix (Fin k) (Fin r) ℂ) (z : HerSpace n (HerMat k)) :
    kronToMatrix n r (ampMap n (conjHerMatLinear S) z) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ S)ᴴ * kronToMatrix n k z *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ S) := by
  induction z using TensorProduct.inductionOn with
  | tmul A B =>
    simp only [ampMap_tmul, kronToMatrix_tmul, conjHerMatLinear, LinearMap.coe_mk, AddHom.coe_mk,
      coe_conjHerMat]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  | add z₁ z₂ hz₁ hz₂ =>
    simp only [map_add, hz₁, hz₂, Matrix.mul_add, Matrix.add_mul]

private theorem conjHerMat_supportCompressMat_self {k : ℕ} (M₀ : HerMat k) :
    conjHerMat (supportCompressMat M₀) M₀ = 1 := by
  let eJ := (Fintype.equivFin (supportEigenIdx M₀)).symm
  let U : Matrix (Fin k) (Fin k) ℂ :=
    ((herMatIsHermitian M₀).eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)
  let ι : Matrix (Fin k) (Fin (Fintype.card (supportEigenIdx M₀))) ℂ :=
    Matrix.of fun i p ↦
      if i = (eJ p).1 then
        (((Real.sqrt ((herMatIsHermitian M₀).eigenvalues (eJ p).1))⁻¹ : ℝ) : ℂ)
      else 0
  have hdiag : Uᴴ * (M₀ : Matrix (Fin k) (Fin k) ℂ) * U =
      Matrix.diagonal (RCLike.ofReal ∘ (herMatIsHermitian M₀).eigenvalues) := by
    simpa [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using
      (herMatIsHermitian M₀).conjStarAlgAut_star_eigenvectorUnitary
  apply Subtype.ext
  change (U * ι)ᴴ * (M₀ : Matrix (Fin k) (Fin k) ℂ) * (U * ι) = 1
  have hmul : (U * ι)ᴴ * (M₀ : Matrix (Fin k) (Fin k) ℂ) * (U * ι) =
      ιᴴ * (Uᴴ * (M₀ : Matrix (Fin k) (Fin k) ℂ) * U) * ι := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hmul, hdiag]
  ext p q
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply,
    Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, ι, Matrix.of_apply, mul_ite, ite_mul,
    mul_zero, zero_mul, apply_ite star, star_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
    have hpos : 0 < (herMatIsHermitian M₀).eigenvalues (eJ p).1 := (eJ p).2
    have hsq : Real.sqrt ((herMatIsHermitian M₀).eigenvalues (eJ p).1) *
        Real.sqrt ((herMatIsHermitian M₀).eigenvalues (eJ p).1) =
        (herMatIsHermitian M₀).eigenvalues (eJ p).1 := Real.mul_self_sqrt hpos.le
    have hne : Real.sqrt ((herMatIsHermitian M₀).eigenvalues (eJ p).1) ≠ 0 :=
      (Real.sqrt_pos.mpr hpos).ne'
    have hreal : (Real.sqrt ((herMatIsHermitian M₀).eigenvalues (eJ p).1))⁻¹ *
        (herMatIsHermitian M₀).eigenvalues (eJ p).1 *
        (Real.sqrt ((herMatIsHermitian M₀).eigenvalues (eJ p).1))⁻¹ = 1 := by
      field_simp [hne]
      rw [sq, hsq]
    exact_mod_cast hreal
  · simp only [hpq, ↓reduceIte]
    have hne : (eJ q).1 ≠ (eJ p).1 := fun h ↦ hpq (eJ.injective (Subtype.ext h)).symm
    simp [hne]

private theorem posSemidef_mulVec_eq_zero_of_quad_eq_zero {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℂ} (hP : P.PosSemidef) {w : ι → ℂ} (hw : star w ⬝ᵥ (P *ᵥ w) = 0) :
    P *ᵥ w = 0 := by
  classical
  have hP_quad : ∀ v : ι → ℂ, 0 ≤ star v ⬝ᵥ (P *ᵥ v) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hP).2
  ext i
  let e : ι → ℂ := Pi.single i 1
  let c : ℂ := star e ⬝ᵥ (P *ᵥ w)
  have hew : star w ⬝ᵥ (P *ᵥ e) = star c := by
    have h1 : star (star e ⬝ᵥ (P *ᵥ w)) = star w ⬝ᵥ (P *ᵥ e) := by
      rw [star_dotProduct, star_mulVec, star_star, ← dotProduct_mulVec, hP.1.eq]
    exact h1.symm
  let d : ℝ := (star e ⬝ᵥ (P *ᵥ e)).re
  have hd_nonneg : 0 ≤ d := (Complex.nonneg_iff.mp (hP_quad e)).1
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * Complex.normSq c * d - 2 * t * Complex.normSq c := fun t ↦ by
    let z : ι → ℂ := w - ((t : ℂ) * c) • e
    have hz : 0 ≤ (star z ⬝ᵥ (P *ᵥ z)).re := (Complex.nonneg_iff.mp (hP_quad z)).1
    have hexp : star z ⬝ᵥ (P *ᵥ z) =
        star w ⬝ᵥ (P *ᵥ w) - ((t : ℂ) * c) * (star w ⬝ᵥ (P *ᵥ e)) -
          star ((t : ℂ) * c) * (star e ⬝ᵥ (P *ᵥ w)) +
          (star ((t : ℂ) * c) * ((t : ℂ) * c)) * (star e ⬝ᵥ (P *ᵥ e)) := by
      simp only [z, star_sub, star_smul, sub_dotProduct, smul_dotProduct, mulVec_sub, mulVec_smul,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    rw [hexp, hw, hew] at hz
    have him : 0 = (star e ⬝ᵥ (P *ᵥ e)).im := (Complex.nonneg_iff.mp (hP_quad e)).2
    have hre_e : star e ⬝ᵥ (P *ᵥ e) = (d : ℂ) := Complex.ext rfl him.symm
    rw [hre_e] at hz
    have hcc : star c * c = (Complex.normSq c : ℂ) := by
      rw [RCLike.star_def, Complex.conj_mul']
      norm_cast
      exact Complex.sq_norm c
    have hcc' : c * star c = (Complex.normSq c : ℂ) := by
      rw [mul_comm, hcc]
    have hcalc : (0 - ((t : ℂ) * c) * star c - star ((t : ℂ) * c) * c +
        star ((t : ℂ) * c) * ((t : ℂ) * c) * (d : ℂ)).re =
        t ^ 2 * Complex.normSq c * d - 2 * t * Complex.normSq c := by
      have h1 : star ((t : ℂ) * c) = (t : ℂ) * star c := by simp
      rw [h1, mul_assoc (t : ℂ) c (star c), hcc', mul_assoc (t : ℂ) (star c) c, hcc]
      have h2 : (t : ℂ) * star c * ((t : ℂ) * c) * (d : ℂ) =
          (((t ^ 2 * d : ℝ) : ℂ)) * (star c * c) := by
        push_cast
        ring
      rw [h2, hcc]
      norm_cast
      ring
    rw [hcalc] at hz
    exact hz
  have hc0 : c = 0 := by
    by_contra hcne
    have hcnorm : 0 < Complex.normSq c := Complex.normSq_pos.mpr hcne
    let t : ℝ := 1 / (d + 1)
    have ht : 0 < t := div_pos zero_lt_one (by linarith)
    have hq := hquad t
    have htd : t * d < 1 := by
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      linarith
    have hneg : t ^ 2 * Complex.normSq c * d - 2 * t * Complex.normSq c < 0 := by
      have hfactor : t ^ 2 * Complex.normSq c * d - 2 * t * Complex.normSq c =
          (Complex.normSq c * t) * (t * d - 2) := by ring
      rw [hfactor]
      exact mul_neg_of_pos_of_neg (mul_pos hcnorm ht) (by linarith)
    linarith
  simpa [c, e, dotProduct, Pi.single_apply] using hc0

private theorem posSemidef_of_conjHerMat_supportCompressMat {n k : ℕ}
    {B : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ} (hB : B.IsHermitian)
    {M₀ : HerMat k} (hM₀ : (M₀ : Matrix (Fin k) (Fin k) ℂ).PosSemidef)
    {R : ℝ}
    (hdom_add :
      (R • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (M₀ : Matrix (Fin k) (Fin k) ℂ)) + B).PosSemidef)
    (hdom_sub :
      (R • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (M₀ : Matrix (Fin k) (Fin k) ℂ)) - B).PosSemidef)
    (hcomp : (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ supportCompressMat M₀)ᴴ * B *
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ supportCompressMat M₀)).PosSemidef) :
    B.PosSemidef := by
  have hdom_add_q := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdom_add).2
  have hdom_sub_q := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdom_sub).2
  have hcomp_q := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hcomp).2
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hB, fun ξ ↦ ?_⟩
  let eJ := (Fintype.equivFin (supportEigenIdx M₀)).symm
  let U : Matrix (Fin k) (Fin k) ℂ :=
    ((herMatIsHermitian M₀).eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)
  let Un : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ := (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ U
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self (herMatIsHermitian M₀).eigenvectorUnitary
  have hUn_mul : Un * Unᴴ = 1 := by
    dsimp [Un]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, conjTranspose_one,
      Matrix.mul_one, hU_mul, Matrix.one_kronecker_one]
  let η : Fin n × Fin k → ℂ := Unᴴ *ᵥ ξ
  have hξη : ξ = Un *ᵥ η := by
    dsimp [η]
    rw [Matrix.mulVec_mulVec, hUn_mul, Matrix.one_mulVec]
  let η_pos : Fin n × Fin k → ℂ :=
    fun pq ↦ if 0 < (herMatIsHermitian M₀).eigenvalues pq.2 then η pq else 0
  let η_zero : Fin n × Fin k → ℂ :=
    fun pq ↦ if 0 < (herMatIsHermitian M₀).eigenvalues pq.2 then 0 else η pq
  have hη_split : η = η_pos + η_zero := funext fun pq ↦ by
    dsimp [η_pos, η_zero]
    split_ifs <;> simp
  let ξ_pos : Fin n × Fin k → ℂ := Un *ᵥ η_pos
  let ξ_zero : Fin n × Fin k → ℂ := Un *ᵥ η_zero
  have hξ_split : ξ = ξ_pos + ξ_zero := by
    rw [hξη, hη_split, Matrix.mulVec_add]
  let ζ : Fin n × Fin (Fintype.card (supportEigenIdx M₀)) → ℂ := fun pr ↦
    ((Real.sqrt ((herMatIsHermitian M₀).eigenvalues (eJ pr.2).1) : ℝ) : ℂ) * η (pr.1, (eJ pr.2).1)
  have hξ_pos_eq : ξ_pos = ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ supportCompressMat M₀) *ᵥ ζ := by
    have hS : (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ supportCompressMat M₀ =
        Un * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
          Matrix.of fun i p ↦
            if i = (eJ p).1 then
              (((Real.sqrt ((herMatIsHermitian M₀).eigenvalues (eJ p).1))⁻¹ : ℝ) : ℂ)
            else 0) := by
      dsimp [supportCompressMat, Un]
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [hS, ← Matrix.mulVec_mulVec]
    dsimp [ξ_pos]
    congr 1
    ext ⟨p, q⟩
    simp only [mulVec, dotProduct, kronecker_apply, Matrix.one_apply, Matrix.of_apply,
      Fintype.sum_prod_type, mul_ite, mul_zero, ite_mul, zero_mul, η_pos, ζ]
    rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte, one_mul]
      by_cases hq : 0 < (herMatIsHermitian M₀).eigenvalues q
      · simp only [hq, ↓reduceIte]
        let idx : Fin (Fintype.card (supportEigenIdx M₀)) :=
          Fintype.equivFin (supportEigenIdx M₀) ⟨q, hq⟩
        have hidx : (eJ idx).1 = q := congrArg Subtype.val ((Fintype.equivFin _).symm_apply_apply _)
        rw [Finset.sum_eq_single idx]
        · simp only [hidx, ↓reduceIte, ← mul_assoc]
          have hinv : (((Real.sqrt ((herMatIsHermitian M₀).eigenvalues q))⁻¹ : ℝ) : ℂ) *
              ((Real.sqrt ((herMatIsHermitian M₀).eigenvalues q) : ℝ) : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hq).ne',
              Complex.ofReal_one]
          rw [hinv, one_mul]
        · intro r _ hr
          have hne : q ≠ (eJ r).1 := fun heq ↦ hr (by
            apply (Fintype.equivFin (supportEigenIdx M₀)).symm.injective
            exact Subtype.ext (heq.symm.trans hidx.symm))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ idx) h
      · simp only [hq, ↓reduceIte]
        refine (Finset.sum_eq_zero fun r _ ↦ ?_).symm
        have hne : q ≠ (eJ r).1 := fun heq ↦ hq (heq ▸ (eJ r).2)
        simp [hne]
    · intro x _ hx
      simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ p) h
  have hdiag : Uᴴ * (M₀ : Matrix (Fin k) (Fin k) ℂ) * U =
      Matrix.diagonal (RCLike.ofReal ∘ (herMatIsHermitian M₀).eigenvalues) := by
    simpa [U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using
      (herMatIsHermitian M₀).conjStarAlgAut_star_eigenvectorUnitary
  have hM0_ξ0 :
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (M₀ : Matrix (Fin k) (Fin k) ℂ)) *ᵥ ξ_zero = 0 := by
    have hconj : Unᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (M₀ : Matrix (Fin k) (Fin k) ℂ)) * Un =
        (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
          Matrix.diagonal (RCLike.ofReal ∘ (herMatIsHermitian M₀).eigenvalues) := by
      dsimp [Un]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        conjTranspose_one, Matrix.mul_one, Matrix.mul_one, hdiag]
      simp only [RCLike.ofReal_eq_complex_ofReal]
    have hquad0 : star ξ_zero ⬝ᵥ
        (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (M₀ : Matrix (Fin k) (Fin k) ℂ)) *ᵥ ξ_zero) = 0 := by
      dsimp [ξ_zero]
      rw [star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hconj]
      simp only [dotProduct, mulVec, kronecker_apply, Matrix.one_apply, Matrix.diagonal_apply,
        Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Fintype.sum_prod_type, mul_ite,
        mul_zero, ite_mul, zero_mul]
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases hq : 0 < (herMatIsHermitian M₀).eigenvalues q
      · simp [η_zero, hq]
      · have heig0 : (herMatIsHermitian M₀).eigenvalues q = 0 :=
          le_antisymm (not_lt.mp hq) (by
            have hd := (hM₀.conjTranspose_mul_mul_same U).diag_nonneg (i := q)
            rw [hdiag] at hd
            simpa [Complex.nonneg_iff] using hd)
        simp [heig0]
    have h1M0 : ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (M₀ : Matrix (Fin k) (Fin k) ℂ)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun w ↦ ?_⟩
      · rw [IsHermitian, Matrix.conjTranspose_kronecker, conjTranspose_one,
          (herMatIsHermitian M₀).eq]
      · obtain ⟨S₀, hS₀⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM₀.nonneg
        have hsq : (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (M₀ : Matrix (Fin k) (Fin k) ℂ) =
            ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ S₀)ᴴ * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ S₀) := by
          rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, conjTranspose_one,
            Matrix.mul_one, hS₀, Matrix.star_eq_conjTranspose]
        have h1 : star (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ S₀) *ᵥ w) ⬝ᵥ
            (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ S₀) *ᵥ w) =
            star w ⬝ᵥ ((((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ S₀)ᴴ *
              ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ S₀)) *ᵥ w) := by
          rw [star_mulVec, dotProduct_mulVec, dotProduct_mulVec, Matrix.vecMul_vecMul]
        rw [hsq, ← h1]
        exact dotProduct_star_self_nonneg _
    exact posSemidef_mulVec_eq_zero_of_quad_eq_zero h1M0 hquad0
  have hP_ξ0 : (R • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (M₀ : Matrix (Fin k) (Fin k) ℂ)) + B) *ᵥ
      ξ_zero = B *ᵥ ξ_zero := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, hM0_ξ0, smul_zero, zero_add]
  have hM_ξ0 : (R • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (M₀ : Matrix (Fin k) (Fin k) ℂ)) - B) *ᵥ
      ξ_zero = -(B *ᵥ ξ_zero) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hM0_ξ0, smul_zero, zero_sub]
  have hB_ξ0 : B *ᵥ ξ_zero = 0 := by
    have h1 := hdom_add_q ξ_zero
    have h2 := hdom_sub_q ξ_zero
    rw [hP_ξ0] at h1
    rw [hM_ξ0, dotProduct_neg] at h2
    have hq0 : star ξ_zero ⬝ᵥ (B *ᵥ ξ_zero) = 0 := le_antisymm (neg_nonneg.mp h2) h1
    have hqP : star ξ_zero ⬝ᵥ
        ((R • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (M₀ : Matrix (Fin k) (Fin k) ℂ)) + B) *ᵥ ξ_zero) =
        0 := by
      rw [hP_ξ0, hq0]
    have hPz := posSemidef_mulVec_eq_zero_of_quad_eq_zero hdom_add hqP
    rwa [hP_ξ0] at hPz
  have hcross : star ξ_zero ⬝ᵥ (B *ᵥ ξ_pos) = 0 := by
    have h1 : star (star ξ_pos ⬝ᵥ (B *ᵥ ξ_zero)) = star ξ_zero ⬝ᵥ (B *ᵥ ξ_pos) := by
      rw [star_dotProduct, star_mulVec, star_star, ← dotProduct_mulVec, hB.eq]
    rw [← h1, hB_ξ0, dotProduct_zero, star_zero]
  have htot : star ξ ⬝ᵥ (B *ᵥ ξ) =
      star ζ ⬝ᵥ ((((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ supportCompressMat M₀)ᴴ * B *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ supportCompressMat M₀)) *ᵥ ζ) := by
    rw [hξ_split, Matrix.mulVec_add, hB_ξ0, add_zero, star_add, add_dotProduct, hcross, add_zero,
      hξ_pos_eq, star_mulVec, ← dotProduct_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
  rw [htot]
  exact hcomp_q ζ

/-- **Proposition 4.5 (`\label{thm:productreal}`, `duality.tex` lines 1105–1130)**: every operator
system `C` on `V` admitting a dual `D` on `W` embeds via a unital complete order embedding into an
`ℓ^∞`-product of matrix algebras `lp (fun i : I ↦ HerMat (m i)) ⊤` that is continuous from
`WeakBilin hCD.pairing` to the product topology. -/
theorem exists_weak_continuous_ellInfty_matrix_realization
    {C : OperatorSystem V} {D : OperatorSystem W}
    (hCD : OperatorSystemDuality C D) :
    ∃ (I : Type v) (m : I → ℕ) (ρ : V →ₗ[ℝ] lp (fun i : I ↦ HerMat (m i)) ⊤),
      C.IsUnital (ellInftyHerMatOperatorSystem m) ρ ∧
      C.IsCompleteOrderEmbedding (ellInftyHerMatOperatorSystem m) ρ ∧
      ∀ i : I, Continuous
        (fun v : WeakBilin hCD.pairing ↦ ρ ((toWeakBilin hCD.pairing).symm v) i) := by
  let I := Σ k : ℕ, {d : HerSpace k W // d ∈ D.cone k ∧ d ≠ 0}
  let m : I → ℕ := fun i ↦
    Fintype.card (supportEigenIdx (dualElemToHerMat hCD.pairing i.1 i.2.1 C.unit))
  let φ : ∀ i : I, V →ₗ[ℝ] HerMat (m i) := fun i ↦
    (conjHerMatLinear
      (supportCompressMat (dualElemToHerMat hCD.pairing i.1 i.2.1 C.unit))).comp
      (dualElemToHerMat hCD.pairing i.1 i.2.1)
  have hφ_unital : ∀ i : I, C.IsUnital (herMatOperatorSystem (m i)) (φ i) := fun i ↦
    conjHerMat_supportCompressMat_self _
  have hφ_cp : ∀ i : I, C.IsCompletelyPositive (herMatOperatorSystem (m i)) (φ i) := by
    intro i n
    rintro _ ⟨a, ha, rfl⟩
    have hcomp_eq : ampMap n (φ i) a =
        ampMap n (conjHerMatLinear
          (supportCompressMat (dualElemToHerMat hCD.pairing i.1 i.2.1 C.unit)))
          (ampMap n (dualElemToHerMat hCD.pairing i.1 i.2.1) a) := by
      clear ha
      induction a using TensorProduct.inductionOn with
      | tmul A v => rfl
      | add a₁ a₂ ha₁ ha₂ => simp only [map_add, ha₁, ha₂]
    have hψ_mem : ampMap n (dualElemToHerMat hCD.pairing i.1 i.2.1) a ∈
        (herMatOperatorSystem i.1).cone n :=
      dualElemToHerMat_isCompletelyPositive hCD i.2.2.1 n ⟨a, ha, rfl⟩
    change (kronToMatrix n (m i) (ampMap n (φ i) a)).PosSemidef
    rw [hcomp_eq, kronToMatrix_ampMap_conjHerMatLinear]
    exact hψ_mem.conjTranspose_mul_mul_same _
  have hφ_norm : ∀ i : I, ∀ v : V, ‖φ i v‖ ≤ C.orderUnitNorm v := fun i v ↦ by
    rw [← herMatOperatorSystem_orderUnitNorm]
    exact OperatorSystem.orderUnitNorm_map_le (hφ_unital i) (hφ_cp i 1) v
  let ρ : V →ₗ[ℝ] lp (fun i : I ↦ HerMat (m i)) ⊤ :=
    { toFun := fun v ↦
        ⟨fun i ↦ φ i v, memℓp_infty ⟨C.orderUnitNorm v, by
          rintro _ ⟨i, rfl⟩
          exact hφ_norm i v⟩⟩
      map_add' := fun u v ↦ lp.ext <| funext fun i ↦ map_add (φ i) u v
      map_smul' := fun r v ↦ lp.ext <| funext fun i ↦ map_smul (φ i) r v }
  have hunital : C.IsUnital (ellInftyHerMatOperatorSystem m) ρ :=
    lp.ext <| funext fun i ↦ hφ_unital i
  have horder : ∀ n : ℕ,
      ((ellInftyHerMatOperatorSystem m).cone n).comap (ampMap n ρ) = C.cone n := by
    intro n
    ext a
    simp only [PointedCone.mem_comap]
    refine ⟨fun ha ↦ ?_, fun ha i ↦ ?_⟩
    · rw [(hCD.levelwise_conic n).2]
      intro d hd
      by_cases hd0 : d = 0
      · subst hd0; simp
      · let i : I := ⟨n, ⟨d, hd, hd0⟩⟩
        let M₀ := dualElemToHerMat hCD.pairing n d C.unit
        have hM₀_psd : (M₀ : Matrix (Fin n) (Fin n) ℂ).PosSemidef := by
          have hm := dualElemToHerMat_isCompletelyPositive hCD hd 1
            ⟨herUnit 1 C.unit, by rw [← C.aous_unit, ← C.aous_cone]; exact (C.aous 1).unit_mem, rfl⟩
          change (kronToMatrix 1 n (ampMap 1 (dualElemToHerMat hCD.pairing n d)
            (herUnit 1 C.unit))).PosSemidef at hm
          rw [herUnit_def, ampMap_tmul, kronToMatrix_tmul, selfAdjoint.val_one] at hm
          have hsub := hm.conjTranspose_mul_mul_same
            (Matrix.of fun (pq : Fin 1 × Fin n) (j : Fin n) ↦ if pq.2 = j then (1 : ℂ) else 0)
          convert hsub using 1
          ext r s
          simp [M₀, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
        obtain ⟨R, _, hRadd, hRsub⟩ := (C.aous n).exists_pos_smul_unit_add_sub_mem a
        rw [C.aous_cone n, C.aous_unit n] at hRadd hRsub
        have hdom_add : (R • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (M₀ : Matrix (Fin n) (Fin n) ℂ)) +
            kronToMatrix n n (ampMap n (dualElemToHerMat hCD.pairing n d) a)).PosSemidef := by
          have hm := dualElemToHerMat_isCompletelyPositive hCD hd n ⟨_, hRadd, rfl⟩
          change (kronToMatrix n n (ampMap n (dualElemToHerMat hCD.pairing n d)
            (R • herUnit n C.unit + a))).PosSemidef at hm
          rwa [map_add, map_smul, herUnit_def, ampMap_tmul, map_add, map_smul, kronToMatrix_tmul,
            selfAdjoint.val_one] at hm
        have hdom_sub : (R • ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (M₀ : Matrix (Fin n) (Fin n) ℂ)) -
            kronToMatrix n n (ampMap n (dualElemToHerMat hCD.pairing n d) a)).PosSemidef := by
          have hm := dualElemToHerMat_isCompletelyPositive hCD hd n ⟨_, hRsub, rfl⟩
          change (kronToMatrix n n (ampMap n (dualElemToHerMat hCD.pairing n d)
            (R • herUnit n C.unit - a))).PosSemidef at hm
          rwa [map_sub, map_smul, herUnit_def, ampMap_tmul, map_sub, map_smul, kronToMatrix_tmul,
            selfAdjoint.val_one] at hm
        have hai := ha i
        change (kronToMatrix n (m i) (ampMap n (lpHerMatEval m i) (ampMap n ρ a))).PosSemidef at hai
        have heq_amp : ampMap n (lpHerMatEval m i) (ampMap n ρ a) =
            ampMap n (conjHerMatLinear (supportCompressMat M₀))
              (ampMap n (dualElemToHerMat hCD.pairing n d) a) := by
          clear ha hai hRadd hRsub hdom_add hdom_sub
          induction a using TensorProduct.inductionOn with
          | tmul A v => rfl
          | add a₁ a₂ ha₁ ha₂ => simp only [map_add, ha₁, ha₂]
        rw [heq_amp, kronToMatrix_ampMap_conjHerMatLinear] at hai
        have hB_psd := posSemidef_of_conjHerMat_supportCompressMat
          (kronToMatrix_isHermitian n n _) hM₀_psd hdom_add hdom_sub hai
        have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB_psd).2
          (fun pq : Fin n × Fin n ↦ (1 : Matrix (Fin n) (Fin n) ℂ) pq.1 pq.2)
        have hre := quadForm_kronToMatrix_ampMap_dualElemToHerMat hCD.pairing n n d a 1
        have hconj1 : conjHerSpace V (1 : Matrix (Fin n) (Fin n) ℂ) a = a := by
          clear ha hai hRadd hRsub hdom_add hdom_sub hB_psd hquad hre heq_amp
          induction a using TensorProduct.inductionOn with
          | tmul A v =>
            rw [conjHerSpace_tmul]
            congr 1
            apply Subtype.ext
            simp [coe_conjHerMat]
          | add a₁ a₂ ha₁ ha₂ => simp only [map_add, ha₁, ha₂]
        rw [hconj1] at hre
        have hnonneg : 0 ≤
            (star (fun pq : Fin n × Fin n ↦ (1 : Matrix (Fin n) (Fin n) ℂ) pq.1 pq.2) ⬝ᵥ
              (kronToMatrix n n (ampMap n (dualElemToHerMat hCD.pairing n d) a) *ᵥ
                (fun pq : Fin n × Fin n ↦ (1 : Matrix (Fin n) (Fin n) ℂ) pq.1 pq.2))).re :=
          (Complex.nonneg_iff.mp hquad).1
        rwa [hre] at hnonneg
    · have heq_amp : ampMap n (lpHerMatEval m i) (ampMap n ρ a) = ampMap n (φ i) a := by
        clear ha
        induction a using TensorProduct.inductionOn with
        | tmul A v => rfl
        | add a₁ a₂ ha₁ ha₂ => simp only [map_add, ha₁, ha₂]
      change ampMap n (lpHerMatEval m i) (ampMap n ρ a) ∈ (herMatOperatorSystem (m i)).cone n
      rw [heq_amp]
      exact hφ_cp i n ⟨a, ha, rfl⟩
  have hinj : Function.Injective ρ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hpos : herSpaceOneEquiv V v ∈ C.cone 1 := by
      rw [← horder 1, PointedCone.mem_comap, herSpaceOneEquiv_apply, ampMap_tmul, hv,
        TensorProduct.tmul_zero]
      exact ((ellInftyHerMatOperatorSystem m).cone 1).zero_mem
    have hneg : -(herSpaceOneEquiv V v) ∈ C.cone 1 := by
      rw [← horder 1, PointedCone.mem_comap, ← map_neg, herSpaceOneEquiv_apply,
        ampMap_tmul, map_neg, hv, neg_zero, TensorProduct.tmul_zero]
      exact ((ellInftyHerMatOperatorSystem m).cone 1).zero_mem
    rw [← C.aous_cone 1] at hpos hneg
    have h0 := (C.aous 1).salient _ hpos hneg
    rw [← map_zero (herSpaceOneEquiv V)] at h0
    exact (herSpaceOneEquiv V).injective h0
  refine ⟨I, m, ρ, hunital, ⟨hinj, horder⟩, fun i ↦ ?_⟩
  have : FiniteDimensional ℝ (HerMat i.1) := finiteDim_herMat i.1
  have : FiniteDimensional ℝ (HerMat (m i)) := finiteDim_herMat (m i)
  let L := conjHerMatLinear
    (supportCompressMat (dualElemToHerMat hCD.pairing i.1 i.2.1 C.unit))
  exact L.continuous_of_finiteDimensional.comp
    (dualElemToHerMat_weakContinuous hCD.pairing i.1 i.2.1)

end ChoiEffrosMatrixRealization

end Papers.arxiv_2608_16395
