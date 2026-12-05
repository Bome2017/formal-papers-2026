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

public import Papers.arxiv_2608_16395.ProductRealizations
public import Mathlib.Analysis.InnerProductSpace.Positive

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.InnerProductSpace.HilbertSum

/-!
# Operator System of Self-Adjoint Bounded Operators and Block-Diagonal Embeddings

Construction of the canonical operator system `boundedOperatorsOpSys H` on
`selfAdjoint (H →L[ℂ] H)` for a complex Hilbert space `H` (Section 2.2, lines 375–380) and the
unital complete order embedding of an `ℓ^∞`-product of finite-dimensional Hermitian matrix
algebras `lp (fun i : I ↦ HerMat (m i)) ⊤` into `selfAdjoint (BlockHilbert m →L[ℂ] BlockHilbert m)`
(used in Theorem 4.6, `duality.tex` lines 1135–1189).

## Main declarations

- `Papers.arxiv_2608_16395.boundedMatrixPosCone`: cone of positive operator matrices in
  `Matrix (Fin n) (Fin n) (H →L[ℂ] H)` characterized via finite operator quadratic forms.
- `Papers.arxiv_2608_16395.herSpaceToBoundedMatrix`: identification of
  `HerSpace n (selfAdjoint (H →L[ℂ] H))` with `Matrix (Fin n) (Fin n) (H →L[ℂ] H)`.
- `Papers.arxiv_2608_16395.boundedOperatorsOpSys`: canonical operator system structure on
  `selfAdjoint (H →L[ℂ] H)`.
- `Papers.arxiv_2608_16395.BlockHilbert`, `Papers.arxiv_2608_16395.blockDiagOp`,
  `Papers.arxiv_2608_16395.blockDiagLinear`: block-diagonal embedding of
  `lp (fun i : I ↦ HerMat (m i)) ⊤` into `selfAdjoint (BlockHilbert m →L[ℂ] BlockHilbert m)`.

## Source correspondence

- `duality.tex`, Section 2.2 (lines 375–380) and Section 4.3
  (lines 1147–1189).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Filter Function Matrix Set TensorProduct Topology
open scoped ENNReal InnerProduct InnerProductSpace Kronecker MatrixOrder NNReal lp

namespace Papers.arxiv_2608_16395

section BoundedOperatorSystem

open scoped ComplexOrder

/-- Cone of positive operator matrices `M : Matrix (Fin n) (Fin n) (H →L[ℂ] H)` defined via
positivity of all finite operator quadratic forms `∑_{i,j} ξ_i^* M_{ij} ξ_j ≥ 0`. -/
def boundedMatrixPosCone (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (n : ℕ) :
    PointedCone ℝ (Matrix (Fin n) (Fin n) (H →L[ℂ] H)) where
  carrier := {M | ∀ ξ : Fin n → (H →L[ℂ] H),
    (∑ i : Fin n, ∑ j : Fin n, ContinuousLinearMap.adjoint (ξ i) * M i j * ξ j).IsPositive}
  zero_mem' ξ := by simp
  add_mem' {M₁ M₂} h₁ h₂ ξ := by
    have heq :
        (∑ i : Fin n, ∑ j : Fin n, ContinuousLinearMap.adjoint (ξ i) * (M₁ + M₂) i j * ξ j) =
        (∑ i : Fin n, ∑ j : Fin n, ContinuousLinearMap.adjoint (ξ i) * M₁ i j * ξ j) +
        (∑ i : Fin n, ∑ j : Fin n, ContinuousLinearMap.adjoint (ξ i) * M₂ i j * ξ j) := by
      simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    rw [heq]
    exact (h₁ ξ).add (h₂ ξ)
  smul_mem' c {M} hM ξ := by
    have heq :
        (∑ i : Fin n, ∑ j : Fin n, ContinuousLinearMap.adjoint (ξ i) * ((c : ℝ) • M) i j * ξ j) =
        ((c : ℝ) : ℂ) •
          (∑ i : Fin n, ∑ j : Fin n, ContinuousLinearMap.adjoint (ξ i) * M i j * ξ j) := by
      simp only [Matrix.smul_apply, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact (IsScalarTower.algebraMap_smul ℂ (c : ℝ)
        (ContinuousLinearMap.adjoint (ξ i) * M i j * ξ j)).symm
    have hc_complex : (0 : ℂ) ≤ ((c : ℝ) : ℂ) := by
      rw [Complex.nonneg_iff]
      exact ⟨by simpa using c.2, by simp⟩
    change (∑ i : Fin n, ∑ j : Fin n,
      ContinuousLinearMap.adjoint (ξ i) * ((c : ℝ) • M) i j * ξ j).IsPositive
    rw [heq]
    exact (hM ξ).smul_of_nonneg hc_complex

@[simp] private theorem mem_boundedMatrixPosCone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) (H →L[ℂ] H)) :
    M ∈ boundedMatrixPosCone H n ↔
      ∀ ξ : Fin n → (H →L[ℂ] H),
        (∑ i : Fin n, ∑ j : Fin n, ContinuousLinearMap.adjoint (ξ i) * M i j * ξ j).IsPositive :=
  ⟨fun h ↦ h, fun h ↦ h⟩

private theorem eq_zero_of_inner_self_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) (hT : ∀ h : H, ⟪h, T h⟫_ℂ = 0) :
    T = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [zero_apply, inner_zero_right]
  have hp1 := hT (y + x)
  have hp2 := hT (y - x)
  have hp3 := hT (y + Complex.I • x)
  have hp4 := hT (y - Complex.I • x)
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, hT y, hT x, Complex.conj_I,
    zero_add, add_zero, zero_sub, sub_zero, mul_zero, neg_mul] at hp1 hp2 hp3 hp4
  have hp3' : -Complex.I * ⟪x, T y⟫_ℂ + Complex.I * ⟪y, T x⟫_ℂ = 0 := by
    simpa [neg_mul] using hp3
  have hp4' : Complex.I * ⟪x, T y⟫_ℂ - Complex.I * ⟪y, T x⟫_ℂ = 0 := by
    simpa [neg_mul] using hp4
  have hpol : (4 : ℂ) * ⟪y, T x⟫_ℂ = 0 := by
    calc (4 : ℂ) * ⟪y, T x⟫_ℂ
        = (2 - 2 * Complex.I ^ 2) * ⟪y, T x⟫_ℂ := by simp only [Complex.I_sq]; ring
      _ = (⟪x, T y⟫_ℂ + ⟪y, T x⟫_ℂ) - (-⟪x, T y⟫_ℂ - ⟪y, T x⟫_ℂ) -
            Complex.I * (-Complex.I * ⟪x, T y⟫_ℂ + Complex.I * ⟪y, T x⟫_ℂ) +
            Complex.I * (Complex.I * ⟪x, T y⟫_ℂ - Complex.I * ⟪y, T x⟫_ℂ) := by
          ring_nf
          simp only [Complex.I_sq]
          ring
      _ = 0 := by rw [hp1, hp2, hp3', hp4']; ring
  exact (mul_eq_zero.mp hpol).resolve_left (by norm_num)

private theorem boundedMatrixPosCone_salient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (n : ℕ)
    {M : Matrix (Fin n) (Fin n) (H →L[ℂ] H)}
    (hM : M ∈ boundedMatrixPosCone H n) (hneg : -M ∈ boundedMatrixPosCone H n) :
    M = 0 := by
  classical
  have hquad0 : ∀ (ξ : Fin n → (H →L[ℂ] H)) (h : H),
      ⟪h, (∑ i : Fin n, ∑ j : Fin n,
        ContinuousLinearMap.adjoint (ξ i) * M i j * ξ j) h⟫_ℂ = 0 := by
    intro ξ h
    have h1 := ((ContinuousLinearMap.isPositive_iff_complex _).mp
      ((mem_boundedMatrixPosCone n M).mp hM ξ) h).1
    have h2 := ((ContinuousLinearMap.isPositive_iff_complex _).mp
      ((mem_boundedMatrixPosCone n M).mp hM ξ) h).2
    have h3 := ((ContinuousLinearMap.isPositive_iff_complex _).mp
      ((mem_boundedMatrixPosCone n (-M)).mp hneg ξ) h).2
    have hneg_eq :
        RCLike.re ⟪(∑ i : Fin n, ∑ j : Fin n,
          ContinuousLinearMap.adjoint (ξ i) * (-M) i j * ξ j) h, h⟫_ℂ =
        -RCLike.re ⟪(∑ i : Fin n, ∑ j : Fin n,
          ContinuousLinearMap.adjoint (ξ i) * M i j * ξ j) h, h⟫_ℂ := by
      simp [Matrix.neg_apply, sum_apply, mul_apply_eq_comp, inner_neg_left]
    rw [hneg_eq] at h3
    have hre0 : RCLike.re ⟪(∑ i : Fin n, ∑ j : Fin n,
        ContinuousLinearMap.adjoint (ξ i) * M i j * ξ j) h, h⟫_ℂ = 0 := by linarith
    rw [hre0, Complex.ofReal_zero] at h1
    rw [← inner_conj_symm, h1.symm, map_zero]
  have hdiag0 : ∀ (i : Fin n) (h : H), ⟪h, M i i h⟫_ℂ = 0 := by
    intro i h
    have hq := hquad0 (Pi.single i 1) h
    simp only [Pi.single_apply, apply_ite ContinuousLinearMap.adjoint, map_zero,
      ContinuousLinearMap.adjoint_one, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hq
    exact hq
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij
    exact eq_zero_of_inner_self_eq_zero (M i i) (hdiag0 i)
  · have hsum_ij : ∀ (c : ℂ) (h : H),
        ⟪h, (c • M i j + star c • M j i) h⟫_ℂ = 0 := fun c h ↦ by
      let ξ : Fin n → (H →L[ℂ] H) := Pi.single i 1 + Pi.single j (c • (1 : H →L[ℂ] H))
      have hq := hquad0 ξ h
      have hpair :
          ∑ p : Fin n, ∑ q : Fin n, ContinuousLinearMap.adjoint (ξ p) * M p q * ξ q =
          M i i + c • M i j + star c • M j i + (star c * c) • M j j := by
        simp only [ξ, Pi.add_apply, Pi.single_apply, map_add, apply_ite ContinuousLinearMap.adjoint,
          map_zero, ContinuousLinearMap.adjoint_one, map_smulₛₗ, Complex.star_def, add_mul,
          mul_add, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, smul_mul_assoc,
          mul_smul_comm]
        simp_rw [smul_add, smul_ite, smul_zero]
        ext z
        simp only [add_apply, sum_apply, apply_ite (fun T : H →L[ℂ] H ↦ T z), zero_apply,
          smul_apply, smul_smul]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        abel_nf
        congr 3
        rw [mul_comm]
      rw [hpair] at hq
      simp only [add_apply, smul_apply, inner_add_right,
        inner_smul_right, hdiag0 i h, hdiag0 j h, mul_zero, zero_add, add_zero] at hq
      simpa [add_apply, smul_apply, inner_add_right, inner_smul_right] using hq
    have hdiag_ij : ∀ h : H, ⟪h, M i j h⟫_ℂ = 0 := fun h ↦ by
      have ha := hsum_ij 1 h
      have hb := hsum_ij Complex.I h
      simp only [one_smul, star_one, Complex.star_def, Complex.conj_I, neg_smul] at ha hb
      have ha' : ⟪h, M i j h⟫_ℂ + ⟪h, M j i h⟫_ℂ = 0 := by
        simpa [add_apply, inner_add_right] using ha
      have hb' : Complex.I * ⟪h, M i j h⟫_ℂ - Complex.I * ⟪h, M j i h⟫_ℂ = 0 := by
        rw [sub_eq_add_neg]
        simpa [add_apply, neg_apply, smul_apply, inner_add_right, inner_neg_right,
          inner_smul_right, smul_eq_mul] using hb
      have hcomb : Complex.I * (⟪h, M i j h⟫_ℂ + ⟪h, M j i h⟫_ℂ) +
          (Complex.I * ⟪h, M i j h⟫_ℂ - Complex.I * ⟪h, M j i h⟫_ℂ) = 0 := by
        rw [ha', hb']; simp
      have h2I : (2 * Complex.I) * ⟪h, M i j h⟫_ℂ = 0 := by
        linear_combination hcomb
      exact (mul_eq_zero.mp h2I).resolve_left (by norm_num [Complex.I_ne_zero])
    exact eq_zero_of_inner_self_eq_zero (M i j) hdiag_ij

/-- Identification of `Her_n(B(H)_sa)` with operator matrices in
`Matrix (Fin n) (Fin n) (H →L[ℂ] H)`. -/
def herSpaceToBoundedMatrix (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (n : ℕ) :
    HerSpace n (selfAdjoint (H →L[ℂ] H)) →ₗ[ℝ] Matrix (Fin n) (Fin n) (H →L[ℂ] H) :=
  TensorProduct.lift
    { toFun := fun A ↦
        { toFun := fun T ↦
            Matrix.of fun i j ↦ ((A : Matrix (Fin n) (Fin n) ℂ) i j) • (T : H →L[ℂ] H)
          map_add' := fun T₁ T₂ ↦ by
            ext i j x
            simp [smul_add]
          map_smul' := fun r T ↦ by
            ext i j x
            simp only [selfAdjoint.val_smul, Matrix.of_apply, smul_apply]
            exact smul_comm _ _ _ }
      map_add' := fun A₁ A₂ ↦ LinearMap.ext fun T ↦ by
        ext i j x
        simp [add_smul]
      map_smul' := fun r A ↦ LinearMap.ext fun T ↦ by
        ext i j x
        simp [selfAdjoint.val_smul, smul_apply, Complex.real_smul, mul_smul] }

@[simp] theorem herSpaceToBoundedMatrix_tmul_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (n : ℕ) (A : HerMat n)
    (T : selfAdjoint (H →L[ℂ] H)) (i j : Fin n) :
    herSpaceToBoundedMatrix H n (A ⊗ₜ[ℝ] T) i j =
      ((A : Matrix (Fin n) (Fin n) ℂ) i j) • (T : H →L[ℂ] H) := rfl

private theorem herSpaceToBoundedMatrix_unit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (n : ℕ) :
    herSpaceToBoundedMatrix H n (herUnit n (1 : selfAdjoint (H →L[ℂ] H))) = 1 := by
  ext i j x
  simp only [herUnit_def, herSpaceToBoundedMatrix_tmul_apply, Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij]

private theorem herSpaceToBoundedMatrix_adjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (n : ℕ)
    (a : HerSpace n (selfAdjoint (H →L[ℂ] H))) (i j : Fin n) :
    ContinuousLinearMap.adjoint (herSpaceToBoundedMatrix H n a i j) =
      herSpaceToBoundedMatrix H n a j i := by
  induction a using TensorProduct.inductionOn with
  | tmul A T =>
    simp only [herSpaceToBoundedMatrix_tmul_apply, map_smulₛₗ]
    have hA : starRingEnd ℂ ((A : Matrix (Fin n) (Fin n) ℂ) i j) =
        (A : Matrix (Fin n) (Fin n) ℂ) j i :=
      congrFun (congrFun A.2 j) i
    have hT : ContinuousLinearMap.adjoint (T : H →L[ℂ] H) = (T : H →L[ℂ] H) := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact T.2.star_eq
    rw [hA, hT]
  | add a₁ a₂ ha₁ ha₂ =>
    simp only [map_add, Matrix.add_apply, ha₁, ha₂]

private theorem herSpaceToBoundedMatrix_injective {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (n : ℕ) :
    Function.Injective (herSpaceToBoundedMatrix H n) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have : FiniteDimensional ℝ (HerMat n) := finiteDim_herMat n
  let b := Module.finBasis ℝ (HerMat n)
  let r := Module.finrank ℝ (HerMat n)
  let bDual : Fin r → HerMat n := fun k ↦ functionalToHerMat n (b.coord k)
  have hortho : ∀ k l : Fin r,
      ∑ i : Fin n, ∑ j : Fin n,
        (transposeHerMat (bDual k) : Matrix (Fin n) (Fin n) ℂ) i j *
          (b l : Matrix (Fin n) (Fin n) ℂ) i j =
      if k = l then (1 : ℂ) else 0 := fun k l ↦ by
    have h1 : herTracePairing n (bDual k) (b l) = if k = l then 1 else 0 := by
      rw [herTracePairing_symm, herTracePairing_functionalToHerMat, Module.Basis.coord_apply,
        Module.Basis.repr_self]
      by_cases hkl : k = l
      · subst hkl; simp
      · simp [hkl]
    have htr_eq : (∑ i : Fin n, ∑ j : Fin n,
        (transposeHerMat (bDual k) : Matrix (Fin n) (Fin n) ℂ) i j *
          (b l : Matrix (Fin n) (Fin n) ℂ) i j) =
        Matrix.trace
          ((bDual k : Matrix (Fin n) (Fin n) ℂ) * (b l : Matrix (Fin n) (Fin n) ℂ)) := by
      rw [Finset.sum_comm]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, coe_transposeHerMat,
        Matrix.transpose_apply]
    have him : (Matrix.trace
        ((bDual k : Matrix (Fin n) (Fin n) ℂ) * (b l : Matrix (Fin n) (Fin n) ℂ))).im = 0 := by
      rw [← Complex.conj_eq_iff_im, ← RCLike.star_def, ← Matrix.trace_conjTranspose,
        Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
        (bDual k).2, (b l).2, Matrix.trace_mul_comm]
    rw [htr_eq]
    have hre : (Matrix.trace
        ((bDual k : Matrix (Fin n) (Fin n) ℂ) * (b l : Matrix (Fin n) (Fin n) ℂ))).re =
        if k = l then 1 else 0 := h1
    apply Complex.ext
    · rw [hre]
      by_cases hkl : k = l <;> simp [hkl]
    · rw [him]
      by_cases hkl : k = l <;> simp [hkl]
  let coeff : Fin r → HerSpace n (selfAdjoint (H →L[ℂ] H)) →ₗ[ℝ] selfAdjoint (H →L[ℂ] H) :=
    fun k ↦ TensorProduct.lift
      { toFun := fun A ↦ b.coord k A • LinearMap.id
        map_add' := fun A₁ A₂ ↦ LinearMap.ext fun T ↦ by simp [map_add, add_smul]
        map_smul' := fun c A ↦ LinearMap.ext fun T ↦ by simp [map_smul, smul_smul] }
  have hdecomp : ∀ z : HerSpace n (selfAdjoint (H →L[ℂ] H)), z = ∑ l : Fin r, b l ⊗ₜ[ℝ] coeff l z :=
    fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul A T =>
        have hA : A = ∑ l : Fin r, b.repr A l • b l := (b.sum_repr A).symm
        conv_lhs => rw [hA, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [coeff, TensorProduct.smul_tmul]
      | add z₁ z₂ hz₁ hz₂ =>
        simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
        rw [← hz₁, ← hz₂]
  have hproj : ∀ k : Fin r,
      ∑ i : Fin n, ∑ j : Fin n,
        ((transposeHerMat (bDual k) : Matrix (Fin n) (Fin n) ℂ) i j) •
          (herSpaceToBoundedMatrix H n a i j) =
      (coeff k a : H →L[ℂ] H) := fun k ↦ by
    conv_lhs => rw [hdecomp a]
    simp only [map_sum, Matrix.sum_apply, herSpaceToBoundedMatrix_tmul_apply, Finset.smul_sum,
      smul_smul]
    conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    rw [show (coeff k a : H →L[ℂ] H) =
      ∑ l : Fin r, if k = l then (coeff l a : H →L[ℂ] H) else 0 by simp]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hsum_eq :
        (∑ i : Fin n, ∑ j : Fin n, ((transposeHerMat (bDual k) : Matrix (Fin n) (Fin n) ℂ) i j *
          (b l : Matrix (Fin n) (Fin n) ℂ) i j) • (coeff l a : H →L[ℂ] H)) =
        (∑ i : Fin n, ∑ j : Fin n, (transposeHerMat (bDual k) : Matrix (Fin n) (Fin n) ℂ) i j *
          (b l : Matrix (Fin n) (Fin n) ℂ) i j) • (coeff l a : H →L[ℂ] H) := by
      ext z
      simp [sum_apply, Finset.sum_smul]
    rw [hsum_eq, hortho k l]
    split_ifs <;> simp
  rw [hdecomp a]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hck : (coeff k a : H →L[ℂ] H) = 0 := by
    rw [← hproj k, ha]
    simp
  have hck' : coeff k a = 0 := Subtype.ext hck
  rw [hck', TensorProduct.tmul_zero]

private theorem sum_four_swap {α β γ δ M : Type*} [AddCommMonoid M]
    (s₁ : Finset α) (s₂ : Finset β) (s₃ : Finset γ) (s₄ : Finset δ)
    (f : α → β → γ → δ → M) :
    ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, f a b c d =
    ∑ d ∈ s₄, ∑ c ∈ s₃, ∑ a ∈ s₁, ∑ b ∈ s₂, f a b c d := by
  conv_lhs =>
    arg 2; ext a
    arg 2; ext b
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext d
    arg 2; ext a
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext d
    rw [Finset.sum_comm]

/-- Canonical operator system structure on `selfAdjoint (H →L[ℂ] H)` for a complex Hilbert
space `H` (Section 2.2, lines 375–380). -/
def boundedOperatorsOpSys (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    OperatorSystem (selfAdjoint (H →L[ℂ] H)) where
  cone n := (boundedMatrixPosCone H n).comap (herSpaceToBoundedMatrix H n)
  unit := 1
  aous m :=
    { cone := (boundedMatrixPosCone H m).comap (herSpaceToBoundedMatrix H m)
      unit := herUnit m (1 : selfAdjoint (H →L[ℂ] H))
      unit_mem := by
        rw [PointedCone.mem_comap, herSpaceToBoundedMatrix_unit, mem_boundedMatrixPosCone]
        intro ξ
        have heq :
            (∑ i : Fin m, ∑ j : Fin m,
              ContinuousLinearMap.adjoint (ξ i) *
                (1 : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) i j * ξ j) =
            ∑ i : Fin m, ContinuousLinearMap.adjoint (ξ i) * ξ i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Matrix.one_apply]
        rw [heq]
        exact ContinuousLinearMap.isPositive_sum _ fun i _ ↦
          ContinuousLinearMap.isPositive_adjoint_comp_self (ξ i)
      salient := fun a ha hneg ↦ by
        have hM : herSpaceToBoundedMatrix H m a ∈ boundedMatrixPosCone H m :=
          PointedCone.mem_comap.mp ha
        have hnegM : -(herSpaceToBoundedMatrix H m a) ∈ boundedMatrixPosCone H m := by
          rw [← map_neg]
          exact PointedCone.mem_comap.mp hneg
        exact herSpaceToBoundedMatrix_injective (H := H) m
          ((boundedMatrixPosCone_salient m hM hnegM).trans (map_zero _).symm)
      orderUnit := fun a ↦ by
        let M := herSpaceToBoundedMatrix H m a
        let R : ℝ := (∑ i : Fin m, ∑ j : Fin m, ‖M i j‖) + 1
        refine ⟨R, by positivity, ?_⟩
        rw [PointedCone.mem_comap, map_add, map_smul, herSpaceToBoundedMatrix_unit,
          mem_boundedMatrixPosCone]
        intro ξ
        rw [ContinuousLinearMap.isPositive_iff_complex]
        intro h
        let v : Fin m → H := fun i ↦ ξ i h
        have hmat : ∀ i j : Fin m,
            ((R • (1 : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) +
              herSpaceToBoundedMatrix H m a) i j) =
            (if i = j then R • (1 : H →L[ℂ] H) else 0) +
              herSpaceToBoundedMatrix H m a i j := fun i j ↦ by
          simp [Matrix.one_apply]
        have hsplit :
            ⟪h, (∑ i : Fin m, ∑ j : Fin m,
              ContinuousLinearMap.adjoint (ξ i) *
                ((R • (1 : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) +
                  herSpaceToBoundedMatrix H m a) i j) * ξ j) h⟫_ℂ =
            ((R * ∑ i : Fin m, ‖v i‖ ^ 2 : ℝ) : ℂ) +
              ∑ i : Fin m, ∑ j : Fin m, ⟪v i, herSpaceToBoundedMatrix H m a i j (v j)⟫_ℂ := by
          simp_rw [hmat, mul_add, add_mul, Finset.sum_add_distrib, add_apply, inner_add_right]
          congr 1
          · have hdiag_sum :
                (∑ i : Fin m, ∑ j : Fin m,
                  ContinuousLinearMap.adjoint (ξ i) *
                    (if i = j then R • (1 : H →L[ℂ] H) else 0) * ξ j) =
                (R : ℂ) • ∑ i : Fin m, ContinuousLinearMap.adjoint (ξ i) * ξ i := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
            rw [hdiag_sum, smul_apply, sum_apply, inner_smul_right, inner_sum,
              Complex.ofReal_mul, Complex.ofReal_sum]
            congr 2
            ext i
            rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right,
              inner_self_eq_norm_sq_to_K]
            simp [v]
          · simp [sum_apply, mul_apply_eq_comp, inner_sum,
              ContinuousLinearMap.adjoint_inner_right, v]
        have hsymm_T : ⟪(∑ i : Fin m, ∑ j : Fin m,
              ContinuousLinearMap.adjoint (ξ i) *
                ((R • (1 : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) +
                  herSpaceToBoundedMatrix H m a) i j) * ξ j) h, h⟫_ℂ =
            starRingEnd ℂ ⟪h, (∑ i : Fin m, ∑ j : Fin m,
              ContinuousLinearMap.adjoint (ξ i) *
                ((R • (1 : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) +
                  herSpaceToBoundedMatrix H m a) i j) * ξ j) h⟫_ℂ :=
          (inner_conj_symm _ _).symm
        rw [hsymm_T, hsplit]
        have him_M : (∑ i : Fin m, ∑ j : Fin m,
            ⟪v i, herSpaceToBoundedMatrix H m a i j (v j)⟫_ℂ).im = 0 := by
          rw [← Complex.conj_eq_iff_im, ← RCLike.star_def, star_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [star_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [RCLike.star_def, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
            herSpaceToBoundedMatrix_adjoint m a j i]
        have hre_M : |(∑ i : Fin m, ∑ j : Fin m, ⟪v i, M i j (v j)⟫_ℂ).re| ≤
            R * ∑ i : Fin m, ‖v i‖ ^ 2 := by
          calc |(∑ i : Fin m, ∑ j : Fin m, ⟪v i, M i j (v j)⟫_ℂ).re|
              ≤ ‖∑ i : Fin m, ∑ j : Fin m, ⟪v i, M i j (v j)⟫_ℂ‖ := Complex.abs_re_le_norm _
            _ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖⟪v i, M i j (v j)⟫_ℂ‖ :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
            _ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖M i j‖ * (∑ k : Fin m, ‖v k‖ ^ 2) := by
                refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
                have h1 : ‖⟪v i, M i j (v j)⟫_ℂ‖ ≤ ‖M i j‖ * (‖v i‖ * ‖v j‖) := by
                  calc ‖⟪v i, M i j (v j)⟫_ℂ‖ ≤ ‖v i‖ * ‖M i j (v j)‖ := norm_inner_le_norm _ _
                    _ ≤ ‖v i‖ * (‖M i j‖ * ‖v j‖) :=
                        mul_le_mul_of_nonneg_left ((M i j).le_opNorm _) (norm_nonneg _)
                    _ = ‖M i j‖ * (‖v i‖ * ‖v j‖) := by ring
                have h2 : ‖v i‖ * ‖v j‖ ≤ ∑ k : Fin m, ‖v k‖ ^ 2 := by
                  have hsq := two_mul_le_add_sq ‖v i‖ ‖v j‖
                  have hi : ‖v i‖ ^ 2 ≤ ∑ k : Fin m, ‖v k‖ ^ 2 :=
                    Finset.single_le_sum (f := fun k : Fin m ↦ ‖v k‖ ^ 2)
                      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
                  have hj : ‖v j‖ ^ 2 ≤ ∑ k : Fin m, ‖v k‖ ^ 2 :=
                    Finset.single_le_sum (f := fun k : Fin m ↦ ‖v k‖ ^ 2)
                      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
                  linarith
                exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
            _ = (∑ i : Fin m, ∑ j : Fin m, ‖M i j‖) * ∑ k : Fin m, ‖v k‖ ^ 2 := by
                simp_rw [← Finset.sum_mul]
            _ ≤ R * ∑ k : Fin m, ‖v k‖ ^ 2 := by
                refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                dsimp [R]
                linarith
        refine ⟨?_, ?_⟩
        · rw [RCLike.re_to_complex]
          apply Complex.ext
          · rfl
          · simp only [Complex.ofReal_im, Complex.add_im, Complex.conj_im, neg_zero, zero_add,
              him_M]
        · simp only [RCLike.re_to_complex, Complex.add_re, Complex.conj_re, Complex.ofReal_re]
          have := (abs_le.mp hre_M).1
          change _ ≤ _ + (∑ i : Fin m, ∑ j : Fin m, ⟪v i, M i j (v j)⟫_ℂ).re
          linarith
      archimedean := fun a harch ↦ by
        rw [PointedCone.mem_comap, mem_boundedMatrixPosCone]
        intro ξ
        rw [ContinuousLinearMap.isPositive_iff_complex]
        intro h
        let v : Fin m → H := fun i ↦ ξ i h
        have him_M : (∑ i : Fin m, ∑ j : Fin m,
            ⟪v i, herSpaceToBoundedMatrix H m a i j (v j)⟫_ℂ).im = 0 := by
          rw [← Complex.conj_eq_iff_im, ← RCLike.star_def, star_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [star_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [RCLike.star_def, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
            herSpaceToBoundedMatrix_adjoint m a j i]
        have hinner_M :
            ⟪h, (∑ i : Fin m, ∑ j : Fin m,
              ContinuousLinearMap.adjoint (ξ i) *
                herSpaceToBoundedMatrix H m a i j * ξ j) h⟫_ℂ =
            ∑ i : Fin m, ∑ j : Fin m, ⟪v i, herSpaceToBoundedMatrix H m a i j (v j)⟫_ℂ := by
          simp [sum_apply, mul_apply_eq_comp, inner_sum, ContinuousLinearMap.adjoint_inner_right, v]
        have hsymm_M : ⟪(∑ i : Fin m, ∑ j : Fin m,
              ContinuousLinearMap.adjoint (ξ i) *
                herSpaceToBoundedMatrix H m a i j * ξ j) h, h⟫_ℂ =
            starRingEnd ℂ ⟪h, (∑ i : Fin m, ∑ j : Fin m,
              ContinuousLinearMap.adjoint (ξ i) *
                herSpaceToBoundedMatrix H m a i j * ξ j) h⟫_ℂ :=
          (inner_conj_symm _ _).symm
        rw [hsymm_M, hinner_M]
        refine ⟨?_, ?_⟩
        · rw [RCLike.re_to_complex]
          apply Complex.ext
          · rfl
          · simp only [Complex.ofReal_im, Complex.conj_im, him_M, neg_zero]
        · simp only [RCLike.re_to_complex, Complex.conj_re]
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          by_cases hv0 : ∑ i : Fin m, ‖v i‖ ^ 2 = 0
          · have hvi0 : ∀ i : Fin m, v i = 0 := fun i ↦ by
              have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hv0 i
                (Finset.mem_univ i)
              exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
            simp [hvi0, hε.le]
          · have hv_pos : 0 < ∑ i : Fin m, ‖v i‖ ^ 2 :=
              lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hv0)
            let δ : ℝ := ε / (∑ i : Fin m, ‖v i‖ ^ 2)
            have hδ : 0 < δ := div_pos hε hv_pos
            have hpos_δ : herSpaceToBoundedMatrix H m
                (δ • herUnit m (1 : selfAdjoint (H →L[ℂ] H)) + a) ∈
                boundedMatrixPosCone H m := PointedCone.mem_comap.mp (harch δ hδ)
            have hvec := ((ContinuousLinearMap.isPositive_iff_complex _).mp
              ((mem_boundedMatrixPosCone m _).mp hpos_δ ξ) h).2
            rw [RCLike.re_to_complex, ← Complex.conj_re, inner_conj_symm] at hvec
            rw [map_add, map_smul, herSpaceToBoundedMatrix_unit] at hvec
            have hmat : ∀ i j : Fin m,
                ((δ • (1 : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) +
                  herSpaceToBoundedMatrix H m a) i j) =
                (if i = j then δ • (1 : H →L[ℂ] H) else 0) +
                  herSpaceToBoundedMatrix H m a i j := fun i j ↦ by
              simp [Matrix.one_apply]
            have hsplit :
                (⟪h, (∑ i : Fin m, ∑ j : Fin m,
                  ContinuousLinearMap.adjoint (ξ i) *
                    ((δ • (1 : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) +
                      herSpaceToBoundedMatrix H m a) i j) * ξ j) h⟫_ℂ).re =
                δ * (∑ i : Fin m, ‖v i‖ ^ 2) +
                  (∑ i : Fin m, ∑ j : Fin m,
                    ⟪v i, herSpaceToBoundedMatrix H m a i j (v j)⟫_ℂ).re := by
              have hsum_eq :
                  (∑ i : Fin m, ∑ j : Fin m,
                    ContinuousLinearMap.adjoint (ξ i) *
                      ((δ • (1 : Matrix (Fin m) (Fin m) (H →L[ℂ] H)) +
                        herSpaceToBoundedMatrix H m a) i j) * ξ j) =
                  ((δ : ℂ) • ∑ i : Fin m, ContinuousLinearMap.adjoint (ξ i) * ξ i) +
                    (∑ i : Fin m, ∑ j : Fin m,
                      ContinuousLinearMap.adjoint (ξ i) *
                        herSpaceToBoundedMatrix H m a i j * ξ j) := by
                calc
                  _ = ∑ i : Fin m, ∑ j : Fin m,
                        (ContinuousLinearMap.adjoint (ξ i) *
                          (if i = j then δ • (1 : H →L[ℂ] H) else 0) * ξ j +
                         ContinuousLinearMap.adjoint (ξ i) *
                          herSpaceToBoundedMatrix H m a i j * ξ j) := by
                    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [hmat, mul_add, add_mul]
                  _ = (∑ i : Fin m, ∑ j : Fin m,
                        ContinuousLinearMap.adjoint (ξ i) *
                          (if i = j then δ • (1 : H →L[ℂ] H) else 0) * ξ j) +
                      (∑ i : Fin m, ∑ j : Fin m,
                        ContinuousLinearMap.adjoint (ξ i) *
                          herSpaceToBoundedMatrix H m a i j * ξ j) := by
                    simp only [Finset.sum_add_distrib]
                  _ = _ := by
                    congr 1
                    rw [Finset.smul_sum]
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
              rw [hsum_eq, add_apply, inner_add_right, Complex.add_re, smul_apply, sum_apply,
                inner_smul_right, inner_sum]
              congr 1
              · simp [Complex.mul_re, Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re,
                  mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right,
                  inner_self_eq_norm_sq_to_K, v]
              · simp [sum_apply, mul_apply_eq_comp, inner_sum,
                  ContinuousLinearMap.adjoint_inner_right, v]
            rw [hsplit] at hvec
            have hδmul : δ * (∑ i : Fin m, ‖v i‖ ^ 2) = ε := div_mul_cancel₀ ε hv0
            linarith }
  aous_cone _ := rfl
  aous_unit _ := rfl
  conj_mem {m n} x {a} ha := by
    have ha' := (mem_boundedMatrixPosCone m _).mp (PointedCone.mem_comap.mp ha)
    rw [PointedCone.mem_comap, mem_boundedMatrixPosCone]
    intro ξ
    let η : Fin m → (H →L[ℂ] H) := fun p ↦ ∑ i : Fin n, x p i • ξ i
    have hquad :
        ∑ i : Fin n, ∑ j : Fin n,
          ContinuousLinearMap.adjoint (ξ i) *
            (herSpaceToBoundedMatrix H n (conjHerSpace _ x a) i j) * ξ j =
        ∑ p : Fin m, ∑ q : Fin m,
          ContinuousLinearMap.adjoint (η p) * (herSpaceToBoundedMatrix H m a p q) * η q := by
      clear ha ha'
      induction a using TensorProduct.inductionOn with
      | tmul A T =>
        simp only [conjHerSpace_tmul, herSpaceToBoundedMatrix_tmul_apply, coe_conjHerMat,
          conjTranspose_apply, Matrix.mul_apply, η, map_sum, map_smulₛₗ, Finset.sum_smul,
          Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
          Finset.smul_sum, smul_smul]
        rw [sum_four_swap]
        conv_rhs =>
          arg 2; ext p
          arg 2; ext q
          rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        simp only [RCLike.star_def]
        ring
      | add a₁ a₂ ha₁ ha₂ =>
        simp only [map_add, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib, ha₁, ha₂]
    rw [hquad]
    exact ha' η

end BoundedOperatorSystem

section BlockDiagonalEmbedding

open scoped ComplexOrder Matrix.Norms.L2Operator

/-- Hilbert direct sum `⊕_{i : I} ℂ^{m(i)}` carrying block-diagonal matrix algebras. -/
@[ext]
structure BlockHilbert {I : Type*} (m : I → ℕ) where
  /-- Underlying `ℓ^2` sequence of vectors in `ℂ^{m(i)}`. -/
  toLp : lp (fun i : I ↦ EuclideanSpace ℂ (Fin (m i))) 2

namespace BlockHilbert

variable {I : Type*} {m : I → ℕ}

instance : Zero (BlockHilbert m) := ⟨⟨0⟩⟩
instance : Add (BlockHilbert m) := ⟨fun f g ↦ ⟨f.toLp + g.toLp⟩⟩
instance : Neg (BlockHilbert m) := ⟨fun f ↦ ⟨-f.toLp⟩⟩
instance : Sub (BlockHilbert m) := ⟨fun f g ↦ ⟨f.toLp - g.toLp⟩⟩
instance : SMul ℕ (BlockHilbert m) := ⟨fun n f ↦ ⟨n • f.toLp⟩⟩
instance : SMul ℤ (BlockHilbert m) := ⟨fun n f ↦ ⟨n • f.toLp⟩⟩
instance : SMul ℂ (BlockHilbert m) := ⟨fun c f ↦ ⟨c • f.toLp⟩⟩
instance : SMul ℝ (BlockHilbert m) := ⟨fun r f ↦ ⟨r • f.toLp⟩⟩

@[simp] theorem add_toLp (f g : BlockHilbert m) : (f + g).toLp = f.toLp + g.toLp := rfl
@[simp] theorem smul_real_toLp (r : ℝ) (f : BlockHilbert m) : (r • f).toLp = r • f.toLp := rfl
@[simp] theorem smul_complex_toLp (c : ℂ) (f : BlockHilbert m) : (c • f).toLp = c • f.toLp := rfl

instance : AddCommGroup (BlockHilbert m) where
  add_assoc _ _ _ := BlockHilbert.ext (add_assoc _ _ _)
  zero_add _ := BlockHilbert.ext (zero_add _)
  add_zero _ := BlockHilbert.ext (add_zero _)
  nsmul n a := n • a
  nsmul_zero _ := BlockHilbert.ext (zero_nsmul _)
  nsmul_succ _ _ := BlockHilbert.ext (succ_nsmul _ _)
  zsmul n a := n • a
  zsmul_zero' _ := BlockHilbert.ext (zero_zsmul _)
  zsmul_succ' n a := BlockHilbert.ext (SubNegMonoid.zsmul_succ' n a.toLp)
  zsmul_neg' n a := BlockHilbert.ext (SubNegMonoid.zsmul_neg' n a.toLp)
  neg_add_cancel _ := BlockHilbert.ext (neg_add_cancel _)
  add_comm _ _ := BlockHilbert.ext (add_comm _ _)
  sub_eq_add_neg _ _ := BlockHilbert.ext (sub_eq_add_neg _ _)

instance : Module ℂ (BlockHilbert m) where
  one_smul _ := BlockHilbert.ext (one_smul _ _)
  mul_smul _ _ _ := BlockHilbert.ext (mul_smul _ _ _)
  smul_zero _ := BlockHilbert.ext (smul_zero _)
  smul_add _ _ _ := BlockHilbert.ext (smul_add _ _ _)
  add_smul _ _ _ := BlockHilbert.ext (add_smul _ _ _)
  zero_smul _ := BlockHilbert.ext (zero_smul _ _)

/-- Inner product core on `BlockHilbert m` inherited from
`lp (fun i ↦ EuclideanSpace ℂ (Fin (m i))) 2`. -/
@[instance_reducible]
def innerCore : InnerProductSpace.Core ℂ (BlockHilbert m) where
  inner f g := ⟪f.toLp, g.toLp⟫_ℂ
  conj_inner_symm f g := InnerProductSpace.conj_inner_symm f.toLp g.toLp
  re_inner_nonneg _ := inner_self_nonneg
  definite _ h := BlockHilbert.ext (inner_self_eq_zero.mp h)
  add_left f g h := InnerProductSpace.add_left f.toLp g.toLp h.toLp
  smul_left f g c := InnerProductSpace.smul_left f.toLp g.toLp c

instance : NormedAddCommGroup (BlockHilbert m) :=
  innerCore.toNormedAddCommGroup

instance : InnerProductSpace ℂ (BlockHilbert m) :=
  InnerProductSpace.ofCore innerCore.toCore

/-- Isometric equivalence between `BlockHilbert m` and
`lp (fun i ↦ EuclideanSpace ℂ (Fin (m i))) 2`. -/
def toLpEquiv : BlockHilbert m ≃ₗᵢ[ℂ] lp (fun i : I ↦ EuclideanSpace ℂ (Fin (m i))) 2 where
  toFun := toLp
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    rfl

instance : CompleteSpace (BlockHilbert m) :=
  (completeSpace_congr (e := toLpEquiv.toEquiv) toLpEquiv.isometry.isUniformEmbedding).mpr
    inferInstance

end BlockHilbert

/-- Block-diagonal bounded operator on `BlockHilbert m` associated with an `ℓ^∞`-tuple of
Hermitian matrices. -/
def blockDiagOp {I : Type*} (m : I → ℕ) (x : lp (fun i : I ↦ HerMat (m i)) ⊤) :
    BlockHilbert m →L[ℂ] BlockHilbert m :=
  BlockHilbert.toLpEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp <|
    (lp.mapCLM 2
      (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i))
        (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ))
      (norm_nonneg x)
      (fun i ↦ by
        rw [Matrix.l2_opNorm_toEuclideanCLM]
        exact lp.norm_apply_le_norm (by simp) x i)).comp
    BlockHilbert.toLpEquiv.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem blockDiagOp_toLp_apply {I : Type*} (m : I → ℕ)
    (x : lp (fun i : I ↦ HerMat (m i)) ⊤) (f : BlockHilbert m) (i : I) :
    (blockDiagOp m x f).toLp i =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i))
        (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ) (f.toLp i) :=
  rfl

theorem blockDiagOp_isSelfAdjoint {I : Type*} (m : I → ℕ)
    (x : lp (fun i : I ↦ HerMat (m i)) ⊤) :
    IsSelfAdjoint (blockDiagOp m x) := by
  have hsa : IsSelfAdjoint
      (lp.mapCLM 2
        (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i))
          (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ))
        (norm_nonneg x)
        (fun i ↦ by
          rw [Matrix.l2_opNorm_toEuclideanCLM]
          exact lp.norm_apply_le_norm (by simp) x i)) := by
    rw [lp.isSelfAdjoint_mapCLM_iff]
    intro i
    rw [isSelfAdjoint_iff, ← map_star]
    exact congrArg _ (x i).2
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa f.toLp g.toLp

/-- Real-linear embedding of `lp (fun i : I ↦ HerMat (m i)) ⊤` into
`selfAdjoint (BlockHilbert m →L[ℂ] BlockHilbert m)`. -/
def blockDiagLinear {I : Type*} (m : I → ℕ) :
    lp (fun i : I ↦ HerMat (m i)) ⊤ →ₗ[ℝ]
      selfAdjoint (BlockHilbert m →L[ℂ] BlockHilbert m) where
  toFun x := ⟨blockDiagOp m x, blockDiagOp_isSelfAdjoint m x⟩
  map_add' x y := Subtype.ext <| ContinuousLinearMap.ext fun f ↦ BlockHilbert.ext <|
    lp.ext <| funext fun i ↦ by
      simp [blockDiagOp_toLp_apply, AddSubgroup.coe_add, map_add]
  map_smul' r x := Subtype.ext <| ContinuousLinearMap.ext fun f ↦ BlockHilbert.ext <|
    lp.ext <| funext fun i ↦ by
      simp only [RingHom.id_apply]
      exact DFunLike.congr_fun
        (map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i))) (r : ℂ)
          (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ))
        (f.toLp i)

theorem blockDiagLinear_isUnital {I : Type*} (m : I → ℕ) :
    (ellInftyHerMatOperatorSystem m).IsUnital
      (boundedOperatorsOpSys (BlockHilbert m)) (blockDiagLinear m) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro f
  apply BlockHilbert.ext
  apply lp.ext
  funext i
  change ((blockDiagOp m (lpHerMatOne m)) f).toLp i =
    ((1 : BlockHilbert m →L[ℂ] BlockHilbert m) f).toLp i
  rw [blockDiagOp_toLp_apply]
  change Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i))
    (1 : Matrix (Fin (m i)) (Fin (m i)) ℂ) (f.toLp i) =
    ((1 : BlockHilbert m →L[ℂ] BlockHilbert m) f).toLp i
  rw [map_one]
  rfl

private theorem summable_blockDiagLinear_quadForm {I : Type*} (m : I → ℕ) (n : ℕ)
    (a : HerSpace n (lp (fun i : I ↦ HerMat (m i)) ⊤)) (ξ : Fin n → BlockHilbert m) :
    Summable fun i : I ↦
      star (fun rj : Fin n × Fin (m i) ↦ ((ξ rj.1).toLp i).ofLp rj.2) ⬝ᵥ
        (kronToMatrix n (m i) (ampMap n (lpHerMatEval m i) a) *ᵥ
          (fun rj : Fin n × Fin (m i) ↦ ((ξ rj.1).toLp i).ofLp rj.2)) := by
  induction a using TensorProduct.inductionOn with
  | tmul A x =>
    have hle : ∀ i : I,
        ‖star (fun rj : Fin n × Fin (m i) ↦ ((ξ rj.1).toLp i).ofLp rj.2) ⬝ᵥ
          (kronToMatrix n (m i) (ampMap n (lpHerMatEval m i) (A ⊗ₜ[ℝ] x)) *ᵥ
            (fun rj : Fin n × Fin (m i) ↦ ((ξ rj.1).toLp i).ofLp rj.2))‖ ≤
        (‖(A : Matrix (Fin n) (Fin n) ℂ)‖ * ‖x‖) *
          ∑ r : Fin n, ‖(ξ r).toLp i‖ ^ 2 := fun i ↦ by
      let vi : EuclideanSpace ℂ (Fin n × Fin (m i)) :=
        WithLp.toLp 2 (fun rj : Fin n × Fin (m i) ↦ ((ξ rj.1).toLp i).ofLp rj.2)
      let Mi := kronToMatrix n (m i) (ampMap n (lpHerMatEval m i) (A ⊗ₜ[ℝ] x))
      have hMi : ‖Mi‖ ≤ ‖(A : Matrix (Fin n) (Fin n) ℂ)‖ * ‖x‖ := by
        dsimp [Mi]
        exact (norm_kronecker_le _ _).trans
          (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by simp) x i) (norm_nonneg _))
      have hinner_eq :
          star (fun rj : Fin n × Fin (m i) ↦ ((ξ rj.1).toLp i).ofLp rj.2) ⬝ᵥ
            (Mi *ᵥ (fun rj : Fin n × Fin (m i) ↦ ((ξ rj.1).toLp i).ofLp rj.2)) =
          ⟪vi, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n × Fin (m i)) Mi vi⟫_ℂ := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, vi]
      rw [hinner_eq]
      calc ‖⟪vi, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n × Fin (m i)) Mi vi⟫_ℂ‖
          ≤ ‖vi‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n × Fin (m i)) Mi vi‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖vi‖ * (‖Mi‖ * ‖vi‖) := by
            have hle_op := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n × Fin (m i)) Mi).le_opNorm vi
            rw [Matrix.l2_opNorm_toEuclideanCLM] at hle_op
            exact mul_le_mul_of_nonneg_left hle_op (norm_nonneg _)
        _ = ‖Mi‖ * ‖vi‖ ^ 2 := by ring
        _ ≤ (‖(A : Matrix (Fin n) (Fin n) ℂ)‖ * ‖x‖) * ∑ r : Fin n, ‖(ξ r).toLp i‖ ^ 2 := by
            have hvi_sq : ‖vi‖ ^ 2 = ∑ r : Fin n, ‖(ξ r).toLp i‖ ^ 2 := by
              simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, vi]
            rw [hvi_sq]
            exact mul_le_mul_of_nonneg_right hMi (by positivity)
    have hsum_ξ : Summable fun i : I ↦
        (‖(A : Matrix (Fin n) (Fin n) ℂ)‖ * ‖x‖) * ∑ r : Fin n, ‖(ξ r).toLp i‖ ^ 2 := by
      refine Summable.mul_left _ (summable_sum fun r _ ↦ ?_)
      simpa [Real.rpow_two] using (lp.memℓp (ξ r).toLp).summable (by norm_num)
    exact Summable.of_norm_bounded hsum_ξ hle
  | add b₁ b₂ hb₁ hb₂ =>
    have hadd_fn : (fun i : I ↦
        star (fun rj : Fin n × Fin (m i) ↦ ((ξ rj.1).toLp i).ofLp rj.2) ⬝ᵥ
          (kronToMatrix n (m i) (ampMap n (lpHerMatEval m i) (b₁ + b₂)) *ᵥ
            (fun rj : Fin n × Fin (m i) ↦ ((ξ rj.1).toLp i).ofLp rj.2))) =
        fun i : I ↦
          star (fun rj : Fin n × Fin (m i) ↦ ((ξ rj.1).toLp i).ofLp rj.2) ⬝ᵥ
            (kronToMatrix n (m i) (ampMap n (lpHerMatEval m i) b₁) *ᵥ
              (fun rj : Fin n × Fin (m i) ↦ ((ξ rj.1).toLp i).ofLp rj.2)) +
          star (fun rj : Fin n × Fin (m i) ↦ ((ξ rj.1).toLp i).ofLp rj.2) ⬝ᵥ
            (kronToMatrix n (m i) (ampMap n (lpHerMatEval m i) b₂) *ᵥ
              (fun rj : Fin n × Fin (m i) ↦ ((ξ rj.1).toLp i).ofLp rj.2)) :=
      funext fun i ↦ by simp only [map_add, Matrix.add_mulVec, dotProduct_add]
    rw [hadd_fn]
    exact hb₁.add hb₂

private theorem blockDiagLinear_quadForm {I : Type*} (m : I → ℕ) (n : ℕ)
    (a : HerSpace n (lp (fun i : I ↦ HerMat (m i)) ⊤)) (ξ : Fin n → BlockHilbert m) :
    ∑ r : Fin n, ∑ s : Fin n,
      ⟪ξ r, (herSpaceToBoundedMatrix (BlockHilbert m) n
        (ampMap n (blockDiagLinear m) a) r s) (ξ s)⟫_ℂ =
      ∑' i : I,
        star (fun rj : Fin n × Fin (m i) ↦ ((ξ rj.1).toLp i).ofLp rj.2) ⬝ᵥ
          (kronToMatrix n (m i) (ampMap n (lpHerMatEval m i) a) *ᵥ
            (fun rj : Fin n × Fin (m i) ↦ ((ξ rj.1).toLp i).ofLp rj.2)) := by
  induction a using TensorProduct.inductionOn with
  | tmul A x =>
    have hsum_rs : ∀ r s : Fin n,
        Summable fun i : I ↦
          ⟪(ξ r).toLp i, (((A : Matrix (Fin n) (Fin n) ℂ) r s) •
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i))
              (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ)) ((ξ s).toLp i)⟫_ℂ :=
      fun r s ↦ lp.summable_inner (ξ r).toLp
        ((((A : Matrix (Fin n) (Fin n) ℂ) r s) • blockDiagOp m x) (ξ s)).toLp
    have hinner : ∀ r s : Fin n,
        ⟪ξ r, (herSpaceToBoundedMatrix (BlockHilbert m) n
          (ampMap n (blockDiagLinear m) (A ⊗ₜ[ℝ] x)) r s) (ξ s)⟫_ℂ =
          ∑' i : I,
            ⟪(ξ r).toLp i, (((A : Matrix (Fin n) (Fin n) ℂ) r s) •
              Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i))
                (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ)) ((ξ s).toLp i)⟫_ℂ := fun r s ↦ by
      change ⟪(ξ r).toLp, ((A : Matrix (Fin n) (Fin n) ℂ) r s) • (blockDiagOp m x (ξ s)).toLp⟫_ℂ = _
      rw [lp.inner_eq_tsum]
      rfl
    simp_rw [hinner]
    have hswap_s : ∀ r : Fin n,
        (∑ s : Fin n, ∑' i : I,
          ⟪(ξ r).toLp i, (((A : Matrix (Fin n) (Fin n) ℂ) r s) •
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i))
              (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ)) ((ξ s).toLp i)⟫_ℂ) =
        ∑' i : I, ∑ s : Fin n,
          ⟪(ξ r).toLp i, (((A : Matrix (Fin n) (Fin n) ℂ) r s) •
            Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i))
              (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ)) ((ξ s).toLp i)⟫_ℂ := fun r ↦
      (Summable.tsum_finsetSum (fun s _ ↦ hsum_rs r s)).symm
    simp_rw [hswap_s]
    rw [← Summable.tsum_finsetSum (fun r _ ↦ summable_sum fun s _ ↦ hsum_rs r s)]
    refine tsum_congr fun i ↦ ?_
    simp only [ampMap_tmul, lpHerMatEval_apply, kronToMatrix_tmul,
      EuclideanSpace.inner_eq_star_dotProduct, smul_apply, WithLp.ofLp_smul,
      Matrix.ofLp_toEuclideanCLM, dotProduct, mulVec, kronecker_apply, Fintype.sum_prod_type,
      Pi.star_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  | add a₁ a₂ ha₁ ha₂ =>
    have hT_add : ∀ r s : Fin n,
        herSpaceToBoundedMatrix (BlockHilbert m) n (ampMap n (blockDiagLinear m) (a₁ + a₂)) r s =
        herSpaceToBoundedMatrix (BlockHilbert m) n (ampMap n (blockDiagLinear m) a₁) r s +
        herSpaceToBoundedMatrix (BlockHilbert m) n (ampMap n (blockDiagLinear m) a₂) r s := by
      intro r s
      simp only [map_add, Matrix.add_apply]
    simp_rw [hT_add, add_apply, inner_add_right, Finset.sum_add_distrib]
    rw [ha₁, ha₂, ← (summable_blockDiagLinear_quadForm m n a₁ ξ).tsum_add
      (summable_blockDiagLinear_quadForm m n a₂ ξ)]
    refine tsum_congr fun i ↦ ?_
    simp only [map_add, Matrix.add_mulVec, dotProduct_add]

theorem blockDiagLinear_isCompleteOrderEmbedding {I : Type*} (m : I → ℕ) :
    (ellInftyHerMatOperatorSystem m).IsCompleteOrderEmbedding
      (boundedOperatorsOpSys (BlockHilbert m)) (blockDiagLinear m) := by
  classical
  refine ⟨?_, fun n ↦ ?_⟩
  · intro x y hxy
    have hop :
        lp.mapCLM 2
          (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i))
            (x i : Matrix (Fin (m i)) (Fin (m i)) ℂ))
          (norm_nonneg x)
          (fun i ↦ by
            rw [Matrix.l2_opNorm_toEuclideanCLM]
            exact lp.norm_apply_le_norm (by simp) x i) =
        lp.mapCLM 2
          (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i))
            (y i : Matrix (Fin (m i)) (Fin (m i)) ℂ))
          (norm_nonneg y)
          (fun i ↦ by
            rw [Matrix.l2_opNorm_toEuclideanCLM]
            exact lp.norm_apply_le_norm (by simp) y i) := by
      apply ContinuousLinearMap.ext
      intro f
      apply lp.ext
      funext i
      change ((blockDiagLinear m x : BlockHilbert m →L[ℂ] BlockHilbert m) ⟨f⟩).toLp i =
        ((blockDiagLinear m y : BlockHilbert m →L[ℂ] BlockHilbert m) ⟨f⟩).toLp i
      exact congrArg (fun T : selfAdjoint (BlockHilbert m →L[ℂ] BlockHilbert m) ↦
        ((T : BlockHilbert m →L[ℂ] BlockHilbert m) ⟨f⟩).toLp i) hxy
    have hfam := (lp.mapCLM_inj (norm_nonneg x)
      (fun i ↦ by
        rw [Matrix.l2_opNorm_toEuclideanCLM]
        exact lp.norm_apply_le_norm (by simp) x i)
      (norm_nonneg y)
      (fun i ↦ by
        rw [Matrix.l2_opNorm_toEuclideanCLM]
        exact lp.norm_apply_le_norm (by simp) y i)).mp hop
    apply lp.ext
    funext i
    exact Subtype.ext (Matrix.toEuclideanCLM.injective (congrFun hfam i))
  · ext a
    refine ⟨fun hnonneg i ↦ ?_, fun hpos ↦ ?_⟩
    · have hnonneg' : ∀ ξ : Fin n → (BlockHilbert m →L[ℂ] BlockHilbert m),
          (∑ r : Fin n, ∑ s : Fin n, ContinuousLinearMap.adjoint (ξ r) *
            herSpaceToBoundedMatrix (BlockHilbert m) n (ampMap n (blockDiagLinear m) a) r s *
            ξ s).IsPositive := hnonneg
      change (kronToMatrix n (m i) (ampMap n (lpHerMatEval m i) a)).PosSemidef
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨kronToMatrix_isHermitian n (m i) _, fun v ↦ ?_⟩
      rcases Nat.eq_zero_or_pos (m i) with hm0 | hm_pos
      · have hv0 : v = 0 := funext fun ⟨_, j⟩ ↦ Fin.elim0 (hm0 ▸ j)
        simp [hv0]
      let k₀ : Fin (m i) := ⟨0, hm_pos⟩
      let ξ_op : Fin n → (BlockHilbert m →L[ℂ] BlockHilbert m) := fun r ↦
        BlockHilbert.toLpEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp <|
          (lp.singleContinuousLinearMap ℂ
            (fun i' : I ↦ EuclideanSpace ℂ (Fin (m i'))) 2 i).comp <|
            ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i))
              (Matrix.of fun j _ ↦ v (r, j))).comp
              (lp.evalCLM ℂ (fun i' : I ↦ EuclideanSpace ℂ (Fin (m i'))) 2 i)).comp
          BlockHilbert.toLpEquiv.toContinuousLinearEquiv.toContinuousLinearMap
      let e0 : EuclideanSpace ℂ (Fin (m i)) := WithLp.toLp 2 (Pi.single k₀ (1 : ℂ))
      let h₀ : BlockHilbert m := ⟨lp.single 2 i e0⟩
      have heval_h₀ :
          lp.evalCLM ℂ (fun i' : I ↦ EuclideanSpace ℂ (Fin (m i'))) 2 i h₀.toLp = e0 := by
        rw [lp.evalCLM_apply]
        have h0_eq : h₀.toLp = lp.single 2 i e0 := rfl
        rw [h0_eq, lp.single_apply, Pi.single_eq_same]
      have hξ_apply : ∀ r : Fin n,
          (ξ_op r h₀).toLp =
            lp.single 2 i (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i))
              (Matrix.of fun j _ ↦ v (r, j)) e0) := fun r ↦ by
        simp only [ξ_op, ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply]
        have h1 : (BlockHilbert.toLpEquiv.toContinuousLinearEquiv.toContinuousLinearMap h₀) =
            h₀.toLp := rfl
        rw [h1, heval_h₀]
        rfl
      have hξ_h₀ : ∀ (r : Fin n) (j : Fin (m i)),
          ((ξ_op r h₀).toLp i).ofLp j = v (r, j) := fun r j ↦ by
        rw [hξ_apply r, lp.single_apply, Pi.single_eq_same, Matrix.ofLp_toEuclideanCLM]
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, e0]
        rw [Finset.sum_eq_single k₀]
        · simp [k₀]
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro hk; exact (hk (Finset.mem_univ k₀)).elim
      have hξ_ne : ∀ (r : Fin n) {i' : I}, i' ≠ i → (ξ_op r h₀).toLp i' = 0 := fun r i' hi' ↦ by
        rw [hξ_apply r]
        change Pi.single (M := fun j' : I ↦ EuclideanSpace ℂ (Fin (m j'))) i
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (m i))
            (Matrix.of fun j _ ↦ v (r, j)) e0) i' = 0
        exact Pi.single_eq_of_ne hi' _
      have hvec := ((ContinuousLinearMap.isPositive_iff_complex _).mp (hnonneg' ξ_op) h₀).2
      have hsymm_val :
          ⟪(∑ r : Fin n, ∑ s : Fin n, ContinuousLinearMap.adjoint (ξ_op r) *
            herSpaceToBoundedMatrix (BlockHilbert m) n (ampMap n (blockDiagLinear m) a) r s *
            ξ_op s) h₀, h₀⟫_ℂ =
          ⟪h₀, (∑ r : Fin n, ∑ s : Fin n, ContinuousLinearMap.adjoint (ξ_op r) *
            herSpaceToBoundedMatrix (BlockHilbert m) n (ampMap n (blockDiagLinear m) a) r s *
            ξ_op s) h₀⟫_ℂ := by
        have h1 := ((ContinuousLinearMap.isPositive_iff_complex _).mp (hnonneg' ξ_op) h₀).1
        have hconj :
            starRingEnd ℂ ⟪(∑ r : Fin n, ∑ s : Fin n, ContinuousLinearMap.adjoint (ξ_op r) *
              herSpaceToBoundedMatrix (BlockHilbert m) n (ampMap n (blockDiagLinear m) a) r s *
              ξ_op s) h₀, h₀⟫_ℂ =
            ⟪(∑ r : Fin n, ∑ s : Fin n, ContinuousLinearMap.adjoint (ξ_op r) *
              herSpaceToBoundedMatrix (BlockHilbert m) n (ampMap n (blockDiagLinear m) a) r s *
              ξ_op s) h₀, h₀⟫_ℂ :=
          Complex.conj_eq_iff_re.mpr (by simpa using h1)
        calc
          ⟪(∑ r : Fin n, ∑ s : Fin n, ContinuousLinearMap.adjoint (ξ_op r) *
            herSpaceToBoundedMatrix (BlockHilbert m) n (ampMap n (blockDiagLinear m) a) r s *
            ξ_op s) h₀, h₀⟫_ℂ =
          starRingEnd ℂ ⟪(∑ r : Fin n, ∑ s : Fin n, ContinuousLinearMap.adjoint (ξ_op r) *
            herSpaceToBoundedMatrix (BlockHilbert m) n (ampMap n (blockDiagLinear m) a) r s *
            ξ_op s) h₀, h₀⟫_ℂ := hconj.symm
          _ = _ := inner_conj_symm _ _
      have hinner_eq :
          ⟪h₀, (∑ r : Fin n, ∑ s : Fin n, ContinuousLinearMap.adjoint (ξ_op r) *
            herSpaceToBoundedMatrix (BlockHilbert m) n (ampMap n (blockDiagLinear m) a) r s *
            ξ_op s) h₀⟫_ℂ =
          ∑ r : Fin n, ∑ s : Fin n, ⟪ξ_op r h₀,
            herSpaceToBoundedMatrix (BlockHilbert m) n (ampMap n (blockDiagLinear m) a) r s
              (ξ_op s h₀)⟫_ℂ := by
        simp [sum_apply, mul_apply_eq_comp,
          inner_sum, ContinuousLinearMap.adjoint_inner_right]
      rw [hsymm_val, hinner_eq, blockDiagLinear_quadForm] at hvec
      have hsumm := summable_blockDiagLinear_quadForm m n a (fun r ↦ ξ_op r h₀)
      rw [RCLike.re_to_complex, Complex.re_tsum hsumm] at hvec
      have htsum_single :
          (∑' i' : I,
            (star (fun rj : Fin n × Fin (m i') ↦ ((ξ_op rj.1 h₀).toLp i').ofLp rj.2) ⬝ᵥ
              (kronToMatrix n (m i') (ampMap n (lpHerMatEval m i') a) *ᵥ
                (fun rj : Fin n × Fin (m i') ↦ ((ξ_op rj.1 h₀).toLp i').ofLp rj.2))).re) =
          (star v ⬝ᵥ (kronToMatrix n (m i) (ampMap n (lpHerMatEval m i) a) *ᵥ v)).re := by
        rw [tsum_eq_single i]
        · congr 1
          have hv_eq :
              (fun rj : Fin n × Fin (m i) ↦ ((ξ_op rj.1 h₀).toLp i).ofLp rj.2) = v :=
            funext fun ⟨r, j⟩ ↦ hξ_h₀ r j
          rw [hv_eq]
        · intro i' hi'
          have hv0 :
              (fun rj : Fin n × Fin (m i') ↦ ((ξ_op rj.1 h₀).toLp i').ofLp rj.2) = 0 :=
            funext fun ⟨r, j⟩ ↦ by simp [hξ_ne r hi']
          rw [hv0, star_zero, zero_dotProduct, Complex.zero_re]
      rw [htsum_single] at hvec
      rw [Complex.nonneg_iff]
      refine ⟨hvec, ?_⟩
      set M := kronToMatrix n (m i) (ampMap n (lpHerMatEval m i) a)
      have hh : M.IsHermitian := kronToMatrix_isHermitian n (m i) (ampMap n (lpHerMatEval m i) a)
      symm
      rw [← Complex.conj_eq_iff_im, ← RCLike.star_def]
      simp only [dotProduct, mulVec, star_sum, star_mul, hh.apply, Pi.star_apply, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    · change ∀ ξ : Fin n → (BlockHilbert m →L[ℂ] BlockHilbert m),
        (∑ r : Fin n, ∑ s : Fin n, ContinuousLinearMap.adjoint (ξ r) *
          herSpaceToBoundedMatrix (BlockHilbert m) n (ampMap n (blockDiagLinear m) a) r s *
          ξ s).IsPositive
      intro ξ
      rw [ContinuousLinearMap.isPositive_iff_complex]
      intro h
      have hinner_eq :
          ⟪h, (∑ r : Fin n, ∑ s : Fin n, ContinuousLinearMap.adjoint (ξ r) *
            herSpaceToBoundedMatrix (BlockHilbert m) n (ampMap n (blockDiagLinear m) a) r s *
            ξ s) h⟫_ℂ =
          ∑ r : Fin n, ∑ s : Fin n, ⟪ξ r h,
            herSpaceToBoundedMatrix (BlockHilbert m) n (ampMap n (blockDiagLinear m) a) r s
              (ξ s h)⟫_ℂ := by
        simp [sum_apply, mul_apply_eq_comp,
          inner_sum, ContinuousLinearMap.adjoint_inner_right]
      have hterm_nonneg : ∀ i : I,
          0 ≤ star (fun rj : Fin n × Fin (m i) ↦ ((ξ rj.1 h).toLp i).ofLp rj.2) ⬝ᵥ
            (kronToMatrix n (m i) (ampMap n (lpHerMatEval m i) a) *ᵥ
              (fun rj : Fin n × Fin (m i) ↦ ((ξ rj.1 h).toLp i).ofLp rj.2)) := fun i ↦
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpos i)).2 _
      have hsumm_i := summable_blockDiagLinear_quadForm m n a (fun r ↦ ξ r h)
      have him_fn :
          (fun i : I ↦
            (star (fun rj : Fin n × Fin (m i) ↦ ((ξ rj.1 h).toLp i).ofLp rj.2) ⬝ᵥ
              (kronToMatrix n (m i) (ampMap n (lpHerMatEval m i) a) *ᵥ
                (fun rj : Fin n × Fin (m i) ↦ ((ξ rj.1 h).toLp i).ofLp rj.2))).im) =
          fun _ ↦ 0 :=
        funext fun i ↦ (Complex.nonneg_iff.mp (hterm_nonneg i)).2.symm
      have him_zero :
          (⟪h, (∑ r : Fin n, ∑ s : Fin n, ContinuousLinearMap.adjoint (ξ r) *
            herSpaceToBoundedMatrix (BlockHilbert m) n (ampMap n (blockDiagLinear m) a) r s *
            ξ s) h⟫_ℂ).im = 0 := by
        rw [hinner_eq, blockDiagLinear_quadForm, Complex.im_tsum hsumm_i, him_fn, tsum_zero]
      have hre_nonneg :
          0 ≤ (⟪h, (∑ r : Fin n, ∑ s : Fin n, ContinuousLinearMap.adjoint (ξ r) *
            herSpaceToBoundedMatrix (BlockHilbert m) n (ampMap n (blockDiagLinear m) a) r s *
            ξ s) h⟫_ℂ).re := by
        rw [hinner_eq, blockDiagLinear_quadForm, Complex.re_tsum hsumm_i]
        exact tsum_nonneg fun i ↦ (Complex.nonneg_iff.mp (hterm_nonneg i)).1
      have hsymm_val :
          ⟪(∑ r : Fin n, ∑ s : Fin n, ContinuousLinearMap.adjoint (ξ r) *
            herSpaceToBoundedMatrix (BlockHilbert m) n (ampMap n (blockDiagLinear m) a) r s *
            ξ s) h, h⟫_ℂ =
          ⟪h, (∑ r : Fin n, ∑ s : Fin n, ContinuousLinearMap.adjoint (ξ r) *
            herSpaceToBoundedMatrix (BlockHilbert m) n (ampMap n (blockDiagLinear m) a) r s *
            ξ s) h⟫_ℂ := by
        rw [← inner_conj_symm, Complex.conj_eq_iff_im.mpr him_zero]
      rw [hsymm_val]
      exact ⟨Complex.ext rfl him_zero.symm, hre_nonneg⟩

end BlockDiagonalEmbedding

end Papers.arxiv_2608_16395
