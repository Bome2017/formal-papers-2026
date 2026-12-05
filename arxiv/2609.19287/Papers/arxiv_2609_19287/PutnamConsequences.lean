module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sameer Chavan, Md. Ramiz Reza, Shanola S.
   Sequeira, "Sum of self-commutators of commuting operators", arXiv:2609.19287,
   https://arxiv.org/abs/2609.19287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import PaperLib.Analysis.Spectral.EssentialTaylorSpectrum
public import PaperLib.Analysis.Spectral.TaylorSpectralMapping
public import Papers.arxiv_2609_19287.DoublyCommuting
public import Papers.arxiv_2609_19287.Putnam

import PaperLib.Analysis.CStarAlgebra.PureState
import PaperLib.Analysis.Fredholm.CalkinAlgebra
import PaperLib.Analysis.NormaloidOperator.PutnamInequality
import PaperLib.Analysis.Spectral.JointApproxSpectrum
import Mathlib.Analysis.CStarAlgebra.Fuglede
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Consequences and Applications of the Multivariable Putnam Theorem

Formalization of the remaining Section 4 applications from `arXiv:2609.19287v1`:

- **Optimality `(3.5)` (`\label{optimal}`, `sum-hyponormality.tex:873–879`)**: any hyponormal
  operator `T` attaining equality in Putnam's inequality yields equality in `(2.29)` for the pair
  `(T, T)`, instantiated on `lp.unilateralShift`.
- **Example 4.5 (`\label{classical-Putnam}`, `L881–898`)**: strict sub-optimality of Putnam's
  area bound on `(A ⊗ I, I ⊗ B)` via Ceauşescu–Vasilescu (`taylorSpectrum_hilbertTensor_pair`)
  and Brunn–Minkowski on `ℂ` (`TauCeti.volume_real_rpow_add_volume_real_rpow_le`), instantiated on
  `lp.unilateralShift`.
- **Proposition 4.6 (`\label{real-imaginary-spectrum}`, `L901–918`)**: normality and essential
  normality when joint (resp. essential) Taylor spectrum lies in `altRealImagSet d`, under all
  three regimes (`d ≤ 2`, `IsDoublyCommutingTuple`, and same-parity `[T_j†, T_l] = 0`).
- **Proposition 4.7 (`\label{main-3-coro}`, `L922–946`)**: complete proof of part `(b)` (compact
  imaginary parts via simultaneous diagonalization) and combined `(a) ∨ (b)` criterion.
- **Corollary `\label{coro-single}` (`L966–976`)**: `List.TFAE` characterizing essential normality
  when `[T†, T]` is compact.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_19287

open Filter MeasureTheory Topology
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Real Pointwise

/-! ### 1. Optimality of `(2.29)` (`\label{optimal}`, `L873–879`) -/

section Optimality

/-- Planar Lebesgue measure scales by `‖a‖ ^ 2` under multiplication by `a : ℂ`. -/
theorem volume_complex_mul_image (a : ℂ) (E : Set ℂ) :
    MeasureTheory.volume ((fun z : ℂ ↦ a * z) '' E) =
      ENNReal.ofReal (‖a‖ ^ 2) * MeasureTheory.volume E := by
  let L : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z ↦ a * z
      map_add' := fun x y ↦ mul_add a x y
      map_smul' := fun r z ↦ by simp [Complex.real_smul]; ring }
  have hdet : LinearMap.det L = ‖a‖ ^ 2 := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI L, Matrix.det_fin_two]
    have hentry (i j : Fin 2) :
        LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L i j =
          (Complex.basisOneI.repr (a * Complex.basisOneI j)) i :=
      LinearMap.toMatrix_apply Complex.basisOneI Complex.basisOneI L i j
    rw [hentry 0 0, hentry 1 1, hentry 0 1, hentry 1 0, Complex.coe_basisOneI]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
      Complex.coe_basisOneI_repr, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.I_im, zero_sub, Complex.mul_im, add_zero,
      Matrix.cons_val_fin_one]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  change MeasureTheory.volume (L '' E) = _
  rw [Measure.addHaar_image_linearMap, hdet, abs_of_nonneg (sq_nonneg ‖a‖)]

/-- Spectrum of `a • A` equals the `a`-scaled image of `spectrum ℂ A` for `a ≠ 0`. -/
theorem spectrum_smul_eq_mul_image {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : ℂ} (ha : a ≠ 0) (A : H →L[ℂ] H) :
    spectrum ℂ (a • A) = (fun z : ℂ ↦ a * z) '' spectrum ℂ A := by
  have isUnit_smul_iff (X : H →L[ℂ] H) : IsUnit (a • X) ↔ IsUnit X := by
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨⟨X, a • ↑u⁻¹, ?_, ?_⟩, rfl⟩
      · calc X * (a • ↑u⁻¹) = a • (X * ↑u⁻¹) := mul_smul_comm a X ↑u⁻¹
          _ = (a • X) * ↑u⁻¹ := (smul_mul_assoc a X ↑u⁻¹).symm
          _ = ↑u * ↑u⁻¹ := by rw [hu]
          _ = 1 := Units.mul_inv u
      · calc (a • ↑u⁻¹) * X = ↑u⁻¹ * (a • X) := by rw [smul_mul_assoc, mul_smul_comm]
          _ = ↑u⁻¹ * ↑u := by rw [hu]
          _ = 1 := Units.inv_mul u
    · rintro ⟨u, hu⟩
      refine ⟨⟨a • X, a⁻¹ • ↑u⁻¹, ?_, ?_⟩, rfl⟩
      · calc (a • X) * (a⁻¹ • ↑u⁻¹) = (a * a⁻¹) • (X * ↑u⁻¹) := by
              rw [smul_mul_assoc, mul_smul_comm, smul_smul]
          _ = 1 := by rw [mul_inv_cancel₀ ha, ← hu, Units.mul_inv, one_smul]
      · calc (a⁻¹ • ↑u⁻¹) * (a • X) = (a⁻¹ * a) • (↑u⁻¹ * X) := by
              rw [smul_mul_assoc, mul_smul_comm, smul_smul]
          _ = 1 := by rw [inv_mul_cancel₀ ha, ← hu, Units.inv_mul, one_smul]
  ext w
  simp only [Set.mem_image, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  constructor
  · intro hw
    refine ⟨a⁻¹ * w, fun hu ↦ hw ?_, mul_inv_cancel_left₀ ha w⟩
    have hsm : w • (1 : H →L[ℂ] H) - a • A = a • ((a⁻¹ * w) • (1 : H →L[ℂ] H) - A) := by
      rw [smul_sub, smul_smul, mul_inv_cancel_left₀ ha w]
    exact hsm ▸ (isUnit_smul_iff _).mpr hu
  · rintro ⟨z, hz, rfl⟩ hu
    have hsm : (a * z) • (1 : H →L[ℂ] H) - a • A = a • (z • (1 : H →L[ℂ] H) - A) := by
      rw [smul_sub, smul_smul]
    exact hz ((isUnit_smul_iff _).mp (hsm ▸ hu))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Optimality `(3.5)` (`\label{optimal}`, `sum-hyponormality.tex:873–879`)**: any hyponormal
operator `T` attaining equality in Putnam's inequality yields equality in `(2.29)` for the
commuting pair `(T, T)`. -/
theorem putnam_eq_pair_of_putnam_eq {T : H →L[ℂ] H} (hT : T.IsHyponormal)
    (heq : ENNReal.ofReal (Real.pi * ‖selfCommutator T‖) =
      MeasureTheory.volume (spectrum ℂ T)) :
    let P : Fin 2 → H →L[ℂ] H := ![T, T]
    IsSumHyponormal P ∧
      (∀ j l, Commute (imaginaryPart (P j) : H →L[ℂ] H) (imaginaryPart (P l) : H →L[ℂ] H)) ∧
      altLinearEval P = (1 + Complex.I) • T ∧
      ‖tupleCommutator P‖ = 2 * ‖selfCommutator T‖ ∧
      ENNReal.ofReal (Real.pi * ‖tupleCommutator P‖) =
        MeasureTheory.volume (spectrum ℂ (altLinearEval P)) := by
  let P : Fin 2 → H →L[ℂ] H := ![T, T]
  have hP_comm : ContinuousLinearMap.IsCommutingTuple P :=
    (ContinuousLinearMap.isCommutingTuple_iff P).mpr fun j l ↦ by
      fin_cases j <;> fin_cases l <;> exact Commute.refl T
  have hP_tc : tupleCommutator P = (2 : ℂ) • selfCommutator T := by
    rw [tupleCommutator_def, Fin.sum_univ_two, two_smul ℂ]; rfl
  have hP_sh : IsSumHyponormal P := by
    refine isSumHyponormal_iff.mpr ⟨hP_comm, ?_⟩
    rw [hP_tc, two_smul ℂ]
    have hpos := (isHyponormal_iff_selfCommutator_nonneg T).mp hT
    exact add_nonneg hpos hpos
  have hP_im :
      ∀ j l, Commute (imaginaryPart (P j) : H →L[ℂ] H) (imaginaryPart (P l) : H →L[ℂ] H) :=
    fun j l ↦ by
      fin_cases j <;> fin_cases l <;> exact Commute.refl (imaginaryPart T : H →L[ℂ] H)
  have halt : altLinearEval P = (1 + Complex.I) • T := by
    rw [altLinearEval_eq_sum_pairs (by norm_num : 1 ≤ 2)]
    simp [P, add_smul, one_smul]
  have hnorm_tc : ‖tupleCommutator P‖ = 2 * ‖selfCommutator T‖ := by
    rw [hP_tc, norm_smul, Complex.norm_ofNat]
  have h1i_ne : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  have h1i_norm : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; norm_num
  have hvol : MeasureTheory.volume (spectrum ℂ (altLinearEval P)) =
      ENNReal.ofReal (Real.pi * ‖tupleCommutator P‖) := by
    rw [halt, spectrum_smul_eq_mul_image h1i_ne, volume_complex_mul_image, h1i_norm, ← heq,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), hnorm_tc]
    congr 1; ring
  exact ⟨hP_sh, hP_im, halt, hnorm_tc, hvol.symm⟩

/-- Non-trivial optimality witness for `(2.29)` on `ℓ²(ℕ)` using `lp.unilateralShift`:
`(S, S)` is sum-hyponormal with commuting imaginary parts, non-normal (`‖[P†, P]‖ = 2`), and
attains exact equality `2π = m₂(σ(S + i S))`. -/
theorem putnam_optimal_unilateralShift_witness :
    let S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := lp.unilateralShift
    let P : Fin 2 → lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := ![S, S]
    IsSumHyponormal P ∧
      (∀ j l,
        Commute (imaginaryPart (P j) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
          (imaginaryPart (P l) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      ¬ IsNormalTuple P ∧
      ‖tupleCommutator P‖ = 2 ∧
      ENNReal.ofReal (Real.pi * ‖tupleCommutator P‖) =
        MeasureTheory.volume (spectrum ℂ (altLinearEval P)) ∧
      MeasureTheory.volume (spectrum ℂ (altLinearEval P)) = ENNReal.ofReal (2 * Real.pi) := by
  let S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := lp.unilateralShift
  have heq := lp.putnam_eq_unilateralShift
  rw [← selfCommutator_eq_sub] at heq
  obtain ⟨hsh, hIm, _, hnorm, hvol⟩ :=
    putnam_eq_pair_of_putnam_eq lp.isHyponormal_unilateralShift heq
  have hnorm_S : ‖selfCommutator S‖ = 1 := by
    have hrw := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_ofReal (by positivity), lp.spectrum_unilateralShift,
      Complex.volume_closedBall, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.coe_toReal, NNReal.coe_real_pi] at hrw
    exact mul_left_cancel₀ Real.pi_ne_zero (hrw.trans (mul_one Real.pi).symm)
  have hnorm2 : ‖tupleCommutator ![S, S]‖ = 2 := by rw [hnorm, hnorm_S, mul_one]
  have hnotN : ¬ IsNormalTuple ![S, S] := fun hN ↦ by
    have h0 : selfCommutator S = 0 := (isNormalTuple_iff_selfCommutator_eq_zero.mp hN).2 0
    rw [h0, norm_zero] at hnorm_S
    exact zero_ne_one hnorm_S
  refine ⟨hsh, hIm, hnotN, hnorm2, hvol, ?_⟩
  rw [← hvol, hnorm2, mul_comm Real.pi 2]

end Optimality

/-! ### 2. Example 4.5 (`\label{classical-Putnam}`, `L881–898`) -/

section ClassicalPutnamExample

private lemma isHyponormal_mapL_id_right
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : A.IsHyponormal) :
    (HilbertTensor.mapL A (1 : H →L[ℂ] H)).IsHyponormal := by
  rw [isHyponormal_iff_selfCommutator_nonneg]
  let φ := HilbertTensor.includeLeftStarAlgHom ℂ H H
  have hself : selfCommutator (HilbertTensor.mapL A (1 : H →L[ℂ] H)) =
      φ (selfCommutator A) := by
    have hT : HilbertTensor.mapL A (1 : H →L[ℂ] H) = φ A :=
      (HilbertTensor.includeLeftStarAlgHom_apply A).symm
    rw [selfCommutator_eq_sub, selfCommutator_eq_sub, hT,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, ← map_mul, ← map_mul, ← map_sub]
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    ((isHyponormal_iff_selfCommutator_nonneg A).mp hA)
  rw [hself, hC, map_mul, map_star]
  exact star_mul_self_nonneg (φ C)

private lemma isHyponormal_mapL_id_left
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B : H →L[ℂ] H} (hB : B.IsHyponormal) :
    (HilbertTensor.mapL (1 : H →L[ℂ] H) B).IsHyponormal := by
  rw [isHyponormal_iff_selfCommutator_nonneg]
  let φ := HilbertTensor.includeRightStarAlgHom ℂ H H
  have hself : selfCommutator (HilbertTensor.mapL (1 : H →L[ℂ] H) B) =
      φ (selfCommutator B) := by
    have hT : HilbertTensor.mapL (1 : H →L[ℂ] H) B = φ B :=
      (HilbertTensor.includeRightStarAlgHom_apply B).symm
    rw [selfCommutator_eq_sub, selfCommutator_eq_sub, hT,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, ← map_mul, ← map_mul, ← map_sub]
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    ((isHyponormal_iff_selfCommutator_nonneg B).mp hB)
  rw [hself, hC, map_mul, map_star]
  exact star_mul_self_nonneg (φ C)

private lemma not_isStarNormal_mapL_id_right
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {A : H →L[ℂ] H} (hA : ¬ IsStarNormal A) :
    ¬ IsStarNormal (HilbertTensor.mapL A (1 : H →L[ℂ] H)) := by
  intro hN
  rw [isStarNormal_iff_selfCommutator_eq_zero] at hA hN
  apply hA
  ext x
  rw [zero_apply]
  obtain ⟨y, hy⟩ := exists_ne (0 : H)
  have htm : HilbertTensor.tmul ℂ (selfCommutator A x) y = 0 := by
    have happ : selfCommutator (HilbertTensor.mapL A (1 : H →L[ℂ] H)) (HilbertTensor.tmul ℂ x y) =
        HilbertTensor.tmul ℂ (selfCommutator A x) y := by
      change selfCommutator (HilbertTensor.mapL A (.id ℂ H)) (HilbertTensor.tmul ℂ x y) = _
      rw [selfCommutator_apply, HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply,
        HilbertTensor.adjoint_mapL_id_right, HilbertTensor.mapL_tmul, HilbertTensor.mapL_tmul,
        HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
        selfCommutator_apply, sub_eq_add_neg, ← HilbertTensor.neg_tmul, ← HilbertTensor.add_tmul]
      rw [← sub_eq_add_neg]
    have h0 := DFunLike.congr_fun hN (HilbertTensor.tmul ℂ x y)
    rw [zero_apply] at h0
    exact happ.symm.trans h0
  have hnorm : ‖selfCommutator A x‖ * ‖y‖ = 0 := by
    rw [← HilbertTensor.norm_tmul (𝕜 := ℂ), htm, norm_zero]
  exact norm_eq_zero.mp ((mul_eq_zero.mp hnorm).resolve_right (norm_ne_zero_iff.mpr hy))

private lemma not_isStarNormal_mapL_id_left
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {B : H →L[ℂ] H} (hB : ¬ IsStarNormal B) :
    ¬ IsStarNormal (HilbertTensor.mapL (1 : H →L[ℂ] H) B) := by
  intro hN
  rw [isStarNormal_iff_selfCommutator_eq_zero] at hB hN
  apply hB
  ext y
  rw [zero_apply]
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have htm : HilbertTensor.tmul ℂ x (selfCommutator B y) = 0 := by
    have happ : selfCommutator (HilbertTensor.mapL (1 : H →L[ℂ] H) B) (HilbertTensor.tmul ℂ x y) =
        HilbertTensor.tmul ℂ x (selfCommutator B y) := by
      change selfCommutator (HilbertTensor.mapL (.id ℂ H) B) (HilbertTensor.tmul ℂ x y) = _
      rw [selfCommutator_apply, HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply,
        HilbertTensor.adjoint_mapL_id_left, HilbertTensor.mapL_tmul, HilbertTensor.mapL_tmul,
        HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
        selfCommutator_apply, sub_eq_add_neg, ← HilbertTensor.tmul_neg, ← HilbertTensor.tmul_add]
      rw [← sub_eq_add_neg]
    have h0 := DFunLike.congr_fun hN (HilbertTensor.tmul ℂ x y)
    rw [zero_apply] at h0
    exact happ.symm.trans h0
  have hnorm : ‖x‖ * ‖selfCommutator B y‖ = 0 := by
    rw [← HilbertTensor.norm_tmul (𝕜 := ℂ), htm, norm_zero]
  exact norm_eq_zero.mp ((mul_eq_zero.mp hnorm).resolve_left (norm_ne_zero_iff.mpr hx))

/-- **Example 4.5 (`\label{classical-Putnam}`, `sum-hyponormality.tex:881–898`)**:
for any non-normal hyponormal operators `A, B` on a nonzero complex Hilbert space `H`, the doubly
commuting tensor pair `T = (A ⊗ 1, 1 ⊗ B)` on `HilbertTensor ℂ H H` satisfies
`σ(T) = σ(T₀) × σ(T₁)`, `σ(T₀ + i T₁) = σ(T₀) + σ(i T₁)`, Brunn–Minkowski's inequality, and the
strictly sub-optimal chain
`‖[T†, T]‖ ≤ (m₂(σ(T₀)) + m₂(σ(T₁))) / π < (m₂(σ(T₀))^{1/2} + m₂(σ(T₁))^{1/2})² / π` and
`(m₂(σ(T₀))^{1/2} + m₂(σ(T₁))^{1/2})² / π ≤ m₂(σ(T₀ + i T₁)) / π`. -/
theorem classicalPutnam_example
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {A B : H →L[ℂ] H} (hA_hyp : A.IsHyponormal) (hB_hyp : B.IsHyponormal)
    (hA_nn : ¬ IsStarNormal A) (hB_nn : ¬ IsStarNormal B) :
    let T₁ : HilbertTensor ℂ H H →L[ℂ] HilbertTensor ℂ H H :=
      HilbertTensor.mapL A (1 : H →L[ℂ] H)
    let T₂ : HilbertTensor ℂ H H →L[ℂ] HilbertTensor ℂ H H :=
      HilbertTensor.mapL (1 : H →L[ℂ] H) B
    let T : Fin 2 → HilbertTensor ℂ H H →L[ℂ] HilbertTensor ℂ H H := ![T₁, T₂]
    OperatorDilation.IsDoublyCommuting T ∧ IsHyponormalTuple T ∧ IsSumHyponormal T ∧
      ¬ IsStarNormal T₁ ∧ ¬ IsStarNormal T₂ ∧
      ContinuousLinearMap.taylorSpectrum T =
        {μ : Fin 2 → ℂ | μ 0 ∈ spectrum ℂ T₁ ∧ μ 1 ∈ spectrum ℂ T₂} ∧
      spectrum ℂ (T₁ + Complex.I • T₂) = spectrum ℂ T₁ + spectrum ℂ (Complex.I • T₂) ∧
      (MeasureTheory.volume.real (spectrum ℂ T₁) ^ (1 / 2 : ℝ) +
        MeasureTheory.volume.real (spectrum ℂ T₂) ^ (1 / 2 : ℝ)) ^ 2 ≤
        MeasureTheory.volume.real (spectrum ℂ (T₁ + Complex.I • T₂)) ∧
      ‖tupleCommutator T‖ ≤
        (MeasureTheory.volume.real (spectrum ℂ T₁) +
          MeasureTheory.volume.real (spectrum ℂ T₂)) / Real.pi ∧
      (MeasureTheory.volume.real (spectrum ℂ T₁) +
        MeasureTheory.volume.real (spectrum ℂ T₂)) / Real.pi <
        (MeasureTheory.volume.real (spectrum ℂ T₁) ^ (1 / 2 : ℝ) +
          MeasureTheory.volume.real (spectrum ℂ T₂) ^ (1 / 2 : ℝ)) ^ 2 / Real.pi ∧
      (MeasureTheory.volume.real (spectrum ℂ T₁) ^ (1 / 2 : ℝ) +
        MeasureTheory.volume.real (spectrum ℂ T₂) ^ (1 / 2 : ℝ)) ^ 2 / Real.pi ≤
        MeasureTheory.volume.real (spectrum ℂ (T₁ + Complex.I • T₂)) / Real.pi := by
  let T₁ : HilbertTensor ℂ H H →L[ℂ] HilbertTensor ℂ H H := HilbertTensor.mapL A (1 : H →L[ℂ] H)
  let T₂ : HilbertTensor ℂ H H →L[ℂ] HilbertTensor ℂ H H := HilbertTensor.mapL (1 : H →L[ℂ] H) B
  let T : Fin 2 → HilbertTensor ℂ H H →L[ℂ] HilbertTensor ℂ H H := ![T₁, T₂]
  have hT_comm : ContinuousLinearMap.IsCommutingTuple T :=
    (ContinuousLinearMap.isCommutingTuple_iff T).mpr fun j k ↦ by
      fin_cases j <;> fin_cases k
      · exact Commute.refl _
      · change T₁ * T₂ = T₂ * T₁
        dsimp only [T₁, T₂]
        rw [← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul, mul_one, one_mul, mul_one, one_mul]
      · change T₂ * T₁ = T₁ * T₂
        dsimp only [T₁, T₂]
        rw [← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul, mul_one, one_mul, mul_one, one_mul]
      · exact Commute.refl _
  have hT_dc : OperatorDilation.IsDoublyCommuting T := by
    refine isDoublyCommuting_iff_commute.mpr ⟨hT_comm, fun j k hjk ↦ ?_⟩
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · change Commute (HilbertTensor.mapL A (.id ℂ H)).adjoint (HilbertTensor.mapL (.id ℂ H) B)
      rw [HilbertTensor.adjoint_mapL_id_right, commute_iff_eq, ← HilbertTensor.mapL_mul,
        ← HilbertTensor.mapL_mul]
      change HilbertTensor.mapL (A.adjoint * 1) (1 * B) =
        HilbertTensor.mapL (1 * A.adjoint) (B * 1)
      rw [mul_one, one_mul, mul_one, one_mul]
    · change Commute (HilbertTensor.mapL (.id ℂ H) B).adjoint (HilbertTensor.mapL A (.id ℂ H))
      rw [HilbertTensor.adjoint_mapL_id_left, commute_iff_eq, ← HilbertTensor.mapL_mul,
        ← HilbertTensor.mapL_mul]
      change HilbertTensor.mapL (1 * A) (B.adjoint * 1) =
        HilbertTensor.mapL (A * 1) (1 * B.adjoint)
      rw [one_mul, mul_one, mul_one, one_mul]
    · exact absurd rfl hjk
  have hT1_hyp : T₁.IsHyponormal := isHyponormal_mapL_id_right hA_hyp
  have hT2_hyp : T₂.IsHyponormal := isHyponormal_mapL_id_left hB_hyp
  have hT_hyp : IsHyponormalTuple T :=
    (isHyponormalTuple_iff_of_isDoublyCommuting hT_dc).mpr fun j ↦ by fin_cases j <;> assumption
  have hT_sh : IsSumHyponormal T := hT_hyp.isSumHyponormal
  have hT1_nn : ¬ IsStarNormal T₁ := not_isStarNormal_mapL_id_right hA_nn
  have hT2_nn : ¬ IsStarNormal T₂ := not_isStarNormal_mapL_id_left hB_nn
  have : Nontrivial (H →L[ℂ] H) := ⟨⟨1, 0, fun h ↦ by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    exact hx (by simpa using DFunLike.congr_fun h x)⟩⟩
  have hspA_ne : (spectrum ℂ A).Nonempty := spectrum.nonempty A
  have hspB_ne : (spectrum ℂ B).Nonempty := spectrum.nonempty B
  have hts_AB : ContinuousLinearMap.taylorSpectrum T =
      {μ : Fin 2 → ℂ | μ 0 ∈ spectrum ℂ A ∧ μ 1 ∈ spectrum ℂ B} :=
    ContinuousLinearMap.taylorSpectrum_hilbertTensor_pair A B
  have hsp_T1 : spectrum ℂ T₁ = spectrum ℂ A := by
    change spectrum ℂ (T 0) = spectrum ℂ A
    rw [← ContinuousLinearMap.spectrum_eq_proj_taylorSpectrum hT_comm.apply 0, hts_AB]
    ext z
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨μ, ⟨hμ0, _⟩, rfl⟩; exact hμ0
    · obtain ⟨w, hw⟩ := hspB_ne
      exact ⟨![z, w], ⟨hz, hw⟩, rfl⟩
  have hsp_T2 : spectrum ℂ T₂ = spectrum ℂ B := by
    change spectrum ℂ (T 1) = spectrum ℂ B
    rw [← ContinuousLinearMap.spectrum_eq_proj_taylorSpectrum hT_comm.apply 1, hts_AB]
    ext z
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨μ, ⟨_, hμ1⟩, rfl⟩; exact hμ1
    · obtain ⟨w, hw⟩ := hspA_ne
      exact ⟨![w, z], ⟨hw, hz⟩, rfl⟩
  have hts_eq : ContinuousLinearMap.taylorSpectrum T =
      {μ : Fin 2 → ℂ | μ 0 ∈ spectrum ℂ T₁ ∧ μ 1 ∈ spectrum ℂ T₂} := by
    rw [hts_AB, hsp_T1, hsp_T2]
  have hsp_sum :
      spectrum ℂ (T₁ + Complex.I • T₂) = spectrum ℂ T₁ + spectrum ℂ (Complex.I • T₂) := by
    have halt : T₁ + Complex.I • T₂ =
        ContinuousLinearMap.tuplePolyEval T (altLinearPoly 2) := by
      rw [altLinearPoly_def, ContinuousLinearMap.tuplePolyEval_linear, ← altLinearEval_def,
        altLinearEval_eq_sum_pairs (by norm_num : 1 ≤ 2)]
      simp [T]
    rw [halt, ContinuousLinearMap.taylorSpectralMapping_mvPolynomial hT_comm.apply, hts_eq,
      spectrum_smul_eq_mul_image Complex.I_ne_zero T₂]
    ext z
    constructor
    · rintro ⟨μ, ⟨hμ0, hμ1⟩, rfl⟩
      refine ⟨μ 0, hμ0, Complex.I * μ 1, ⟨μ 1, hμ1, rfl⟩, ?_⟩
      change μ 0 + Complex.I * μ 1 = MvPolynomial.eval μ (altLinearPoly 2)
      rw [← altLinearEval_complex_eq_eval, altLinearEval_def, Fin.sum_univ_two,
        altLinearCoeff_of_mod_two_eq_zero (by decide),
        altLinearCoeff_of_mod_two_ne_zero (by decide), one_smul, smul_eq_mul]
    · rintro ⟨z₁, hz₁, _, ⟨z₂, hz₂, rfl⟩, rfl⟩
      refine ⟨![z₁, z₂], ⟨hz₁, hz₂⟩, ?_⟩
      change MvPolynomial.eval ![z₁, z₂] (altLinearPoly 2) = z₁ + Complex.I * z₂
      rw [← altLinearEval_complex_eq_eval, altLinearEval_def, Fin.sum_univ_two,
        altLinearCoeff_of_mod_two_eq_zero (by decide),
        altLinearCoeff_of_mod_two_ne_zero (by decide), one_smul, smul_eq_mul]
      rfl
  have hfin_C : Module.finrank ℝ ℂ ≠ 0 := by rw [Complex.finrank_real_complex]; norm_num
  have hsp1_ne : (spectrum ℂ T₁).Nonempty := hsp_T1 ▸ hspA_ne
  have hsp2_ne : (spectrum ℂ T₂).Nonempty := hsp_T2 ▸ hspB_ne
  have hspI_ne : (spectrum ℂ (Complex.I • T₂)).Nonempty := spectrum.nonempty _
  have hsp1_cp : IsCompact (spectrum ℂ T₁) := spectrum.isCompact T₁
  have hspI_cp : IsCompact (spectrum ℂ (Complex.I • T₂)) := spectrum.isCompact (Complex.I • T₂)
  have hspI_nm : NullMeasurableSet (spectrum ℂ (Complex.I • T₂)) MeasureTheory.volume :=
    hspI_cp.isClosed.measurableSet.nullMeasurableSet
  have hsum_cp : IsCompact (spectrum ℂ T₁ + spectrum ℂ (Complex.I • T₂)) := hsp1_cp.add hspI_cp
  have hsum_fin : MeasureTheory.volume (spectrum ℂ T₁ + spectrum ℂ (Complex.I • T₂)) ≠ ∞ :=
    hsum_cp.measure_lt_top.ne
  have hbm := TauCeti.volume_real_rpow_add_volume_real_rpow_le hfin_C hsp1_ne
    hspI_ne hspI_nm hsum_fin
  rw [Complex.finrank_real_complex, ← hsp_sum] at hbm
  have hvol_T2 : MeasureTheory.volume.real (spectrum ℂ (Complex.I • T₂)) =
      MeasureTheory.volume.real (spectrum ℂ T₂) := by
    rw [spectrum_smul_eq_mul_image Complex.I_ne_zero T₂, Measure.real_def, Measure.real_def,
      volume_complex_mul_image, Complex.norm_I, one_pow, ENNReal.ofReal_one, one_mul]
  rw [hvol_T2] at hbm
  have hbm_sq : (MeasureTheory.volume.real (spectrum ℂ T₁) ^ (1 / 2 : ℝ) +
      MeasureTheory.volume.real (spectrum ℂ T₂) ^ (1 / 2 : ℝ)) ^ 2 ≤
      MeasureTheory.volume.real (spectrum ℂ (T₁ + Complex.I • T₂)) := by
    have hlhs : 0 ≤ MeasureTheory.volume.real (spectrum ℂ T₁) ^ (2 : ℝ)⁻¹ +
        MeasureTheory.volume.real (spectrum ℂ T₂) ^ (2 : ℝ)⁻¹ := by positivity
    have hrhs : (MeasureTheory.volume.real (spectrum ℂ (T₁ + Complex.I • T₂)) ^ (2 : ℝ)⁻¹) ^ 2 =
        MeasureTheory.volume.real (spectrum ℂ (T₁ + Complex.I • T₂)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul MeasureTheory.measureReal_nonneg]
      norm_num
    rw [one_div]
    calc (MeasureTheory.volume.real (spectrum ℂ T₁) ^ (2 : ℝ)⁻¹ +
          MeasureTheory.volume.real (spectrum ℂ T₂) ^ (2 : ℝ)⁻¹) ^ 2
        ≤ (MeasureTheory.volume.real (spectrum ℂ (T₁ + Complex.I • T₂)) ^ (2 : ℝ)⁻¹) ^ 2 :=
          pow_le_pow_left₀ hlhs hbm 2
      _ = MeasureTheory.volume.real (spectrum ℂ (T₁ + Complex.I • T₂)) := hrhs
  have hnorm_le : ‖tupleCommutator T‖ ≤
      (MeasureTheory.volume.real (spectrum ℂ T₁) +
        MeasureTheory.volume.real (spectrum ℂ T₂)) / Real.pi := by
    have htc : tupleCommutator T = selfCommutator T₁ + selfCommutator T₂ := by
      rw [tupleCommutator_def, Fin.sum_univ_two]; rfl
    have h1 := hT1_hyp.norm_selfCommutator_le_div_pi
    have h2 := hT2_hyp.norm_selfCommutator_le_div_pi
    rw [← selfCommutator_eq_sub, ← Measure.real_def] at h1 h2
    calc ‖tupleCommutator T‖ ≤ ‖selfCommutator T₁‖ + ‖selfCommutator T₂‖ := htc ▸ norm_add_le _ _
      _ ≤ MeasureTheory.volume.real (spectrum ℂ T₁) / Real.pi +
            MeasureTheory.volume.real (spectrum ℂ T₂) / Real.pi := add_le_add h1 h2
      _ = (MeasureTheory.volume.real (spectrum ℂ T₁) +
            MeasureTheory.volume.real (spectrum ℂ T₂)) / Real.pi := (add_div _ _ _).symm
  have hvol1_pos : 0 < MeasureTheory.volume.real (spectrum ℂ T₁) := by
    have hne0 : MeasureTheory.volume (spectrum ℂ T₁) ≠ 0 := fun hz ↦
      hT1_nn (hT1_hyp.isStarNormal_of_volume_spectrum_eq_zero hz)
    rw [Measure.real_def]
    exact ENNReal.toReal_pos hne0 hsp1_cp.measure_lt_top.ne
  have hvol2_pos : 0 < MeasureTheory.volume.real (spectrum ℂ T₂) := by
    have hne0 : MeasureTheory.volume (spectrum ℂ T₂) ≠ 0 := fun hz ↦
      hT2_nn (hT2_hyp.isStarNormal_of_volume_spectrum_eq_zero hz)
    rw [Measure.real_def]
    exact ENNReal.toReal_pos hne0 (spectrum.isCompact T₂).measure_lt_top.ne
  have hstrict : (MeasureTheory.volume.real (spectrum ℂ T₁) +
      MeasureTheory.volume.real (spectrum ℂ T₂)) / Real.pi <
      (MeasureTheory.volume.real (spectrum ℂ T₁) ^ (1 / 2 : ℝ) +
        MeasureTheory.volume.real (spectrum ℂ T₂) ^ (1 / 2 : ℝ)) ^ 2 / Real.pi := by
    refine div_lt_div_of_pos_right ?_ Real.pi_pos
    have hsq1 : (MeasureTheory.volume.real (spectrum ℂ T₁) ^ (1 / 2 : ℝ)) ^ 2 =
        MeasureTheory.volume.real (spectrum ℂ T₁) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hvol1_pos.le]; norm_num
    have hsq2 : (MeasureTheory.volume.real (spectrum ℂ T₂) ^ (1 / 2 : ℝ)) ^ 2 =
        MeasureTheory.volume.real (spectrum ℂ T₂) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hvol2_pos.le]; norm_num
    have hcross : 0 < 2 * (MeasureTheory.volume.real (spectrum ℂ T₁) ^ (1 / 2 : ℝ) *
        MeasureTheory.volume.real (spectrum ℂ T₂) ^ (1 / 2 : ℝ)) := by positivity
    linarith [add_sq (MeasureTheory.volume.real (spectrum ℂ T₁) ^ (1 / 2 : ℝ))
      (MeasureTheory.volume.real (spectrum ℂ T₂) ^ (1 / 2 : ℝ))]
  have hlast : (MeasureTheory.volume.real (spectrum ℂ T₁) ^ (1 / 2 : ℝ) +
      MeasureTheory.volume.real (spectrum ℂ T₂) ^ (1 / 2 : ℝ)) ^ 2 / Real.pi ≤
      MeasureTheory.volume.real (spectrum ℂ (T₁ + Complex.I • T₂)) / Real.pi :=
    div_le_div_of_nonneg_right hbm_sq Real.pi_pos.le
  exact ⟨hT_dc, hT_hyp, hT_sh, hT1_nn, hT2_nn, hts_eq, hsp_sum, hbm_sq, hnorm_le, hstrict,
    hlast⟩

/-- Concrete non-vacuity witness for Example 4.5 with
`A = B = lp.unilateralShift` on `HilbertTensor ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)`.
-/
theorem classicalPutnam_unilateralShift_witness :
    let H₀ := lp (fun _ : ℕ ↦ ℂ) 2
    let S : H₀ →L[ℂ] H₀ := lp.unilateralShift
    let T₁ : HilbertTensor ℂ H₀ H₀ →L[ℂ] HilbertTensor ℂ H₀ H₀ :=
      HilbertTensor.mapL S (1 : H₀ →L[ℂ] H₀)
    let T₂ : HilbertTensor ℂ H₀ H₀ →L[ℂ] HilbertTensor ℂ H₀ H₀ :=
      HilbertTensor.mapL (1 : H₀ →L[ℂ] H₀) S
    let T : Fin 2 → HilbertTensor ℂ H₀ H₀ →L[ℂ] HilbertTensor ℂ H₀ H₀ := ![T₁, T₂]
    OperatorDilation.IsDoublyCommuting T ∧ IsHyponormalTuple T ∧ IsSumHyponormal T ∧
      ‖tupleCommutator T‖ ≤
        (MeasureTheory.volume.real (spectrum ℂ T₁) +
          MeasureTheory.volume.real (spectrum ℂ T₂)) / Real.pi ∧
      (MeasureTheory.volume.real (spectrum ℂ T₁) +
        MeasureTheory.volume.real (spectrum ℂ T₂)) / Real.pi <
        (MeasureTheory.volume.real (spectrum ℂ T₁) ^ (1 / 2 : ℝ) +
          MeasureTheory.volume.real (spectrum ℂ T₂) ^ (1 / 2 : ℝ)) ^ 2 / Real.pi ∧
      (MeasureTheory.volume.real (spectrum ℂ T₁) ^ (1 / 2 : ℝ) +
        MeasureTheory.volume.real (spectrum ℂ T₂) ^ (1 / 2 : ℝ)) ^ 2 / Real.pi ≤
        MeasureTheory.volume.real (spectrum ℂ (T₁ + Complex.I • T₂)) / Real.pi := by
  let H₀ := lp (fun _ : ℕ ↦ ℂ) 2
  have : Nontrivial H₀ :=
    ⟨⟨lp.single 2 0 1, 0, fun h ↦ by
      have := congrArg (fun f : H₀ ↦ f 0) h; simp at this⟩⟩
  have hS_nn : ¬ IsStarNormal lp.unilateralShift := fun hN ↦ by
    have h0 := (isStarNormal_iff_selfCommutator_eq_zero lp.unilateralShift).mp hN
    have heq := lp.putnam_eq_unilateralShift
    rw [← selfCommutator_eq_sub, h0, norm_zero, mul_zero, ENNReal.ofReal_zero,
      lp.spectrum_unilateralShift, Complex.volume_closedBall, ENNReal.ofReal_one, one_pow,
      one_mul] at heq
    exact NNReal.pi_pos.ne' (ENNReal.coe_eq_zero.mp heq.symm)
  obtain ⟨hdc, hhyp, hsh, _, _, _, _, _, h1, h2, h3⟩ :=
    classicalPutnam_example lp.isHyponormal_unilateralShift lp.isHyponormal_unilateralShift
      hS_nn hS_nn
  exact ⟨hdc, hhyp, hsh, h1, h2, h3⟩

end ClassicalPutnamExample

/-! ### 3. Proposition 4.6 (`\label{real-imaginary-spectrum}`, `L901–918`) -/

section RealImaginarySpectrum

/-- Alternating real/pure-imaginary coordinate locus in `ℂ^d`:
even `0`-indexed coordinates lie in `ℝ` (`im = 0`) and odd coordinates lie in `i ℝ` (`re = 0`),
matching `{ (z_1, ..., z_d) : z_{2j-1}, i z_{2j} ∈ ℝ }` (`sum-hyponormality.tex:906–910`). -/
def altRealImagSet (d : ℕ) : Set (Fin d → ℂ) :=
  {z : Fin d → ℂ | ∀ j : Fin d, if j.val % 2 = 0 then (z j).im = 0 else (z j).re = 0}

/-- Membership characterization for `altRealImagSet`. -/
@[simp, grind =] theorem mem_altRealImagSet_iff {d : ℕ} {z : Fin d → ℂ} :
    z ∈ altRealImagSet d ↔
      ∀ j : Fin d, if j.val % 2 = 0 then (z j).im = 0 else (z j).re = 0 := by rfl

/-- On `altRealImagSet d`, the alternating linear combination `altLinearEval z` is real
(`im = 0`). -/
theorem altRealImagSet_subset_preimage_im_eq_zero (d : ℕ) :
    altRealImagSet d ⊆ (altLinearEval : (Fin d → ℂ) → ℂ) ⁻¹' {w : ℂ | w.im = 0} := by
  intro z hz
  rw [Set.mem_preimage, Set.mem_ofPred_eq, altLinearEval_def, Complex.im_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj := hz j
  by_cases hm : j.val % 2 = 0
  · simp only [hm, ↓reduceIte, altLinearCoeff_of_mod_two_eq_zero hm, one_smul] at hj ⊢
    exact hj
  · simp only [hm, ↓reduceIte, altLinearCoeff_of_mod_two_ne_zero hm, smul_eq_mul,
      Complex.mul_im, Complex.I_re, Complex.I_im] at hj ⊢
    linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma map_isSumHyponormal_starAlgHom
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type*} [Fintype ι] (φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (K →L[ℂ] K))
    {T : ι → H →L[ℂ] H} (hT : IsSumHyponormal T) :
    IsSumHyponormal (fun j ↦ φ (T j)) := by
  rcases isSumHyponormal_iff.mp hT with ⟨hT_comm, hT_pos⟩
  refine isSumHyponormal_iff.mpr
    ⟨(ContinuousLinearMap.isCommutingTuple_iff _).mpr fun j k ↦ (hT_comm.apply j k).map φ, ?_⟩
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT_pos
  have htc : tupleCommutator (fun j ↦ φ (T j)) = φ (tupleCommutator T) := by
    simp only [tupleCommutator_def, selfCommutator_eq_sub, map_sum, map_sub, map_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [← ContinuousLinearMap.star_eq_adjoint, map_star]
  rw [htc, hC, map_mul, map_star]
  exact star_mul_self_nonneg (φ C)

private lemma map_imaginaryPart_starAlgHom
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (K →L[ℂ] K)) (A : H →L[ℂ] H) :
    (imaginaryPart (φ A) : K →L[ℂ] K) = φ (imaginaryPart A : H →L[ℂ] H) := by
  rw [imaginaryPart_coe_eq_inv_two_mul_I_sub, imaginaryPart_coe_eq_inv_two_mul_I_sub,
    map_smul, map_sub, ← ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.star_eq_adjoint, map_star]

private lemma isEssentiallyNormalTuple_of_calkin_altRealImag.{u}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : ℕ} {T : Fin d → E →L[ℂ] E} (hT_comm : ContinuousLinearMap.IsCommutingTuple T)
    (hspec : ContinuousLinearMap.essentialTaylorSpectrum T ⊆ altRealImagSet d)
    (hred : ∀ (K₀ : Type u) [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
      (ρ : ContinuousLinearMap.CalkinAlgebra ℂ E →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀)),
      let S : Fin d → K₀ →L[ℂ] K₀ := fun j ↦ ρ (ContinuousLinearMap.calkinStarAlgHom E (T j))
      ContinuousLinearMap.taylorSpectrum S ⊆ altRealImagSet d → IsNormalTuple S) :
    IsEssentiallyNormalTuple T := by
  by_cases hH : FiniteDimensional ℂ E
  · refine isEssentiallyNormalTuple_iff_isCompactOperator_selfCommutator.mpr ⟨hT_comm, fun j ↦ ?_⟩
    have hid : IsCompactOperator (1 : E →L[ℂ] E) :=
      (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ) (E := E)).mpr hH
    simpa using hid.comp_clm (selfCommutator (T j))
  · have : Nontrivial (ContinuousLinearMap.CalkinAlgebra ℂ E) :=
      ContinuousLinearMap.nontrivial_calkinAlgebra_of_not_finiteDimensional hH
    obtain ⟨K₀, _, _, _, ρ, hρ⟩ :=
      CStarAlgebra.exists_unital_isometric_starAlgHom (ContinuousLinearMap.CalkinAlgebra ℂ E)
    let S : Fin d → K₀ →L[ℂ] K₀ := fun j ↦ ρ (ContinuousLinearMap.calkinStarAlgHom E (T j))
    have hS_spec : ContinuousLinearMap.taylorSpectrum S ⊆ altRealImagSet d := by
      have heq :=
        ContinuousLinearMap.taylorSpectrum_comp_calkinStarAlgHom_eq_essentialTaylorSpectrum
          ρ hρ.injective hT_comm.apply
      exact heq ▸ hspec
    have hN := hred K₀ ρ hS_spec
    refine isEssentiallyNormalTuple_iff_isCompactOperator_selfCommutator.mpr ⟨hT_comm, fun j ↦ ?_⟩
    let φ := ρ.comp (ContinuousLinearMap.calkinStarAlgHom E)
    have hself : φ (selfCommutator (T j)) = selfCommutator (S j) := by
      simp only [S, φ, selfCommutator_eq_sub, map_sub, map_mul,
        ← ContinuousLinearMap.star_eq_adjoint, map_star]
      rfl
    have h0 : selfCommutator (S j) = 0 := (isNormalTuple_iff_selfCommutator_eq_zero.mp hN).2 j
    have hmk : ContinuousLinearMap.calkinStarAlgHom E (selfCommutator (T j)) = 0 :=
      hρ.injective (by change φ (selfCommutator (T j)) = ρ 0; rw [hself, h0, map_zero])
    rwa [ContinuousLinearMap.calkinStarAlgHom_apply,
      ContinuousLinearMap.calkinMk_eq_zero_iff] at hmk

/-- **Proposition 4.6 (`\label{real-imaginary-spectrum}`, `d ≤ 2`, normal case)**:
if `d ≤ 2`, `T` is sum-hyponormal with commuting imaginary parts, and `σ(T) ⊆ altRealImagSet d`,
then `T` is normal. -/
theorem IsSumHyponormal.isNormalTuple_of_taylorSpectrum_subset_altRealImag_of_le_two
    {d : ℕ} (hd : d ≤ 2) {T : Fin d → H →L[ℂ] H} (hT : IsSumHyponormal T)
    (hIm : ∀ j l, Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H))
    (hspec : ContinuousLinearMap.taylorSpectrum T ⊆ altRealImagSet d) : IsNormalTuple T :=
  hT.isNormalTuple_of_taylorSpectrum_subset_preimage_of_le_two hd hIm
    (Complex.volume_setOf_im_eq 0) (hspec.trans (altRealImagSet_subset_preimage_im_eq_zero d))

/-- **Proposition 4.6 (`\label{real-imaginary-spectrum}`, doubly commuting all-`d`, normal case)**:
if `T` is doubly commuting and sum-hyponormal and `σ(T) ⊆ altRealImagSet d`, then `T` is normal.
-/
theorem isNormalTuple_of_taylorSpectrum_subset_altRealImag_of_isDoublyCommuting
    {d : ℕ} {T : Fin d → H →L[ℂ] H} (hT_dc : OperatorDilation.IsDoublyCommuting T)
    (hT_sh : IsSumHyponormal T)
    (hspec : ContinuousLinearMap.taylorSpectrum T ⊆ altRealImagSet d) : IsNormalTuple T :=
  isNormalTuple_of_taylorSpectrum_subset_preimage_of_isDoublyCommuting hT_dc hT_sh
    (Complex.volume_setOf_im_eq 0) (hspec.trans (altRealImagSet_subset_preimage_im_eq_zero d))

/-- **Proposition 4.6 (`\label{real-imaginary-spectrum}`, same-parity all-`d`, normal case)**:
if `T` is sum-hyponormal with commuting imaginary parts, `[T_j†, T_l] = 0` for `j ≠ l` of the
same parity, and `σ(T) ⊆ altRealImagSet d`, then `T` is normal. -/
theorem IsSumHyponormal.isNormalTuple_of_taylorSpectrum_subset_altRealImag_of_sameParity
    {d : ℕ} {T : Fin d → H →L[ℂ] H} (hT : IsSumHyponormal T)
    (hIm : ∀ j l, Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H))
    (hpar : ∀ j l : Fin d, j ≠ l → j.val % 2 = l.val % 2 →
      opCommutator (T j).adjoint (T l) = 0)
    (hspec : ContinuousLinearMap.taylorSpectrum T ⊆ altRealImagSet d) : IsNormalTuple T :=
  hT.isNormalTuple_of_taylorSpectrum_subset_preimage_of_sameParity hIm hpar
    (Complex.volume_setOf_im_eq 0) (hspec.trans (altRealImagSet_subset_preimage_im_eq_zero d))

/-- **Proposition 4.6 (`\label{real-imaginary-spectrum}`, `d ≤ 2`, essential case)**:
if `d ≤ 2`, `T` is sum-hyponormal with commuting imaginary parts, and `σ_e(T) ⊆ altRealImagSet d`,
then `T` is essentially normal. -/
theorem IsSumHyponormal.isEssentiallyNormalTuple_of_essSpectrum_subset_altRealImag_le_two
    {d : ℕ} (hd : d ≤ 2) {T : Fin d → H →L[ℂ] H} (hT : IsSumHyponormal T)
    (hIm : ∀ j l, Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H))
    (hspec : ContinuousLinearMap.essentialTaylorSpectrum T ⊆ altRealImagSet d) :
    IsEssentiallyNormalTuple T := by
  refine isEssentiallyNormalTuple_of_calkin_altRealImag (isSumHyponormal_iff.mp hT).1 hspec ?_
  intro K₀ _ _ _ ρ S hS_spec
  let φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀) := ρ.comp (ContinuousLinearMap.calkinStarAlgHom H)
  have hS_sh : IsSumHyponormal S := map_isSumHyponormal_starAlgHom φ hT
  have hS_im :
      ∀ j l, Commute (imaginaryPart (S j) : K₀ →L[ℂ] K₀) (imaginaryPart (S l) : K₀ →L[ℂ] K₀) :=
    fun j l ↦ by
      change Commute (imaginaryPart (φ (T j)) : K₀ →L[ℂ] K₀)
        (imaginaryPart (φ (T l)) : K₀ →L[ℂ] K₀)
      rw [map_imaginaryPart_starAlgHom, map_imaginaryPart_starAlgHom]
      exact (hIm j l).map φ
  exact hS_sh.isNormalTuple_of_taylorSpectrum_subset_altRealImag_of_le_two hd hS_im hS_spec

/-- **Proposition 4.6 (`\label{real-imaginary-spectrum}`, doubly commuting all-`d`,
essential case)**:
if `T` is doubly commuting and sum-hyponormal and `σ_e(T) ⊆ altRealImagSet d`, then `T` is
essentially normal. -/
theorem isEssentiallyNormalTuple_of_essSpectrum_subset_altRealImag_of_isDoublyCommuting
    {d : ℕ} {T : Fin d → H →L[ℂ] H} (hT_dc : OperatorDilation.IsDoublyCommuting T)
    (hT_sh : IsSumHyponormal T)
    (hspec : ContinuousLinearMap.essentialTaylorSpectrum T ⊆ altRealImagSet d) :
    IsEssentiallyNormalTuple T := by
  have hT_comm := isCommutingTuple_of_isDoublyCommuting hT_dc
  refine isEssentiallyNormalTuple_of_calkin_altRealImag hT_comm hspec ?_
  intro K₀ _ _ _ ρ S hS_spec
  let φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀) := ρ.comp (ContinuousLinearMap.calkinStarAlgHom H)
  have hS_dc : OperatorDilation.IsDoublyCommuting S := by
    refine isDoublyCommuting_iff_commute.mpr
      ⟨(ContinuousLinearMap.isCommutingTuple_iff _).mpr fun j k ↦ (hT_comm.apply j k).map φ,
        fun j k hjk ↦ ?_⟩
    change Commute (φ (T j)).adjoint (φ (T k))
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, ContinuousLinearMap.star_eq_adjoint]
    exact (commute_adjoint_of_isDoublyCommuting hT_dc hjk).map φ
  exact isNormalTuple_of_taylorSpectrum_subset_altRealImag_of_isDoublyCommuting hS_dc
    (map_isSumHyponormal_starAlgHom φ hT_sh) hS_spec

/-- **Proposition 4.6 (`\label{real-imaginary-spectrum}`, same-parity all-`d`, essential case)**:
if `T` is sum-hyponormal with commuting imaginary parts, `[T_j†, T_l] = 0` for `j ≠ l` of the
same parity, and `σ_e(T) ⊆ altRealImagSet d`, then `T` is essentially normal. -/
theorem IsSumHyponormal.isEssentiallyNormalTuple_of_essSpectrum_subset_altRealImag_sameParity
    {d : ℕ} {T : Fin d → H →L[ℂ] H} (hT : IsSumHyponormal T)
    (hIm : ∀ j l, Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H))
    (hpar : ∀ j l : Fin d, j ≠ l → j.val % 2 = l.val % 2 →
      opCommutator (T j).adjoint (T l) = 0)
    (hspec : ContinuousLinearMap.essentialTaylorSpectrum T ⊆ altRealImagSet d) :
    IsEssentiallyNormalTuple T := by
  refine isEssentiallyNormalTuple_of_calkin_altRealImag (isSumHyponormal_iff.mp hT).1 hspec ?_
  intro K₀ _ _ _ ρ S hS_spec
  let φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀) := ρ.comp (ContinuousLinearMap.calkinStarAlgHom H)
  have hS_im :
      ∀ j l, Commute (imaginaryPart (S j) : K₀ →L[ℂ] K₀) (imaginaryPart (S l) : K₀ →L[ℂ] K₀) :=
    fun j l ↦ by
      change Commute (imaginaryPart (φ (T j)) : K₀ →L[ℂ] K₀)
        (imaginaryPart (φ (T l)) : K₀ →L[ℂ] K₀)
      rw [map_imaginaryPart_starAlgHom, map_imaginaryPart_starAlgHom]
      exact (hIm j l).map φ
  have hS_par : ∀ j l : Fin d, j ≠ l → j.val % 2 = l.val % 2 →
      opCommutator (S j).adjoint (S l) = 0 := fun j l hjl hmod ↦ by
    have heq : opCommutator (S j).adjoint (S l) = φ (opCommutator (T j).adjoint (T l)) := by
      change opCommutator (φ (T j)).adjoint (φ (T l)) = _
      simp only [opCommutator_def, map_sub, map_mul, ← ContinuousLinearMap.star_eq_adjoint,
        map_star]
    rw [heq, hpar j l hjl hmod, map_zero]
  have hS_sh : IsSumHyponormal S := map_isSumHyponormal_starAlgHom φ hT
  exact hS_sh.isNormalTuple_of_taylorSpectrum_subset_altRealImag_of_sameParity
    hS_im hS_par hS_spec

end RealImaginarySpectrum

/-! ### 4. Proposition 4.7 (`\label{main-3-coro}`, `L922–946`) -/

section MainThreeCoro

private lemma norm_add_I_smul_eq_norm_sub_I_smul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (r : ℝ) (e : H) :
    ‖A e + (Complex.I * (r : ℂ)) • e‖ = ‖A e - (Complex.I * (r : ℂ)) • e‖ := by
  have him_zero : (⟪A e, e⟫_ℂ).im = 0 := by
    have hconj : star ⟪A e, e⟫_ℂ = ⟪A e, e⟫_ℂ := by
      rw [Complex.star_def, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
        hA.adjoint_eq]
    exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)
  have hre0 : (⟪A e, (Complex.I * (r : ℂ)) • e⟫_ℂ).re = 0 := by
    rw [inner_smul_right, Complex.mul_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, him_zero]
    ring
  have hsq : ‖A e + (Complex.I * (r : ℂ)) • e‖ ^ 2 =
      ‖A e - (Complex.I * (r : ℂ)) • e‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
    simp only [RCLike.re_to_complex, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, Complex.add_re, Complex.sub_re]
    have hre1 : (⟪(Complex.I * (r : ℂ)) • e, A e⟫_ℂ).re = 0 := by
      rw [← inner_conj_symm, Complex.conj_re, hre0]
    rw [hre0, hre1]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Proposition 4.7 (`\label{main-3-coro}`, part (b), `sum-hyponormality.tex:927, 934–946`)**:
if `T` is a sum-hyponormal finite tuple with commuting compact imaginary parts, then `T` is
normal. -/
theorem IsSumHyponormal.isNormalTuple_of_commute_imagPart_of_isCompactOperator
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H} (hT : IsSumHyponormal T)
    (hIm : ∀ j l, Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H))
    (hcpt : ∀ j, IsCompactOperator (imaginaryPart (T j) : H →L[ℂ] H)) : IsNormalTuple T := by
  have hIm_comm :
      ContinuousLinearMap.IsCommutingTuple (fun j ↦ (imaginaryPart (T j) : H →L[ℂ] H)) :=
    (ContinuousLinearMap.isCommutingTuple_iff _).mpr hIm
  obtain ⟨κ, b, lam, hb⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_common_eigenvectors_of_isCompactOperator_isSelfAdjoint
      hIm_comm hcpt fun j ↦ isSelfAdjoint_imaginaryPart_coe (T j)
  have hT_pos := (isSumHyponormal_iff.mp hT).2
  obtain ⟨Q, hQ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT_pos
  have hQ_adj : tupleCommutator T = Q.adjoint * Q := by
    rwa [← ContinuousLinearMap.star_eq_adjoint]
  have hker_basis : ∀ k : κ, tupleCommutator T (b k) = 0 := fun k ↦ by
    have hnorm_eq : ∀ j : ι, ‖T j (b k)‖ = ‖(T j).adjoint (b k)‖ := fun j ↦ by
      have h1 : T j (b k) =
          (realPart (T j) : H →L[ℂ] H) (b k) + (Complex.I * (lam k j : ℂ)) • b k := by
        calc T j (b k) =
              ((realPart (T j) : H →L[ℂ] H) + Complex.I • (imaginaryPart (T j) : H →L[ℂ] H))
                (b k) := by
              rw [realPart_add_I_smul_imaginaryPart]
          _ = (realPart (T j) : H →L[ℂ] H) (b k) +
                Complex.I • ((imaginaryPart (T j) : H →L[ℂ] H) (b k)) := by simp
          _ = (realPart (T j) : H →L[ℂ] H) (b k) + (Complex.I * (lam k j : ℂ)) • b k := by
              rw [hb k j, smul_smul]
      have h2 : (T j).adjoint (b k) =
          (realPart (T j) : H →L[ℂ] H) (b k) - (Complex.I * (lam k j : ℂ)) • b k := by
        calc (T j).adjoint (b k) =
              ((realPart (T j) : H →L[ℂ] H) - Complex.I • (imaginaryPart (T j) : H →L[ℂ] H))
                (b k) := by
                rw [realPart_sub_I_smul_imaginaryPart]
          _ = (realPart (T j) : H →L[ℂ] H) (b k) -
                Complex.I • ((imaginaryPart (T j) : H →L[ℂ] H) (b k)) := by simp
          _ = (realPart (T j) : H →L[ℂ] H) (b k) - (Complex.I * (lam k j : ℂ)) • b k := by
              rw [hb k j, smul_smul]
      rw [h1, h2]
      exact norm_add_I_smul_eq_norm_sub_I_smul (realPart (T j) : H →L[ℂ] H)
        (isSelfAdjoint_realPart_coe (T j)) (lam k j) (b k)
    have hre0 : (⟪tupleCommutator T (b k), b k⟫_ℂ).re = 0 := by
      rw [re_inner_tupleCommutator_eq]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hnorm_eq j, sub_self]
    have hQbk : Q (b k) = 0 := by
      have hsq0 : ‖Q (b k)‖ ^ 2 = 0 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]
        have hin : ⟪Q (b k), Q (b k)⟫_ℂ = ⟪tupleCommutator T (b k), b k⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← mul_apply_eq_comp, ← hQ_adj]
        rw [hin, hre0]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    rw [hQ_adj, mul_apply_eq_comp, hQbk, map_zero]
  have hker_top : LinearMap.ker (tupleCommutator T : H →ₗ[ℂ] H) = ⊤ := by
    let K : Submodule ℂ H := LinearMap.ker (tupleCommutator T : H →ₗ[ℂ] H)
    have hK_cl : IsClosed (K : Set H) := (tupleCommutator T).isClosed_ker
    have hspan : Submodule.span ℂ (Set.range b) ≤ K :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr fun k ↦
        (LinearMap.mem_ker.mpr (hker_basis k)))
    have hclo := Submodule.topologicalClosure_minimal _ hspan hK_cl
    rw [b.dense_span] at hclo
    exact top_le_iff.mp hclo
  have hsn : IsSumNormal T := by
    refine isSumNormal_iff.mpr ⟨(isSumHyponormal_iff.mp hT).1, ContinuousLinearMap.ext fun x ↦ ?_⟩
    exact LinearMap.mem_ker.mp (hker_top ▸ Submodule.mem_top)
  exact hsn.isNormalTuple_of_commute_imagPart hIm

/-- **Proposition 4.7 (`\label{main-3-coro}`, combined `(a) ∨ (b)`,
`sum-hyponormality.tex:922–930`)**:
a sum-hyponormal commuting `d`-tuple with commuting imaginary parts is normal whenever either `(a)`
it is sum-normal or `(b)` every `(imaginaryPart (T j) : H →L[ℂ] H)` is compact. -/
theorem IsSumHyponormal.isNormalTuple_of_commute_imagPart_of_sumNormal_or_compactImagPart
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H} (hT : IsSumHyponormal T)
    (hIm : ∀ j l, Commute (imaginaryPart (T j) : H →L[ℂ] H) (imaginaryPart (T l) : H →L[ℂ] H))
    (hcond : IsSumNormal T ∨ ∀ j, IsCompactOperator (imaginaryPart (T j) : H →L[ℂ] H)) :
    IsNormalTuple T := by
  rcases hcond with hsn | hcpt
  · exact hsn.isNormalTuple_of_commute_imagPart hIm
  · exact hT.isNormalTuple_of_commute_imagPart_of_isCompactOperator hIm hcpt

end MainThreeCoro

/-! ### 5. Corollary `\label{coro-single}` (`L966–976`) -/

section CoroSingle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Corollary `\label{coro-single}` (`sum-hyponormality.tex:966–976`, TFAE)**:
for any commuting tuple `T` with compact tuple commutator `[T†, T] ∈ C(H)`, the following are
equivalent:
`(i)` `T` is essentially normal;
`(ii)` `[T_j†, T_k]` is compact for all `j ≠ k`;
`(iii)` `[T_j, [T_k†, T_k]]` is compact for all `j ≠ k`. -/
theorem tfae_isEssentiallyNormalTuple_of_isCompactOperator_tupleCommutator
    {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H} (hT : ContinuousLinearMap.IsCommutingTuple T)
    (hcpt : IsCompactOperator (tupleCommutator T)) :
    List.TFAE
      [ IsEssentiallyNormalTuple T,
        ∀ j k : ι, j ≠ k → IsCompactOperator (opCommutator (T j).adjoint (T k)),
        ∀ j k : ι, j ≠ k → IsCompactOperator (opCommutator (T j) (selfCommutator (T k))) ] := by
  by_cases hH : FiniteDimensional ℂ H
  · have hid : IsCompactOperator (1 : H →L[ℂ] H) :=
      (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ) (E := H)).mpr hH
    have hc (A : H →L[ℂ] H) : IsCompactOperator A := by simpa using hid.comp_clm A
    have h1 : IsEssentiallyNormalTuple T :=
      isEssentiallyNormalTuple_iff_isCompactOperator_selfCommutator.mpr ⟨hT, fun j ↦ hc _⟩
    have h2 : ∀ j k : ι, j ≠ k → IsCompactOperator (opCommutator (T j).adjoint (T k)) :=
      fun _ _ _ ↦ hc _
    have h3 : ∀ j k : ι, j ≠ k →
        IsCompactOperator (opCommutator (T j) (selfCommutator (T k))) :=
      fun _ _ _ ↦ hc _
    tfae_have 1 → 2 := fun _ ↦ h2
    tfae_have 2 → 3 := fun _ ↦ h3
    tfae_have 3 → 1 := fun _ ↦ h1
    tfae_finish
  · have : Nontrivial (ContinuousLinearMap.CalkinAlgebra ℂ H) :=
      ContinuousLinearMap.nontrivial_calkinAlgebra_of_not_finiteDimensional hH
    obtain ⟨K₀, _, _, _, ρ, hρ⟩ :=
      CStarAlgebra.exists_unital_isometric_starAlgHom (ContinuousLinearMap.CalkinAlgebra ℂ H)
    let φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀) := ρ.comp (ContinuousLinearMap.calkinStarAlgHom H)
    let S : ι → K₀ →L[ℂ] K₀ := fun j ↦ φ (T j)
    have hφ_zero (A : H →L[ℂ] H) : IsCompactOperator A ↔ φ A = 0 := by
      rw [← ContinuousLinearMap.calkinMk_eq_zero_iff (𝕜 := ℂ),
        ← ContinuousLinearMap.calkinStarAlgHom_apply]
      exact ⟨fun h ↦ by change ρ (ContinuousLinearMap.calkinStarAlgHom H A) = 0; rw [h, map_zero],
        fun h ↦ hρ.injective (by rw [map_zero]; exact h)⟩
    have hS_comm : ContinuousLinearMap.IsCommutingTuple S :=
      (ContinuousLinearMap.isCommutingTuple_iff S).mpr fun j k ↦ (hT.apply j k).map φ
    have hS_tc : tupleCommutator S = φ (tupleCommutator T) := by
      simp only [S, tupleCommutator_def, selfCommutator_eq_sub, map_sum, map_sub, map_mul,
        ← ContinuousLinearMap.star_eq_adjoint, map_star]
    have hS_sn : IsSumNormal S :=
      isSumNormal_iff.mpr ⟨hS_comm, by rw [hS_tc, (hφ_zero _).mp hcpt]⟩
    have hS_self (j : ι) : selfCommutator (S j) = φ (selfCommutator (T j)) := by
      simp only [S, selfCommutator_eq_sub, map_sub, map_mul,
        ← ContinuousLinearMap.star_eq_adjoint, map_star]
    have hS_adj_op (j k : ι) :
        opCommutator (S j).adjoint (S k) = φ (opCommutator (T j).adjoint (T k)) := by
      simp only [S, opCommutator_def, map_sub, map_mul,
        ← ContinuousLinearMap.star_eq_adjoint, map_star]
    have hS_double_op (j k : ι) :
        opCommutator (S j) (selfCommutator (S k)) =
          φ (opCommutator (T j) (selfCommutator (T k))) := by
      rw [hS_self k]; simp only [S, opCommutator_def, map_sub, map_mul]
    have h1_iff : IsEssentiallyNormalTuple T ↔ IsNormalTuple S := by
      rw [isEssentiallyNormalTuple_iff_isCompactOperator_selfCommutator,
        isNormalTuple_iff_selfCommutator_eq_zero]
      refine ⟨fun ⟨_, hc⟩ ↦ ⟨hS_comm, fun j ↦ by rw [hS_self j, (hφ_zero _).mp (hc j)]⟩,
        fun ⟨_, hz⟩ ↦ ⟨hT, fun j ↦ (hφ_zero _).mpr (by rw [← hS_self j, hz j])⟩⟩
    have h2_iff :
        (∀ j k : ι, j ≠ k → IsCompactOperator (opCommutator (T j).adjoint (T k))) ↔
          OperatorDilation.IsDoublyCommuting S := by
      rw [isDoublyCommuting_iff_commute]
      refine ⟨fun hc ↦ ⟨hS_comm, fun j k hjk ↦ ?_⟩, fun ⟨_, hdc⟩ j k hjk ↦ ?_⟩
      · rw [← opCommutator_eq_zero_iff_commute, hS_adj_op j k]
        exact (hφ_zero _).mp (hc j k hjk)
      · refine (hφ_zero _).mpr ?_
        rw [← hS_adj_op j k, opCommutator_eq_zero_iff_commute]
        exact hdc j k hjk
    have h3_iff :
        (∀ j k : ι, j ≠ k → IsCompactOperator (opCommutator (T j) (selfCommutator (T k)))) ↔
          (∀ j k : ι, j ≠ k → Commute (S j) (selfCommutator (S k))) := by
      refine forall₃_congr fun j k _ ↦ ?_
      rw [hφ_zero, ← hS_double_op j k, opCommutator_eq_zero_iff_commute]
    tfae_have 1 → 2 := fun h1 ↦ h2_iff.mpr <| by
      have hN := h1_iff.mp h1
      refine isDoublyCommuting_iff_commute.mpr ⟨hS_comm, fun j k _ ↦ ?_⟩
      simpa [ContinuousLinearMap.star_eq_adjoint] using
        (((isNormalTuple_iff.mp hN).2 j).commute_star_right (hS_comm.apply k j)).symm
    tfae_have 2 → 1 := fun h2 ↦
      h1_iff.mpr (isNormalTuple_of_isSumNormal_of_isDoublyCommuting (h2_iff.mp h2) hS_sn)
    tfae_have 1 → 3 := fun h1 ↦ h3_iff.mpr fun j k _ ↦ by
      have hN := h1_iff.mp h1
      rw [(isNormalTuple_iff_selfCommutator_eq_zero.mp hN).2 k]
      exact Commute.zero_right _
    tfae_have 3 → 1 := fun h3 ↦ h1_iff.mpr (hS_sn.isNormalTuple_of_commute_selfCommutator
      (h3_iff.mp h3))
    tfae_finish

/-- Equivalence `(i) ↔ (ii)` of Corollary `\label{coro-single}`. -/
theorem isEssentiallyNormalTuple_iff_compact_opCommutator_adjoint
    {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H} (hT : ContinuousLinearMap.IsCommutingTuple T)
    (hcpt : IsCompactOperator (tupleCommutator T)) :
    IsEssentiallyNormalTuple T ↔
      ∀ j k : ι, j ≠ k → IsCompactOperator (opCommutator (T j).adjoint (T k)) :=
  (tfae_isEssentiallyNormalTuple_of_isCompactOperator_tupleCommutator hT hcpt).out 1 2

/-- Equivalence `(i) ↔ (iii)` of Corollary `\label{coro-single}`. -/
theorem isEssentiallyNormalTuple_iff_compact_opCommutator_selfCommutator
    {ι : Type*} [Fintype ι] {T : ι → H →L[ℂ] H} (hT : ContinuousLinearMap.IsCommutingTuple T)
    (hcpt : IsCompactOperator (tupleCommutator T)) :
    IsEssentiallyNormalTuple T ↔
      ∀ j k : ι, j ≠ k → IsCompactOperator (opCommutator (T j) (selfCommutator (T k))) :=
  (tfae_isEssentiallyNormalTuple_of_isCompactOperator_tupleCommutator hT hcpt).out 1 3

end CoroSingle

end Papers.arxiv_2609_19287
