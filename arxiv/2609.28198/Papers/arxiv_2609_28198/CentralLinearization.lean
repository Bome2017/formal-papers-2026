module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian E. Häggblom, "Gaussian
   Critical-Threshold Instability in Real Phase Retrieval", arXiv:2609.28198,
   https://arxiv.org/abs/2609.28198. Original paper copyright (c) 2026 Christian E. Häggblom,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2609_28198.Defs
public import Papers.arxiv_2609_28198.RectHardEdge

import PaperLib.Probability.RandomMatrix.GaussianComparison
import PaperLib.Probability.RandomMatrix.GaussianMatrixGram
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2609_28198.Combinatorics
import Papers.arxiv_2609_28198.InverseTailAsymptotic
import Papers.arxiv_2609_28198.OverlapProfile
import Papers.arxiv_2609_28198.ThetaConcentration

/-!
# Conditional Linearization and Central-Overlap Asymptotic Independence (Sections 9.2 and 9.4)

Formalization of Lemma `lem:conditional-linearization` (Section 9.2) and Proposition
`prop:central-asymptotic-independence` (Section 9.4) of Christian E. Häggblom,
"Gaussian Critical-Threshold Instability in Real Phase Retrieval" (`arXiv:2609.28198`).

All proofs use standard Lean axioms.

## Main declarations

* Gaussian-average identification of the row-conditioned factor mean:
  `integral_haarRowNormMean_rowCondFactor_eq`.
* Pointwise block-inverse probability sandwich (`eq:block-inverse-probability-sandwich`):
  `condBadCompletionProb_sandwich`.
* Conditional linearization (`lem:conditional-linearization`): `conditional_linearization`.
* Central-overlap asymptotic independence (`prop:central-asymptotic-independence`):
  `central_asymptotic_independence`.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix Real Topology

namespace Papers.arxiv_2609_28198

/-! ### 1. Gaussian-Average Identification for the Row-Conditioned Factor -/

section GaussianAverageIdentification

private lemma ae_norm_haarSphereMeasure_eq_one {s : ℕ} (hs : 0 < s) :
    ∀ᵐ u ∂(haarSphereMeasure s), ‖WithLp.toLp 2 u‖ = 1 := by
  let e0 : Fin s → ℝ := Pi.single (M := fun _ ↦ ℝ) (⟨0, hs⟩ : Fin s) 1
  rw [haarSphereMeasure_eq_map_of_pos hs]
  have hcont : Continuous (fun Q : Matrix.orthogonalGroup (Fin s) ℝ ↦
      (Q : Matrix (Fin s) (Fin s) ℝ) *ᵥ e0) :=
    continuous_pi fun i ↦ by
      have hcol : (fun Q : Matrix.orthogonalGroup (Fin s) ℝ ↦
          ((Q : Matrix (Fin s) (Fin s) ℝ) *ᵥ e0) i) =
          fun Q : Matrix.orthogonalGroup (Fin s) ℝ ↦ (Q : Matrix (Fin s) (Fin s) ℝ) i ⟨0, hs⟩ := by
        ext Q; simp [e0, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hcol]
      exact (continuous_apply (⟨0, hs⟩ : Fin s)).comp
        ((continuous_apply i).comp continuous_subtype_val)
  have hmeas : MeasurableSet {u : Fin s → ℝ | ‖WithLp.toLp 2 u‖ = 1} :=
    measurableSet_eq_fun (continuous_norm.comp (PiLp.continuous_toLp 2 _)).measurable
      measurable_const
  rw [ae_map_iff hcont.measurable.aemeasurable hmeas]
  refine Filter.Eventually.of_forall fun Q ↦ ?_
  have hQtQ : (Q : Matrix (Fin s) (Fin s) ℝ)ᵀ * (Q : Matrix (Fin s) (Fin s) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp Q.2
  have hnorm : ‖(Q : Matrix (Fin s) (Fin s) ℝ).toEuclideanLin (WithLp.toLp 2 e0)‖ =
      ‖WithLp.toLp 2 e0‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hinner := inner_gram_eq_norm_sq (Q : Matrix (Fin s) (Fin s) ℝ) (WithLp.toLp 2 e0)
    rw [hQtQ] at hinner
    have h1 : (1 : Matrix (Fin s) (Fin s) ℝ).toEuclideanLin (WithLp.toLp 2 e0) =
        WithLp.toLp 2 e0 := by
      ext i; change ((1 : Matrix (Fin s) (Fin s) ℝ) *ᵥ e0) i = e0 i; simp
    rw [h1, real_inner_self_eq_norm_sq] at hinner
    exact hinner.symm
  change ‖(Q : Matrix (Fin s) (Fin s) ℝ).toEuclideanLin (WithLp.toLp 2 e0)‖ = 1
  rw [hnorm]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, one_pow]
  simp [e0, Pi.single_apply]

private lemma measurePreserving_rowZero_stdGaussianMatrix (m : ℕ) :
    MeasurePreserving (fun H : Matrix (Fin 1) (Fin m) ℝ ↦ WithLp.toLp 2 (H 0))
      (stdGaussianMatrix 1 m) (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  let e : Fin 1 × Fin m ≃ Fin m :=
    { toFun := Prod.snd
      invFun := fun j ↦ (0, j)
      left_inv := fun ⟨i, j⟩ ↦ by fin_cases i; rfl
      right_inv := fun _ ↦ rfl }
  have h1 : MeasurePreserving
      (fun H : Matrix (Fin 1) (Fin m) ℝ ↦ fun p : Fin 1 × Fin m ↦ H p.1 p.2)
      (stdGaussianMatrix 1 m) (Measure.pi fun _ : Fin 1 × Fin m ↦ gaussianReal 0 1) :=
    measurePreserving_entry_stdGaussianMatrix 1 m
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) e)
      (Measure.pi fun _ : Fin 1 × Fin m ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin m ↦ gaussianReal 0 1) e
  have h3 : MeasurePreserving (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m))
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
    ⟨(PiLp.continuous_toLp 2 _).measurable, map_pi_eq_stdGaussian⟩
  have hcomp := h3.comp (h2.comp h1)
  have hfun : (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ∘
      (MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) e) ∘
      (fun H : Matrix (Fin 1) (Fin m) ℝ ↦ fun p : Fin 1 × Fin m ↦ H p.1 p.2) =
      fun H : Matrix (Fin 1) (Fin m) ℝ ↦ WithLp.toLp 2 (H 0) := by
    ext H j
    simp [Function.comp_def, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, e]
  rwa [hfun] at hcomp

private lemma measurePreserving_transpose_mulVec_stdGaussianMatrix {s m : ℕ} {u : Fin s → ℝ}
    (hu : ‖WithLp.toLp 2 u‖ = 1) :
    MeasurePreserving (fun G₁ : Matrix (Fin s) (Fin m) ℝ ↦ WithLp.toLp 2 (G₁ᵀ *ᵥ u))
      (stdGaussianMatrix s m) (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  let U : Matrix (Fin s) (Fin 1) ℝ := Matrix.of fun i _ ↦ u i
  have hU : Uᵀ * U = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply_eq]
    have hsq : ‖WithLp.toLp 2 u‖ ^ 2 = 1 := by rw [hu, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [Real.norm_eq_abs, sq] using hsq
  have hmp := (measurePreserving_rowZero_stdGaussianMatrix m).comp
    (measurePreserving_transpose_mul_stdGaussianMatrix (n := m) hU)
  have hfun : (fun H : Matrix (Fin 1) (Fin m) ℝ ↦ WithLp.toLp 2 (H 0)) ∘
      (fun G₁ : Matrix (Fin s) (Fin m) ℝ ↦ Uᵀ * G₁) =
      fun G₁ : Matrix (Fin s) (Fin m) ℝ ↦ WithLp.toLp 2 (G₁ᵀ *ᵥ u) := by
    ext G₁ j
    simp [U, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rwa [hfun] at hmp

private lemma measurePreserving_ortho_stdGaussian {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q * Qᵀ = 1) :
    MeasurePreserving (fun z : EuclideanSpace ℝ (Fin m) ↦ Q.toEuclideanLin z)
      (stdGaussian (EuclideanSpace ℝ (Fin m))) (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  have hmp0 := measurePreserving_rowZero_stdGaussianMatrix m
  have hQt : Qᵀᵀ * Qᵀ = 1 := by simpa using hQ
  have hmul := measurePreserving_mul_right_stdGaussianMatrix (m := 1) hQt
  refine ⟨(LinearMap.continuous_of_finiteDimensional Q.toEuclideanLin).measurable, ?_⟩
  rw [← hmp0.map_eq, Measure.map_map
    (LinearMap.continuous_of_finiteDimensional Q.toEuclideanLin).measurable hmp0.measurable]
  have hfun : (fun z : EuclideanSpace ℝ (Fin m) ↦ Q.toEuclideanLin z) ∘
      (fun H : Matrix (Fin 1) (Fin m) ℝ ↦ WithLp.toLp 2 (H 0)) =
      (fun H : Matrix (Fin 1) (Fin m) ℝ ↦ WithLp.toLp 2 (H 0)) ∘
      (fun H : Matrix (Fin 1) (Fin m) ℝ ↦ H * Qᵀ) := by
    ext H j
    change (Q *ᵥ (H 0)) j = (H * Qᵀ) 0 j
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
  rw [hfun, ← Measure.map_map hmp0.measurable hmul.measurable, hmul.map_eq, hmp0.map_eq]

private lemma exists_ortho_mul_inv_eq {m : ℕ} {A S : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (hSA : S * Sᵀ = A) (hS : IsUnit S.det) :
    ∃ Q : Matrix (Fin m) (Fin m) ℝ, Q * Qᵀ = 1 ∧
      ∀ z : EuclideanSpace ℝ (Fin m),
        ‖WithLp.toLp 2 (S⁻¹ᵀ *ᵥ z.ofLp)‖ ^ 2 =
          (Q.toEuclideanLin z).ofLp ⬝ᵥ (A⁻¹ *ᵥ (Q.toEuclideanLin z).ofLp) := by
  have hH : A.IsHermitian := hA.isHermitian
  let U : Matrix (Fin m) (Fin m) ℝ := (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hspec : A = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have hs := hH.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  let d : Fin m → ℝ := fun i ↦ (Real.sqrt (hH.eigenvalues i))⁻¹
  let Rinv : Matrix (Fin m) (Fin m) ℝ := U * Matrix.diagonal d * Uᵀ
  have hRinv_symm : Rinvᵀ = Rinv := by
    simp [Rinv, Matrix.transpose_mul, Matrix.mul_assoc]
  have hRinv_A_Rinv : Rinv * A * Rinv = 1 := by
    have hdiag : Matrix.diagonal d * Matrix.diagonal hH.eigenvalues * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        have hpos : 0 < hH.eigenvalues i := hA.eigenvalues_pos i
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, d]
        have hsq : Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues i) =
            hH.eigenvalues i := Real.mul_self_sqrt hpos.le
        field_simp [(Real.sqrt_pos.mpr hpos).ne']
        linarith
      · simp [hij]
    calc Rinv * A * Rinv
        = U * Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal hH.eigenvalues *
            (Uᵀ * U) * Matrix.diagonal d * Uᵀ := by
          conv_lhs => rw [hspec]
          simp only [Rinv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal hH.eigenvalues * Matrix.diagonal d) * Uᵀ := by
          rw [hUtU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [hdiag, Matrix.mul_one, hUUt]
  have hA_Rinv2 : A * (Rinv * Rinv) = 1 := by
    have hdiag : Matrix.diagonal hH.eigenvalues * Matrix.diagonal d * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        have hpos : 0 < hH.eigenvalues i := hA.eigenvalues_pos i
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, d]
        have hsq : Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues i) =
            hH.eigenvalues i := Real.mul_self_sqrt hpos.le
        field_simp [(Real.sqrt_pos.mpr hpos).ne']
        linarith
      · simp [hij]
    calc A * (Rinv * Rinv)
        = U * Matrix.diagonal hH.eigenvalues * (Uᵀ * U) * Matrix.diagonal d *
            (Uᵀ * U) * Matrix.diagonal d * Uᵀ := by
          conv_lhs => rw [hspec]
          simp only [Rinv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal hH.eigenvalues * Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by
          rw [hUtU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [hdiag, Matrix.mul_one, hUUt]
  have hA_unit : IsUnit A.det := by
    have hdet : A.det * (Rinv * Rinv).det = 1 := by
      rw [← Matrix.det_mul, hA_Rinv2, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (by rw [hdet]; exact one_ne_zero))
  have hRinv2 : Rinv * Rinv = A⁻¹ := by
    calc Rinv * Rinv = (A⁻¹ * A) * (Rinv * Rinv) := by
          rw [Matrix.nonsing_inv_mul A hA_unit, Matrix.one_mul]
      _ = A⁻¹ * (A * (Rinv * Rinv)) := by rw [Matrix.mul_assoc]
      _ = A⁻¹ := by rw [hA_Rinv2, Matrix.mul_one]
  let Q : Matrix (Fin m) (Fin m) ℝ := Rinv * S
  have hQQt : Q * Qᵀ = 1 := by
    calc Q * Qᵀ = Rinv * (S * Sᵀ) * Rinvᵀ := by
          simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Rinv * A * Rinv := by rw [hSA, hRinv_symm]
      _ = 1 := hRinv_A_Rinv
  have hSinv : S⁻¹ = Qᵀ * Rinv := by
    have hmul : S * (Qᵀ * Rinv) = 1 := by
      calc S * (Qᵀ * Rinv) = (S * Sᵀ) * (Rinvᵀ * Rinv) := by
            simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = A * (Rinv * Rinv) := by rw [hSA, hRinv_symm]
        _ = 1 := hA_Rinv2
    calc S⁻¹ = S⁻¹ * (S * (Qᵀ * Rinv)) := by rw [hmul, Matrix.mul_one]
      _ = (S⁻¹ * S) * (Qᵀ * Rinv) := (Matrix.mul_assoc _ _ _).symm
      _ = Qᵀ * Rinv := by rw [Matrix.nonsing_inv_mul S hS, Matrix.one_mul]
  have hSinvT : S⁻¹ᵀ = Rinv * Q := by
    rw [hSinv, Matrix.transpose_mul, hRinv_symm, Matrix.transpose_transpose]
  refine ⟨Q, hQQt, fun z ↦ ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  have hdot : ∑ i : Fin m, ‖(S⁻¹ᵀ *ᵥ z.ofLp) i‖ ^ 2 =
      (S⁻¹ᵀ *ᵥ z.ofLp) ⬝ᵥ (S⁻¹ᵀ *ᵥ z.ofLp) := by
    simp [dotProduct, Real.norm_eq_abs, sq]
  rw [hdot, hSinvT]
  change ((Rinv * Q) *ᵥ z.ofLp) ⬝ᵥ ((Rinv * Q) *ᵥ z.ofLp) =
    (Q *ᵥ z.ofLp) ⬝ᵥ (A⁻¹ *ᵥ (Q *ᵥ z.ofLp))
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have h1 : (Rinv *ᵥ (Q *ᵥ z.ofLp)) ᵥ* Rinv = (Rinv * Rinv) *ᵥ (Q *ᵥ z.ofLp) := by
    conv_lhs => rw [← hRinv_symm]
    rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hRinv_symm]
  rw [h1, hRinv2, dotProduct_comm]

private lemma spectralNorm_rowCondFactor_le {M s : ℕ} (h : M - s ≤ M)
    (C : Matrix (Fin (M - s)) (Fin M) ℝ) (G₁ : Matrix (Fin s) (Fin (M - s)) ℝ) :
    Matrix.spectralNorm (rowCondFactor h C G₁) ≤
      Matrix.spectralNorm G₁ * Matrix.spectralNorm (rowOrthoLeft h C)⁻¹ + 1 := by
  rw [rowCondFactor_def]
  have h3 := spectralNorm_horizStack_le (-(G₁ * (rowOrthoLeft h C)⁻¹))
    (1 : Matrix (Fin s) (Fin s) ℝ)
  rw [Matrix.spectralNorm_neg] at h3
  have h1le : Matrix.spectralNorm (1 : Matrix (Fin s) (Fin s) ℝ) ≤ 1 := by
    rw [Matrix.spectralNorm_le_iff zero_le_one]
    intro x
    have hx : (1 : Matrix (Fin s) (Fin s) ℝ).toEuclideanLin x = x := by
      ext i; change ((1 : Matrix (Fin s) (Fin s) ℝ) *ᵥ x.ofLp) i = x.ofLp i; simp
    rw [hx, one_mul]
  linarith [Matrix.spectralNorm_mul_le G₁ (rowOrthoLeft h C)⁻¹]

/-- Gaussian-average identification for the row-conditioned factor mean (Section 9.2):
`𝔼_{G₁}[a_s(K(C, G₁))] = 𝔼_z[√(1 + zᵀ (C Cᵀ)⁻¹ z)]` for any `C` with `(C Cᵀ).PosDef`. -/
theorem integral_haarRowNormMean_rowCondFactor_eq {M s : ℕ} (hs : 1 ≤ s)
    (C : Matrix (Fin (M - s)) (Fin M) ℝ) (hC : (C * Cᵀ).PosDef) :
    ∫ G₁, haarRowNormMean (rowCondFactor (Nat.sub_le M s) C G₁)
        ∂(TauCeti.Probability.stdGaussianMatrix s (M - s)) =
      ∫ z : EuclideanSpace ℝ (Fin (M - s)),
        Real.sqrt (1 + z.ofLp ⬝ᵥ ((C * Cᵀ)⁻¹ *ᵥ z.ofLp))
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (M - s)))) := by
  let h : M - s ≤ M := Nat.sub_le M s
  let S : Matrix (Fin (M - s)) (Fin (M - s)) ℝ := rowOrthoLeft h C
  let μG := stdGaussianMatrix s (M - s)
  let μu := haarSphereMeasure s
  have hS_gram : S * Sᵀ = C * Cᵀ := rowOrthoLeft_mul_transpose_eq h hC
  have hS_unit : IsUnit S.det := rowOrthoLeft_isUnit_det h hC
  have hF_cont : Continuous (fun p : Matrix (Fin s) (Fin (M - s)) ℝ × (Fin s → ℝ) ↦
      ‖WithLp.toLp 2 ((rowCondFactor h C p.1)ᵀ *ᵥ p.2)‖) := by
    have hK_cont : Continuous (fun G₁ : Matrix (Fin s) (Fin (M - s)) ℝ ↦
        rowCondFactor h C G₁) := by
      have hmul : Continuous (fun G₁ : Matrix (Fin s) (Fin (M - s)) ℝ ↦ -(G₁ * S⁻¹)) :=
        continuous_pi fun i ↦ continuous_pi fun j ↦ by
          have hcoord : ∀ k : Fin (M - s),
              Continuous (fun G₁ : Matrix (Fin s) (Fin (M - s)) ℝ ↦ G₁ i k) :=
            fun k ↦ (continuous_apply k).comp (continuous_apply i)
          have hfun : (fun G₁ : Matrix (Fin s) (Fin (M - s)) ℝ ↦ (-(G₁ * S⁻¹)) i j) =
              fun G₁ ↦ -(∑ k : Fin (M - s), G₁ i k * S⁻¹ k j) := by
            ext G₁; simp [Matrix.mul_apply]
          rw [hfun]
          fun_prop
      have hK_eq : (fun G₁ : Matrix (Fin s) (Fin (M - s)) ℝ ↦ rowCondFactor h C G₁) =
          (fun p ↦ horizStack p.1 p.2) ∘
            fun G₁ ↦ (-(G₁ * S⁻¹), (1 : Matrix (Fin s) (Fin s) ℝ)) := by
        ext G₁ i j; rw [Function.comp_apply, rowCondFactor_def]
      rw [hK_eq]
      exact continuous_horizStack.comp (hmul.prodMk continuous_const)
    have hvec_cont : Continuous (fun p : Matrix (Fin s) (Fin (M - s)) ℝ × (Fin s → ℝ) ↦
        (rowCondFactor h C p.1)ᵀ *ᵥ p.2) :=
      continuous_pi fun j ↦ by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        have h1 : ∀ i : Fin s,
            Continuous (fun p : Matrix (Fin s) (Fin (M - s)) ℝ × (Fin s → ℝ) ↦
              rowCondFactor h C p.1 i j) :=
          fun i ↦ ((continuous_apply j).comp ((continuous_apply i).comp hK_cont)).comp
            continuous_fst
        have h2 : ∀ i : Fin s,
            Continuous (fun p : Matrix (Fin s) (Fin (M - s)) ℝ × (Fin s → ℝ) ↦ p.2 i) :=
          fun i ↦ (continuous_apply i).comp continuous_snd
        fun_prop
    exact continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp hvec_cont)
  have hdom_G : Integrable (fun G₁ : Matrix (Fin s) (Fin (M - s)) ℝ ↦
      Matrix.spectralNorm G₁ * Matrix.spectralNorm S⁻¹ + 1) μG := by
    have h1 : Integrable (fun G₁ : Matrix (Fin s) (Fin (M - s)) ℝ ↦
        Matrix.spectralNorm G₁) μG :=
      (integrable_spectralNorm_rpow_stdGaussianMatrix s (M - s) zero_lt_one).congr
        (Filter.Eventually.of_forall fun G₁ ↦ Real.rpow_one _)
    exact (h1.mul_const _).add (integrable_const 1)
  have hF_int : Integrable (Function.uncurry fun G₁ u ↦
      ‖WithLp.toLp 2 ((rowCondFactor h C G₁)ᵀ *ᵥ u)‖) (μG.prod μu) := by
    refine (hdom_G.comp_fst μu).mono' hF_cont.aestronglyMeasurable ?_
    have hae_u : ∀ᵐ p ∂(μG.prod μu), ‖WithLp.toLp 2 p.2‖ = 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_norm_haarSphereMeasure_eq_one (by omega : 0 < s))
    filter_upwards [hae_u] with p hu
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h1 : ‖WithLp.toLp 2 ((rowCondFactor h C p.1)ᵀ *ᵥ p.2)‖ ≤
        Matrix.spectralNorm (rowCondFactor h C p.1) * ‖WithLp.toLp 2 p.2‖ := by
      have := Matrix.norm_toEuclideanLin_le_spectralNorm (rowCondFactor h C p.1)ᵀ
        (WithLp.toLp 2 p.2)
      rwa [Matrix.spectralNorm_transpose] at this
    rw [hu, mul_one] at h1
    exact h1.trans (spectralNorm_rowCondFactor_le h C p.1)
  have hswap : ∫ G₁, haarRowNormMean (rowCondFactor h C G₁) ∂μG =
      ∫ u, ∫ G₁, ‖WithLp.toLp 2 ((rowCondFactor h C G₁)ᵀ *ᵥ u)‖ ∂μG ∂μu := by
    simp_rw [haarRowNormMean_def]
    exact integral_integral_swap hF_int
  rw [hswap]
  obtain ⟨Q, hQQt, hQnorm⟩ := exists_ortho_mul_inv_eq hC hS_gram hS_unit
  have hmpQ := measurePreserving_ortho_stdGaussian hQQt
  have hinner_eq : ∀ᵐ u ∂μu,
      ∫ G₁, ‖WithLp.toLp 2 ((rowCondFactor h C G₁)ᵀ *ᵥ u)‖ ∂μG =
        ∫ z : EuclideanSpace ℝ (Fin (M - s)),
          Real.sqrt (1 + z.ofLp ⬝ᵥ ((C * Cᵀ)⁻¹ *ᵥ z.ofLp))
          ∂(stdGaussian (EuclideanSpace ℝ (Fin (M - s)))) := by
    filter_upwards [ae_norm_haarSphereMeasure_eq_one (by omega : 0 < s)] with u hu
    have hpt : ∀ G₁ : Matrix (Fin s) (Fin (M - s)) ℝ,
        ‖WithLp.toLp 2 ((rowCondFactor h C G₁)ᵀ *ᵥ u)‖ =
          Real.sqrt (1 + ‖WithLp.toLp 2 (S⁻¹ᵀ *ᵥ (G₁ᵀ *ᵥ u))‖ ^ 2) := by
      intro G₁
      rw [rowCondFactor_def, ← Real.sqrt_sq (norm_nonneg _),
        norm_horizStack_transpose_mulVec_sq, hu, one_pow, add_comm]
      congr 2
      have hvec : (-(G₁ * S⁻¹))ᵀ *ᵥ u = -(S⁻¹ᵀ *ᵥ (G₁ᵀ *ᵥ u)) := by
        rw [Matrix.transpose_neg, Matrix.neg_mulVec, Matrix.transpose_mul, Matrix.mulVec_mulVec]
      rw [hvec]
      have hneg : WithLp.toLp 2 (-(S⁻¹ᵀ *ᵥ (G₁ᵀ *ᵥ u))) =
          -WithLp.toLp 2 (S⁻¹ᵀ *ᵥ (G₁ᵀ *ᵥ u)) := rfl
      rw [hneg, norm_neg]
    simp_rw [hpt]
    let g : EuclideanSpace ℝ (Fin (M - s)) → ℝ :=
      fun z ↦ Real.sqrt (1 + ‖WithLp.toLp 2 (S⁻¹ᵀ *ᵥ z.ofLp)‖ ^ 2)
    have hg_cont : Continuous g := by
      have hlin : Continuous (fun z : EuclideanSpace ℝ (Fin (M - s)) ↦
          S⁻¹ᵀ.toEuclideanLin z) := LinearMap.continuous_of_finiteDimensional _
      exact Real.continuous_sqrt.comp (continuous_const.add ((continuous_norm.comp hlin).pow 2))
    have hmpu := measurePreserving_transpose_mulVec_stdGaussianMatrix (m := M - s) hu
    have hstep1 : ∫ G₁, g (WithLp.toLp 2 (G₁ᵀ *ᵥ u)) ∂μG =
        ∫ z, g z ∂(stdGaussian (EuclideanSpace ℝ (Fin (M - s)))) := by
      have hmap := integral_map (μ := μG) hmpu.measurable.aemeasurable hg_cont.aestronglyMeasurable
      rw [hmpu.map_eq] at hmap
      exact hmap.symm
    change ∫ G₁, g (WithLp.toLp 2 (G₁ᵀ *ᵥ u)) ∂μG = _
    rw [hstep1]
    let f : EuclideanSpace ℝ (Fin (M - s)) → ℝ :=
      fun z ↦ Real.sqrt (1 + z.ofLp ⬝ᵥ ((C * Cᵀ)⁻¹ *ᵥ z.ofLp))
    have hf_cont : Continuous f := by
      have hq : Continuous (fun z : EuclideanSpace ℝ (Fin (M - s)) ↦
          z.ofLp ⬝ᵥ ((C * Cᵀ)⁻¹ *ᵥ z.ofLp)) := by
        have hcoord : ∀ i : Fin (M - s),
            Continuous (fun z : EuclideanSpace ℝ (Fin (M - s)) ↦ z.ofLp i) :=
          fun i ↦ (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
        simp only [dotProduct, Matrix.mulVec]
        fun_prop
      exact Real.continuous_sqrt.comp (continuous_const.add hq)
    have hg_eq : g = fun z ↦ f (Q.toEuclideanLin z) := by
      ext z
      simp only [g, f, hQnorm z]
    rw [hg_eq]
    have hmapQ := integral_map (μ := stdGaussian (EuclideanSpace ℝ (Fin (M - s))))
      hmpQ.measurable.aemeasurable hf_cont.aestronglyMeasurable
    rw [hmpQ.map_eq] at hmapQ
    exact hmapQ.symm
  rw [integral_congr_ae hinner_eq, integral_const, probReal_univ, one_smul]

end GaussianAverageIdentification

/-! ### 2. Pointwise Block-Inverse Probability Sandwich -/

section BlockInverseSandwich

private lemma integrable_of_bounded_zero_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_meas : Measurable f)
    (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1) : Integrable f μ :=
  Integrable.mono' (integrable_const (1 : ℝ)) hf_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hf0 ω)]; exact hf1 ω)

private lemma sigmaMin_pos_of_isUnit_det' {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A.det) :
    0 < sigmaMin A := by
  refine (sigmaMin_pos_iff hm A).mpr ?_
  have hmul : A.mulVecLin.comp A⁻¹.mulVecLin = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv A hA, Matrix.mulVecLin_one]
  have hsurj : Function.Surjective A.mulVecLin :=
    Function.RightInverse.surjective (fun x ↦ congrArg (fun f : _ →ₗ[ℝ] _ ↦ f x) hmul)
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top]
  simp

/-- Pointwise block-inverse probability sandwich (Section 9.2,
`eq:block-inverse-probability-sandwich`):
`𝔼_{G₁}[Ψ_s(K; R)] ≤ q_C(t) ≤ 𝔼_{G₁}[Ψ_s(K; R - D)]`, where `R = √M / t`,
`D = ‖S⁻¹‖₂`, and `K = rowCondFactor h C G₁`. -/
theorem condBadCompletionProb_sandwich {M s : ℕ} (hs : 1 ≤ s) (hsM : s ≤ M - 1)
    (C : Matrix (Fin (M - s)) (Fin M) ℝ) (hC : (C * Cᵀ).PosDef) {t : ℝ} (ht : 0 < t) :
    let h : M - s ≤ M := Nat.sub_le M s
    let R : ℝ := Real.sqrt (M : ℝ) / t
    let D : ℝ := Matrix.spectralNorm (ProbabilityTheory.rowOrthoLeft h C)⁻¹
    let μG := TauCeti.Probability.stdGaussianMatrix s (M - s)
    (∫ G₁, inverseTailProb (rowCondFactor h C G₁) R ∂μG) ≤
      condBadCompletionProb (M := M) (s := s) C t ∧
    condBadCompletionProb (M := M) (s := s) C t ≤
      ∫ G₁, inverseTailProb (rowCondFactor h C G₁) (R - D) ∂μG := by
  dsimp only
  let h : M - s ≤ M := Nat.sub_le M s
  let S : Matrix (Fin (M - s)) (Fin (M - s)) ℝ := rowOrthoLeft h C
  let R : ℝ := Real.sqrt (M : ℝ) / t
  let D : ℝ := Matrix.spectralNorm S⁻¹
  let μG := stdGaussianMatrix s (M - s)
  have hS : IsUnit S.det := rowOrthoLeft_isUnit_det h hC
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hR_pos : 0 < R := div_pos hsqrt_pos ht
  have hms1 : 1 ≤ (M - s) + s := by omega
  rw [condBadCompletionProb_eq_integral_blockLowerTri hs hsM C hC t]
  have hK_meas : Measurable (fun G₁ : Matrix (Fin s) (Fin (M - s)) ℝ ↦ rowCondFactor h C G₁) :=
    (measurable_rowCondFactor h).comp (measurable_const.prodMk measurable_id)
  have hint_lo : Integrable (fun G₁ ↦ inverseTailProb (rowCondFactor h C G₁) R) μG :=
    integrable_of_bounded_zero_one
      ((measurable_inverseTailProb_uncurry s ((M - s) + s)).comp
        (hK_meas.prodMk measurable_const))
      (fun _ ↦ inverseTailProb_nonneg _ _) (fun _ ↦ inverseTailProb_le_one _ _)
  have hint_hi : Integrable (fun G₁ ↦ inverseTailProb (rowCondFactor h C G₁) (R - D)) μG :=
    integrable_of_bounded_zero_one
      ((measurable_inverseTailProb_uncurry s ((M - s) + s)).comp
        (hK_meas.prodMk measurable_const))
      (fun _ ↦ inverseTailProb_nonneg _ _) (fun _ ↦ inverseTailProb_le_one _ _)
  have hset_mid : MeasurableSet
      {p : Matrix (Fin s) (Fin (M - s)) ℝ × Matrix (Fin s) (Fin s) ℝ |
        sigmaMin (blockLowerTri S p.1 p.2) ≤ t / Real.sqrt (M : ℝ)} :=
    measurableSet_le
      (measurable_sigmaMin.comp
        (measurable_blockLowerTri.comp (measurable_const.prodMk measurable_id)))
      measurable_const
  have hint_mid : Integrable (fun G₁ ↦ (stdGaussianMatrix s s).real
      {G₂ | sigmaMin (blockLowerTri S G₁ G₂) ≤ t / Real.sqrt (M : ℝ)}) μG :=
    integrable_of_bounded_zero_one
      (ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hset_mid))
      (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ by
        rw [Measure.real_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
  have hiff : ∀ (G₁ : Matrix (Fin s) (Fin (M - s)) ℝ) (G₂ : Matrix (Fin s) (Fin s) ℝ),
      IsUnit G₂.det →
      (sigmaMin (blockLowerTri S G₁ G₂) ≤ t / Real.sqrt (M : ℝ) ↔
        R ≤ Matrix.spectralNorm (blockLowerTri S G₁ G₂)⁻¹) := by
    intro G₁ G₂ hG₂
    have hL_unit : IsUnit (blockLowerTri S G₁ G₂).det := (blockLowerTri_inv S G₁ G₂ hS hG₂).1
    have hσ_pos : 0 < sigmaMin (blockLowerTri S G₁ G₂) := sigmaMin_pos_of_isUnit_det' hms1 hL_unit
    have ht_div_pos : 0 < t / Real.sqrt (M : ℝ) := div_pos ht hsqrt_pos
    rw [spectralNorm_inv_eq_inv_sigmaMin hms1 hL_unit]
    have hR_eq : R = (t / Real.sqrt (M : ℝ))⁻¹ := by simp [R]
    rw [hR_eq]
    exact ⟨fun hle ↦ inv_anti₀ hσ_pos hle,
      fun hle ↦ (inv_le_inv₀ ht_div_pos hσ_pos).mp hle⟩
  refine ⟨integral_mono hint_lo hint_mid fun G₁ ↦ ?_,
    integral_mono hint_mid hint_hi fun G₁ ↦ ?_⟩
  · rw [inverseTailProb_of_pos _ hR_pos]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_isUnit_det_stdGaussianMatrix s] with G₂ hG₂ hmem
    rw [hiff G₁ G₂ hG₂]
    have hsnd := (spectralNorm_inv_blockLowerTri_sandwich S G₁ G₂ hS hG₂).1
    rw [rowCondFactor_def] at hmem
    exact hmem.trans hsnd
  · by_cases hRD : R - D ≤ 0
    · rw [inverseTailProb_of_nonpos _ hRD, Measure.real_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    · push Not at hRD
      rw [inverseTailProb_of_pos _ hRD]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [ae_isUnit_det_stdGaussianMatrix s] with G₂ hG₂ hmem
      rw [hiff G₁ G₂ hG₂] at hmem
      have hsnd := (spectralNorm_inv_blockLowerTri_sandwich S G₁ G₂ hS hG₂).2
      rw [rowCondFactor_def]
      linarith

end BlockInverseSandwich

/-! ### 3. Conditional Linearization (Section 9.2) -/

section ConditionalLinearization

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂μ := by
  set m : ℝ := ∫ ω, f ω ∂μ
  have hsub : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ ((f ω) ^ 2 - (2 * m) * f ω) + m ^ 2 := by
    ext ω; ring
  have h1 : Integrable (fun ω ↦ (f ω) ^ 2 - (2 * m) * f ω) μ := hf2.sub (hf.const_mul (2 * m))
  have hnn : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [hsub, integral_add h1 (integrable_const _), integral_sub hf2 (hf.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
  linarith

private lemma measurable_matrix_inv_sq (m : ℕ) :
    Measurable (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A⁻¹) := by
  have hadj : Continuous (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A.adjugate) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have h : (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A.adjugate i j) =
        fun A ↦ (A.updateRow j (Pi.single i 1)).det := by
      ext A; exact Matrix.adjugate_apply A i j
    rw [h]
    refine Continuous.matrix_det (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)
    by_cases hr : r = j
    · subst hr; simp [Matrix.updateRow_self, continuous_const]
    · simp only [Matrix.updateRow_ne hr]; exact (continuous_apply c).comp (continuous_apply r)
  have h : (fun A : Matrix (Fin m) (Fin m) ℝ ↦ A⁻¹) = fun A ↦ A.det⁻¹ • A.adjugate := by
    ext A; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h]
  exact (continuous_id.matrix_det.measurable.inv).smul hadj.measurable

private lemma eventually_exp_le_RM {w : ℕ → ℝ}
    (hw_top : Filter.Tendsto w Filter.atTop Filter.atTop)
    (hw_subexp : Filter.Tendsto (fun M : ℕ ↦ Real.log (w M) / (M : ℝ))
      Filter.atTop (nhds 0)) :
    ∀ᶠ M : ℕ in Filter.atTop,
      0 < w M ∧ 1 ≤ M ∧
        Real.exp ((Real.log 4 / 2) * (M : ℝ)) ≤
          Real.sqrt (M : ℝ) / (w M / (K_M M : ℝ)) := by
  have hdiff : Filter.Tendsto
      (fun M : ℕ ↦ Real.log (Real.sqrt (M : ℝ) * (K_M M : ℝ)) / (M : ℝ) -
        Real.log (w M) / (M : ℝ))
      Filter.atTop (nhds (Real.log 4)) := by
    simpa only [sub_zero] using tendsto_log_sqrt_mul_K_M_div.sub hw_subexp
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hge : ∀ᶠ M : ℕ in Filter.atTop,
      Real.log 4 / 2 ≤ Real.log (Real.sqrt (M : ℝ) * (K_M M : ℝ)) / (M : ℝ) -
        Real.log (w M) / (M : ℝ) :=
    hdiff.eventually (Ici_mem_nhds (by linarith))
  filter_upwards [hw_top.eventually_gt_atTop 0, Filter.eventually_ge_atTop 1, hge] with
      M hw_pos hM1 hlog_ge
  refine ⟨hw_pos, hM1, ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hK_pos : (0 : ℝ) < (K_M M : ℝ) := Nat.cast_pos.mpr (by
    rw [K_M_def]; exact Nat.choose_pos (by omega))
  have hRM_eq : Real.sqrt (M : ℝ) / (w M / (K_M M : ℝ)) =
      (Real.sqrt (M : ℝ) * (K_M M : ℝ)) / w M := by field_simp [hw_pos.ne', hK_pos.ne']
  rw [hRM_eq]
  have hmul : (Real.log 4 / 2) * (M : ℝ) ≤
      Real.log ((Real.sqrt (M : ℝ) * (K_M M : ℝ)) / w M) := by
    rw [Real.log_div (mul_pos hsqrt_pos hK_pos).ne' hw_pos.ne']
    have := mul_le_mul_of_nonneg_right hlog_ge hM_pos.le
    rw [sub_mul, div_mul_cancel₀ _ hM_pos.ne', div_mul_cancel₀ _ hM_pos.ne'] at this
    exact this
  exact (Real.exp_le_exp.mpr hmul).trans_eq (Real.exp_log (by positivity))

private lemma tendsto_cube_mul_exp_neg_zero {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) ^ 3 * Real.exp (-c * (M : ℝ)))
      Filter.atTop (nhds 0) := by
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
    ((Filter.tendsto_id.const_mul_atTop hc).comp tendsto_natCast_atTop_atTop)
  have hscale := h0.const_mul (c ^ 3)⁻¹
  rw [mul_zero] at hscale
  refine hscale.congr fun M ↦ ?_
  simp only [Function.comp_def, id_eq, mul_pow, neg_mul]
  field_simp [hc.ne']

/-- Pointwise conditional `L²` decomposition for a fixed full-row-rank shared block `Cmat`. -/
private lemma condBadCompletionProb_sub_theta_sq_le {M s : ℕ} (hs : 1 ≤ s) (hsM : s ≤ M - 1)
    {tM : ℝ} (htM : 0 < tM) (Cmat : Matrix (Fin (M - s)) (Fin M) ℝ)
    (hCpos : (Cmat * Cmatᵀ).PosDef)
    (hsup_G_int2 : Integrable (fun G₁ ↦
      (supInverseTailErr (Real.sqrt (M : ℝ) / tM)
        (rowCondFactor (Nat.sub_le M s) Cmat G₁)) ^ 2) (stdGaussianMatrix s (M - s))) :
    let h : M - s ≤ M := Nat.sub_le M s
    let R_M : ℝ := Real.sqrt (M : ℝ) / tM
    let D : ℝ := Matrix.spectralNorm (rowOrthoLeft h Cmat)⁻¹
    let μG := stdGaussianMatrix s (M - s)
    (condBadCompletionProb (M := M) (s := s) Cmat tM - tM * thetaCoeff M s Cmat) ^ 2 ≤
      2 * (∫ G₁, (inverseTailProb (rowCondFactor h Cmat G₁) (R_M + (-1) * D) -
        inverseTailProb (rowCondFactor h Cmat G₁) R_M) ^ 2 ∂μG) +
      2 * (∫ G₁, (supInverseTailErr R_M (rowCondFactor h Cmat G₁)) ^ 2 ∂μG) := by
  dsimp only
  let h : M - s ≤ M := Nat.sub_le M s
  let R_M : ℝ := Real.sqrt (M : ℝ) / tM
  let D : ℝ := Matrix.spectralNorm (rowOrthoLeft h Cmat)⁻¹
  let μG := stdGaussianMatrix s (M - s)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hR_pos : 0 < R_M := div_pos hsqrt_pos htM
  have hK_G_meas : Measurable (fun G₁ : Matrix (Fin s) (Fin (M - s)) ℝ ↦
      rowCondFactor h Cmat G₁) :=
    (measurable_rowCondFactor h).comp (measurable_const.prodMk measurable_id)
  have hpsi_R_int : Integrable (fun G₁ ↦ inverseTailProb (rowCondFactor h Cmat G₁) R_M) μG :=
    integrable_of_bounded_zero_one
      ((measurable_inverseTailProb_uncurry s ((M - s) + s)).comp
        (hK_G_meas.prodMk measurable_const))
      (fun _ ↦ inverseTailProb_nonneg _ _) (fun _ ↦ inverseTailProb_le_one _ _)
  have hpsi_RD_int :
      Integrable (fun G₁ ↦ inverseTailProb (rowCondFactor h Cmat G₁) (R_M - D)) μG :=
    integrable_of_bounded_zero_one
      ((measurable_inverseTailProb_uncurry s ((M - s) + s)).comp
        (hK_G_meas.prodMk measurable_const))
      (fun _ ↦ inverseTailProb_nonneg _ _) (fun _ ↦ inverseTailProb_le_one _ _)
  have hdiff_G_int : Integrable (fun G₁ ↦
      inverseTailProb (rowCondFactor h Cmat G₁) (R_M - D) -
      inverseTailProb (rowCondFactor h Cmat G₁) R_M) μG := hpsi_RD_int.sub hpsi_R_int
  have hdiff_G_int2 : Integrable (fun G₁ ↦
      (inverseTailProb (rowCondFactor h Cmat G₁) (R_M - D) -
      inverseTailProb (rowCondFactor h Cmat G₁) R_M) ^ 2) μG := by
    refine integrable_of_bounded_zero_one
      ((((measurable_inverseTailProb_uncurry s ((M - s) + s)).comp
          (hK_G_meas.prodMk measurable_const)).sub
        ((measurable_inverseTailProb_uncurry s ((M - s) + s)).comp
          (hK_G_meas.prodMk measurable_const))).pow_const 2)
      (fun _ ↦ sq_nonneg _) (fun G₁ ↦ ?_)
    have h1 : |inverseTailProb (rowCondFactor h Cmat G₁) (R_M - D) -
        inverseTailProb (rowCondFactor h Cmat G₁) R_M| ≤ 1 :=
      abs_le.mpr ⟨by linarith [inverseTailProb_nonneg (rowCondFactor h Cmat G₁) (R_M - D),
          inverseTailProb_le_one (rowCondFactor h Cmat G₁) R_M],
        by linarith [inverseTailProb_le_one (rowCondFactor h Cmat G₁) (R_M - D),
          inverseTailProb_nonneg (rowCondFactor h Cmat G₁) R_M]⟩
    rw [← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) h1 2
  set qHat : ℝ := ∫ G₁, inverseTailProb (rowCondFactor h Cmat G₁) R_M ∂μG
  have hsnd := condBadCompletionProb_sandwich hs hsM Cmat hCpos htM
  have hq_sub_qHat : (condBadCompletionProb (M := M) (s := s) Cmat tM - qHat) ^ 2 ≤
      ∫ G₁, (inverseTailProb (rowCondFactor h Cmat G₁) (R_M + (-1) * D) -
        inverseTailProb (rowCondFactor h Cmat G₁) R_M) ^ 2 ∂μG := by
    have h0 : 0 ≤ condBadCompletionProb (M := M) (s := s) Cmat tM - qHat := by linarith [hsnd.1]
    have hle : condBadCompletionProb (M := M) (s := s) Cmat tM - qHat ≤
        ∫ G₁, (inverseTailProb (rowCondFactor h Cmat G₁) (R_M - D) -
          inverseTailProb (rowCondFactor h Cmat G₁) R_M) ∂μG := by
      rw [integral_sub hpsi_RD_int hpsi_R_int]
      linarith [hsnd.2]
    have hsq1 := (pow_le_pow_left₀ h0 hle 2).trans
      (sq_integral_le_integral_sq hdiff_G_int hdiff_G_int2)
    refine hsq1.trans_eq ?_
    simp only [neg_one_mul, sub_eq_add_neg]
  have hhaar_G_int : Integrable (fun G₁ ↦ haarRowNormMean (rowCondFactor h Cmat G₁)) μG := by
    have h1 : Integrable (fun G₁ : Matrix (Fin s) (Fin (M - s)) ℝ ↦
        Matrix.spectralNorm G₁ * D + 1) μG :=
      (((integrable_spectralNorm_rpow_stdGaussianMatrix s (M - s) zero_lt_one).congr
        (Filter.Eventually.of_forall fun G₁ ↦ Real.rpow_one _)).mul_const D).add
        (integrable_const 1)
    refine h1.mono' ((measurable_haarRowNormMean s ((M - s) + s)).comp
      hK_G_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun G₁ ↦ ?_)
    rw [Real.norm_of_nonneg (haarRowNormMean_nonneg _)]
    exact (haarRowNormMean_le_spectralNorm _).trans (spectralNorm_rowCondFactor_le h Cmat G₁)
  have htM_theta : tM * thetaCoeff M s Cmat =
      ∫ G₁, gammaCoeff s / R_M * haarRowNormMean (rowCondFactor h Cmat G₁) ∂μG := by
    rw [thetaCoeff_def, ← integral_haarRowNormMean_rowCondFactor_eq hs Cmat hCpos,
      integral_const_mul, ← mul_assoc]
    congr 1
    dsimp only [R_M]
    field_simp [hsqrt_pos.ne', htM.ne']
  have hhaar_scaled_int : Integrable (fun G₁ ↦
      gammaCoeff s / R_M * haarRowNormMean (rowCondFactor h Cmat G₁)) μG :=
    hhaar_G_int.const_mul _
  have hqHat_sub_int : Integrable (fun G₁ ↦
      inverseTailProb (rowCondFactor h Cmat G₁) R_M -
      gammaCoeff s / R_M * haarRowNormMean (rowCondFactor h Cmat G₁)) μG :=
    hpsi_R_int.sub hhaar_scaled_int
  have hsup_G_int1 : Integrable (fun G₁ ↦
      supInverseTailErr R_M (rowCondFactor h Cmat G₁)) μG := by
    refine ((integrable_const (1 : ℝ)).add hsup_G_int2).mono'
      ((measurable_supInverseTailErr s ((M - s) + s) hR_pos).comp
        hK_G_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun G₁ ↦ ?_)
    rw [Real.norm_of_nonneg (supInverseTailErr_nonneg _ _), Pi.add_apply]
    nlinarith [sq_nonneg (supInverseTailErr R_M (rowCondFactor h Cmat G₁) - 1)]
  have hqHat_sub_theta : (qHat - tM * thetaCoeff M s Cmat) ^ 2 ≤
      ∫ G₁, (supInverseTailErr R_M (rowCondFactor h Cmat G₁)) ^ 2 ∂μG := by
    have habs : |qHat - tM * thetaCoeff M s Cmat| ≤
        ∫ G₁, supInverseTailErr R_M (rowCondFactor h Cmat G₁) ∂μG := by
      rw [htM_theta]
      dsimp only [qHat]
      rw [← integral_sub hpsi_R_int hhaar_scaled_int]
      exact abs_integral_le_integral_abs.trans
        (integral_mono hqHat_sub_int.abs hsup_G_int1 fun G₁ ↦
          abs_sub_le_supInverseTailErr hR_pos (r := R_M) ⟨by linarith, by linarith⟩ _)
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans
      (sq_integral_le_integral_sq hsup_G_int1 hsup_G_int2)
  set a := condBadCompletionProb (M := M) (s := s) Cmat tM - qHat
  set b := qHat - tM * thetaCoeff M s Cmat
  have hab : condBadCompletionProb (M := M) (s := s) Cmat tM - tM * thetaCoeff M s Cmat = a + b :=
    by ring
  rw [hab]
  nlinarith [sq_nonneg (a - b), hq_sub_qHat, hqHat_sub_theta]

/-- Pure scalar assembly of the quantitative inverse-tail and threshold-shift bounds into a single
`C_tot * M^3 * R^(-1/10) * tM^2` upper bound. -/
private lemma conditional_linearization_scalar_bound
    {M s R tM C_spec C_45 C_4 E_sup E_shift E_K45 E_K4 E_D4 : ℝ}
    (hM1 : 1 ≤ M) (hs0 : 0 ≤ s) (hsM : s ≤ M) (hR1 : 1 ≤ R) (htM : 0 < tM)
    (hMR : M / R ^ 2 = tM ^ 2)
    (hC_spec : 0 < C_spec) (hC_4 : 0 < C_4)
    (hK45_nn : 0 ≤ E_K45) (hK45_le : E_K45 ≤ C_45)
    (hK4_le : E_K4 ≤ C_4) (hD4_nn : 0 ≤ E_D4) (hD4_le : E_D4 ≤ C_4 * M ^ (-(2 : ℝ)))
    (hsup_bd : E_sup ≤ C_spec * (1 + E_K45) *
      (s ^ 4 * R ^ (-(51 : ℝ) / 10) + s * R ^ (-(21 : ℝ) / 10) +
        s ^ 2 * R ^ (-(38 : ℝ) / 10) + R ^ (-(9 : ℝ) / 4)))
    (hshift_bd : E_shift ≤ 8 * E_sup + 8 * (s / R ^ 4) * Real.sqrt (E_K4 * E_D4) +
      16 * E_D4 / R ^ 4) :
    2 * E_shift + 2 * E_sup ≤
      (72 * C_spec * (1 + C_45) + 48 * C_4) * (M ^ 3 * R ^ (-(1 : ℝ) / 10)) * tM ^ 2 := by
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hR21_nn : 0 ≤ R ^ (-(21 : ℝ) / 10) := Real.rpow_nonneg hR_pos.le _
  have hR10_nn : 0 ≤ R ^ (-(1 : ℝ) / 10) := Real.rpow_nonneg hR_pos.le _
  have hM3_ge1 : 1 ≤ M ^ 3 := one_le_pow₀ hM1
  have hR_neg2_le : R ^ (-(2 : ℝ)) ≤ R ^ (-(1 : ℝ) / 10) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
  have hsup_terms :
      s ^ 4 * R ^ (-(51 : ℝ) / 10) + s * R ^ (-(21 : ℝ) / 10) +
        s ^ 2 * R ^ (-(38 : ℝ) / 10) + R ^ (-(9 : ℝ) / 4) ≤
        4 * M ^ 3 * R ^ (-(1 : ℝ) / 10) * tM ^ 2 := by
    have hMR_rpow : M / R ^ 2 = M * R ^ (-(2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_two, ← Real.rpow_neg hR_pos.le]
    have hprod_eq : 4 * M ^ 3 * R ^ (-(1 : ℝ) / 10) * tM ^ 2 =
        4 * (M ^ 4 * R ^ (-(21 : ℝ) / 10)) := by
      rw [← hMR, hMR_rpow]
      calc 4 * M ^ 3 * R ^ (-(1 : ℝ) / 10) * (M * R ^ (-(2 : ℝ)))
          = 4 * (M ^ 4 * (R ^ (-(1 : ℝ) / 10) * R ^ (-(2 : ℝ)))) := by ring
        _ = 4 * (M ^ 4 * R ^ (-(21 : ℝ) / 10)) := by
          rw [← Real.rpow_add hR_pos]; congr 3; norm_num
    rw [hprod_eq]
    have h1 : s ^ 4 * R ^ (-(51 : ℝ) / 10) ≤ M ^ 4 * R ^ (-(21 : ℝ) / 10) :=
      mul_le_mul (pow_le_pow_left₀ hs0 hsM 4)
        (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num))
        (Real.rpow_nonneg hR_pos.le _) (pow_nonneg hM_pos.le 4)
    have h2 : s * R ^ (-(21 : ℝ) / 10) ≤ M ^ 4 * R ^ (-(21 : ℝ) / 10) :=
      mul_le_mul_of_nonneg_right (hsM.trans (le_self_pow₀ hM1 (by norm_num : 4 ≠ 0))) hR21_nn
    have h3 : s ^ 2 * R ^ (-(38 : ℝ) / 10) ≤ M ^ 4 * R ^ (-(21 : ℝ) / 10) :=
      mul_le_mul
        ((pow_le_pow_left₀ hs0 hsM 2).trans (pow_le_pow_right₀ hM1 (by norm_num : 2 ≤ 4)))
        (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num))
        (Real.rpow_nonneg hR_pos.le _) (pow_nonneg hM_pos.le 4)
    have h4 : R ^ (-(9 : ℝ) / 4) ≤ M ^ 4 * R ^ (-(21 : ℝ) / 10) :=
      (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)).trans
        (le_mul_of_one_le_left hR21_nn (one_le_pow₀ hM1))
    linarith
  have hsup_final : E_sup ≤ 4 * C_spec * (1 + C_45) * (M ^ 3 * R ^ (-(1 : ℝ) / 10)) * tM ^ 2 := by
    have h1 := hsup_bd.trans (mul_le_mul_of_nonneg_left hsup_terms (by positivity))
    have h2 : C_spec * (1 + E_K45) ≤ C_spec * (1 + C_45) :=
      mul_le_mul_of_nonneg_left (by linarith) hC_spec.le
    calc E_sup
        ≤ C_spec * (1 + E_K45) * (4 * M ^ 3 * R ^ (-(1 : ℝ) / 10) * tM ^ 2) := h1
      _ ≤ C_spec * (1 + C_45) * (4 * M ^ 3 * R ^ (-(1 : ℝ) / 10) * tM ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 4 * C_spec * (1 + C_45) * (M ^ 3 * R ^ (-(1 : ℝ) / 10)) * tM ^ 2 := by ring
  have hMneg2_le : M ^ (-(2 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hM_pos.le, Real.rpow_two]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hM1)
  have hD4_le_C4 : E_D4 ≤ C_4 :=
    hD4_le.trans ((mul_le_mul_of_nonneg_left hMneg2_le hC_4.le).trans_eq (mul_one _))
  have hsqrt_KD : Real.sqrt (E_K4 * E_D4) ≤ C_4 := by
    have hprod : E_K4 * E_D4 ≤ C_4 ^ 2 := by
      rw [sq]
      exact mul_le_mul hK4_le hD4_le_C4 hD4_nn hC_4.le
    exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq hC_4.le)
  have hinv_R4 : 1 / R ^ 4 = R ^ (-(2 : ℝ)) * (tM ^ 2 / M) := by
    rw [← hMR, Real.rpow_neg hR_pos.le, Real.rpow_two]
    field_simp [hR_pos.ne', hM_pos.ne']
  have hR_neg2_tM : R ^ (-(2 : ℝ)) * tM ^ 2 ≤ M ^ 3 * R ^ (-(1 : ℝ) / 10) * tM ^ 2 := by
    have h1 : R ^ (-(2 : ℝ)) ≤ M ^ 3 * R ^ (-(1 : ℝ) / 10) :=
      hR_neg2_le.trans (le_mul_of_one_le_left hR10_nn hM3_ge1)
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg tM)
  have ht1 : 8 * (s / R ^ 4) * Real.sqrt (E_K4 * E_D4) ≤
      8 * C_4 * (M ^ 3 * R ^ (-(1 : ℝ) / 10)) * tM ^ 2 := by
    have hrew : s / R ^ 4 = (s / M) * (R ^ (-(2 : ℝ)) * tM ^ 2) := by
      rw [div_eq_mul_one_div, hinv_R4]; ring
    rw [hrew]
    have h1 : (s / M) * (R ^ (-(2 : ℝ)) * tM ^ 2) ≤ M ^ 3 * R ^ (-(1 : ℝ) / 10) * tM ^ 2 :=
      (mul_le_of_le_one_left (by positivity) ((div_le_one hM_pos).mpr hsM)).trans hR_neg2_tM
    have h2 : 8 * ((s / M) * (R ^ (-(2 : ℝ)) * tM ^ 2)) * Real.sqrt (E_K4 * E_D4) ≤
        8 * (M ^ 3 * R ^ (-(1 : ℝ) / 10) * tM ^ 2) * C_4 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hsqrt_KD
        (Real.sqrt_nonneg _) (by positivity)
    linarith
  have ht2 : 16 * E_D4 / R ^ 4 ≤ 16 * C_4 * (M ^ 3 * R ^ (-(1 : ℝ) / 10)) * tM ^ 2 := by
    have hrew : 16 * E_D4 / R ^ 4 = 16 * E_D4 * ((1 / M) * (R ^ (-(2 : ℝ)) * tM ^ 2)) := by
      rw [div_eq_mul_one_div, hinv_R4]; ring
    rw [hrew]
    have h1 : (1 / M) * (R ^ (-(2 : ℝ)) * tM ^ 2) ≤ M ^ 3 * R ^ (-(1 : ℝ) / 10) * tM ^ 2 :=
      (mul_le_of_le_one_left (by positivity) ((div_le_one hM_pos).mpr hM1)).trans hR_neg2_tM
    have h2 : 16 * E_D4 * ((1 / M) * (R ^ (-(2 : ℝ)) * tM ^ 2)) ≤
        16 * C_4 * (M ^ 3 * R ^ (-(1 : ℝ) / 10) * tM ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hD4_le_C4 (by norm_num)) h1
        (by positivity) (by positivity)
    linarith
  linarith

/-- **Conditional linearization** (Section 9.2, Lemma `lem:conditional-linearization`,
`eq:conditional-linearization`–`eq:theta-def`):
uniformly over central overlaps `s ∈ centralOverlapSet η M`, the conditional bad-completion
probability `q_C(t_M)` satisfies `𝔼_C[(q_C(t_M) - t_M Θ_{M,s}(C))²] = o(t_M²)`. -/
theorem conditional_linearization {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {w : ℕ → ℝ} (hw_top : Filter.Tendsto w Filter.atTop Filter.atTop)
    (hw_subexp : Filter.Tendsto (fun M : ℕ ↦ Real.log (w M) / (M : ℝ))
      Filter.atTop (nhds 0)) :
    ∀ ε > 0, ∃ M₀ : ℕ, ∀ M s : ℕ, M₀ ≤ M → s ∈ centralOverlapSet η M →
      let tM := w M / (K_M M : ℝ)
      Integrable (fun C : Matrix (Fin (M - s)) (Fin M) ℝ ↦
        (condBadCompletionProb (M := M) (s := s) C tM - tM * thetaCoeff M s C) ^ 2)
        (TauCeti.Probability.stdGaussianMatrix (M - s) M) ∧
      ∫ C, (condBadCompletionProb (M := M) (s := s) C tM - tM * thetaCoeff M s C) ^ 2
        ∂(TauCeti.Probability.stdGaussianMatrix (M - s) M) ≤ ε * tM ^ 2 := by
  obtain ⟨C_spec, hC_spec, R₀, hR₀, hspec⟩ := specialized_inverse_tail_quantitative
  obtain ⟨M_45, C_45, hC_45, hmom45⟩ :=
    row_conditioned_factor_moments hη0 hη1 (by norm_num : (0 : ℝ) < 45)
  obtain ⟨M_4, C_4, hC_4, hmom4⟩ :=
    row_conditioned_factor_moments hη0 hη1 (by norm_num : (0 : ℝ) < 4)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hc_pos : 0 < Real.log 4 / 2 := by positivity
  obtain ⟨M_exp, hM_exp⟩ := Filter.eventually_atTop.mp (eventually_exp_le_RM hw_top hw_subexp)
  have hexp_top : Filter.Tendsto (fun M : ℕ ↦ Real.exp ((Real.log 4 / 2) * (M : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hc_pos tendsto_natCast_atTop_atTop)
  obtain ⟨M_R0, hM_R0⟩ := Filter.eventually_atTop.mp (hexp_top.eventually_ge_atTop R₀)
  let C_tot : ℝ := 72 * C_spec * (1 + C_45) + 48 * C_4
  have hC_tot_pos : 0 < C_tot := by positivity
  intro ε hε
  have hlim : Filter.Tendsto
      (fun M : ℕ ↦ C_tot * ((M : ℝ) ^ 3 * Real.exp (-(Real.log 4 / 20) * (M : ℝ))))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_cube_mul_exp_neg_zero (c := Real.log 4 / 20) (by positivity)).const_mul C_tot
  obtain ⟨M_eps, hM_eps⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iic_mem_nhds hε))
  let M_s : ℕ := Nat.ceil (2 / η) + 2
  let M₀ : ℕ := max (max M_45 M_4) (max (max M_exp M_R0) (max M_eps M_s))
  refine ⟨M₀, fun M s hM hs_mem ↦ ?_⟩
  dsimp only
  have hM_45 : M_45 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hM_4 : M_4 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hM_exp' : M_exp ≤ M :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hM
  have hM_R0' : M_R0 ≤ M :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hM
  have hM_eps' : M_eps ≤ M :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hM
  have hM_s' : M_s ≤ M :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hM
  obtain ⟨hw_pos, hM1, hRM_exp⟩ := hM_exp M hM_exp'
  have hηM_gt2 : (2 : ℝ) < η * (M : ℝ) := by
    have h1 : 2 / η < (M : ℝ) := by
      have hceil : 2 / η ≤ (Nat.ceil (2 / η) : ℝ) := Nat.le_ceil _
      have hle : ((Nat.ceil (2 / η) : ℝ) + 2) ≤ (M : ℝ) := by exact_mod_cast hM_s'
      linarith
    linarith [(div_lt_iff₀ hη0).mp h1]
  have hs_mem' := mem_centralOverlapSet.mp hs_mem
  have hs2 : 2 ≤ s := by
    have : (2 : ℝ) < (s : ℝ) := lt_of_lt_of_le hηM_gt2 hs_mem'.1
    exact_mod_cast this.le
  have hs1 : 1 ≤ s := by omega
  have hsM : s ≤ M - 1 := by
    have h1 : (s : ℝ) + 1 < (M : ℝ) := by linarith [hs_mem'.2]
    have h2 : s + 1 ≤ M := by exact_mod_cast h1.le
    omega
  have h : M - s ≤ M := Nat.sub_le M s
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hs_le_M : (s : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : s ≤ M)
  have hK_pos : (0 : ℝ) < (K_M M : ℝ) := Nat.cast_pos.mpr (by
    rw [K_M_def]; exact Nat.choose_pos (by omega))
  set tM : ℝ := w M / (K_M M : ℝ)
  have htM_pos : 0 < tM := div_pos hw_pos hK_pos
  set R_M : ℝ := Real.sqrt (M : ℝ) / tM
  have hR_ge_R0 : R₀ ≤ R_M := (hM_R0 M hM_R0').trans hRM_exp
  have hR_pos : 0 < R_M := lt_of_lt_of_le (by norm_num) (hR₀.trans hR_ge_R0)
  have hR_ge1 : 1 ≤ R_M := by linarith [hR₀.trans hR_ge_R0]
  let μC := stdGaussianMatrix (M - s) M
  let μG := stdGaussianMatrix s (M - s)
  let K_fn : Matrix (Fin (M - s)) (Fin M) ℝ × Matrix (Fin s) (Fin (M - s)) ℝ →
      Matrix (Fin s) (Fin ((M - s) + s)) ℝ := fun pCG ↦ rowCondFactor h pCG.1 pCG.2
  let D_fn : Matrix (Fin (M - s)) (Fin M) ℝ × Matrix (Fin s) (Fin (M - s)) ℝ → ℝ :=
    fun pCG ↦ Matrix.spectralNorm (rowOrthoLeft h pCG.1)⁻¹
  have hK_meas : Measurable K_fn := measurable_rowCondFactor h
  have hD_meas : Measurable D_fn :=
    continuous_spectralNorm.measurable.comp
      ((measurable_matrix_inv_sq (M - s)).comp ((measurable_rowOrthoLeft h).comp measurable_fst))
  have hm45 := (hmom45 M s hM_45 hs_mem).2.2
  have hm4 := hmom4 M s hM_4 hs_mem
  have hD_int4 : Integrable (fun pCG ↦ (D_fn pCG) ^ (4 : ℝ)) (μC.prod μG) :=
    hm4.1.1.comp_fst μG
  have hD_exp4 : ∫ pCG, (D_fn pCG) ^ (4 : ℝ) ∂(μC.prod μG) ≤ C_4 * (M : ℝ) ^ (-(2 : ℝ)) := by
    have heq : ∫ pCG, (D_fn pCG) ^ (4 : ℝ) ∂(μC.prod μG) =
        ∫ Cmat, Matrix.spectralNorm (rowOrthoLeft h Cmat)⁻¹ ^ (4 : ℝ) ∂μC := by
      rw [integral_prod _ hD_int4]; simp [D_fn]
    rw [heq]
    have hbd := hm4.1.2
    norm_num at hbd ⊢
    exact hbd
  obtain ⟨hsup_int2, hsup_bd⟩ := hspec s ((M - s) + s) hs2 R_M hR_ge_R0 (μC.prod μG) K_fn
    hK_meas hm45.1
  obtain ⟨hshift_int2, hshift_bd⟩ := inverse_tail_threshold_shift_quantitative hR_pos
    (μC.prod μG) K_fn D_fn (fun _ ↦ -1) hK_meas hD_meas measurable_const
    (fun _ ↦ Matrix.spectralNorm_nonneg _) (fun _ ↦ by norm_num) hm4.2.2.1 hD_int4
  let shiftSq : Matrix (Fin (M - s)) (Fin M) ℝ → ℝ :=
    fun Cmat ↦ ∫ G₁, (inverseTailProb (rowCondFactor h Cmat G₁)
      (R_M + (-1) * Matrix.spectralNorm (rowOrthoLeft h Cmat)⁻¹) -
      inverseTailProb (rowCondFactor h Cmat G₁) R_M) ^ 2 ∂μG
  let errSq : Matrix (Fin (M - s)) (Fin M) ℝ → ℝ :=
    fun Cmat ↦ ∫ G₁, (supInverseTailErr R_M (rowCondFactor h Cmat G₁)) ^ 2 ∂μG
  have hshiftSq_int : Integrable shiftSq μC := hshift_int2.integral_prod_left
  have herrSq_int : Integrable errSq μC := hsup_int2.integral_prod_left
  have hdom_ae : ∀ᵐ Cmat ∂μC,
      (condBadCompletionProb (M := M) (s := s) Cmat tM - tM * thetaCoeff M s Cmat) ^ 2 ≤
        2 * shiftSq Cmat + 2 * errSq Cmat := by
    filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix h,
      hsup_int2.prod_right_ae] with Cmat hCpos hsup_G_int2
    exact condBadCompletionProb_sub_theta_sq_le hs1 hsM htM_pos Cmat hCpos hsup_G_int2
  have hmeas_main : Measurable (fun Cmat : Matrix (Fin (M - s)) (Fin M) ℝ ↦
      (condBadCompletionProb (M := M) (s := s) Cmat tM - tM * thetaCoeff M s Cmat) ^ 2) :=
    ((measurable_condBadCompletionProb M s tM).sub
      (measurable_const.mul (measurable_thetaCoeff M s))).pow_const 2
  have hint_dom : Integrable (fun Cmat ↦ 2 * shiftSq Cmat + 2 * errSq Cmat) μC :=
    (hshiftSq_int.const_mul 2).add (herrSq_int.const_mul 2)
  have hint_main : Integrable (fun Cmat ↦
      (condBadCompletionProb (M := M) (s := s) Cmat tM - tM * thetaCoeff M s Cmat) ^ 2) μC :=
    hint_dom.mono' hmeas_main.aestronglyMeasurable (by
      filter_upwards [hdom_ae] with Cmat hle
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle)
  refine ⟨hint_main, ?_⟩
  have hint_le := integral_mono_ae hint_main hint_dom hdom_ae
  rw [integral_add (hshiftSq_int.const_mul 2) (herrSq_int.const_mul 2),
    integral_const_mul, integral_const_mul,
    show ∫ Cmat, shiftSq Cmat ∂μC = ∫ pCG, (inverseTailProb (K_fn pCG)
      (R_M + (-1) * D_fn pCG) - inverseTailProb (K_fn pCG) R_M) ^ 2 ∂(μC.prod μG) from
      (integral_prod _ hshift_int2).symm,
    show ∫ Cmat, errSq Cmat ∂μC = ∫ pCG, (supInverseTailErr R_M (K_fn pCG)) ^ 2 ∂(μC.prod μG) from
      (integral_prod _ hsup_int2).symm] at hint_le
  have hM_div_R2 : (M : ℝ) / R_M ^ 2 = tM ^ 2 := by
    dsimp only [R_M]
    rw [div_pow, Real.sq_sqrt hM_pos.le]
    field_simp [hM_pos.ne', htM_pos.ne']
  have hcomb :
      ∫ Cmat, (condBadCompletionProb (M := M) (s := s) Cmat tM - tM * thetaCoeff M s Cmat) ^ 2
        ∂μC ≤ C_tot * ((M : ℝ) ^ 3 * R_M ^ (-(1 : ℝ) / 10)) * tM ^ 2 :=
    hint_le.trans (conditional_linearization_scalar_bound hM_ge1 (Nat.cast_nonneg s) hs_le_M
      hR_ge1 htM_pos hM_div_R2 hC_spec hC_4
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (Matrix.spectralNorm_nonneg _) _) hm45.2
      hm4.2.2.2 (integral_nonneg fun _ ↦ Real.rpow_nonneg (Matrix.spectralNorm_nonneg _) _)
      hD_exp4 hsup_bd hshift_bd)
  have hR_rpow_exp : R_M ^ (-(1 : ℝ) / 10) ≤ Real.exp (-(Real.log 4 / 20) * (M : ℝ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hRM_exp
      (by norm_num : -(1 : ℝ) / 10 ≤ 0)
    rw [← Real.exp_mul] at h1
    refine h1.trans_eq ?_
    congr 1; ring
  have hM3_exp : C_tot * ((M : ℝ) ^ 3 * R_M ^ (-(1 : ℝ) / 10)) ≤ ε := by
    have h1 : C_tot * ((M : ℝ) ^ 3 * R_M ^ (-(1 : ℝ) / 10)) ≤
        C_tot * ((M : ℝ) ^ 3 * Real.exp (-(Real.log 4 / 20) * (M : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hR_rpow_exp (pow_nonneg hM_pos.le 3)) hC_tot_pos.le
    exact h1.trans (hM_eps M hM_eps')
  exact hcomb.trans (mul_le_mul_of_nonneg_right hM3_exp (sq_nonneg tM))

end ConditionalLinearization

/-! ### 4. Central-Overlap Asymptotic Independence (Section 9.4) -/

section CentralAsymptoticIndependence

/-- **Central-overlap asymptotic independence** (Section 9.4,
Proposition `prop:central-asymptotic-independence`, `eq:central-asymptotic-independence`):
uniformly for `s ∈ centralOverlapSet η M`, `q_{M,s}(t_M) = (1 + o(1)) p_M(t_M)²`. -/
theorem central_asymptotic_independence {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {w : ℕ → ℝ} (hw_top : Filter.Tendsto w Filter.atTop Filter.atTop)
    (hw_subexp : Filter.Tendsto (fun M : ℕ ↦ Real.log (w M) / (M : ℝ))
      Filter.atTop (nhds 0)) :
    ∀ ε > 0, ∃ M₀ : ℕ, ∀ M s : ℕ, M₀ ≤ M → s ∈ centralOverlapSet η M →
      let tM := w M / (K_M M : ℝ)
      |pairOverlapProb M s tM - (singleMinorProb M tM) ^ 2| ≤
        ε * (singleMinorProb M tM) ^ 2 := by
  intro ε hε
  let δ : ℝ := min (1 / 4) (ε / 44)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have h44δ : 44 * δ ≤ ε := by linarith [min_le_right (1 / 4 : ℝ) (ε / 44)]
  obtain ⟨M₁, hlin⟩ := conditional_linearization hη0 hη1 hw_top hw_subexp (δ ^ 2)
    (sq_pos_of_pos hδ_pos)
  obtain ⟨M₂, C_θ, hC_θ, hθ_quant⟩ := theta_concentration_quantitative hη0 hη1
  obtain ⟨M₃, hw_pos_ev⟩ := Filter.eventually_atTop.mp (hw_top.eventually_gt_atTop 0)
  let M₄ : ℕ := max (Nat.ceil (C_θ / δ ^ 2)) 1
  let M₀ : ℕ := max (max M₁ M₂) (max M₃ M₄)
  refine ⟨M₀, fun M s hM hs_mem ↦ ?_⟩
  dsimp only
  have hM₁ : M₁ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hM₂ : M₂ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hM₃ : M₃ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hM₄ : M₄ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM₄
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < (K_M M : ℝ) := Nat.cast_pos.mpr (by
    rw [K_M_def]; exact Nat.choose_pos (by omega))
  set tM : ℝ := w M / (K_M M : ℝ)
  have htM_pos : 0 < tM := div_pos (hw_pos_ev M hM₃) hK_pos
  have hs_le_M : s ≤ M := by
    have h1 : (s : ℝ) ≤ (M : ℝ) := by
      have := (mem_centralOverlapSet.mp hs_mem).2
      have hηM : 0 ≤ η * (M : ℝ) := mul_nonneg hη0.le hM_pos.le
      linarith
    exact_mod_cast h1
  let μC := stdGaussianMatrix (M - s) M
  let q : Matrix (Fin (M - s)) (Fin M) ℝ → ℝ :=
    fun Cmat ↦ condBadCompletionProb (M := M) (s := s) Cmat tM
  let Θ : Matrix (Fin (M - s)) (Fin M) ℝ → ℝ := thetaCoeff M s
  obtain ⟨hlin_int, hlin_bd⟩ := hlin M s hM₁ hs_mem
  obtain ⟨_, hθ_int, hθ_bd0⟩ := hθ_quant M s hM₂ hs_mem
  have hθ_bd : ∫ Cmat, (Θ Cmat - 1) ^ 2 ∂μC ≤ δ ^ 2 := by
    have hM_ge : C_θ / δ ^ 2 ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hM₄))
    have hdiv : C_θ / (M : ℝ) ≤ δ ^ 2 := (div_le_iff₀ hM_pos).mpr (by
      have := (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp hM_ge
      linarith)
    exact hθ_bd0.trans hdiv
  have hq_int : Integrable q μC :=
    integrable_of_bounded_zero_one (measurable_condBadCompletionProb M s tM)
      (fun Cmat ↦ condBadCompletionProb_nonneg Cmat tM)
      (fun Cmat ↦ condBadCompletionProb_le_one Cmat tM)
  have hq2_int : Integrable (fun Cmat ↦ (q Cmat) ^ 2) μC :=
    integrable_of_bounded_zero_one ((measurable_condBadCompletionProb M s tM).pow_const 2)
      (fun _ ↦ sq_nonneg _) (fun Cmat ↦ by
        have hle := condBadCompletionProb_le_one Cmat tM
        have hnn := condBadCompletionProb_nonneg Cmat tM
        nlinarith)
  have hsub_int : Integrable (fun Cmat ↦ q Cmat - tM) μC := hq_int.sub (integrable_const tM)
  have hsub2_int : Integrable (fun Cmat ↦ (q Cmat - tM) ^ 2) μC := by
    have heq : (fun Cmat ↦ (q Cmat - tM) ^ 2) =
        fun Cmat ↦ ((q Cmat) ^ 2 - (2 * tM) * q Cmat) + tM ^ 2 := by ext Cmat; ring
    rw [heq]
    exact (hq2_int.sub (hq_int.const_mul (2 * tM))).add (integrable_const _)
  have hL2_sub : ∫ Cmat, (q Cmat - tM) ^ 2 ∂μC ≤ 4 * δ ^ 2 * tM ^ 2 := by
    have hpt : ∀ Cmat, (q Cmat - tM) ^ 2 ≤
        2 * (q Cmat - tM * Θ Cmat) ^ 2 + (2 * tM ^ 2) * (Θ Cmat - 1) ^ 2 := fun Cmat ↦ by
      have : q Cmat - tM = (q Cmat - tM * Θ Cmat) + tM * (Θ Cmat - 1) := by ring
      rw [this]
      nlinarith [sq_nonneg ((q Cmat - tM * Θ Cmat) - tM * (Θ Cmat - 1))]
    have hrhs_int := (hlin_int.const_mul 2).add (hθ_int.const_mul (2 * tM ^ 2))
    have hle := integral_mono hsub2_int hrhs_int hpt
    dsimp only [Pi.add_apply] at hle
    rw [integral_add (hlin_int.const_mul 2) (hθ_int.const_mul (2 * tM ^ 2)),
      integral_const_mul, integral_const_mul] at hle
    have hθ_mul : (2 * tM ^ 2) * ∫ Cmat, (Θ Cmat - 1) ^ 2 ∂μC ≤ (2 * tM ^ 2) * δ ^ 2 :=
      mul_le_mul_of_nonneg_left hθ_bd (by positivity)
    linarith [hlin_bd, hθ_mul]
  have hp_eq : ∫ Cmat, q Cmat ∂μC = singleMinorProb M tM :=
    integral_condBadCompletionProb_eq_singleMinorProb hs_le_M tM
  have hp_sub : ∫ Cmat, (q Cmat - tM) ∂μC = singleMinorProb M tM - tM := by
    rw [integral_sub hq_int (integrable_const tM), hp_eq, integral_const, probReal_univ, one_smul]
  have hp_diff : |singleMinorProb M tM - tM| ≤ 2 * δ * tM := by
    have hsq : (singleMinorProb M tM - tM) ^ 2 ≤ (2 * δ * tM) ^ 2 := by
      rw [← hp_sub]
      refine (sq_integral_le_integral_sq hsub_int hsub2_int).trans ?_
      exact hL2_sub.trans_eq (by ring)
    rw [← sq_abs] at hsq
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq
  have h2δ_le_half : 2 * δ * tM ≤ tM / 2 := by
    have := mul_le_mul_of_nonneg_right hδ_le_quarter htM_pos.le
    linarith
  have hp_lower : tM / 2 ≤ singleMinorProb M tM := by
    linarith [(abs_le.mp hp_diff).1]
  have hp_upper : singleMinorProb M tM ≤ 2 * tM := by
    linarith [(abs_le.mp hp_diff).2]
  have hp_sq_diff : |(singleMinorProb M tM) ^ 2 - tM ^ 2| ≤ 6 * δ * tM ^ 2 := by
    have hfac : (singleMinorProb M tM) ^ 2 - tM ^ 2 =
        (singleMinorProb M tM - tM) * (singleMinorProb M tM + tM) := by ring
    have hsum_nn : 0 ≤ singleMinorProb M tM + tM :=
      add_nonneg (singleMinorProb_nonneg M tM) htM_pos.le
    rw [hfac, abs_mul, abs_of_nonneg hsum_nn]
    have hsum_le : singleMinorProb M tM + tM ≤ 3 * tM := by linarith
    calc |singleMinorProb M tM - tM| * (singleMinorProb M tM + tM)
        ≤ (2 * δ * tM) * (3 * tM) :=
          mul_le_mul hp_diff hsum_le hsum_nn (by positivity)
      _ = 6 * δ * tM ^ 2 := by ring
  have hq_sq_diff : |pairOverlapProb M s tM - tM ^ 2| ≤ 5 * δ * tM ^ 2 := by
    have hexpand : (fun Cmat ↦ (q Cmat) ^ 2 - tM ^ 2) =
        fun Cmat ↦ (q Cmat - tM) ^ 2 + (2 * tM) * (q Cmat - tM) := by ext Cmat; ring
    have hdiff_eq : pairOverlapProb M s tM - tM ^ 2 =
        (∫ Cmat, (q Cmat - tM) ^ 2 ∂μC) + (2 * tM) * (singleMinorProb M tM - tM) := by
      have h1 : pairOverlapProb M s tM - tM ^ 2 = ∫ Cmat, ((q Cmat) ^ 2 - tM ^ 2) ∂μC := by
        rw [pairOverlapProb_def, integral_sub hq2_int (integrable_const _), integral_const,
          probReal_univ, one_smul]
      rw [h1, hexpand, integral_add hsub2_int (hsub_int.const_mul (2 * tM)),
        integral_const_mul, hp_sub]
    rw [hdiff_eq]
    have h1 := abs_add_le (∫ Cmat, (q Cmat - tM) ^ 2 ∂μC)
      ((2 * tM) * (singleMinorProb M tM - tM))
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), abs_mul,
      abs_of_pos (by positivity : 0 < 2 * tM)] at h1
    have hδ2_le : 4 * δ ^ 2 ≤ δ := by
      have := mul_le_mul_of_nonneg_left hδ_le_quarter hδ_pos.le
      linarith
    have hδ2_tM : 4 * δ ^ 2 * tM ^ 2 ≤ δ * tM ^ 2 :=
      mul_le_mul_of_nonneg_right hδ2_le (sq_nonneg tM)
    have h2 : 2 * tM * |singleMinorProb M tM - tM| ≤ 4 * δ * tM ^ 2 := by
      have := mul_le_mul_of_nonneg_left hp_diff (by positivity : 0 ≤ 2 * tM)
      linarith
    linarith [h1, hL2_sub, hδ2_tM, h2]
  have htri : |pairOverlapProb M s tM - (singleMinorProb M tM) ^ 2| ≤ 11 * δ * tM ^ 2 := by
    have h1 : pairOverlapProb M s tM - (singleMinorProb M tM) ^ 2 =
        (pairOverlapProb M s tM - tM ^ 2) - ((singleMinorProb M tM) ^ 2 - tM ^ 2) := by ring
    rw [h1]
    linarith [abs_sub (pairOverlapProb M s tM - tM ^ 2) ((singleMinorProb M tM) ^ 2 - tM ^ 2),
      hq_sq_diff, hp_sq_diff]
  have htM_sq_le : tM ^ 2 ≤ 4 * (singleMinorProb M tM) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ tM / 2) hp_lower 2
    linarith
  calc |pairOverlapProb M s tM - (singleMinorProb M tM) ^ 2|
      ≤ 11 * δ * tM ^ 2 := htri
    _ ≤ 11 * δ * (4 * (singleMinorProb M tM) ^ 2) :=
        mul_le_mul_of_nonneg_left htM_sq_le (by positivity)
    _ = (44 * δ) * (singleMinorProb M tM) ^ 2 := by ring
    _ ≤ ε * (singleMinorProb M tM) ^ 2 :=
        mul_le_mul_of_nonneg_right h44δ (sq_nonneg _)

end CentralAsymptoticIndependence

end Papers.arxiv_2609_28198
