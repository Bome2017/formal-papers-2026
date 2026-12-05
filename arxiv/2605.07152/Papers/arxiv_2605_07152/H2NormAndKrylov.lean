module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfo Borzi, Guofeng Zhang, "Symplectic H2
   Model Reduction for High-Dimensional Linear Quantum Systems", arXiv:2605.07152 (v1),
   https://arxiv.org/abs/2605.07152v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.NumericalAnalysis.ModelReduction.RationalKrylov
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Quantum Transfer Matrices, $\mathcal{H}_2$ Norms, Lyapunov Gramians, and Krylov Interpolation

This module formalizes the input-output transfer function, $\mathcal{H}_2$ norm and error-system
characterizations, continuous-time Lyapunov Gramians, Petrov–Galerkin tangential and Hermite
interpolation conditions, cyclic tangential direction pools, and real-basis complex-shift
interpolation from Sections 2–4 of Alfio Borzì and Guofeng Zhang, *Symplectic $\mathcal{H}_2$ Model
Reduction for High-Dimensional Linear Quantum Systems* (`arXiv:2605.07152v1`).

## Main declarations

- **Transfer matrix & feedthrough cancellation**: `quantumTransfer`, `quantumTransfer_def`,
  `quantumTransfer_apply`, `quantumTransfer_zero_D`, `quantumTransfer_sub_eq_pencilTransfer`,
  `isHurwitzPencil_one_of_isHurwitzStable`, `isUnit_sub_of_isHurwitzStable`.
- **Continuous Lyapunov Gramians**: `controllabilityGramian`, `observabilityGramian`,
  `isSymm_controllabilityGramian`, `isSymm_observabilityGramian`,
  `posSemidef_controllabilityGramian`, `posSemidef_observabilityGramian`,
  `controllabilityGramian_lyapunov`, `observabilityGramian_lyapunov`,
  `controllabilityGramian_unique`, `observabilityGramian_unique`,
  `trace_mul_controllabilityGramian_eq_observabilityGramian`.
- **$\mathcal{H}_2$ norms & Plancherel–Lyapunov theorem**: `h2NormSq`, `h2ErrorNormSq`,
  `h2ErrorNormSq_eq_integral_norm_sq`, `isHurwitzStable_fromBlocks`, `h2ErrorNormSq_eq_h2NormSq`,
  `h2NormSq_eq_trace_controllabilityGramian`, `h2NormSq_eq_trace_observabilityGramian`,
  `h2ErrorNormSq_eq_trace_controllabilityGramian`, `h2ErrorNormSq_eq_trace_observabilityGramian`.
- **Petrov–Galerkin tangential & Hermite interpolation**:
  `petrovGalerkin_quantumTransfer_tangential_interp`,
  `petrovGalerkin_quantumTransfer_left_tangential_interp`,
  `petrovGalerkin_quantumTransfer_hermite_interp`, `hasDerivAt_quantumTransfer`,
  `petrovGalerkin_quantumTransfer_deriv_hermite_interp`.
- **Cyclic directions & complex-shift real basis**: `cyclicIndex1`, `cyclicDirection`,
  `cyclicIndex1_periodic`, `cyclicDirection_periodic`, `span_cyclicDirection_Icc_eq_top`,
  `span_cyclicDirection_range_eq_top`, `complexShiftResolventVec`,
  `star_comp_complexShiftResolventVec`,
  `petrovGalerkin_quantumTransfer_complexShift_realBasis_interp`.
- **Non-vacuity witness**: `h2NormAndKrylov_fin_two_witness`.

## Source correspondence

Corresponds to `QIRKAv11.tex` (`arXiv:2605.07152v1`):
- Section 2 (`\label{sec-full-order-transfer}`, `eq:H2_error_norm`): `quantumTransfer`,
  `quantumTransfer_sub_eq_pencilTransfer`, `isHurwitzPencil_one_of_isHurwitzStable`, `h2NormSq`,
  `h2ErrorNormSq`, `h2ErrorNormSq_eq_h2NormSq`.
- Section 3 (`\label{sec-H2-model-red}`, `eq:necessary`, `eq:left_inverse`):
  `petrovGalerkin_quantumTransfer_tangential_interp`,
  `petrovGalerkin_quantumTransfer_left_tangential_interp`,
  `petrovGalerkin_quantumTransfer_hermite_interp`,
  `petrovGalerkin_quantumTransfer_deriv_hermite_interp`.
- Section 4 (`\label{sec:symp_qirka}`, `eq:tangential_choice`, Detail (3) complex shifts,
  continuous Lyapunov equations, and $\mathcal{H}_2$ Gramian trace identities): `cyclicIndex1`,
  `cyclicDirection`, `complexShiftResolventVec`, `star_comp_complexShiftResolventVec`,
  `petrovGalerkin_quantumTransfer_complexShift_realBasis_interp`, `controllabilityGramian`,
  `observabilityGramian`, `controllabilityGramian_lyapunov`, `observabilityGramian_lyapunov`,
  `controllabilityGramian_unique`, `observabilityGramian_unique`,
  `h2NormSq_eq_trace_controllabilityGramian`, `h2NormSq_eq_trace_observabilityGramian`,
  `h2ErrorNormSq_eq_trace_controllabilityGramian`, `h2ErrorNormSq_eq_trace_observabilityGramian`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter FourierTransform MeasureTheory SchwartzMap Topology
open scoped ComplexInnerProductSpace Matrix

namespace Papers.arxiv_2605_07152

/-! ### 1. Quantum Transfer Matrix and Feedthrough Cancellation -/

section QuantumTransfer

variable {n m p 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]

/-- Input-output transfer matrix $\Xi_G(s) = C(sI - A)^{-1} B + D$ of a linear system
$(A, B, C, D)$. -/
noncomputable def quantumTransfer (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜)
    (D : Matrix p m 𝕜) (s : 𝕜) : Matrix p m 𝕜 :=
  Matrix.pencilTransfer 1 A B C s + D

/-- Definitional expansion of `quantumTransfer`. -/
theorem quantumTransfer_def (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜)
    (D : Matrix p m 𝕜) (s : 𝕜) :
    quantumTransfer A B C D s = Matrix.pencilTransfer 1 A B C s + D :=
  rfl

/-- Entrywise evaluation of `quantumTransfer`. -/
@[simp, grind =]
theorem quantumTransfer_apply (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜)
    (D : Matrix p m 𝕜) (s : 𝕜) (i : p) (j : m) :
    quantumTransfer A B C D s i j = (C * (s • 1 - A)⁻¹ * B) i j + D i j :=
  rfl

/-- When the feedthrough matrix vanishes ($D = 0$), `quantumTransfer` reduces to
`Matrix.pencilTransfer 1 A B C s`. -/
@[simp, grind =]
theorem quantumTransfer_zero_D (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜) (s : 𝕜) :
    quantumTransfer A B C 0 s = Matrix.pencilTransfer 1 A B C s := by
  simp [quantumTransfer_def]

/-- Feedthrough cancellation ($D_r = D$): the error transfer matrix $\Xi_G(s) - \Xi_{G_r}(s)$
is strictly proper and equals $C(sI - A)^{-1} B - C_r(sI - A_r)^{-1} B_r$. -/
theorem quantumTransfer_sub_eq_pencilTransfer {r : Type*} [Fintype r] [DecidableEq r]
    (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜) (D : Matrix p m 𝕜)
    (A_r : Matrix r r 𝕜) (B_r : Matrix r m 𝕜) (C_r : Matrix p r 𝕜) (s : 𝕜) :
    quantumTransfer A B C D s - quantumTransfer A_r B_r C_r D s =
      Matrix.pencilTransfer 1 A B C s - Matrix.pencilTransfer 1 A_r B_r C_r s := by
  simp only [quantumTransfer_def, add_sub_add_right_eq_sub]

end QuantumTransfer

section HurwitzPencilBridge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every Hurwitz-stable real matrix $A$ defines a Hurwitz-stable complex pencil
$(I, A_{\mathbb{C}})$: $I$ is invertible and $sI - A_{\mathbb{C}}$ is invertible for all
$s \in \mathbb{C}$ with $\mathrm{Re}(s) \ge 0$. -/
theorem isHurwitzPencil_one_of_isHurwitzStable {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    Matrix.IsHurwitzPencil 1 (A.map Complex.ofReal) := by
  refine ⟨isUnit_one, fun s hs ↦ ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  have hmap : A.map Complex.ofReal = A.map (algebraMap ℝ ℂ) := rfl
  have heval : (A.map (algebraMap ℝ ℂ)).charpoly.eval s = 0 := by
    rw [Matrix.eval_charpoly]
    have hsc : Matrix.scalar n s = s • (1 : Matrix n n ℂ) := by
      ext i j; simp [Matrix.scalar, Matrix.one_apply, Algebra.algebraMap_eq_smul_one]
    rwa [hsc, ← hmap]
  have haev : Polynomial.aeval s A.charpoly = 0 := by
    rwa [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map]
  linarith [Matrix.isHurwitzStable_iff.mp hA s haev]

/-- For a Hurwitz-stable real matrix $A$, $sI - A_{\mathbb{C}}$ is invertible whenever
$\mathrm{Re}(s) \ge 0$. -/
theorem isUnit_sub_of_isHurwitzStable {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {s : ℂ}
    (hs : 0 ≤ s.re) :
    IsUnit (s • (1 : Matrix n n ℂ) - A.map Complex.ofReal) :=
  (isHurwitzPencil_one_of_isHurwitzStable hA).2 s hs

end HurwitzPencilBridge

/-! ### 2. Continuous Lyapunov Gramians and Uniqueness -/

section LyapunovGramians

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- Infinite-horizon continuous-time controllability Gramian
$W_c = \int_0^\infty e^{t A} B B^\top e^{t A^\top} \, dt$. -/
noncomputable def controllabilityGramian [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    Matrix n n ℝ :=
  Matrix.infiniteControllabilityGramian A B

/-- Definitional expansion of `controllabilityGramian`. -/
theorem controllabilityGramian_def [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    controllabilityGramian A B = Matrix.infiniteControllabilityGramian A B :=
  rfl

/-- Infinite-horizon continuous-time observability Gramian
$W_o = \int_0^\infty e^{t A^\top} C^\top C e^{t A} \, dt$. -/
noncomputable def observabilityGramian [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    Matrix n n ℝ :=
  Matrix.infiniteControllabilityGramian Aᵀ Cᵀ

/-- Definitional expansion of `observabilityGramian`. -/
theorem observabilityGramian_def [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    observabilityGramian A C = Matrix.infiniteControllabilityGramian Aᵀ Cᵀ :=
  rfl

/-- Transposing `controllabilityGramian` leaves it unchanged. -/
@[simp]
theorem transpose_controllabilityGramian [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    (controllabilityGramian A B)ᵀ = controllabilityGramian A B :=
  Matrix.transpose_infiniteControllabilityGramian A B

/-- The continuous controllability Gramian is symmetric. -/
theorem isSymm_controllabilityGramian [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    (controllabilityGramian A B).IsSymm :=
  Matrix.isSymm_infiniteControllabilityGramian A B

/-- Transposing `observabilityGramian` leaves it unchanged. -/
@[simp]
theorem transpose_observabilityGramian [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    (observabilityGramian A C)ᵀ = observabilityGramian A C :=
  Matrix.transpose_infiniteControllabilityGramian Aᵀ Cᵀ

/-- The continuous observability Gramian is symmetric. -/
theorem isSymm_observabilityGramian [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    (observabilityGramian A C).IsSymm :=
  Matrix.isSymm_infiniteControllabilityGramian Aᵀ Cᵀ

/-- The continuous controllability Gramian is positive semidefinite. -/
theorem posSemidef_controllabilityGramian [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    (controllabilityGramian A B).PosSemidef :=
  Matrix.posSemidef_infiniteControllabilityGramian A B

/-- The continuous observability Gramian is positive semidefinite. -/
theorem posSemidef_observabilityGramian [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    (observabilityGramian A C).PosSemidef :=
  Matrix.posSemidef_infiniteControllabilityGramian Aᵀ Cᵀ

/-- **Controllability Lyapunov equation**: for Hurwitz-stable $A$,
$A W_c + W_c A^\top + B B^\top = 0$. -/
theorem controllabilityGramian_lyapunov [Fintype m] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) :
    A * controllabilityGramian A B + controllabilityGramian A B * Aᵀ + B * Bᵀ = 0 := by
  rw [controllabilityGramian_def, hA.mul_infiniteControllabilityGramian_add_mul_transpose B,
    neg_add_cancel]

/-- **Observability Lyapunov equation**: for Hurwitz-stable $A$,
$A^\top W_o + W_o A + C^\top C = 0$. -/
theorem observabilityGramian_lyapunov [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (C : Matrix p n ℝ) :
    Aᵀ * observabilityGramian A C + observabilityGramian A C * A + Cᵀ * C = 0 := by
  have h := hA.transpose.mul_infiniteControllabilityGramian_add_mul_transpose Cᵀ
  rw [Matrix.transpose_transpose, Matrix.transpose_transpose] at h
  rw [observabilityGramian_def, h, neg_add_cancel]

/-- **Uniqueness of the controllability Gramian**: for Hurwitz-stable $A$, any solution $W$ of
$A W + W A^\top + B B^\top = 0$ equals `controllabilityGramian A B`. -/
theorem controllabilityGramian_unique [Fintype m] {A W : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (hW : A * W + W * Aᵀ + B * Bᵀ = 0) :
    W = controllabilityGramian A B :=
  hA.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq (eq_neg_of_add_eq_zero_left hW)

/-- **Uniqueness of the observability Gramian**: for Hurwitz-stable $A$, any solution $W$ of
$A^\top W + W A + C^\top C = 0$ equals `observabilityGramian A C`. -/
theorem observabilityGramian_unique [Fintype p] {A W : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (C : Matrix p n ℝ) (hW : Aᵀ * W + W * A + Cᵀ * C = 0) :
    W = observabilityGramian A C := by
  have hW' : Aᵀ * W + W * (Aᵀ)ᵀ = -(Cᵀ * (Cᵀ)ᵀ) := by
    rw [Matrix.transpose_transpose, Matrix.transpose_transpose]
    exact eq_neg_of_add_eq_zero_left hW
  exact hA.transpose.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq hW'

/-- **Lyapunov trace duality**: for Hurwitz-stable $A$,
$\mathrm{trace}(C W_c C^\top) = \mathrm{trace}(B^\top W_o B)$. -/
theorem trace_mul_controllabilityGramian_eq_observabilityGramian [Fintype m] [Fintype p]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    (C * controllabilityGramian A B * Cᵀ).trace =
      (Bᵀ * observabilityGramian A C * B).trace := by
  set Wc := controllabilityGramian A B
  set Wo := observabilityGramian A C
  have hWc : A * Wc + Wc * Aᵀ = -(B * Bᵀ) :=
    eq_neg_of_add_eq_zero_left (controllabilityGramian_lyapunov hA B)
  have hWo : Cᵀ * C = -(Aᵀ * Wo + Wo * A) :=
    eq_neg_of_add_eq_zero_left (add_comm (Cᵀ * C) _ ▸ observabilityGramian_lyapunov hA C)
  calc
    (C * Wc * Cᵀ).trace = (Cᵀ * (C * Wc)).trace := Matrix.trace_mul_comm (C * Wc) Cᵀ
    _ = ((Cᵀ * C) * Wc).trace := by rw [Matrix.mul_assoc]
    _ = ((-(Aᵀ * Wo + Wo * A)) * Wc).trace := by rw [hWo]
    _ = -((Aᵀ * (Wo * Wc)).trace + (Wo * A * Wc).trace) := by
          simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.trace_neg, Matrix.trace_add,
            Matrix.mul_assoc]
    _ = -((Wo * Wc * Aᵀ).trace + (Wo * A * Wc).trace) := by
          rw [Matrix.trace_mul_comm Aᵀ (Wo * Wc)]
    _ = -(Wo * (Wc * Aᵀ + A * Wc)).trace := by
          simp only [Matrix.mul_add, Matrix.trace_add, Matrix.mul_assoc]
    _ = -(Wo * (-(B * Bᵀ))).trace := by rw [add_comm, hWc]
    _ = ((Wo * B) * Bᵀ).trace := by
          simp only [Matrix.mul_neg, Matrix.trace_neg, neg_neg, Matrix.mul_assoc]
    _ = (Bᵀ * Wo * B).trace := by
          rw [Matrix.trace_mul_comm (Wo * B) Bᵀ, Matrix.mul_assoc]

end LyapunovGramians

/-! ### 3. $\mathcal{H}_2$ Norm, Augmented Error System, and Plancherel–Lyapunov Identities -/

section PlancherelHelpers

private lemma fourier_toLp_ae_eq {f : ℝ → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ((Lp.fourierTransformₗᵢ ℝ ℂ (hf2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      𝓕 f := by
  let f₂ : Lp ℂ 2 (volume : Measure ℝ) := hf2.toLp f
  let g₂ : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ f₂
  have hfhat_cont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf1
  have hdiff_loc : LocallyIntegrable (fun ξ : ℝ ↦ (g₂ : ℝ → ℂ) ξ - 𝓕 f ξ) volume :=
    ((Lp.memLp g₂).locallyIntegrable one_le_two).sub hfhat_cont.locallyIntegrable
  have hdiff_ae : (fun ξ : ℝ ↦ (g₂ : ℝ → ℂ) ξ - 𝓕 f ξ) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun φ hφ_smooth hφ_cpt ↦ ?_
    have hψ_cpt : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφ_cpt.comp_left rfl
    have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ φ) := by fun_prop
    let ψ : SchwartzMap ℝ ℂ := hψ_cpt.toSchwartzMap hψ_smooth
    have hψ_apply : ∀ ξ : ℝ, ψ ξ = (φ ξ : ℂ) := fun ξ ↦ by
      simp [ψ, HasCompactSupport.toSchwartzMap_toFun]
    have hint_L2 : Integrable (fun ξ : ℝ ↦ φ ξ • (g₂ : ℝ → ℂ) ξ) volume :=
      ((Lp.memLp g₂).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
        hφ_smooth.continuous hφ_cpt
    have hint_fhat : Integrable (fun ξ : ℝ ↦ φ ξ • 𝓕 f ξ) volume :=
      (Continuous.smul hφ_smooth.continuous hfhat_cont).integrable_of_hasCompactSupport
        hφ_cpt.smul_right
    have hsub_eq : (∫ ξ : ℝ, φ ξ • ((g₂ : ℝ → ℂ) ξ - 𝓕 f ξ)) =
        (∫ ξ : ℝ, φ ξ • (g₂ : ℝ → ℂ) ξ) - ∫ ξ : ℝ, φ ξ • 𝓕 f ξ := by
      simp_rw [smul_sub]
      exact integral_sub hint_L2 hint_fhat
    rw [hsub_eq, sub_eq_zero]
    let fψ : SchwartzMap ℝ ℂ := 𝓕 ψ
    have hlhs : (∫ ξ : ℝ, φ ξ • (g₂ : ℝ → ℂ) ξ) = ∫ x : ℝ, (fψ : ℝ → ℂ) x * f x := by
      have h1 : (∫ ξ : ℝ, φ ξ • (g₂ : ℝ → ℂ) ξ) = Lp.toTemperedDistribution g₂ ψ := by
        rw [Lp.toTemperedDistribution_apply]
        refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
        simp [hψ_apply ξ, Complex.real_smul]
      have hdist_eq : (g₂ : 𝓢'(ℝ, ℂ)) = 𝓕 (f₂ : 𝓢'(ℝ, ℂ)) :=
        (Lp.fourier_toTemperedDistribution_eq f₂).symm
      have h2 : Lp.toTemperedDistribution g₂ ψ = Lp.toTemperedDistribution f₂ fψ :=
        congrArg (fun T : 𝓢'(ℝ, ℂ) ↦ T ψ) hdist_eq
      rw [h1, h2, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp] with x hx
      dsimp [f₂]; rw [hx]
    have hrhs : (∫ ξ : ℝ, φ ξ • 𝓕 f ξ) = ∫ x : ℝ, (fψ : ℝ → ℂ) x * f x := by
      have hflip := VectorFourier.integral_bilin_fourierIntegral_eq_flip
        (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner (ψ.integrable (μ := volume)) hf1
      have hsymm : (innerₗ ℝ).flip = innerₗ ℝ := LinearMap.ext₂ fun x y ↦ by simp
      rw [hsymm] at hflip
      calc (∫ ξ : ℝ, φ ξ • 𝓕 f ξ)
          = ∫ ξ : ℝ, ψ ξ * 𝓕 f ξ := by
            refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
            simp [hψ_apply ξ, Complex.real_smul]
        _ = ∫ x : ℝ, 𝓕 (ψ : ℝ → ℂ) x * f x := hflip.symm
        _ = ∫ x : ℝ, (fψ : ℝ → ℂ) x * f x := by
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp [fψ]; rw [SchwartzMap.fourier_coe]
    rw [hlhs, hrhs]
  filter_upwards [hdiff_ae] with ξ hξ
  exact sub_eq_zero.mp hξ

private lemma plancherel_norm_sq {f : ℝ → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    Integrable (fun ξ : ℝ ↦ ‖𝓕 f ξ‖ ^ 2) volume ∧
      (∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2) = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  let f₂ : Lp ℂ 2 (volume : Measure ℝ) := hf2.toLp f
  let g₂ : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ f₂
  have hae : (g₂ : ℝ → ℂ) =ᵐ[volume] 𝓕 f := fourier_toLp_ae_eq hf1 hf2
  have hfhat_mem : MemLp (𝓕 f) 2 volume := (Lp.memLp g₂).ae_eq hae
  have hfhat_int : Integrable (fun ξ : ℝ ↦ ‖𝓕 f ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hfhat_mem.aestronglyMeasurable).mp hfhat_mem
  have hnorm_sq : ∀ g : Lp ℂ 2 (volume : Measure ℝ), ‖g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := fun g ↦ by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
    change Complex.reCLM (∫ x : ℝ, ⟪(g : ℝ → ℂ) x, (g : ℝ → ℂ) x⟫) = _
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [← Complex.ofReal_pow]
  have heq_norm : ‖g₂‖ ^ 2 = ‖f₂‖ ^ 2 := by rw [(Lp.fourierTransformₗᵢ ℝ ℂ).norm_map f₂]
  rw [hnorm_sq g₂, hnorm_sq f₂] at heq_norm
  have hlhs : (∫ ξ : ℝ, ‖(g₂ : ℝ → ℂ) ξ‖ ^ 2) = ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ξ hξ
    rw [hξ]
  have hrhs : (∫ x : ℝ, ‖(f₂ : ℝ → ℂ) x‖ ^ 2) = ∫ x : ℝ, ‖f x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with x hx
    rw [hx]
  rw [hlhs, hrhs] at heq_norm
  exact ⟨hfhat_int, heq_norm⟩

private lemma memLp_two_of_integrable_of_bound {g : ℝ → ℂ} (hg : Integrable g volume) {K : ℝ}
    (hbound : ∀ x : ℝ, ‖g x‖ ≤ K) : MemLp g 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable]
  refine (hg.norm.const_mul K).mono'
    (hg.aestronglyMeasurable.norm.aemeasurable.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha,
      MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_sum_sum {α ι₁ ι₂ : Type*} [MeasurableSpace α] [Fintype ι₁] [Fintype ι₂]
    {μ : Measure α} {f : ι₁ → ι₂ → α → ℝ} (hf : ∀ i j, Integrable (f i j) μ) :
    (∫ x, ∑ i : ι₁, ∑ j : ι₂, f i j x ∂μ) = ∑ i : ι₁, ∑ j : ι₂, ∫ x, f i j x ∂μ := by
  rw [integral_finset_sum_real Finset.univ
    fun i _ ↦ integrable_finset_sum_real Finset.univ fun j _ ↦ hf i j]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_finset_sum_real Finset.univ fun j _ ↦ hf i j

open scoped Matrix.Norms.L2Operator in
private lemma continuous_exp_smul_real {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

open scoped Matrix.Norms.L2Operator in
private lemma fourier_causal_matrix_entry {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (b c : n → ℝ) :
    let h : ℝ → ℂ := fun t ↦
      if 0 ≤ t then Complex.ofReal (dotProduct c (NormedSpace.exp (t • A) *ᵥ b)) else 0
    Integrable h volume ∧ MemLp h 2 volume ∧
      ∀ ξ : ℝ, 𝓕 h ξ =
        dotProduct (Complex.ofReal ∘ c)
          ((((2 * Real.pi * ξ : ℝ) * Complex.I) • (1 : Matrix n n ℂ) -
            A.map Complex.ofReal)⁻¹ *ᵥ (Complex.ofReal ∘ b)) := by
  intro h
  obtain ⟨K₀, α, hK₀, hα, hdec⟩ := hA.exists_l2_opNorm_exp_smul_le
  let Lb : ℝ := ∑ k : n, |b k|
  let Lc : ℝ := ∑ k : n, |c k|
  have hLb_nn : 0 ≤ Lb := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hLc_nn : 0 ≤ Lc := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hexp_vec_bound :
      ∀ {t : ℝ}, 0 ≤ t → ‖NormedSpace.exp (t • A) *ᵥ b‖ ≤ (K₀ * Lb) * Real.exp (-α * t) := by
    intro t ht
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro r
    rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    calc |∑ k : n, NormedSpace.exp (t • A) r k * b k|
        ≤ ∑ k : n, |NormedSpace.exp (t • A) r k * b k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : n, |NormedSpace.exp (t • A) r k| * |b k| :=
          Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
      _ ≤ ∑ k : n, (K₀ * Real.exp (-α * t)) * |b k| := Finset.sum_le_sum fun k _ ↦ by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          simpa [Real.norm_eq_abs] using
            (Matrix.norm_apply_le_l2_opNorm (NormedSpace.exp (t • A)) r k).trans (hdec t ht)
      _ = (K₀ * Lb) * Real.exp (-α * t) := by
          rw [← Finset.mul_sum]; dsimp [Lb]; ring
  let M : ℝ := Lc * (K₀ * Lb)
  have hM_nn : 0 ≤ M := by positivity
  have hh_decay : ∀ {t : ℝ}, 0 ≤ t → ‖h t‖ ≤ M * Real.exp (-α * t) := by
    intro t ht
    simp only [h, ht, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
    calc |dotProduct c (NormedSpace.exp (t • A) *ᵥ b)|
        ≤ ∑ k : n, |c k * (NormedSpace.exp (t • A) *ᵥ b) k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : n, |c k| * ‖NormedSpace.exp (t • A) *ᵥ b‖ := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]
          have hk : |(NormedSpace.exp (t • A) *ᵥ b) k| ≤ ‖NormedSpace.exp (t • A) *ᵥ b‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (NormedSpace.exp (t • A) *ᵥ b) k
          exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)
      _ = Lc * ‖NormedSpace.exp (t • A) *ᵥ b‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ Lc * ((K₀ * Lb) * Real.exp (-α * t)) :=
          mul_le_mul_of_nonneg_left (hexp_vec_bound ht) hLc_nn
      _ = M * Real.exp (-α * t) := by dsimp [M]; ring
  have hexp_vec_cont : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) *ᵥ b :=
    (continuous_exp_smul_real A).matrix_mulVec continuous_const
  have hh_cont_inner : Continuous fun t : ℝ ↦
      Complex.ofReal (dotProduct c (NormedSpace.exp (t • A) *ᵥ b)) :=
    Complex.continuous_ofReal.comp (Continuous.dotProduct continuous_const hexp_vec_cont)
  have hh_meas : AEStronglyMeasurable h volume := by
    have hind : h = Set.indicator (Set.Ici 0)
        (fun t ↦ Complex.ofReal (dotProduct c (NormedSpace.exp (t • A) *ᵥ b))) := by
      ext t; by_cases ht : 0 ≤ t <;> simp [h, ht]
    rw [hind]
    exact (hh_cont_inner.measurable.indicator measurableSet_Ici).aestronglyMeasurable
  have hh_int : Integrable h volume := by
    have hdom_Ioi : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-α * t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul M
    have hdom : Integrable (Set.indicator (Set.Ioi (0 : ℝ))
        (fun t : ℝ ↦ M * Real.exp (-α * t))) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hdom_Ioi
    refine hdom.mono' hh_meas ?_
    filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬ t ≠ 0} = 0)] with t ht0
    rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · simp [h, not_le.mpr hneg, not_lt.mpr hneg.le]
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hpos)]
      exact hh_decay hpos.le
  have hh_L2 : MemLp h 2 volume :=
    memLp_two_of_integrable_of_bound hh_int fun t ↦ by
      by_cases ht : 0 ≤ t
      · exact (hh_decay ht).trans
          (mul_le_of_le_one_right hM_nn (Real.exp_le_one_iff.mpr (by nlinarith)))
      · simp [h, ht, hM_nn]
  refine ⟨hh_int, hh_L2, fun ξ ↦ ?_⟩
  set z : ℂ := ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
  set Aℂ : Matrix n n ℂ := A.map Complex.ofReal
  set bℂ : n → ℂ := Complex.ofReal ∘ b
  set cℂ : n → ℂ := Complex.ofReal ∘ c
  let w : ℝ → n → ℂ := fun t ↦
    Complex.exp (-(z * t)) • (Complex.ofReal ∘ (NormedSpace.exp (t • A) *ᵥ b))
  have hnorm_cexp : ∀ t : ℝ, ‖Complex.exp (-(z * t))‖ = 1 := fun t ↦ by
    rw [Complex.norm_exp]
    have hre : (-(z * (t : ℂ))).re = 0 := by simp [z, Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero]
  have hw_norm : ∀ {t : ℝ}, 0 ≤ t → ‖w t‖ ≤ (K₀ * Lb) * Real.exp (-α * t) := fun {t} ht ↦ by
    rw [norm_smul, hnorm_cexp t, one_mul]
    have hpi : ‖(Complex.ofReal ∘ (NormedSpace.exp (t • A) *ᵥ b) : n → ℂ)‖ =
        ‖NormedSpace.exp (t • A) *ᵥ b‖ := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_)
        ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_)
      · simpa using norm_le_pi_norm (NormedSpace.exp (t • A) *ᵥ b) i
      · simpa using norm_le_pi_norm (Complex.ofReal ∘ (NormedSpace.exp (t • A) *ᵥ b)) i
    rw [hpi]
    exact hexp_vec_bound ht
  have hw_tendsto : Tendsto w atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ (K₀ * Lb) * Real.exp (-α * t)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hw_norm ht
    · have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul (K₀ * Lb)
  have hw_int : IntegrableOn w (Set.Ioi 0) volume := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (K₀ * Lb) * Real.exp (-α * t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul (K₀ * Lb)
    have hw_cont : Continuous w :=
      Continuous.smul
        (Complex.continuous_exp.comp
          (continuous_neg.comp (continuous_const.mul Complex.continuous_ofReal)))
        (continuous_pi fun i ↦ Complex.continuous_ofReal.comp ((continuous_apply i).comp
          hexp_vec_cont))
    refine hdom.mono' hw_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hw_norm (le_of_lt ht)
  let Mz : Matrix n n ℂ := z • (1 : Matrix n n ℂ) - Aℂ
  let L_Mz : (n → ℂ) →L[ℝ] (n → ℂ) :=
    (Mz.mulVecLin.restrictScalars ℝ).toContinuousLinearMap
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (-(L_Mz (w t))) t := fun t ↦ by
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(z * s)))
        (-z * Complex.exp (-(z * t))) t := by
      have hd_arg : HasDerivAt (fun ζ : ℂ ↦ -(z * ζ)) (-z) (t : ℂ) :=
        (((hasDerivAt_id (t : ℂ)).const_mul z).neg).congr_deriv (by ring)
      simpa [mul_comm] using ((Complex.hasDerivAt_exp _).comp (t : ℂ) hd_arg).comp_ofReal
    have hd_real : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) *ᵥ b)
        (A *ᵥ (NormedSpace.exp (t • A) *ᵥ b)) t := by
      let L : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
        { toFun := fun M ↦ M *ᵥ b
          map_add' := fun M N ↦ Matrix.add_mulVec M N b
          map_smul' := fun r M ↦ Matrix.smul_mulVec r M b
          cont := continuous_id.matrix_mulVec continuous_const }
      have hAexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
          (A * NormedSpace.exp (t • A)) t := by
        let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
        exact hasDerivAt_exp_smul_const' A t
      refine (L.hasFDerivAt.comp_hasDerivAt t hAexp).congr_deriv ?_
      simp [L, Matrix.mulVec_mulVec]
    let CL_ofReal : (n → ℝ) →L[ℝ] (n → ℂ) :=
      ({ toFun := fun x ↦ Complex.ofReal ∘ x
         map_add' := fun x y ↦ by ext i; simp
         map_smul' := fun r x ↦ by ext i; simp [Complex.real_smul] } :
        (n → ℝ) →ₗ[ℝ] (n → ℂ)).toContinuousLinearMap
    have hd_vec : HasDerivAt
        (fun s : ℝ ↦ (Complex.ofReal ∘ (NormedSpace.exp (s • A) *ᵥ b) : n → ℂ))
        (Aℂ *ᵥ (Complex.ofReal ∘ (NormedSpace.exp (t • A) *ᵥ b))) t := by
      refine (CL_ofReal.hasFDerivAt.comp_hasDerivAt t hd_real).congr_deriv ?_
      ext i
      change Complex.ofReal ((A *ᵥ (NormedSpace.exp (t • A) *ᵥ b)) i) =
        (Aℂ *ᵥ (Complex.ofReal ∘ (NormedSpace.exp (t • A) *ᵥ b))) i
      simp [Aℂ, Matrix.mulVec, dotProduct]
    refine (hd_exp.smul hd_vec).congr_deriv ?_
    ext i
    simp [L_Mz, Mz, w]
    ring
  have hint_deriv : IntegrableOn (fun t : ℝ ↦ -(L_Mz (w t))) (Set.Ioi 0) volume :=
    (-L_Mz).integrable_comp hw_int
  have hioi := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hw_deriv t) hint_deriv hw_tendsto
  have hw0 : w 0 = bℂ := by ext i; simp [w, bℂ]
  have hioi' : ∫ x in Set.Ioi (0 : ℝ), (-L_Mz) (w x) = -bℂ := by
    simpa [hw0] using hioi
  rw [(-L_Mz).integral_comp_comm hw_int, neg_apply] at hioi'
  have hMz_eq : Mz *ᵥ (∫ t in Set.Ioi (0 : ℝ), w t) = bℂ := neg_inj.mp hioi'
  have hz_re : 0 ≤ z.re := by simp [z, Complex.mul_re]
  have hMz_unit : IsUnit Mz := isUnit_sub_of_isHurwitzStable hA hz_re
  have hdet_u : IsUnit Mz.det := (Matrix.isUnit_iff_isUnit_det Mz).mp hMz_unit
  have hint_w_eq : (∫ t in Set.Ioi (0 : ℝ), w t) = Mz⁻¹ *ᵥ bℂ := by
    rw [← hMz_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Mz hdet_u, Matrix.one_mulVec]
  let φc : (n → ℂ) →L[ℝ] ℂ :=
    ({ toFun := fun x ↦ dotProduct cℂ x
       map_add' := fun x y ↦ dotProduct_add cℂ x y
       map_smul' := fun r x ↦ by
         simp [dotProduct_smul, Complex.real_smul] } : (n → ℂ) →ₗ[ℝ] ℂ).toContinuousLinearMap
  have hf_eq : 𝓕 h ξ = ∫ t in Set.Ioi (0 : ℝ), φc (w t) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hind_eq :
        (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • h v) =
          Set.indicator (Set.Ici (0 : ℝ)) (fun t ↦ φc (w t)) := by
      ext t
      by_cases ht : 0 ≤ t
      · rw [Set.indicator_of_mem ht]
        change Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) • h t = dotProduct cℂ (w t)
        simp only [h, ht, ↓reduceIte, w, dotProduct_smul, smul_eq_mul]
        have harg : (↑(-2 * Real.pi * t * ξ) : ℂ) * Complex.I = -(z * t) := by
          dsimp [z]; push_cast; ring
        have hdot_real : Complex.ofReal (dotProduct c (NormedSpace.exp (t • A) *ᵥ b)) =
            dotProduct cℂ (Complex.ofReal ∘ (NormedSpace.exp (t • A) *ᵥ b)) := by
          simp [cℂ, dotProduct]
        rw [harg, hdot_real]
      · rw [Set.indicator_of_notMem ht]
        simp [h, ht]
    rw [hind_eq, integral_indicator measurableSet_Ici,
      Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  rw [hf_eq, φc.integral_comp_comm hw_int, hint_w_eq]
  rfl

open scoped Matrix.Norms.L2Operator in
private lemma integral_Ici_trace_impulse {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    (∑ i : p, ∑ j : m,
      ∫ t : ℝ, ‖if 0 ≤ t then
        Complex.ofReal (dotProduct (fun k ↦ C i k) (NormedSpace.exp (t • A) *ᵥ (fun k ↦ B k j)))
      else 0‖ ^ 2) =
      (C * controllabilityGramian A B * Cᵀ).trace := by
  have hsingle : ∀ (i : p) (j : m),
      (∫ t : ℝ, ‖if 0 ≤ t then
        Complex.ofReal (dotProduct (fun k ↦ C i k) (NormedSpace.exp (t • A) *ᵥ (fun k ↦ B k j)))
      else 0‖ ^ 2) =
      ∫ t in Set.Ici (0 : ℝ), ((C * NormedSpace.exp (t • A) * B) i j) ^ 2 := by
    intro i j
    have hind : (fun t : ℝ ↦ ‖if 0 ≤ t then
        Complex.ofReal (dotProduct (fun k ↦ C i k) (NormedSpace.exp (t • A) *ᵥ (fun k ↦ B k j)))
      else 0‖ ^ 2) =
        Set.indicator (Set.Ici (0 : ℝ)) (fun t ↦ ((C * NormedSpace.exp (t • A) * B) i j) ^ 2) := by
      ext t
      by_cases ht : 0 ≤ t
      · rw [Set.indicator_of_mem ht]
        have hentry : dotProduct (fun k ↦ C i k) (NormedSpace.exp (t • A) *ᵥ (fun k ↦ B k j)) =
            (C * NormedSpace.exp (t • A) * B) i j := by
          simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          ring
        simp [ht, hentry]
      · rw [Set.indicator_of_notMem ht]
        simp [ht]
    rw [hind, integral_indicator measurableSet_Ici]
  simp_rw [hsingle]
  have hint_mat := hA.integrableOn_exp_smul_mul_exp_smul_transpose (B * Bᵀ)
  let φ : Matrix n n ℝ →L[ℝ] ℝ :=
    ({ toFun := fun X ↦ (C * X * Cᵀ).trace
       map_add' := fun X Y ↦ by
         simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
       map_smul' := fun r X ↦ by
         simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply] } :
      Matrix n n ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hpoint : ∀ t : ℝ,
      (∑ i : p, ∑ j : m, ((C * NormedSpace.exp (t • A) * B) i j) ^ 2) =
        φ (NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ)) := fun t ↦ by
    let M : Matrix p m ℝ := C * NormedSpace.exp (t • A) * B
    have hMMT :
        M * Mᵀ = C * (NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ)) * Cᵀ := by
      dsimp [M]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.exp_transpose,
        Matrix.transpose_smul]
      simp only [Matrix.mul_assoc]
    change ∑ i : p, ∑ j : m, (M i j) ^ 2 = (C * _ * Cᵀ).trace
    rw [← hMMT, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.diag_apply, Matrix.mul_apply, sq]
  have hint_entry : ∀ (i : p) (j : m),
      IntegrableOn (fun t : ℝ ↦ ((C * NormedSpace.exp (t • A) * B) i j) ^ 2)
        (Set.Ici (0 : ℝ)) volume := by
    intro i j
    have hφ_int : IntegrableOn
        (fun t : ℝ ↦ φ (NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ)))
        (Set.Ici (0 : ℝ)) volume := φ.integrable_comp hint_mat
    have hcont : Continuous fun t : ℝ ↦ ((C * NormedSpace.exp (t • A) * B) i j) ^ 2 := by
      have hm : Continuous fun t : ℝ ↦ C * NormedSpace.exp (t • A) * B :=
        (continuous_const.matrix_mul (continuous_exp_smul_real A)).matrix_mul continuous_const
      exact ((continuous_apply j).comp ((continuous_apply i).comp hm)).pow 2
    refine hφ_int.mono' hcont.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (sq_nonneg _), ← hpoint t]
    have hinner : ((C * NormedSpace.exp (t • A) * B) i j) ^ 2 ≤
        ∑ j' : m, ((C * NormedSpace.exp (t • A) * B) i j') ^ 2 :=
      Finset.single_le_sum (fun j' _ ↦ sq_nonneg _) (Finset.mem_univ j)
    exact hinner.trans (Finset.single_le_sum
      (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg _) (Finset.mem_univ i))
  rw [← integral_sum_sum hint_entry]
  have hcongr : (∫ t in Set.Ici (0 : ℝ),
        ∑ i : p, ∑ j : m, ((C * NormedSpace.exp (t • A) * B) i j) ^ 2) =
      ∫ t in Set.Ici (0 : ℝ),
        φ (NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ)) :=
    setIntegral_congr_fun measurableSet_Ici fun t _ ↦ hpoint t
  rw [hcongr, φ.integral_comp_comm hint_mat]
  rfl

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum {p m : Type*} [Fintype p] [Fintype m]
    (M : Matrix p m ℂ) :
    ‖M‖ ^ 2 = ∑ i : p, ∑ j : m, ‖M i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Complex.normSq_eq_norm_sq]

open scoped Matrix.Norms.Frobenius in
private lemma trace_conjTranspose_mul_re_eq_norm_sq {p m : Type*} [Fintype p] [Fintype m]
    (M : Matrix p m ℂ) :
    (Mᴴ * M).trace.re = ‖M‖ ^ 2 := by
  have h := congrArg Complex.re (Matrix.frobenius_inner_eq_trace_conjTranspose_mul M M)
  rw [inner_self_eq_norm_sq_to_K] at h
  simpa [sq] using h.symm

private lemma pencilTransfer_fromBlocks {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (A : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix p n ℂ)
    (A_r : Matrix r r ℂ) (B_r : Matrix r m ℂ) (C_r : Matrix p r ℂ)
    {s : ℂ} (hA : IsUnit (s • 1 - A)) (hA_r : IsUnit (s • 1 - A_r)) :
    Matrix.pencilTransfer 1 (Matrix.fromBlocks A 0 0 A_r)
      (Matrix.fromRows B B_r) (Matrix.fromCols C (-C_r)) s =
      Matrix.pencilTransfer 1 A B C s - Matrix.pencilTransfer 1 A_r B_r C_r s := by
  have hsub : s • (1 : Matrix (n ⊕ r) (n ⊕ r) ℂ) - Matrix.fromBlocks A 0 0 A_r =
      Matrix.fromBlocks (s • 1 - A) 0 0 (s • 1 - A_r) := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have hinv : (Matrix.fromBlocks (s • 1 - A) 0 0 (s • 1 - A_r))⁻¹ =
      Matrix.fromBlocks (s • 1 - A)⁻¹ 0 0 (s • 1 - A_r)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA),
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA_r),
      Matrix.fromBlocks_one]
  rw [Matrix.pencilTransfer_def, Matrix.pencilTransfer_def, Matrix.pencilTransfer_def, hsub, hinv,
    Matrix.fromCols_mul_fromBlocks]
  simp only [Matrix.mul_zero, add_zero, zero_add]
  rw [Matrix.fromCols_mul_fromRows, Matrix.neg_mul, Matrix.neg_mul, ← sub_eq_add_neg]

end PlancherelHelpers

section H2NormAndPlancherel

variable {n r m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]

open scoped Matrix.Norms.Frobenius in
/-- Squared $\mathcal{H}_2$ norm of the strictly proper transfer matrix
$s \mapsto C(sI - A)^{-1} B$:
$$\|C(sI - A)^{-1} B\|_{\mathcal{H}_2}^2
  = \frac{1}{2\pi} \int_{-\infty}^{\infty} \|C(i\omega I - A)^{-1} B\|_F^2 \, d\omega.$$ -/
noncomputable def h2NormSq (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ ω : ℝ,
      ‖Matrix.pencilTransfer 1 (A.map Complex.ofReal) (B.map Complex.ofReal)
        (C.map Complex.ofReal) (ω * Complex.I)‖ ^ 2

open scoped Matrix.Norms.Frobenius in
/-- Definitional expansion of `h2NormSq`. -/
theorem h2NormSq_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    h2NormSq A B C =
      (2 * Real.pi)⁻¹ *
        ∫ ω : ℝ,
          ‖Matrix.pencilTransfer 1 (A.map Complex.ofReal) (B.map Complex.ofReal)
            (C.map Complex.ofReal) (ω * Complex.I)‖ ^ 2 :=
  rfl

/-- Squared $\mathcal{H}_2$ model-reduction error norm for $D_r = D$:
$$\|\Xi_G - \Xi_{G_r}\|_{\mathcal{H}_2}^2
  = \frac{1}{2\pi} \int_{-\infty}^{\infty}
    \mathrm{Re}\,\mathrm{trace}\!\left(
      (\Xi_G(i\omega) - \Xi_{G_r}(i\omega))^* (\Xi_G(i\omega) - \Xi_{G_r}(i\omega))\right)
    \, d\omega.$$ -/
noncomputable def h2ErrorNormSq [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (A_r : Matrix r r ℝ) (B_r : Matrix r m ℝ) (C_r : Matrix p r ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ ω : ℝ,
      ((quantumTransfer (A.map Complex.ofReal) (B.map Complex.ofReal)
          (C.map Complex.ofReal) (D.map Complex.ofReal) (ω * Complex.I) -
        quantumTransfer (A_r.map Complex.ofReal) (B_r.map Complex.ofReal)
          (C_r.map Complex.ofReal) (D.map Complex.ofReal) (ω * Complex.I))ᴴ *
       (quantumTransfer (A.map Complex.ofReal) (B.map Complex.ofReal)
          (C.map Complex.ofReal) (D.map Complex.ofReal) (ω * Complex.I) -
        quantumTransfer (A_r.map Complex.ofReal) (B_r.map Complex.ofReal)
          (C_r.map Complex.ofReal) (D.map Complex.ofReal) (ω * Complex.I))).trace.re

/-- Definitional expansion of `h2ErrorNormSq`. -/
theorem h2ErrorNormSq_def [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (A_r : Matrix r r ℝ) (B_r : Matrix r m ℝ) (C_r : Matrix p r ℝ) :
    h2ErrorNormSq A B C D A_r B_r C_r =
      (2 * Real.pi)⁻¹ *
        ∫ ω : ℝ,
          ((quantumTransfer (A.map Complex.ofReal) (B.map Complex.ofReal)
              (C.map Complex.ofReal) (D.map Complex.ofReal) (ω * Complex.I) -
            quantumTransfer (A_r.map Complex.ofReal) (B_r.map Complex.ofReal)
              (C_r.map Complex.ofReal) (D.map Complex.ofReal) (ω * Complex.I))ᴴ *
           (quantumTransfer (A.map Complex.ofReal) (B.map Complex.ofReal)
              (C.map Complex.ofReal) (D.map Complex.ofReal) (ω * Complex.I) -
            quantumTransfer (A_r.map Complex.ofReal) (B_r.map Complex.ofReal)
              (C_r.map Complex.ofReal) (D.map Complex.ofReal) (ω * Complex.I))).trace.re :=
  rfl

open scoped Matrix.Norms.Frobenius in
/-- Rewrites `h2ErrorNormSq` via feedthrough cancellation and the Frobenius norm identity
$\mathrm{Re}\,\mathrm{trace}(M^* M) = \|M\|_F^2$. -/
theorem h2ErrorNormSq_eq_integral_norm_sq [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (A_r : Matrix r r ℝ) (B_r : Matrix r m ℝ) (C_r : Matrix p r ℝ) :
    h2ErrorNormSq A B C D A_r B_r C_r =
      (2 * Real.pi)⁻¹ *
        ∫ ω : ℝ,
          ‖Matrix.pencilTransfer 1 (A.map Complex.ofReal) (B.map Complex.ofReal)
              (C.map Complex.ofReal) (ω * Complex.I) -
            Matrix.pencilTransfer 1 (A_r.map Complex.ofReal) (B_r.map Complex.ofReal)
              (C_r.map Complex.ofReal) (ω * Complex.I)‖ ^ 2 := by
  rw [h2ErrorNormSq_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [quantumTransfer_sub_eq_pencilTransfer, trace_conjTranspose_mul_re_eq_norm_sq]

/-- Nonnegativity of `h2NormSq`. -/
theorem h2NormSq_nonneg (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    0 ≤ h2NormSq A B C := by
  open scoped Matrix.Norms.Frobenius in
  exact mul_nonneg (inv_nonneg.mpr (by positivity)) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Nonnegativity of `h2ErrorNormSq`. -/
theorem h2ErrorNormSq_nonneg [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (A_r : Matrix r r ℝ) (B_r : Matrix r m ℝ) (C_r : Matrix p r ℝ) :
    0 ≤ h2ErrorNormSq A B C D A_r B_r C_r := by
  open scoped Matrix.Norms.Frobenius in
  rw [h2ErrorNormSq_eq_integral_norm_sq]
  exact mul_nonneg (inv_nonneg.mpr (by positivity)) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- A block-diagonal state matrix `Matrix.fromBlocks A 0 0 A_r` is Hurwitz stable whenever both
$A$ and $A_r$ are Hurwitz stable. -/
theorem isHurwitzStable_fromBlocks [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {A_r : Matrix r r ℝ}
    (hA : A.IsHurwitzStable) (hA_r : A_r.IsHurwitzStable) :
    (Matrix.fromBlocks A 0 0 A_r).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hroot
  have hmap : (Matrix.fromBlocks A 0 0 A_r).map (algebraMap ℝ ℂ) =
      Matrix.fromBlocks (A.map (algebraMap ℝ ℂ)) 0 0 (A_r.map (algebraMap ℝ ℂ)) := by
    rw [Matrix.fromBlocks_map]; simp
  have heval : ((Matrix.fromBlocks A 0 0 A_r).map (algebraMap ℝ ℂ)).charpoly.eval z = 0 := by
    rwa [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map] at hroot
  rw [Matrix.eval_charpoly, hmap] at heval
  have hblock : Matrix.scalar (n ⊕ r) z -
      Matrix.fromBlocks (A.map (algebraMap ℝ ℂ)) 0 0 (A_r.map (algebraMap ℝ ℂ)) =
      Matrix.fromBlocks (Matrix.scalar n z - A.map (algebraMap ℝ ℂ)) 0 0
        (Matrix.scalar r z - A_r.map (algebraMap ℝ ℂ)) := by
    ext (i | i) (j | j) <;> simp [Matrix.scalar, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
  rw [hblock, Matrix.det_fromBlocks_zero₁₂, mul_eq_zero,
    ← Matrix.eval_charpoly, ← Matrix.eval_charpoly] at heval
  rcases heval with h1 | h2
  · have h1' : Polynomial.aeval z A.charpoly = 0 := by
      rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map]
      exact h1
    exact Matrix.isHurwitzStable_iff.mp hA z h1'
  · have h2' : Polynomial.aeval z A_r.charpoly = 0 := by
      rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map]
      exact h2
    exact Matrix.isHurwitzStable_iff.mp hA_r z h2'

/-- **Augmented error-system $\mathcal{H}_2$ equivalence**: when $A$ and $A_r$ are Hurwitz
stable, `h2ErrorNormSq A B C D A_r B_r C_r` equals `h2NormSq` of the augmented block system
$(\mathrm{diag}(A, A_r), [B^\top, B_r^\top]^\top, [C, -C_r])$. -/
theorem h2ErrorNormSq_eq_h2NormSq [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) {A_r : Matrix r r ℝ} (hA_r : A_r.IsHurwitzStable)
    (B_r : Matrix r m ℝ) (C_r : Matrix p r ℝ) :
    h2ErrorNormSq A B C D A_r B_r C_r =
      h2NormSq (Matrix.fromBlocks A 0 0 A_r) (Matrix.fromRows B B_r)
        (Matrix.fromCols C (-C_r)) := by
  open scoped Matrix.Norms.Frobenius in
  rw [h2ErrorNormSq_eq_integral_norm_sq, h2NormSq_def]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hre : 0 ≤ (ω * Complex.I).re := by simp [Complex.mul_re]
  have huA := isUnit_sub_of_isHurwitzStable hA hre
  have huAr := isUnit_sub_of_isHurwitzStable hA_r hre
  have hAmap : (Matrix.fromBlocks A 0 0 A_r).map Complex.ofReal =
      Matrix.fromBlocks (A.map Complex.ofReal) 0 0 (A_r.map Complex.ofReal) := by
    rw [Matrix.fromBlocks_map]; simp
  have hBmap : (Matrix.fromRows B B_r).map Complex.ofReal =
      Matrix.fromRows (B.map Complex.ofReal) (B_r.map Complex.ofReal) :=
    Matrix.fromRows_map B B_r Complex.ofReal
  have hCmap : (Matrix.fromCols C (-C_r)).map Complex.ofReal =
      Matrix.fromCols (C.map Complex.ofReal) (-(C_r.map Complex.ofReal)) := by
    rw [Matrix.fromCols_map]; congr 1; ext i j; simp
  rw [hAmap, hBmap, hCmap, pencilTransfer_fromBlocks _ _ _ _ _ _ huA huAr]

/-- **Plancherel–Lyapunov $\mathcal{H}_2$ norm theorem (controllability Gramian form)**: for
Hurwitz-stable $A$,
$$\|C(sI - A)^{-1} B\|_{\mathcal{H}_2}^2 = \mathrm{trace}(C W_c C^\top).$$ -/
theorem h2NormSq_eq_trace_controllabilityGramian {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    h2NormSq A B C = (C * controllabilityGramian A B * Cᵀ).trace := by
  let g : ℝ → ℝ := fun ω ↦
    open scoped Matrix.Norms.Frobenius in
    ‖Matrix.pencilTransfer 1 (A.map Complex.ofReal) (B.map Complex.ofReal)
      (C.map Complex.ofReal) (ω * Complex.I)‖ ^ 2
  have hscale : (2 * Real.pi)⁻¹ * ∫ ω : ℝ, g ω = ∫ ξ : ℝ, g ((2 * Real.pi) * ξ) := by
    have hcomp := Measure.integral_comp_mul_left g (2 * Real.pi)
    have hpos : 0 < 2 * Real.pi := by positivity
    rw [abs_of_pos (inv_pos.mpr hpos), smul_eq_mul] at hcomp
    exact hcomp.symm
  have hh : ∀ (i : p) (j : m),
      let hij : ℝ → ℂ := fun t ↦ if 0 ≤ t then
        Complex.ofReal (dotProduct (fun k ↦ C i k) (NormedSpace.exp (t • A) *ᵥ (fun k ↦ B k j)))
      else 0
      Integrable (fun ξ : ℝ ↦ ‖𝓕 hij ξ‖ ^ 2) volume ∧
      (∫ ξ : ℝ, ‖𝓕 hij ξ‖ ^ 2) = ∫ t : ℝ, ‖hij t‖ ^ 2 ∧
      ∀ ξ : ℝ, ‖𝓕 hij ξ‖ ^ 2 =
        ‖Matrix.pencilTransfer 1 (A.map Complex.ofReal) (B.map Complex.ofReal)
          (C.map Complex.ofReal) (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) i j‖ ^ 2 := by
    intro i j hij
    obtain ⟨h1, h2, hfour⟩ := fourier_causal_matrix_entry hA (fun k ↦ B k j) (fun k ↦ C i k)
    obtain ⟨hint_f, hplanch⟩ := plancherel_norm_sq h1 h2
    refine ⟨hint_f, hplanch, fun ξ ↦ ?_⟩
    rw [hfour ξ]
    congr 2
    simp only [Matrix.pencilTransfer_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Function.comp_apply, Matrix.map_apply]
    ring
  have hfreq : (∫ ξ : ℝ, g ((2 * Real.pi) * ξ)) =
      ∑ i : p, ∑ j : m,
        ∫ t : ℝ, ‖if 0 ≤ t then
          Complex.ofReal (dotProduct (fun k ↦ C i k) (NormedSpace.exp (t • A) *ᵥ (fun k ↦ B k j)))
        else 0‖ ^ 2 := by
    have hpt : ∀ ξ : ℝ, g ((2 * Real.pi) * ξ) =
        ∑ i : p, ∑ j : m, ‖𝓕 (fun t : ℝ ↦ if 0 ≤ t then
          Complex.ofReal (dotProduct (fun k ↦ C i k) (NormedSpace.exp (t • A) *ᵥ (fun k ↦ B k j)))
        else 0) ξ‖ ^ 2 := fun ξ ↦ by
      dsimp [g]
      have harg : (((2 * Real.pi) * ξ : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I := by
        push_cast; rfl
      rw [harg, frobenius_norm_sq_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact ((hh i j).2.2 ξ).symm
    simp_rw [hpt]
    rw [integral_sum_sum fun i j ↦ (hh i j).1]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact (hh i j).2.1
  change (2 * Real.pi)⁻¹ * ∫ ω : ℝ, g ω = _
  rw [hscale, hfreq, integral_Ici_trace_impulse hA B C]

/-- **Plancherel–Lyapunov $\mathcal{H}_2$ norm theorem (observability Gramian form)**: for
Hurwitz-stable $A$,
$$\|C(sI - A)^{-1} B\|_{\mathcal{H}_2}^2 = \mathrm{trace}(B^\top W_o B).$$ -/
theorem h2NormSq_eq_trace_observabilityGramian {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    h2NormSq A B C = (Bᵀ * observabilityGramian A C * B).trace := by
  rw [h2NormSq_eq_trace_controllabilityGramian hA B C,
    trace_mul_controllabilityGramian_eq_observabilityGramian hA B C]

/-- **Augmented error-system $\mathcal{H}_2$ Gramian trace formula (controllability form)**:
for Hurwitz-stable $A$ and $A_r$, $\|\Xi_G - \Xi_{G_r}\|_{\mathcal{H}_2}^2 =
\mathrm{trace}(C_{\mathrm{err}} W_{c,\mathrm{err}} C_{\mathrm{err}}^\top)$. -/
theorem h2ErrorNormSq_eq_trace_controllabilityGramian [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) {A_r : Matrix r r ℝ} (hA_r : A_r.IsHurwitzStable)
    (B_r : Matrix r m ℝ) (C_r : Matrix p r ℝ) :
    h2ErrorNormSq A B C D A_r B_r C_r =
      (Matrix.fromCols C (-C_r) *
        controllabilityGramian (Matrix.fromBlocks A 0 0 A_r) (Matrix.fromRows B B_r) *
        (Matrix.fromCols C (-C_r))ᵀ).trace := by
  rw [h2ErrorNormSq_eq_h2NormSq hA B C D hA_r B_r C_r,
    h2NormSq_eq_trace_controllabilityGramian (isHurwitzStable_fromBlocks hA hA_r)]

/-- **Augmented error-system $\mathcal{H}_2$ Gramian trace formula (observability form)**:
for Hurwitz-stable $A$ and $A_r$, $\|\Xi_G - \Xi_{G_r}\|_{\mathcal{H}_2}^2 =
\mathrm{trace}(B_{\mathrm{err}}^\top W_{o,\mathrm{err}} B_{\mathrm{err}})$. -/
theorem h2ErrorNormSq_eq_trace_observabilityGramian [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) {A_r : Matrix r r ℝ} (hA_r : A_r.IsHurwitzStable)
    (B_r : Matrix r m ℝ) (C_r : Matrix p r ℝ) :
    h2ErrorNormSq A B C D A_r B_r C_r =
      ((Matrix.fromRows B B_r)ᵀ *
        observabilityGramian (Matrix.fromBlocks A 0 0 A_r) (Matrix.fromCols C (-C_r)) *
        Matrix.fromRows B B_r).trace := by
  rw [h2ErrorNormSq_eq_h2NormSq hA B C D hA_r B_r C_r,
    h2NormSq_eq_trace_observabilityGramian (isHurwitzStable_fromBlocks hA hA_r)]

end H2NormAndPlancherel

/-! ### 4. Petrov–Galerkin Tangential and Bitangential Hermite Interpolation -/

section PetrovGalerkinInterp

variable {n r m p 𝕜 : Type*} [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r] [CommRing 𝕜]

/-- **Petrov–Galerkin right tangential interpolation**: when $U V = I_r$ and
$(\sigma I - A)^{-1} B b \in \mathrm{Range}(V)$, the projected system $(U A V, U B, C V, D)$
matches $\Xi_G(\sigma) b$. -/
theorem petrovGalerkin_quantumTransfer_tangential_interp [Fintype m]
    (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜) (D : Matrix p m 𝕜)
    (V : Matrix n r 𝕜) (U : Matrix r n 𝕜) (σ : 𝕜) (b : m → 𝕜)
    (hUV : U * V = 1) (hfull : IsUnit (σ • 1 - A)) (hred : IsUnit (σ • 1 - U * A * V))
    (hrange : (σ • 1 - A)⁻¹ *ᵥ (B *ᵥ b) ∈ LinearMap.range V.mulVecLin) :
    quantumTransfer A B C D σ *ᵥ b =
      quantumTransfer (U * A * V) (U * B) (C * V) D σ *ᵥ b := by
  have hred' : IsUnit (σ • (Uᵀᵀ * (1 : Matrix n n 𝕜) * V) - Uᵀᵀ * A * V) := by
    simpa only [Matrix.transpose_transpose, Matrix.mul_one, hUV] using hred
  have hp := Matrix.petrovGalerkin_pencilTransfer_tangential_interp
    1 A B C V Uᵀ σ b hfull hred' hrange
  simp only [Matrix.transpose_transpose, Matrix.mul_one, hUV] at hp
  rw [quantumTransfer_def, quantumTransfer_def, Matrix.add_mulVec, Matrix.add_mulVec, hp]

/-- **Petrov–Galerkin left tangential interpolation**: when $U V = I_r$ and
$(\sigma I - A^\top)^{-1} C^\top c \in \mathrm{Range}(U^\top)$, the projected system
$(U A V, U B, C V, D)$ matches $c^\top \Xi_G(\sigma)$. -/
theorem petrovGalerkin_quantumTransfer_left_tangential_interp [Fintype p]
    (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜) (D : Matrix p m 𝕜)
    (V : Matrix n r 𝕜) (U : Matrix r n 𝕜) (σ : 𝕜) (c : p → 𝕜)
    (hUV : U * V = 1) (hfull : IsUnit (σ • 1 - A)) (hred : IsUnit (σ • 1 - U * A * V))
    (hrange : (σ • 1 - Aᵀ)⁻¹ *ᵥ (Cᵀ *ᵥ c) ∈ LinearMap.range Uᵀ.mulVecLin) :
    c ᵥ* quantumTransfer A B C D σ =
      c ᵥ* quantumTransfer (U * A * V) (U * B) (C * V) D σ := by
  have hred' : IsUnit (σ • (Uᵀᵀ * (1 : Matrix n n 𝕜) * V) - Uᵀᵀ * A * V) := by
    simpa only [Matrix.transpose_transpose, Matrix.mul_one, hUV] using hred
  have hrange' : (σ • (1 : Matrix n n 𝕜)ᵀ - Aᵀ)⁻¹ *ᵥ (Cᵀ *ᵥ c) ∈ LinearMap.range Uᵀ.mulVecLin := by
    simpa only [Matrix.transpose_one] using hrange
  have hp := Matrix.petrovGalerkin_pencilTransfer_left_tangential_interp
    1 A B C V Uᵀ σ c hfull hred' hrange'
  simp only [Matrix.transpose_transpose, Matrix.mul_one, hUV] at hp
  rw [quantumTransfer_def, quantumTransfer_def, Matrix.vecMul_add, Matrix.vecMul_add, hp]

/-- **Petrov–Galerkin bitangential Hermite interpolation (resolvent-product form)**: when
$U V = I_r$, $(\sigma I - A)^{-1} B b \in \mathrm{Range}(V)$, and
$(\sigma I - A^\top)^{-1} C^\top c \in \mathrm{Range}(U^\top)$, the projected system matches the
bitangential resolvent product $c^\top C (\sigma I - A)^{-2} B b$. -/
theorem petrovGalerkin_quantumTransfer_hermite_interp [Fintype m] [Fintype p]
    (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (C : Matrix p n 𝕜)
    (V : Matrix n r 𝕜) (U : Matrix r n 𝕜) (σ : 𝕜) (c : p → 𝕜) (b : m → 𝕜)
    (hUV : U * V = 1) (hfull : IsUnit (σ • 1 - A)) (hred : IsUnit (σ • 1 - U * A * V))
    (hrangeR : (σ • 1 - A)⁻¹ *ᵥ (B *ᵥ b) ∈ LinearMap.range V.mulVecLin)
    (hrangeL : (σ • 1 - Aᵀ)⁻¹ *ᵥ (Cᵀ *ᵥ c) ∈ LinearMap.range Uᵀ.mulVecLin) :
    c ⬝ᵥ ((C * (σ • 1 - A)⁻¹ * (σ • 1 - A)⁻¹ * B) *ᵥ b) =
      c ⬝ᵥ (((C * V) * (σ • 1 - U * A * V)⁻¹ * (σ • 1 - U * A * V)⁻¹ * (U * B)) *ᵥ b) := by
  have hred' : IsUnit (σ • (Uᵀᵀ * (1 : Matrix n n 𝕜) * V) - Uᵀᵀ * A * V) := by
    simpa only [Matrix.transpose_transpose, Matrix.mul_one, hUV] using hred
  have hrangeL' : (σ • (1 : Matrix n n 𝕜)ᵀ - Aᵀ)⁻¹ *ᵥ (Cᵀ *ᵥ c) ∈ LinearMap.range Uᵀ.mulVecLin := by
    simpa only [Matrix.transpose_one] using hrangeL
  have hp := Matrix.petrovGalerkin_pencilTransfer_hermite_tangential_interp
    1 A B C V Uᵀ σ c b hfull hred' hrangeR hrangeL'
  simpa only [Matrix.transpose_transpose, Matrix.mul_one, hUV] using hp

/-- Complex Fréchet derivative of `quantumTransfer A B C D` at any regular point $\sigma$:
$\Xi_G'(\sigma) = -C (\sigma I - A)^{-2} B$. -/
theorem hasDerivAt_quantumTransfer [Finite m] [Finite p]
    (A : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix p n ℂ) (D : Matrix p m ℂ)
    {σ : ℂ} (hσ : IsUnit (σ • 1 - A)) :
    HasDerivAt (quantumTransfer A B C D)
      (-(C * (σ • 1 - A)⁻¹ * (σ • 1 - A)⁻¹ * B)) σ := by
  open scoped Matrix.Norms.Frobenius in
  have _ : Fintype m := Fintype.ofFinite m
  have _ : Fintype p := Fintype.ofFinite p
  simpa only [quantumTransfer_def, Matrix.mul_one] using!
    (Matrix.hasDerivAt_pencilTransfer 1 A B C hσ).add_const D

/-- **Petrov–Galerkin bitangential Hermite derivative interpolation**: under the right and left
resolvent range conditions, $c^\top \Xi_G'(\sigma) b = c^\top \Xi_{G_r}'(\sigma) b$. -/
theorem petrovGalerkin_quantumTransfer_deriv_hermite_interp [Fintype m] [Fintype p]
    (A : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix p n ℂ) (D : Matrix p m ℂ)
    (V : Matrix n r ℂ) (U : Matrix r n ℂ) (σ : ℂ) (c : p → ℂ) (b : m → ℂ)
    (hUV : U * V = 1) (hfull : IsUnit (σ • 1 - A)) (hred : IsUnit (σ • 1 - U * A * V))
    (hrangeR : (σ • 1 - A)⁻¹ *ᵥ (B *ᵥ b) ∈ LinearMap.range V.mulVecLin)
    (hrangeL : (σ • 1 - Aᵀ)⁻¹ *ᵥ (Cᵀ *ᵥ c) ∈ LinearMap.range Uᵀ.mulVecLin) :
    c ⬝ᵥ (deriv (quantumTransfer A B C D) σ *ᵥ b) =
      c ⬝ᵥ (deriv (quantumTransfer (U * A * V) (U * B) (C * V) D) σ *ᵥ b) := by
  open scoped Matrix.Norms.Frobenius in
  have h1 : deriv (quantumTransfer A B C D) σ = -(C * (σ • 1 - A)⁻¹ * (σ • 1 - A)⁻¹ * B) :=
    (hasDerivAt_quantumTransfer A B C D hfull).deriv
  open scoped Matrix.Norms.Frobenius in
  have h2 : deriv (quantumTransfer (U * A * V) (U * B) (C * V) D) σ =
      -((C * V) * (σ • 1 - U * A * V)⁻¹ * (σ • 1 - U * A * V)⁻¹ * (U * B)) :=
    (hasDerivAt_quantumTransfer (U * A * V) (U * B) (C * V) D hred).deriv
  rw [h1, h2, Matrix.neg_mulVec, Matrix.neg_mulVec, dotProduct_neg, dotProduct_neg]
  exact congrArg Neg.neg
    (petrovGalerkin_quantumTransfer_hermite_interp A B C V U σ c b hUV hfull hred hrangeR hrangeL)

end PetrovGalerkinInterp

/-! ### 5. Cyclic Tangential Directions and Complex-Shift Real-Basis Interpolation -/

section CyclicDirections

/-- One-based cyclic channel index $\nu(\ell) = 1 + \mathrm{mod}(\ell - 1, 2m)$ for deterministic
tangential direction selection. -/
def cyclicIndex1 (m ℓ : ℕ) : ℕ :=
  1 + (ℓ - 1) % (2 * m)

/-- Definitional expansion of `cyclicIndex1`. -/
theorem cyclicIndex1_def (m ℓ : ℕ) :
    cyclicIndex1 m ℓ = 1 + (ℓ - 1) % (2 * m) :=
  rfl

/-- For $m > 0$, `cyclicIndex1 m ℓ` lies in $\{1, \dots, 2m\}$. -/
theorem cyclicIndex1_mem_Icc {m : ℕ} (hm : 0 < m) (ℓ : ℕ) :
    cyclicIndex1 m ℓ ∈ Set.Icc 1 (2 * m) := by
  have h2m : 0 < 2 * m := by omega
  have hlt := Nat.mod_lt (ℓ - 1) h2m
  exact ⟨by dsimp [cyclicIndex1]; omega, by dsimp [cyclicIndex1]; omega⟩

/-- For $1 \le \ell \le 2m$, `cyclicIndex1 m ℓ` equals $\ell$. -/
theorem cyclicIndex1_eq_self {m ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ 2 * m) :
    cyclicIndex1 m ℓ = ℓ := by
  dsimp [cyclicIndex1]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- Periodicity of `cyclicIndex1` with period $2m$ for $\ell \ge 1$. -/
theorem cyclicIndex1_periodic (m : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    cyclicIndex1 m (ℓ + 2 * m) = cyclicIndex1 m ℓ := by
  dsimp [cyclicIndex1]
  have hsub : ℓ + 2 * m - 1 = (ℓ - 1) + 2 * m := by omega
  rw [hsub, Nat.add_mod_right]

/-- Deterministic cyclic canonical basis tangential direction $t_{i,\ell} = e_{\nu(\ell)} \in
\mathbb{R}^{2m}$. -/
def cyclicDirection (m : ℕ) (hm : 0 < m) (ℓ : ℕ) : Fin (2 * m) → ℝ :=
  Pi.single ⟨(ℓ - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ 1

/-- Definitional expansion of `cyclicDirection`. -/
theorem cyclicDirection_def (m : ℕ) (hm : 0 < m) (ℓ : ℕ) :
    cyclicDirection m hm ℓ = Pi.single ⟨(ℓ - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ 1 :=
  rfl

/-- Entrywise evaluation of `cyclicDirection`. -/
@[simp, grind =]
theorem cyclicDirection_apply (m : ℕ) (hm : 0 < m) (ℓ : ℕ) (j : Fin (2 * m)) :
    cyclicDirection m hm ℓ j =
      if j = ⟨(ℓ - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ then 1 else 0 := by
  simp [cyclicDirection_def, Pi.single_apply]

/-- At $\ell = j + 1$ ($j \in \mathrm{Fin}(2m)$), `cyclicDirection m hm (j + 1)` is the $j$-th
standard basis vector. -/
@[simp]
theorem cyclicDirection_succ_val (m : ℕ) (hm : 0 < m) (j : Fin (2 * m)) :
    cyclicDirection m hm (j.val + 1) = Pi.single j 1 := by
  dsimp [cyclicDirection]
  congr 1
  ext
  simp [Nat.mod_eq_of_lt j.isLt]

/-- Periodicity of `cyclicDirection` with period $2m$ for $\ell \ge 1$. -/
theorem cyclicDirection_periodic (m : ℕ) (hm : 0 < m) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    cyclicDirection m hm (ℓ + 2 * m) = cyclicDirection m hm ℓ := by
  dsimp [cyclicDirection]
  congr 1
  ext
  have hsub : ℓ + 2 * m - 1 = (ℓ - 1) + 2 * m := by omega
  simp [hsub, Nat.add_mod_right]

/-- For any enrichment count $L \ge 2m$, the cyclic directions $\{t_{i,\ell}\}_{\ell=1}^L$ span
all of $\mathbb{R}^{2m}$. -/
theorem span_cyclicDirection_Icc_eq_top (m : ℕ) (hm : 0 < m) {L : ℕ} (hL : 2 * m ≤ L) :
    Submodule.span ℝ (cyclicDirection m hm '' Set.Icc 1 L) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ j : Fin (2 * m), v j • cyclicDirection m hm (j.val + 1) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (v j) (Submodule.subset_span ?_)
  exact ⟨j.val + 1, ⟨by omega, by omega⟩, rfl⟩

/-- The full range of `cyclicDirection m hm` spans $\mathbb{R}^{2m}$. -/
theorem span_cyclicDirection_range_eq_top (m : ℕ) (hm : 0 < m) :
    Submodule.span ℝ (Set.range (cyclicDirection m hm)) = ⊤ := by
  rw [eq_top_iff, ← span_cyclicDirection_Icc_eq_top m hm le_rfl]
  exact Submodule.span_mono (Set.image_subset_range _ _)

end CyclicDirections

section ComplexShiftRealBasis

variable {n m r p : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Complex shifted resolvent vector $z(\sigma, t) = (\sigma I - A)^{-1} B t \in \mathbb{C}^n$
for a real system $(A, B)$, complex shift $\sigma \in \mathbb{C}$, and real tangential direction
$t \in \mathbb{R}^m$. -/
noncomputable def complexShiftResolventVec (A : Matrix n n ℝ) (B : Matrix n m ℝ) (σ : ℂ)
    (t : m → ℝ) : n → ℂ :=
  (σ • 1 - A.map Complex.ofReal)⁻¹ *ᵥ ((B.map Complex.ofReal) *ᵥ (fun j ↦ (t j : ℂ)))

/-- Definitional expansion of `complexShiftResolventVec`. -/
theorem complexShiftResolventVec_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (σ : ℂ) (t : m → ℝ) :
    complexShiftResolventVec A B σ t =
      (σ • 1 - A.map Complex.ofReal)⁻¹ *ᵥ ((B.map Complex.ofReal) *ᵥ (fun j ↦ (t j : ℂ))) :=
  rfl

private lemma map_star_mul {a b c : Type*} [Fintype b] (M : Matrix a b ℂ) (N : Matrix b c ℂ) :
    (M * N).map star = M.map star * N.map star := by
  ext i j
  simp [Matrix.mul_apply, map_sum]

private lemma star_comp_mulVec {a b : Type*} [Fintype b] (M : Matrix a b ℂ) (v : b → ℂ) :
    star ∘ (M *ᵥ v) = (M.map star) *ᵥ (star ∘ v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, map_sum]

private lemma map_ofReal_mul {a b c : Type*} [Fintype b] (X : Matrix a b ℝ) (Y : Matrix b c ℝ) :
    (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_star_nonsing_inv (M : Matrix n n ℂ) :
    M⁻¹.map star = (M.map star)⁻¹ := by
  by_cases hM : IsUnit M.det
  · refine (Matrix.inv_eq_right_inv ?_).symm
    calc M.map star * M⁻¹.map star
        = (M * M⁻¹).map star := (map_star_mul M M⁻¹).symm
      _ = (1 : Matrix n n ℂ).map star := by rw [Matrix.mul_nonsing_inv M hM]
      _ = 1 := by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · have hM' : ¬ IsUnit (M.map star).det := by
      have hdet : (M.map star).det = star M.det := (RingHom.map_det (starRingEnd ℂ) M).symm
      rw [hdet]
      intro hu
      exact hM (isUnit_iff_ne_zero.mpr fun hz ↦ (isUnit_iff_ne_zero.mp hu) (by rw [hz, star_zero]))
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hM, Matrix.nonsing_inv_apply_not_isUnit _ hM']
    ext i j
    simp

private lemma isUnit_map_star {M : Matrix n n ℂ} (hM : IsUnit M) : IsUnit (M.map star) := by
  rw [Matrix.isUnit_iff_isUnit_det] at hM ⊢
  have hdet : (M.map star).det = star M.det := (RingHom.map_det (starRingEnd ℂ) M).symm
  rw [hdet]
  exact hM.star

/-- **Complex-conjugate shift symmetry**: for real $(A, B)$, entrywise conjugation satisfies
$\overline{z(\sigma, t)} = z(\overline{\sigma}, t)$. -/
theorem star_comp_complexShiftResolventVec (A : Matrix n n ℝ) (B : Matrix n m ℝ) (σ : ℂ)
    (t : m → ℝ) :
    star ∘ complexShiftResolventVec A B σ t = complexShiftResolventVec A B (star σ) t := by
  have hA : (σ • (1 : Matrix n n ℂ) - A.map Complex.ofReal).map star =
      star σ • (1 : Matrix n n ℂ) - A.map Complex.ofReal := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hB : (B.map Complex.ofReal).map star = B.map Complex.ofReal := by
    ext i j; simp
  have ht : (star ∘ fun j : m ↦ (t j : ℂ)) = fun j : m ↦ (t j : ℂ) := by
    ext j; simp
  rw [complexShiftResolventVec_def, complexShiftResolventVec_def, star_comp_mulVec,
    star_comp_mulVec, map_star_nonsing_inv, hA, hB, ht]

/-- If $\mathrm{Re}(z(\sigma, t))$ and $\mathrm{Im}(z(\sigma, t))$ belong to the real column
space of $V$, then $z(\sigma, t)$ belongs to the complex column space of $V$. -/
theorem complexShiftResolventVec_mem_range [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (V : Matrix n r ℝ) (σ : ℂ) (t : m → ℝ)
    (hre : (fun i ↦ (complexShiftResolventVec A B σ t i).re) ∈ LinearMap.range V.mulVecLin)
    (him : (fun i ↦ (complexShiftResolventVec A B σ t i).im) ∈ LinearMap.range V.mulVecLin) :
    complexShiftResolventVec A B σ t ∈ LinearMap.range (V.map Complex.ofReal).mulVecLin := by
  obtain ⟨ξ_re, hξ_re⟩ := hre
  obtain ⟨ξ_im, hξ_im⟩ := him
  refine ⟨fun k ↦ (ξ_re k : ℂ) + (ξ_im k : ℂ) * Complex.I, ?_⟩
  ext i
  have h1 : (V *ᵥ ξ_re) i = (complexShiftResolventVec A B σ t i).re := congrFun hξ_re i
  have h2 : (V *ᵥ ξ_im) i = (complexShiftResolventVec A B σ t i).im := congrFun hξ_im i
  calc ((V.map Complex.ofReal).mulVecLin (fun k ↦ (ξ_re k : ℂ) + (ξ_im k : ℂ) * Complex.I)) i
      = ∑ k : r, (V i k : ℂ) * ((ξ_re k : ℂ) + (ξ_im k : ℂ) * Complex.I) := by
        simp [Matrix.mulVec, dotProduct]
    _ = ((∑ k : r, V i k * ξ_re k : ℝ) : ℂ) + ((∑ k : r, V i k * ξ_im k : ℝ) : ℂ) * Complex.I := by
        push_cast
        simp [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, mul_left_comm, mul_comm]
    _ = ((V *ᵥ ξ_re) i : ℂ) + ((V *ᵥ ξ_im) i : ℂ) * Complex.I := rfl
    _ = ((complexShiftResolventVec A B σ t i).re : ℂ) +
          ((complexShiftResolventVec A B σ t i).im : ℂ) * Complex.I := by rw [h1, h2]
    _ = complexShiftResolventVec A B σ t i := Complex.re_add_im _

/-- Under the same real-basis assumption on $\mathrm{Re}(z(\sigma, t))$ and
$\mathrm{Im}(z(\sigma, t))$, the conjugate-shift resolvent $z(\overline{\sigma}, t)$ also lies
in the complex column space of $V$. -/
theorem complexShiftResolventVec_conj_mem_range [Fintype r]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (V : Matrix n r ℝ) (σ : ℂ) (t : m → ℝ)
    (hre : (fun i ↦ (complexShiftResolventVec A B σ t i).re) ∈ LinearMap.range V.mulVecLin)
    (him : (fun i ↦ (complexShiftResolventVec A B σ t i).im) ∈ LinearMap.range V.mulVecLin) :
    complexShiftResolventVec A B (star σ) t ∈ LinearMap.range (V.map Complex.ofReal).mulVecLin := by
  obtain ⟨ξ_re, hξ_re⟩ := hre
  obtain ⟨ξ_im, hξ_im⟩ := him
  refine ⟨fun k ↦ (ξ_re k : ℂ) - (ξ_im k : ℂ) * Complex.I, ?_⟩
  ext i
  have h1 : (V *ᵥ ξ_re) i = (complexShiftResolventVec A B σ t i).re := congrFun hξ_re i
  have h2 : (V *ᵥ ξ_im) i = (complexShiftResolventVec A B σ t i).im := congrFun hξ_im i
  have hconj : complexShiftResolventVec A B (star σ) t i =
      star (complexShiftResolventVec A B σ t i) :=
    (congrFun (star_comp_complexShiftResolventVec A B σ t) i).symm
  calc ((V.map Complex.ofReal).mulVecLin (fun k ↦ (ξ_re k : ℂ) - (ξ_im k : ℂ) * Complex.I)) i
      = ∑ k : r, (V i k : ℂ) * ((ξ_re k : ℂ) - (ξ_im k : ℂ) * Complex.I) := by
        simp [Matrix.mulVec, dotProduct]
    _ = ((∑ k : r, V i k * ξ_re k : ℝ) : ℂ) - ((∑ k : r, V i k * ξ_im k : ℝ) : ℂ) * Complex.I := by
        push_cast
        simp [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_left_comm, mul_comm]
    _ = ((V *ᵥ ξ_re) i : ℂ) - ((V *ᵥ ξ_im) i : ℂ) * Complex.I := rfl
    _ = ((complexShiftResolventVec A B σ t i).re : ℂ) -
          ((complexShiftResolventVec A B σ t i).im : ℂ) * Complex.I := by rw [h1, h2]
    _ = star (complexShiftResolventVec A B σ t i) := Complex.ext (by simp) (by simp)
    _ = complexShiftResolventVec A B (star σ) t i := hconj.symm

/-- **Real-basis complex-shift simultaneous tangential interpolation**: if $U V = I_r$ and the
real and imaginary parts $\mathrm{Re}(z(\sigma, t))$ and $\mathrm{Im}(z(\sigma, t))$ lie in
$\mathrm{Range}(V)$, then the real Petrov–Galerkin reduced model $(U A V, U B, C V, D)$
simultaneously interpolates $\Xi_G$ along $t$ at BOTH $\sigma$ and $\overline{\sigma}$. -/
theorem petrovGalerkin_quantumTransfer_complexShift_realBasis_interp [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (V : Matrix n r ℝ) (U : Matrix r n ℝ) (σ : ℂ) (t : m → ℝ)
    (hUV : U * V = 1)
    (hfull : IsUnit (σ • 1 - A.map Complex.ofReal))
    (hred : IsUnit (σ • 1 - (U * A * V).map Complex.ofReal))
    (hre : (fun i ↦ (complexShiftResolventVec A B σ t i).re) ∈ LinearMap.range V.mulVecLin)
    (him : (fun i ↦ (complexShiftResolventVec A B σ t i).im) ∈ LinearMap.range V.mulVecLin) :
    (quantumTransfer (A.map Complex.ofReal) (B.map Complex.ofReal)
        (C.map Complex.ofReal) (D.map Complex.ofReal) σ *ᵥ (fun j ↦ (t j : ℂ)) =
      quantumTransfer ((U * A * V).map Complex.ofReal) ((U * B).map Complex.ofReal)
        ((C * V).map Complex.ofReal) (D.map Complex.ofReal) σ *ᵥ (fun j ↦ (t j : ℂ))) ∧
    (quantumTransfer (A.map Complex.ofReal) (B.map Complex.ofReal)
        (C.map Complex.ofReal) (D.map Complex.ofReal) (star σ) *ᵥ (fun j ↦ (t j : ℂ)) =
      quantumTransfer ((U * A * V).map Complex.ofReal) ((U * B).map Complex.ofReal)
        ((C * V).map Complex.ofReal) (D.map Complex.ofReal) (star σ) *ᵥ (fun j ↦ (t j : ℂ))) := by
  have hUV_ℂ : U.map Complex.ofReal * V.map Complex.ofReal = 1 := by
    rw [← map_ofReal_mul U V, hUV]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hUAV_ℂ : (U * A * V).map Complex.ofReal =
      U.map Complex.ofReal * A.map Complex.ofReal * V.map Complex.ofReal := by
    rw [map_ofReal_mul (U * A) V, map_ofReal_mul U A]
  have hUB_ℂ : (U * B).map Complex.ofReal = U.map Complex.ofReal * B.map Complex.ofReal :=
    map_ofReal_mul U B
  have hCV_ℂ : (C * V).map Complex.ofReal = C.map Complex.ofReal * V.map Complex.ofReal :=
    map_ofReal_mul C V
  have hfull_conj : IsUnit (star σ • 1 - A.map Complex.ofReal) := by
    have h := isUnit_map_star hfull
    have heq : (σ • (1 : Matrix n n ℂ) - A.map Complex.ofReal).map star =
        star σ • 1 - A.map Complex.ofReal := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rwa [heq] at h
  have hred_conj : IsUnit (star σ • 1 - (U * A * V).map Complex.ofReal) := by
    have h := isUnit_map_star hred
    have heq : (σ • (1 : Matrix r r ℂ) - (U * A * V).map Complex.ofReal).map star =
        star σ • 1 - (U * A * V).map Complex.ofReal := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rwa [heq] at h
  rw [hUAV_ℂ, hUB_ℂ, hCV_ℂ]
  rw [hUAV_ℂ] at hred hred_conj
  exact ⟨petrovGalerkin_quantumTransfer_tangential_interp _ _ _ _ _ _ σ _ hUV_ℂ hfull hred
      (complexShiftResolventVec_mem_range A B V σ t hre him),
    petrovGalerkin_quantumTransfer_tangential_interp _ _ _ _ _ _ (star σ) _
      hUV_ℂ hfull_conj hred_conj
      (complexShiftResolventVec_conj_mem_range A B V σ t hre him)⟩

end ComplexShiftRealBasis

/-! ### 6. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete `Fin 2` full-order / `Fin 1` reduced-order witness verifying the Plancherel–Lyapunov
$\mathcal{H}_2$ norm identity (`h2NormSq = 3 / 2`), cyclic direction spanning, and Petrov–Galerkin
tangential interpolation. -/
theorem h2NormAndKrylov_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun | 0, 0 => -1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => -1
    let B : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun | 0, 0 => 0 | 1, 0 => Real.sqrt 2
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D : Matrix (Fin 2) (Fin 1) ℝ := 0
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun | 0, 0 => 1 | 1, 0 => 1
    let U : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 1 / 2 | 0, 1 => 1 / 2
    h2NormSq A B C = 3 / 2 ∧
    U * V = 1 ∧
    Submodule.span ℝ (cyclicDirection 1 zero_lt_one '' Set.Icc 1 2) = ⊤ ∧
    quantumTransfer A B C D (0 : ℝ) *ᵥ (fun _ ↦ 1) =
      quantumTransfer (U * A * V) (U * B) (C * V) D (0 : ℝ) *ᵥ (fun _ ↦ 1) := by
  intro A B C D V U
  have hA : A.IsHurwitzStable := Matrix.isHurwitzStable_hurwitzControllableAFinTwo
  have hnorm : h2NormSq A B C = 3 / 2 := by
    let P : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun | 0, 0 => 1 / 2 | 0, 1 => 1 / 2 | 1, 0 => 1 / 2 | 1, 1 => 1
    have hP : P = Matrix.infiniteControllabilityGramian A B := by
      refine hA.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq ?_
      ext i j
      fin_cases i <;> fin_cases j
      · simp [A, B, P, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [A, B, P, Matrix.mul_apply, Fin.sum_univ_two]
        norm_num
      · simp [A, B, P, Matrix.mul_apply, Fin.sum_univ_two]
        norm_num
      · simp [A, B, P, Matrix.mul_apply, Fin.sum_univ_two]
        norm_num
    rw [h2NormSq_eq_trace_controllabilityGramian hA B C, controllabilityGramian_def, ← hP]
    dsimp [C]
    rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.trace, Fin.sum_univ_two]
    simp [P]
    norm_num
  have hUV : U * V = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hspan : Submodule.span ℝ (cyclicDirection 1 zero_lt_one '' Set.Icc 1 2) = ⊤ :=
    span_cyclicDirection_Icc_eq_top 1 zero_lt_one le_rfl
  have hfull : IsUnit ((0 : ℝ) • 1 - A) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
    simp [A]
  have hUAV : U * A * V = (-1 / 2 : ℝ) • 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [U, A, V, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hred : IsUnit ((0 : ℝ) • 1 - U * A * V) := by
    rw [hUAV, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simp
  have hrange : ((0 : ℝ) • 1 - A)⁻¹ *ᵥ (B *ᵥ (fun _ ↦ 1)) ∈ LinearMap.range V.mulVecLin := by
    refine ⟨fun _ ↦ Real.sqrt 2, ?_⟩
    have hmul : ((0 : ℝ) • 1 - A) *ᵥ (V *ᵥ (fun _ ↦ Real.sqrt 2)) = B *ᵥ (fun _ ↦ 1) := by
      ext i
      fin_cases i <;>
        simp [A, B, V, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hdet : IsUnit ((0 : ℝ) • 1 - A).det := (Matrix.isUnit_iff_isUnit_det _).mp hfull
    change V *ᵥ (fun _ ↦ Real.sqrt 2) = ((0 : ℝ) • 1 - A)⁻¹ *ᵥ (B *ᵥ (fun _ ↦ 1))
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  exact ⟨hnorm, hUV, hspan,
    petrovGalerkin_quantumTransfer_tangential_interp A B C D V U 0 _ hUV hfull hred hrange⟩

end Witness

end Papers.arxiv_2605_07152
