module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josip Tambača, Ninoslav Truhar, "Optimal
   placement and tuning of pointwise dampers for vibrating strings via a Lyapunov framework",
   arXiv:2606.17748, https://arxiv.org/abs/2606.17748. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17748.FEMString
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Gradient of the Trace Objective and Backtracking Descent

Improper integral representations of primal and dual continuous-time Lyapunov equations under
exponential matrix decay, implicit parameter differentiation of `tr(Z X(p, v))`, explicit rank-one
and rank-two partial derivatives with respect to damper viscosities `v_i` and positions `p_i`,
and Armijo backtracking line search descent.

## Main declarations (`Papers.«arxiv-2606.17748»`)

* Exponential decay & Lyapunov integrals: `HasExpDecay`, `hasExpDecay_transpose`,
  `lyapPrimalIntegral`, `lyapDualIntegral`, `integrableOn_lyapPrimalIntegrand`,
  `integrableOn_lyapDualIntegrand`, `lyapPrimalIntegral_eq`, `lyapDualIntegral_eq`.
* Implicit trace derivative: `hasDerivAt_trace_lyap_general`, `hasDerivAt_trace_lyap`.
* Explicit parameter derivatives: `damperModalVec`, `damperModalDerivVec`,
  `systemMatrixOfParams`, `hasDerivAt_systemMatrix_viscosity`, `traceGradViscosity`,
  `hasDerivAt_trace_lyap_viscosity`, `hasDerivAt_systemMatrix_position`, `traceGradPosition`,
  `hasDerivAt_trace_lyap_position`.
* Armijo backtracking line search: `ArmijoCondition`, `exists_armijo_step`,
  `exists_backtracking_step`.

## Source correspondence

* `StringZAMM2026.tex`:
  * Section 4, integral representations (lines 792–804, 872–881): `HasExpDecay`,
    `lyapPrimalIntegral`, `lyapDualIntegral`, `integrableOn_lyapPrimalIntegrand`,
    `lyapPrimalIntegral_eq`, `lyapDualIntegral_eq`
  * `\eqref{eq:grad_general}` (lines 807–894): `hasDerivAt_trace_lyap_general`,
    `hasDerivAt_trace_lyap`
  * `\eqref{derfonvi}` (lines 898–925): `damperModalVec`, `systemMatrixOfParams`,
    `hasDerivAt_systemMatrix_viscosity`, `traceGradViscosity`, `hasDerivAt_trace_lyap_viscosity`
  * `\eqref{derfonpi}` (lines 929–976): `damperModalDerivVec`,
    `hasDerivAt_systemMatrix_position`, `traceGradPosition`, `hasDerivAt_trace_lyap_position`
  * Algorithm 1, backtracking line search (lines 1053–1179): `ArmijoCondition`,
    `exists_armijo_step`, `exists_backtracking_step`
-/

public section

noncomputable section

open Set Filter Matrix MeasureTheory
open scoped Topology Matrix.Norms.L2Operator

namespace Papers.arxiv_2606_17748

/-! ### Exponential Decay and Improper Lyapunov Integral Representations -/

/-- Exponential decay of the matrix semigroup `t ↦ exp(t • A)` on `[0, ∞)`, holding in particular
for Hurwitz matrices. -/
@[expose] def HasExpDecay {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) : Prop :=
  ∃ C > 0, ∃ α > 0, ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ C * Real.exp (-α * t)

/-- Definitional unfolding of `HasExpDecay`. -/
theorem hasExpDecay_def {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) :
    HasExpDecay A ↔
      ∃ C > 0, ∃ α > 0, ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ C * Real.exp (-α * t) :=
  Iff.rfl

private lemma l2OpNorm_transpose {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m ℝ) :
    ‖Mᵀ‖ = ‖M‖ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

/-- Transposition preserves exponential decay of the matrix exponential. -/
theorem hasExpDecay_transpose {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    (hA : HasExpDecay A) : HasExpDecay Aᵀ := by
  obtain ⟨C, hC, α, hα, hbound⟩ := hA
  refine ⟨C, hC, α, hα, fun t ht ↦ ?_⟩
  rw [← Matrix.transpose_smul, Matrix.exp_transpose, l2OpNorm_transpose]
  exact hbound t ht

/-- Improper integral representation `X = ∫_0^∞ exp(t Aᵀ) Rhs exp(t A) dt` for the primal
Lyapunov equation `Aᵀ X + X A = -Rhs`. -/
@[expose] def lyapPrimalIntegral {m : Type*} [Fintype m] [DecidableEq m]
    (A Rhs : Matrix m m ℝ) : Matrix m m ℝ :=
  ∫ t in Ioi (0 : ℝ), NormedSpace.exp (t • Aᵀ) * Rhs * NormedSpace.exp (t • A)

/-- Definitional unfolding of `lyapPrimalIntegral`. -/
theorem lyapPrimalIntegral_def {m : Type*} [Fintype m] [DecidableEq m] (A Rhs : Matrix m m ℝ) :
    lyapPrimalIntegral A Rhs =
      ∫ t in Ioi (0 : ℝ), NormedSpace.exp (t • Aᵀ) * Rhs * NormedSpace.exp (t • A) := rfl

/-- Improper integral representation `Y = ∫_0^∞ exp(t A) Z exp(t Aᵀ) dt` for the dual
Lyapunov equation `A Y + Y Aᵀ = -Z`. -/
@[expose] def lyapDualIntegral {m : Type*} [Fintype m] [DecidableEq m]
    (A Z : Matrix m m ℝ) : Matrix m m ℝ :=
  ∫ t in Ioi (0 : ℝ), NormedSpace.exp (t • A) * Z * NormedSpace.exp (t • Aᵀ)

/-- Definitional unfolding of `lyapDualIntegral`. -/
theorem lyapDualIntegral_def {m : Type*} [Fintype m] [DecidableEq m] (A Z : Matrix m m ℝ) :
    lyapDualIntegral A Z =
      ∫ t in Ioi (0 : ℝ), NormedSpace.exp (t • A) * Z * NormedSpace.exp (t • Aᵀ) := rfl

/-- The dual Lyapunov integral of `A` with weight `Z` equals the primal Lyapunov integral of `Aᵀ`
with right-hand side `Z`. -/
theorem lyapDualIntegral_eq_lyapPrimalIntegral_transpose {m : Type*} [Fintype m] [DecidableEq m]
    (A Z : Matrix m m ℝ) :
    lyapDualIntegral A Z = lyapPrimalIntegral Aᵀ Z := by
  simp [lyapDualIntegral, lyapPrimalIntegral, Matrix.transpose_transpose]

private lemma continuous_exp_smul_real {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

private lemma tendsto_exp_smul_zero {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    (hA : HasExpDecay A) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • A)) atTop (nhds 0) := by
  obtain ⟨C, _, α, hα, hbound⟩ := hA
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ C * Real.exp (-α * t)) ?_ ?_
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hbound t ht
  · have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hα) tendsto_id)
    simpa using hlim.const_mul C

/-- Under exponential decay of `A`, the primal Lyapunov integrand
`t ↦ exp(t Aᵀ) Rhs exp(t A)` is Bochner integrable on `(0, ∞)`. -/
theorem integrableOn_lyapPrimalIntegrand {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : HasExpDecay A) (Rhs : Matrix m m ℝ) :
    IntegrableOn (fun t : ℝ ↦ NormedSpace.exp (t • Aᵀ) * Rhs * NormedSpace.exp (t • A))
      (Ioi (0 : ℝ)) := by
  obtain ⟨C, hC, α, hα, hbound⟩ := hA
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ NormedSpace.exp (t • Aᵀ) * Rhs * NormedSpace.exp (t • A))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (((continuous_exp_smul_real Aᵀ).mul continuous_const).mul
      (continuous_exp_smul_real A)).aestronglyMeasurable
  have hdom : IntegrableOn (fun t : ℝ ↦ (C ^ 2 * ‖Rhs‖) * Real.exp (-α * t)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul (C ^ 2 * ‖Rhs‖)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  have h1 : ‖NormedSpace.exp (t • Aᵀ)‖ ≤ C * Real.exp (-α * t) := by
    rw [← Matrix.transpose_smul, Matrix.exp_transpose, l2OpNorm_transpose]
    exact hbound t ht0
  have h2 : ‖NormedSpace.exp (t • A)‖ ≤ C := by
    have hexp1 : Real.exp (-α * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) ht0)
    exact (hbound t ht0).trans (mul_le_of_le_one_right hC.le hexp1)
  calc
    ‖NormedSpace.exp (t • Aᵀ) * Rhs * NormedSpace.exp (t • A)‖
      ≤ ‖NormedSpace.exp (t • Aᵀ) * Rhs‖ * ‖NormedSpace.exp (t • A)‖ := norm_mul_le _ _
    _ ≤ (‖NormedSpace.exp (t • Aᵀ)‖ * ‖Rhs‖) * ‖NormedSpace.exp (t • A)‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ((C * Real.exp (-α * t)) * ‖Rhs‖) * C :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2
          (norm_nonneg _) (mul_nonneg (mul_nonneg hC.le (Real.exp_nonneg _)) (norm_nonneg _))
    _ = (C ^ 2 * ‖Rhs‖) * Real.exp (-α * t) := by ring

/-- Under exponential decay of `A`, the dual Lyapunov integrand `t ↦ exp(t A) Z exp(t Aᵀ)` is
Bochner integrable on `(0, ∞)`. -/
theorem integrableOn_lyapDualIntegrand {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : HasExpDecay A) (Z : Matrix m m ℝ) :
    IntegrableOn (fun t : ℝ ↦ NormedSpace.exp (t • A) * Z * NormedSpace.exp (t • Aᵀ))
      (Ioi (0 : ℝ)) := by
  simpa [Matrix.transpose_transpose] using
    integrableOn_lyapPrimalIntegrand (hasExpDecay_transpose hA) Z

/-- Under exponential decay of `A`, `lyapPrimalIntegral A Rhs` solves the primal continuous-time
Lyapunov equation `Aᵀ X + X A = -Rhs`. -/
theorem lyapPrimalIntegral_eq {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : HasExpDecay A) (Rhs : Matrix m m ℝ) :
    Aᵀ * lyapPrimalIntegral A Rhs + lyapPrimalIntegral A Rhs * A = -Rhs := by
  set F : ℝ → Matrix m m ℝ := fun t ↦ NormedSpace.exp (t • Aᵀ) * Rhs * NormedSpace.exp (t • A)
  set F' : ℝ → Matrix m m ℝ := fun t ↦ Aᵀ * F t + F t * A
  have hderiv : ∀ t : ℝ, HasDerivAt F (F' t) t := by
    intro t
    have hL : HasDerivAt (fun s ↦ NormedSpace.exp (s • Aᵀ) * Rhs)
        ((Aᵀ * NormedSpace.exp (t • Aᵀ)) * Rhs) t :=
      (hasDerivAt_exp_smul_const' Aᵀ t).mul_const Rhs
    have hR : HasDerivAt (fun s ↦ NormedSpace.exp (s • A)) (NormedSpace.exp (t • A) * A) t :=
      hasDerivAt_exp_smul_const A t
    refine (hL.mul hR).congr_deriv ?_
    simp only [F, F', Matrix.mul_assoc]
  have hintF : IntegrableOn F (Ioi (0 : ℝ)) := integrableOn_lyapPrimalIntegrand hA Rhs
  let Lmul : Matrix m m ℝ →L[ℝ] Matrix m m ℝ := (LinearMap.mulLeft ℝ Aᵀ).toContinuousLinearMap
  let Rmul : Matrix m m ℝ →L[ℝ] Matrix m m ℝ := (LinearMap.mulRight ℝ A).toContinuousLinearMap
  have hintL : IntegrableOn (fun t ↦ Aᵀ * F t) (Ioi (0 : ℝ)) := Lmul.integrable_comp hintF
  have hintR : IntegrableOn (fun t ↦ F t * A) (Ioi (0 : ℝ)) := Rmul.integrable_comp hintF
  have hintF' : IntegrableOn F' (Ioi (0 : ℝ)) := hintL.add hintR
  have htend : Tendsto F atTop (nhds 0) := by
    have h1 : Tendsto (fun t ↦ NormedSpace.exp (t • Aᵀ)) atTop (nhds 0) :=
      tendsto_exp_smul_zero (hasExpDecay_transpose hA)
    have h2 : Tendsto (fun t ↦ NormedSpace.exp (t • A)) atTop (nhds 0) :=
      tendsto_exp_smul_zero hA
    simpa [F] using (h1.mul tendsto_const_nhds).mul h2
  have hftc : ∫ t in Ioi (0 : ℝ), F' t = -Rhs := by
    have h0 := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hderiv t) hintF' htend
    simpa [F] using h0
  have hcommL : ∫ t in Ioi (0 : ℝ), Aᵀ * F t = Aᵀ * lyapPrimalIntegral A Rhs := by
    simpa [Lmul, lyapPrimalIntegral_def] using Lmul.integral_comp_comm hintF
  have hcommR : ∫ t in Ioi (0 : ℝ), F t * A = lyapPrimalIntegral A Rhs * A := by
    simpa [Rmul, lyapPrimalIntegral_def] using Rmul.integral_comp_comm hintF
  calc
    Aᵀ * lyapPrimalIntegral A Rhs + lyapPrimalIntegral A Rhs * A
      = (∫ t in Ioi (0 : ℝ), Aᵀ * F t) + ∫ t in Ioi (0 : ℝ), F t * A := by
        rw [hcommL, hcommR]
    _ = ∫ t in Ioi (0 : ℝ), F' t := (integral_add hintL hintR).symm
    _ = -Rhs := hftc

/-- Under exponential decay of `A`, `lyapDualIntegral A Z` solves the dual continuous-time
Lyapunov equation `A Y + Y Aᵀ = -Z`. -/
theorem lyapDualIntegral_eq {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : HasExpDecay A) (Z : Matrix m m ℝ) :
    A * lyapDualIntegral A Z + lyapDualIntegral A Z * Aᵀ = -Z := by
  rw [lyapDualIntegral_eq_lyapPrimalIntegral_transpose]
  simpa [Matrix.transpose_transpose] using lyapPrimalIntegral_eq (hasExpDecay_transpose hA) Z

/-! ### General Parameter Derivative of the Trace Objective -/

private noncomputable def transposeCLM (m : Type*) [Fintype m] :
    Matrix m m ℝ →L[ℝ] Matrix m m ℝ :=
  (Matrix.transposeLinearEquiv m m ℝ ℝ).toLinearMap.toContinuousLinearMap

private noncomputable def traceCLM (m : Type*) [Fintype m] :
    Matrix m m ℝ →L[ℝ] ℝ :=
  (Matrix.traceLinearMap m ℝ ℝ).toContinuousLinearMap

/-- General implicit derivative of the Lyapunov trace objective `t ↦ tr(Z X(t))` when
`A(t)ᵀ X(t) + X(t) A(t) = -Rhs` near `θ` and `A(θ) Y + Y A(θ)ᵀ = -Z`. -/
theorem hasDerivAt_trace_lyap_general {m : Type*} [Fintype m]
    {A X : ℝ → Matrix m m ℝ} {A' X' Rhs Y Z : Matrix m m ℝ} {θ : ℝ}
    (hA : HasDerivAt A A' θ) (hX : HasDerivAt X X' θ)
    (hlyap : ∀ᶠ t in nhds θ, (A t)ᵀ * X t + X t * A t = -Rhs)
    (hdual : A θ * Y + Y * (A θ)ᵀ = -Z) :
    HasDerivAt (fun t ↦ Matrix.trace (Z * X t))
      (Matrix.trace (Y * (A'ᵀ * X θ + X θ * A'))) θ := by
  classical
  have hAt : HasDerivAt (fun t ↦ (A t)ᵀ) A'ᵀ θ :=
    (transposeCLM m).hasFDerivAt.comp_hasDerivAt θ hA
  have hdiff_lyap : HasDerivAt (fun t ↦ (A t)ᵀ * X t + X t * A t)
      (A'ᵀ * X θ + (A θ)ᵀ * X' + (X' * A θ + X θ * A')) θ :=
    (hAt.mul hX).add (hX.mul hA)
  have hconst_lyap : HasDerivAt (fun t ↦ (A t)ᵀ * X t + X t * A t) 0 θ :=
    (hasDerivAt_const θ (-Rhs)).congr_of_eventuallyEq hlyap
  have hX'_eq : (A θ)ᵀ * X' + X' * A θ = -(A'ᵀ * X θ + X θ * A') := by
    have h0 := hdiff_lyap.unique hconst_lyap
    exact eq_neg_of_add_eq_zero_right (by rw [← h0]; abel)
  have hZ : Z = -(A θ * Y + Y * (A θ)ᵀ) := by rw [← neg_neg Z, ← hdual]
  have htrace_id : Matrix.trace (Z * X') = Matrix.trace (Y * (A'ᵀ * X θ + X θ * A')) := by
    calc
      Matrix.trace (Z * X')
        = -(Matrix.trace (A θ * (Y * X')) + Matrix.trace (Y * ((A θ)ᵀ * X'))) := by
          rw [hZ, neg_mul, Matrix.trace_neg, add_mul, Matrix.trace_add,
            Matrix.mul_assoc (A θ) Y X', Matrix.mul_assoc Y (A θ)ᵀ X']
      _ = -Matrix.trace (Y * ((A θ)ᵀ * X' + X' * A θ)) := by
          rw [Matrix.trace_mul_comm (A θ) (Y * X'), Matrix.mul_assoc Y X' (A θ),
            add_comm, ← Matrix.trace_add, ← Matrix.mul_add]
      _ = Matrix.trace (Y * (A'ᵀ * X θ + X θ * A')) := by
          rw [hX'_eq, Matrix.mul_neg, Matrix.trace_neg, neg_neg]
  have htr : HasDerivAt (fun t ↦ Matrix.trace (Z * X t)) (Matrix.trace (Z * X')) θ :=
    (traceCLM m).hasFDerivAt.comp_hasDerivAt θ (hX.const_mul Z)
  exact htrace_id ▸ htr

/-- Symmetric-perturbation form (`\eqref{eq:grad_general}`) of the implicit derivative of
`t ↦ tr(Z X(t))` when `A'` is symmetric (`A'ᵀ = A'`). -/
theorem hasDerivAt_trace_lyap {m : Type*} [Fintype m]
    {A X : ℝ → Matrix m m ℝ} {A' X' Rhs Y Z : Matrix m m ℝ} {θ : ℝ}
    (hA : HasDerivAt A A' θ) (hA' : A'.IsSymm) (hX : HasDerivAt X X' θ)
    (hlyap : ∀ᶠ t in nhds θ, (A t)ᵀ * X t + X t * A t = -Rhs)
    (hdual : A θ * Y + Y * (A θ)ᵀ = -Z) :
    HasDerivAt (fun t ↦ Matrix.trace (Z * X t))
      (Matrix.trace (Y * (X θ * A' + A' * X θ))) θ := by
  have h := hasDerivAt_trace_lyap_general hA hX hlyap hdual
  have heq : A'ᵀ * X θ + X θ * A' = X θ * A' + A' * X θ := by
    rw [hA'.eq, add_comm]
  exact heq ▸ h

/-! ### Explicit Partial Derivatives with Respect to Viscosity and Position -/

/-- Phase-space modal damper vector `d(p) = [0; Φᵀ d̂(p)] ∈ ℝ^{2n}`. -/
@[expose] def damperModalVec {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (n + 2) → ℝ) (p : ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (0 : Fin n → ℝ) (Φᵀ *ᵥ modalHatVec x p)

/-- Definitional unfolding of `damperModalVec`. -/
theorem damperModalVec_def {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (n + 2) → ℝ) (p : ℝ) :
    damperModalVec Φ x p = Sum.elim (0 : Fin n → ℝ) (Φᵀ *ᵥ modalHatVec x p) := rfl

/-- Scaled phase-space derivative vector `w(p, v) = v • [0; Φᵀ d̂'(p)] ∈ ℝ^{2n}` away from mesh
nodes. -/
@[expose] def damperModalDerivVec {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (n + 2) → ℝ) (p v : ℝ) : Fin n ⊕ Fin n → ℝ :=
  v • Sum.elim (0 : Fin n → ℝ) (Φᵀ *ᵥ modalHatDerivVec x p)

/-- Definitional unfolding of `damperModalDerivVec`. -/
theorem damperModalDerivVec_def {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (n + 2) → ℝ) (p v : ℝ) :
    damperModalDerivVec Φ x p v = v • Sum.elim (0 : Fin n → ℝ) (Φᵀ *ᵥ modalHatDerivVec x p) := rfl

/-- Modal phase-space system matrix
`A(p, v) = [[0, Ω], [-Ω, -Φᵀ D(p, v) Φ]]` parameterized by damper positions `p` and viscosities
`v`. -/
@[expose] def systemMatrixOfParams {n r : ℕ} (ω : Fin n → ℝ)
    (Φ D₀ : Matrix (Fin n) (Fin n) ℝ) (x : Fin (n + 2) → ℝ) (p v : Fin r → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 (diagonal ω) (-diagonal ω) (-(Φᵀ * totalDampingMatrix D₀ x p v * Φ))

/-- Definitional unfolding of `systemMatrixOfParams`. -/
theorem systemMatrixOfParams_def {n r : ℕ} (ω : Fin n → ℝ)
    (Φ D₀ : Matrix (Fin n) (Fin n) ℝ) (x : Fin (n + 2) → ℝ) (p v : Fin r → ℝ) :
    systemMatrixOfParams ω Φ D₀ x p v =
      Matrix.fromBlocks 0 (diagonal ω) (-diagonal ω)
        (-(Φᵀ * totalDampingMatrix D₀ x p v * Φ)) := rfl

private lemma transpose_mul_vecMulVec_mul {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ)
    (u w : Fin n → ℝ) :
    Φᵀ * vecMulVec u w * Φ = vecMulVec (Φᵀ *ᵥ u) (Φᵀ *ᵥ w) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring

/-- Rank-one decomposition of `systemMatrixOfParams` into the un-damped/internal baseline plus
`∑ k, v k • d(p k) d(p k)ᵀ`. -/
theorem systemMatrixOfParams_eq_sub_sum {n r : ℕ} (ω : Fin n → ℝ)
    (Φ D₀ : Matrix (Fin n) (Fin n) ℝ) (x : Fin (n + 2) → ℝ) (p v : Fin r → ℝ) :
    systemMatrixOfParams ω Φ D₀ x p v =
      Matrix.fromBlocks 0 (diagonal ω) (-diagonal ω) (-(Φᵀ * D₀ * Φ)) -
        ∑ k : Fin r, v k • vecMulVec (damperModalVec Φ x (p k)) (damperModalVec Φ x (p k)) := by
  ext a b
  have hsum : Φᵀ * totalDampingMatrix D₀ x p v * Φ =
      Φᵀ * D₀ * Φ + ∑ k : Fin r,
        v k • vecMulVec (Φᵀ *ᵥ modalHatVec x (p k)) (Φᵀ *ᵥ modalHatVec x (p k)) := by
    simp only [totalDampingMatrix_def, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      transpose_mul_vecMulVec_mul]
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      simp [systemMatrixOfParams, damperModalVec, Matrix.fromBlocks,
        Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
    | inr j =>
      simp [systemMatrixOfParams, damperModalVec, Matrix.fromBlocks,
        Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
  | inr i =>
    cases b with
    | inl j =>
      simp [systemMatrixOfParams, damperModalVec, Matrix.fromBlocks,
        Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
    | inr j =>
      simp only [systemMatrixOfParams, Matrix.fromBlocks_apply₂₂, hsum, neg_add,
        Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.sum_apply,
        Matrix.smul_apply, damperModalVec, Sum.elim_inr, Matrix.vecMulVec_apply, smul_eq_mul]
      ring

/-- Partial derivative of `systemMatrixOfParams` with respect to the `i`-th damper viscosity
`v i`: `∂A/∂v_i = -d_i d_iᵀ`. -/
theorem hasDerivAt_systemMatrix_viscosity {n r : ℕ} (ω : Fin n → ℝ)
    (Φ D₀ : Matrix (Fin n) (Fin n) ℝ) (x : Fin (n + 2) → ℝ) (p v : Fin r → ℝ) (i : Fin r) :
    HasDerivAt (fun s : ℝ ↦ systemMatrixOfParams ω Φ D₀ x p (Function.update v i s))
      (-vecMulVec (damperModalVec Φ x (p i)) (damperModalVec Φ x (p i))) (v i) := by
  set D_i := vecMulVec (damperModalVec Φ x (p i)) (damperModalVec Φ x (p i))
  set A₀ := Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ)
    (diagonal ω) (-diagonal ω) (-(Φᵀ * D₀ * Φ))
  set R := ∑ k ∈ Finset.univ.erase i,
    v k • vecMulVec (damperModalVec Φ x (p k)) (damperModalVec Φ x (p k))
  have hfun : (fun s : ℝ ↦ systemMatrixOfParams ω Φ D₀ x p (Function.update v i s)) =
      fun s : ℝ ↦ (A₀ - R) - s • D_i := by
    ext s a b
    rw [systemMatrixOfParams_eq_sub_sum]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun k : Fin r ↦ Function.update v i s k •
        vecMulVec (damperModalVec Φ x (p k)) (damperModalVec Φ x (p k)))
      (Finset.mem_univ i)
    rw [← hsplit, Function.update_self]
    have herase : ∑ k ∈ Finset.univ.erase i, Function.update v i s k •
        vecMulVec (damperModalVec Φ x (p k)) (damperModalVec Φ x (p k)) = R := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [herase]
    simp only [A₀, D_i, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  have hd : HasDerivAt (fun s : ℝ ↦ (A₀ - R) - s • D_i) (0 - (1 : ℝ) • D_i) (v i) :=
    (hasDerivAt_const (v i) (A₀ - R)).sub ((hasDerivAt_id (v i)).smul_const D_i)
  simpa using hd

/-- Rank-one trace identity `tr((u wᵀ) M) = wᵀ M u`. -/
theorem trace_vecMulVec_mul {ι : Type*} [Fintype ι] (u w : ι → ℝ) (M : Matrix ι ι ℝ) :
    Matrix.trace (vecMulVec u w * M) = dotProduct w (M *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Rank-one trace reduction (`\eqref{derfonvi}`) for the viscosity gradient component:
`-tr(d_i d_iᵀ (Y X + X Y)) = -d_iᵀ (Y X + X Y) d_i`. -/
theorem traceGradViscosity {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) (x : Fin (n + 2) → ℝ)
    (p : ℝ) (X Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    -Matrix.trace (vecMulVec (damperModalVec Φ x p) (damperModalVec Φ x p) * (Y * X + X * Y)) =
      -dotProduct (damperModalVec Φ x p) ((Y * X + X * Y) *ᵥ damperModalVec Φ x p) := by
  rw [trace_vecMulVec_mul]

private lemma trace_mul_neg_symm {ι : Type*} [Fintype ι] (Y X M : Matrix ι ι ℝ) :
    Matrix.trace (Y * (X * (-M) + (-M) * X)) = -Matrix.trace (M * (Y * X + X * Y)) := by
  calc
    Matrix.trace (Y * (X * (-M) + (-M) * X))
      = -(Matrix.trace (Y * (X * M)) + Matrix.trace (Y * (M * X))) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.trace_add,
          Matrix.trace_neg]
        ring
    _ = -(Matrix.trace (M * (Y * X)) + Matrix.trace (M * (X * Y))) := by
        rw [← Matrix.mul_assoc Y X M, Matrix.trace_mul_comm (Y * X) M,
          ← Matrix.mul_assoc Y M X, Matrix.trace_mul_comm (Y * M) X,
          ← Matrix.mul_assoc X Y M, Matrix.trace_mul_comm (X * Y) M]
    _ = -Matrix.trace (M * (Y * X + X * Y)) := by
        rw [← Matrix.trace_add, ← Matrix.mul_add]

/-- Full partial derivative `\eqref{derfonvi}` of the Lyapunov trace objective with respect to
damper viscosity `v_i`. -/
theorem hasDerivAt_trace_lyap_viscosity {n r : ℕ} (ω : Fin n → ℝ)
    (Φ D₀ : Matrix (Fin n) (Fin n) ℝ) (x : Fin (n + 2) → ℝ) (p v : Fin r → ℝ) (i : Fin r)
    {X : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {X' Rhs Y Z : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hX : HasDerivAt X X' (v i))
    (hlyap : ∀ᶠ s in nhds (v i),
      (systemMatrixOfParams ω Φ D₀ x p (Function.update v i s))ᵀ * X s +
        X s * systemMatrixOfParams ω Φ D₀ x p (Function.update v i s) = -Rhs)
    (hdual : systemMatrixOfParams ω Φ D₀ x p v * Y +
      Y * (systemMatrixOfParams ω Φ D₀ x p v)ᵀ = -Z) :
    HasDerivAt (fun s : ℝ ↦ Matrix.trace (Z * X s))
      (-dotProduct (damperModalVec Φ x (p i))
        ((Y * X (v i) + X (v i) * Y) *ᵥ damperModalVec Φ x (p i))) (v i) := by
  set d_i := damperModalVec Φ x (p i)
  have hA := hasDerivAt_systemMatrix_viscosity ω Φ D₀ x p v i
  have hA_eq : systemMatrixOfParams ω Φ D₀ x p (Function.update v i (v i)) =
      systemMatrixOfParams ω Φ D₀ x p v := by
    simp
  have hsymm : (-vecMulVec d_i d_i).IsSymm := by
    ext a b
    simp [Matrix.vecMulVec_apply, mul_comm]
  have htr := hasDerivAt_trace_lyap hA hsymm hX hlyap (hA_eq ▸ hdual)
  have hval : Matrix.trace (Y * (X (v i) * (-vecMulVec d_i d_i) + (-vecMulVec d_i d_i) * X (v i))) =
      -dotProduct d_i ((Y * X (v i) + X (v i) * Y) *ᵥ d_i) := by
    rw [trace_mul_neg_symm, traceGradViscosity]
  exact hval ▸ htr

/-- Away from mesh nodes (`p ∈ (x_k, x_{k+1})`), every `P1` hat function `hatFun x j` is
differentiable at `p` with derivative `hatFunDeriv x j p`. -/
theorem hasDerivAt_hatFun_of_mem_openInterval {L : ℝ} {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : IsValidMesh L (n + 1) x) (k : Fin (n + 1)) {p : ℝ}
    (hp1 : x ⟨k.1, by omega⟩ < p) (hp2 : p < x ⟨k.1 + 1, by omega⟩) (j : Fin n) :
    HasDerivAt (hatFun x j) (hatFunDeriv x j p) p := by
  by_cases hkj1 : k.1 < j.1
  · apply hasDerivAt_hatFun_outside hx j
    left
    exact hp2.trans_le (hx.strictMono.monotone (Fin.mk_le_mk.mpr (by omega)))
  · by_cases hkj2 : k.1 = j.1
    · have hleft : leftNode x j < p := (congrArg x (Fin.ext hkj2.symm)).trans_lt hp1
      have hcenter : p < centerNode x j := hp2.trans_eq (congrArg x (Fin.ext (by dsimp; omega)))
      exact hasDerivAt_hatFun_left x j hleft hcenter
    · by_cases hkj3 : k.1 = j.1 + 1
      · have hcenter : centerNode x j < p := (congrArg x (Fin.ext hkj3.symm)).trans_lt hp1
        have hright : p < rightNode x j := hp2.trans_eq (congrArg x (Fin.ext (by dsimp; omega)))
        exact hasDerivAt_hatFun_right x j hcenter hright
      · apply hasDerivAt_hatFun_outside hx j
        right
        have hge : j.1 + 2 ≤ k.1 := by omega
        exact (hx.strictMono.monotone (Fin.mk_le_mk.mpr hge)).trans_lt hp1

private noncomputable def modalEmbedCLM {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n ⊕ Fin n → ℝ) :=
  { toFun := fun u ↦ Sum.elim (0 : Fin n → ℝ) (Φᵀ *ᵥ u)
    map_add' := fun u w ↦ by
      ext a
      cases a <;> simp [mulVec_add]
    map_smul' := fun c u ↦ by
      ext a
      cases a <;> simp [mulVec_smul]
    cont := by
      refine continuous_pi fun a ↦ ?_
      cases a with
      | inl i => exact continuous_const
      | inr i =>
        change Continuous fun u : Fin n → ℝ ↦ ∑ j : Fin n, Φ j i * u j
        fun_prop }

private lemma hasDerivAt_damperModalVec {L : ℝ} {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ)
    {x : Fin (n + 2) → ℝ} (hx : IsValidMesh L (n + 1) x) (k : Fin (n + 1)) {p : ℝ}
    (hp1 : x ⟨k.1, by omega⟩ < p) (hp2 : p < x ⟨k.1 + 1, by omega⟩) :
    HasDerivAt (damperModalVec Φ x)
      (Sum.elim (0 : Fin n → ℝ) (Φᵀ *ᵥ modalHatDerivVec x p)) p := by
  have hsum_eq : modalHatVec x = fun q : ℝ ↦ ∑ j : Fin n, hatFun x j q • Pi.single j (1 : ℝ) := by
    ext q i
    simp [modalHatVec_apply, Pi.single_apply]
  have hsum_deriv : modalHatDerivVec x p =
      ∑ j : Fin n, hatFunDeriv x j p • Pi.single j (1 : ℝ) := by
    ext i
    simp [modalHatDerivVec_apply, Pi.single_apply]
  have hhat : HasDerivAt (modalHatVec x) (modalHatDerivVec x p) p := by
    rw [hsum_eq, hsum_deriv]
    exact HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_hatFun_of_mem_openInterval hx k hp1 hp2 j).smul_const
        (Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ))
  exact (modalEmbedCLM Φ).hasFDerivAt.comp_hasDerivAt p hhat

private lemma hasDerivAt_vecMulVec_self {n : ℕ}
    {u : ℝ → Fin n ⊕ Fin n → ℝ} {u' : Fin n ⊕ Fin n → ℝ} {p : ℝ} (hu : HasDerivAt u u' p) :
    HasDerivAt (fun q : ℝ ↦ vecMulVec (u q) (u q)) (vecMulVec u' (u p) + vecMulVec (u p) u') p := by
  have hcoord : ∀ a : Fin n ⊕ Fin n, HasDerivAt (fun q : ℝ ↦ u q a) (u' a) p := by
    intro a
    let projA : (Fin n ⊕ Fin n → ℝ) →L[ℝ] ℝ := (LinearMap.proj a).toContinuousLinearMap
    exact projA.hasFDerivAt.comp_hasDerivAt p hu
  have hsum_eq : (fun q : ℝ ↦ vecMulVec (u q) (u q)) =
      fun q : ℝ ↦ ∑ a, ∑ b, (u q a * u q b) • Matrix.single a b (1 : ℝ) := by
    ext q a b
    cases a <;> cases b <;>
      simp [Matrix.vecMulVec_apply, Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hsum_deriv : vecMulVec u' (u p) + vecMulVec (u p) u' =
      ∑ a, ∑ b, (u' a * u p b + u p a * u' b) • Matrix.single a b (1 : ℝ) := by
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.vecMulVec_apply, Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [hsum_eq, hsum_deriv]
  exact HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦
    ((hcoord a).mul (hcoord b)).smul_const (Matrix.single a b (1 : ℝ))

/-- Partial derivative of `systemMatrixOfParams` with respect to the `i`-th damper position
`p i` inside an open mesh interval `(x_k, x_{k+1})`:
`∂A/∂p_i = -(w_i d_iᵀ + d_i w_iᵀ)` where `w_i = v_i d'(p_i)`. -/
theorem hasDerivAt_systemMatrix_position {L : ℝ} {n r : ℕ} (ω : Fin n → ℝ)
    (Φ D₀ : Matrix (Fin n) (Fin n) ℝ) {x : Fin (n + 2) → ℝ} (hx : IsValidMesh L (n + 1) x)
    (k : Fin (n + 1)) (p v : Fin r → ℝ) (i : Fin r)
    (hp1 : x ⟨k.1, by omega⟩ < p i) (hp2 : p i < x ⟨k.1 + 1, by omega⟩) :
    HasDerivAt (fun q : ℝ ↦ systemMatrixOfParams ω Φ D₀ x (Function.update p i q) v)
      (-(vecMulVec (damperModalDerivVec Φ x (p i) (v i)) (damperModalVec Φ x (p i)) +
        vecMulVec (damperModalVec Φ x (p i)) (damperModalDerivVec Φ x (p i) (v i)))) (p i) := by
  set d_i := damperModalVec Φ x (p i)
  set w_i := damperModalDerivVec Φ x (p i) (v i)
  set A₀ := Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ)
    (diagonal ω) (-diagonal ω) (-(Φᵀ * D₀ * Φ))
  set R := ∑ m ∈ Finset.univ.erase i,
    v m • vecMulVec (damperModalVec Φ x (p m)) (damperModalVec Φ x (p m))
  have hfun : (fun q : ℝ ↦ systemMatrixOfParams ω Φ D₀ x (Function.update p i q) v) =
      fun q : ℝ ↦ (A₀ - R) - v i • vecMulVec (damperModalVec Φ x q) (damperModalVec Φ x q) := by
    ext q a b
    rw [systemMatrixOfParams_eq_sub_sum]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun m : Fin r ↦ v m •
        vecMulVec (damperModalVec Φ x (Function.update p i q m))
          (damperModalVec Φ x (Function.update p i q m)))
      (Finset.mem_univ i)
    rw [← hsplit, Function.update_self]
    have herase : ∑ m ∈ Finset.univ.erase i, v m •
        vecMulVec (damperModalVec Φ x (Function.update p i q m))
          (damperModalVec Φ x (Function.update p i q m)) = R := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    rw [herase]
    simp only [A₀, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  have hd_vec := hasDerivAt_damperModalVec Φ hx k hp1 hp2
  have hd_outer := (hasDerivAt_vecMulVec_self hd_vec).const_smul (v i)
  have hd_sub := (hasDerivAt_const (p i) (A₀ - R)).sub hd_outer
  have hscale : (0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) -
      v i • (vecMulVec (Sum.elim (0 : Fin n → ℝ) (Φᵀ *ᵥ modalHatDerivVec x (p i))) d_i +
        vecMulVec d_i (Sum.elim (0 : Fin n → ℝ) (Φᵀ *ᵥ modalHatDerivVec x (p i)))) =
      -(vecMulVec w_i d_i + vecMulVec d_i w_i) := by
    ext a b
    simp only [zero_sub, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, w_i, damperModalDerivVec, Pi.smul_apply]
    ring
  exact hscale ▸ hd_sub

/-- Rank-two trace reduction (`\eqref{derfonpi}`) for the damper-position gradient component:
`-tr((w_i d_iᵀ + d_i w_iᵀ)(Y X + X Y))`
`= -(d_iᵀ Y X w_i + w_iᵀ Y X d_i + d_iᵀ X Y w_i + w_iᵀ X Y d_i)`. -/
theorem traceGradPosition {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ) (x : Fin (n + 2) → ℝ)
    (p v : ℝ) (X Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    -Matrix.trace ((vecMulVec (damperModalDerivVec Φ x p v) (damperModalVec Φ x p) +
        vecMulVec (damperModalVec Φ x p) (damperModalDerivVec Φ x p v)) * (Y * X + X * Y)) =
      -(dotProduct (damperModalVec Φ x p) ((Y * X) *ᵥ damperModalDerivVec Φ x p v) +
        dotProduct (damperModalDerivVec Φ x p v) ((Y * X) *ᵥ damperModalVec Φ x p) +
        dotProduct (damperModalVec Φ x p) ((X * Y) *ᵥ damperModalDerivVec Φ x p v) +
        dotProduct (damperModalDerivVec Φ x p v) ((X * Y) *ᵥ damperModalVec Φ x p)) := by
  set d_i := damperModalVec Φ x p
  set w_i := damperModalDerivVec Φ x p v
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_add,
    trace_vecMulVec_mul w_i d_i (Y * X), trace_vecMulVec_mul w_i d_i (X * Y),
    trace_vecMulVec_mul d_i w_i (Y * X), trace_vecMulVec_mul d_i w_i (X * Y)]
  ring

/-- Full partial derivative `\eqref{derfonpi}` of the Lyapunov trace objective with respect to
damper position `p_i` inside an open mesh interval `(x_k, x_{k+1})`. -/
theorem hasDerivAt_trace_lyap_position {L : ℝ} {n r : ℕ} (ω : Fin n → ℝ)
    (Φ D₀ : Matrix (Fin n) (Fin n) ℝ) {x : Fin (n + 2) → ℝ} (hx : IsValidMesh L (n + 1) x)
    (k : Fin (n + 1)) (p v : Fin r → ℝ) (i : Fin r)
    (hp1 : x ⟨k.1, by omega⟩ < p i) (hp2 : p i < x ⟨k.1 + 1, by omega⟩)
    {X : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    {X' Rhs Y Z : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hX : HasDerivAt X X' (p i))
    (hlyap : ∀ᶠ q in nhds (p i),
      (systemMatrixOfParams ω Φ D₀ x (Function.update p i q) v)ᵀ * X q +
        X q * systemMatrixOfParams ω Φ D₀ x (Function.update p i q) v = -Rhs)
    (hdual : systemMatrixOfParams ω Φ D₀ x p v * Y +
      Y * (systemMatrixOfParams ω Φ D₀ x p v)ᵀ = -Z) :
    HasDerivAt (fun q : ℝ ↦ Matrix.trace (Z * X q))
      (-(dotProduct (damperModalVec Φ x (p i))
          ((Y * X (p i)) *ᵥ damperModalDerivVec Φ x (p i) (v i)) +
        dotProduct (damperModalDerivVec Φ x (p i) (v i))
          ((Y * X (p i)) *ᵥ damperModalVec Φ x (p i)) +
        dotProduct (damperModalVec Φ x (p i))
          ((X (p i) * Y) *ᵥ damperModalDerivVec Φ x (p i) (v i)) +
        dotProduct (damperModalDerivVec Φ x (p i) (v i))
          ((X (p i) * Y) *ᵥ damperModalVec Φ x (p i)))) (p i) := by
  set d_i := damperModalVec Φ x (p i)
  set w_i := damperModalDerivVec Φ x (p i) (v i)
  set M_i := vecMulVec w_i d_i + vecMulVec d_i w_i
  have hA := hasDerivAt_systemMatrix_position ω Φ D₀ hx k p v i hp1 hp2
  have hA_eq : systemMatrixOfParams ω Φ D₀ x (Function.update p i (p i)) v =
      systemMatrixOfParams ω Φ D₀ x p v := by
    simp
  have hsymm : (-M_i).IsSymm := by
    ext a b
    simp only [M_i, Matrix.transpose_apply, Matrix.neg_apply, Matrix.add_apply,
      Matrix.vecMulVec_apply]
    ring
  have htr := hasDerivAt_trace_lyap hA hsymm hX hlyap (hA_eq ▸ hdual)
  have hval : Matrix.trace (Y * (X (p i) * (-M_i) + (-M_i) * X (p i))) =
      -(dotProduct d_i ((Y * X (p i)) *ᵥ w_i) + dotProduct w_i ((Y * X (p i)) *ᵥ d_i) +
        dotProduct d_i ((X (p i) * Y) *ᵥ w_i) + dotProduct w_i ((X (p i) * Y) *ᵥ d_i)) := by
    rw [trace_mul_neg_symm, traceGradPosition]
  exact hval ▸ htr

/-! ### Armijo Backtracking Line Search Descent (Algorithm 1) -/

/-- Armijo sufficient decrease condition `f(θ - α g) ≤ f(θ) - σ α ‖g‖₂²` from Algorithm 1. -/
@[expose] def ArmijoCondition {m : Type*} [Fintype m] (f : (m → ℝ) → ℝ)
    (θ g : m → ℝ) (σ α : ℝ) : Prop :=
  f (θ - α • g) ≤ f θ - σ * α * dotProduct g g

/-- Definitional unfolding of `ArmijoCondition`. -/
theorem armijoCondition_def {m : Type*} [Fintype m] (f : (m → ℝ) → ℝ)
    (θ g : m → ℝ) (σ α : ℝ) :
    ArmijoCondition f θ g σ α ↔ f (θ - α • g) ≤ f θ - σ * α * dotProduct g g :=
  Iff.rfl

private lemma dotProduct_self_pos_of_ne_zero {m : Type*} [Fintype m] {g : m → ℝ} (hg : g ≠ 0) :
    0 < dotProduct g g := by
  have hne : ∃ i : m, g i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hg (funext hall)
  obtain ⟨i₀, hi₀⟩ := hne
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (g i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩

/-- Existence of a strictly decreasing Armijo step size interval `(0, α₀)` at any differentiable
point `θ` with nonzero gradient `g` and Armijo constant `σ < 1`. -/
theorem exists_armijo_step {m : Type*} [Fintype m] {f : (m → ℝ) → ℝ}
    {f' : (m → ℝ) →L[ℝ] ℝ} {θ g : m → ℝ} {σ : ℝ}
    (hf : HasFDerivAt f f' θ) (hgrad : ∀ h : m → ℝ, f' h = dotProduct g h)
    (hg : g ≠ 0) (hσ : σ < 1) :
    ∃ α₀ > 0, ∀ α ∈ Ioo (0 : ℝ) α₀, ArmijoCondition f θ g σ α ∧ f (θ - α • g) < f θ := by
  set S := dotProduct g g
  have hS : 0 < S := dotProduct_self_pos_of_ne_zero hg
  set φ : ℝ → ℝ := fun α ↦ f (θ - α • g)
  have hφ_deriv : HasDerivAt φ (-S) 0 := by
    have hcurve : HasDerivAt (fun α : ℝ ↦ θ - α • g) (-g) 0 := by
      have hsub : HasDerivAt (fun α : ℝ ↦ θ - α • g) (0 - (1 : ℝ) • g) 0 :=
        (hasDerivAt_const (0 : ℝ) θ).sub ((hasDerivAt_id (0 : ℝ)).smul_const g)
      simpa using hsub
    have hθ0 : θ - (0 : ℝ) • g = θ := by simp
    have hcomp : HasDerivAt (fun α : ℝ ↦ f (θ - α • g)) (f' (-g)) 0 :=
      (hθ0.symm ▸ hf).comp_hasDerivAt (0 : ℝ) hcurve
    have hval : f' (-g) = -S := by
      rw [hgrad (-g), dotProduct_neg]
    exact hval ▸ hcomp
  have hslope := hasDerivAt_iff_tendsto_slope.mp hφ_deriv
  have hslope_Ioi : Tendsto (fun α : ℝ ↦ (φ α - φ 0) / α) (nhdsWithin 0 (Ioi (0 : ℝ)))
      (nhds (-S)) := by
    have hsub : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhdsWithin 0 {(0 : ℝ)}ᶜ :=
      nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx
    exact (hslope.mono_left hsub).congr fun α ↦ by simp [slope_def_field, φ]
  have hlt_bound : -S < min (-σ * S) 0 := by
    refine lt_min ?_ (neg_lt_zero.mpr hS)
    have h1 : 0 < (1 - σ) * S := mul_pos (sub_pos.mpr hσ) hS
    linarith
  have hev := (tendsto_order.mp hslope_Ioi).2 (min (-σ * S) 0) hlt_bound
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨α₀, hα₀, hball⟩ := hev
  refine ⟨α₀, hα₀, fun α hα ↦ ?_⟩
  have hdist : dist α 0 < α₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hα.1]
    exact hα.2
  have hquot : (φ α - φ 0) / α < min (-σ * S) 0 := hball hdist hα.1
  have hmul : φ α - φ 0 < min (-σ * S) 0 * α := (div_lt_iff₀ hα.1).mp hquot
  have hφ0 : φ 0 = f θ := by simp [φ]
  refine ⟨?_, ?_⟩
  · rw [ArmijoCondition]
    have hle1 : min (-σ * S) 0 * α ≤ (-σ * S) * α :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hα.1.le
    have hle2 : f (θ - α • g) - f θ ≤ (-σ * S) * α := by
      simpa [φ, hφ0] using hmul.le.trans hle1
    linarith [show (-σ * S) * α = -(σ * α * dotProduct g g) by simp [S]; ring]
  · have hle1 : min (-σ * S) 0 * α ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) hα.1.le
    have hlt2 : f (θ - α • g) - f θ < 0 := by
      simpa [φ, hφ0] using hmul.trans_le hle1
    linarith

/-- Geometric backtracking termination (Algorithm 1 `while` loop): for `β ∈ (0, 1)` and initial
step `α_init > 0`, finitely many reductions `α = β ^ k * α_init` yield an Armijo descent step. -/
theorem exists_backtracking_step {m : Type*} [Fintype m] {f : (m → ℝ) → ℝ}
    {f' : (m → ℝ) →L[ℝ] ℝ} {θ g : m → ℝ} {σ β α_init : ℝ}
    (hf : HasFDerivAt f f' θ) (hgrad : ∀ h : m → ℝ, f' h = dotProduct g h)
    (hg : g ≠ 0) (hσ : σ < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hα_init : 0 < α_init) :
    ∃ k : ℕ, ArmijoCondition f θ g σ (β ^ k * α_init) ∧
      f (θ - (β ^ k * α_init) • g) < f θ := by
  obtain ⟨α₀, hα₀, hstep⟩ := exists_armijo_step hf hgrad hg hσ
  have htend : Tendsto (fun k : ℕ ↦ β ^ k * α_init) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).mul_const α_init
  obtain ⟨k, hk⟩ := ((tendsto_order.mp htend).2 α₀ hα₀).exists
  have hpos : 0 < β ^ k * α_init := mul_pos (pow_pos hβ0 k) hα_init
  exact ⟨k, hstep (β ^ k * α_init) ⟨hpos, hk⟩⟩

end Papers.arxiv_2606_17748

end
