module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeongbin Jo, "McLachlan-projected reduced
   dynamics for ill-posed Schrödingerized backward diffusion", arXiv:2605.17996,
   https://arxiv.org/abs/2605.17996v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jeongbin Jo,
"McLachlan-projected reduced dynamics for ill-posed Schrödingerized backward diffusion",
arXiv:2605.17996 (v1), https://arxiv.org/abs/2605.17996v1.
Original paper copyright (c) 2026 Jeongbin Jo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2605_17996/README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.McLachlanProjection.Perturbation
public import Papers.arxiv_2605_17996.ProjectedDynamics

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Sampled Pencil Perturbations, Total Layered Error Decomposition, and Spectral Flooring

This module formalizes Section IV.B (`Sampled pencil perturbations`), Section IV.C
(`Total error decomposition`), and the spectral-flooring regularization analysis of Section VI.B
(`Masking Hamiltonian Shot Noise`) of Jeongbin Jo, *McLachlan-projected reduced dynamics for
ill-posed Schrödingerized backward diffusion* (`arXiv:2605.17996v1`).

## Main declarations

* **Section IV.B — Sampled pencil perturbations**:
  `Papers.arxiv_2605_17996.sampledGeneratorPerturbationBound`,
  `Papers.arxiv_2605_17996.sampledGeneratorPerturbationBound_def`,
  `Papers.arxiv_2605_17996.sampled_generator_perturbation_bound`,
  `Papers.arxiv_2605_17996.sampled_generator_perturbation_bound_frame`,
  `Papers.arxiv_2605_17996.sampled_coefficient_perturbation_bound`,
  `Papers.arxiv_2605_17996.sampled_coefficient_perturbation_bound_combined`, and
  `Papers.arxiv_2605_17996.orthonormal_frame_sampled_generator_perturbation_bound`.
* **Section IV.C — Total layered physical error decomposition**:
  `Papers.arxiv_2605_17996.sampledReducedState`,
  `Papers.arxiv_2605_17996.sampledReducedState_def`,
  `Papers.arxiv_2605_17996.ofLp_sampledReducedState`,
  `Papers.arxiv_2605_17996.projectionError`,
  `Papers.arxiv_2605_17996.projectionError_def`,
  `Papers.arxiv_2605_17996.samplingError`,
  `Papers.arxiv_2605_17996.samplingError_def`,
  `Papers.arxiv_2605_17996.samplingError_nonneg`,
  `Papers.arxiv_2605_17996.recoveredSampledApprox`,
  `Papers.arxiv_2605_17996.recoveredSampledApprox_def`,
  `Papers.arxiv_2605_17996.layered_physical_error_bound`,
  `Papers.arxiv_2605_17996.layered_physical_error_bound_with_sampling`, and
  `Papers.arxiv_2605_17996.layered_physical_error_bound_backwardDiffusion_fourierLift`.
* **Section VI.B — Spectral eigenvalue flooring of ill-conditioned sampled overlaps**:
  `Papers.arxiv_2605_17996.floored_sampled_pencil_perturbation_bound` and
  `Papers.arxiv_2605_17996.floored_regularization_regimes_benchmark`.

## Source correspondence

* `main.tex`:
  * `\label{sec:error}` (Section IV.B): `\label{prop:sampling}`, and the
    orthonormalization remark (lines 360–364).
  * `\label{sec:error}` (Section IV.C): `\label{cor:layered-error}` and
    `\label{eq:total-error}`.
  * `\label{sec:numerics}` (Section VI.B): spectral eigenvalue flooring regularization of
    ill-conditioned overlaps $S_\star, \widehat{S}_\star$ (lines 540–543).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Matrix
export PaperLib.Matrix (
  isUnit_add_and_l2_opNorm_inv_le_of_mul_lt_one l2_opNorm_pencilGenerator_sub_le
  hermitianFloor exists_small_frobenius_large_precond_and_floored_lt_one_fin_two
)
namespace PosDef
export PaperLib.Matrix.PosDef (
  posDef_add_of_isHermitian_of_l2_opNorm_inv_mul_lt_one norm_pencilODE_sub_le
)
end PosDef
namespace IsHermitian
export PaperLib.Matrix.IsHermitian (
  posDef_hermitianFloor isHermitian_hermitianFloor l2_opNorm_inv_hermitianFloor_le
)
end IsHermitian
end Matrix

namespace Papers.arxiv_2605_17996

/-! ### 1. Sampled Pencil Perturbations (Section IV.B) -/

section SampledPencilPerturbations

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Upper-bound expression
$\frac{\lVert S^{-1}\rVert_2}{1 - \lVert S^{-1}\Delta S\rVert_2}
\bigl(\lVert \Delta H\rVert_2 + \lVert \Delta S\rVert_2 \, \lVert S^{-1} H_K\rVert_2\bigr)$
governing the sampled reduced pencil generator perturbation $\lVert \widehat{G} - G\rVert_2$. -/
noncomputable def sampledGeneratorPerturbationBound
    (S H_K ΔS ΔH : Matrix m m ℂ) : ℝ :=
  (‖S⁻¹‖ / (1 - ‖S⁻¹ * ΔS‖)) * (‖ΔH‖ + ‖ΔS‖ * ‖S⁻¹ * H_K‖)

/-- Definitional unfolding of `Papers.arxiv_2605_17996.sampledGeneratorPerturbationBound`. -/
theorem sampledGeneratorPerturbationBound_def
    (S H_K ΔS ΔH : Matrix m m ℂ) :
    sampledGeneratorPerturbationBound S H_K ΔS ΔH =
      (‖S⁻¹‖ / (1 - ‖S⁻¹ * ΔS‖)) * (‖ΔH‖ + ‖ΔS‖ * ‖S⁻¹ * H_K‖) := rfl

/-- **Sampled-pencil generator perturbation bound**: for nonsingular overlap $S$ and perturbed
pencil $\widehat{S} = S + \Delta S$, $\widehat{H}_K = H_K + \Delta H$ satisfying
$\lVert S^{-1} \Delta S\rVert_2 < 1$, $\widehat{S}$ is invertible and the sampled generator
$\widehat{G} = \widehat{S}^{-1} \widehat{H}_K$ obeys
$\lVert \widehat{G} - G\rVert_2 \le \frac{\lVert S^{-1}\rVert_2}{1 - \lVert S^{-1}\Delta S\rVert_2}
(\lVert \Delta H\rVert_2 + \lVert \Delta S\rVert_2 \lVert G\rVert_2)$ where $G = S^{-1} H_K$. -/
theorem sampled_generator_perturbation_bound {S ΔS : Matrix m m ℂ}
    (hS : IsUnit S) (hΔ : ‖S⁻¹ * ΔS‖ < 1) (H_K ΔH : Matrix m m ℂ) :
    IsUnit (S + ΔS) ∧
      ‖(S + ΔS)⁻¹ * (H_K + ΔH) - S⁻¹ * H_K‖ ≤
        sampledGeneratorPerturbationBound S H_K ΔS ΔH := by
  refine ⟨(Matrix.isUnit_add_and_l2_opNorm_inv_le_of_mul_lt_one hS hΔ).1, ?_⟩
  rw [sampledGeneratorPerturbationBound_def]
  exact Matrix.l2_opNorm_pencilGenerator_sub_le hS hΔ H_K ΔH

/-- **Frame-level sampled generator perturbation bound**: specialization of
`sampled_generator_perturbation_bound` to the exact frame pencil $(S_V, H_V) =
(V^\dagger V, V^\dagger H V)$ of a full-column-rank frame $V \in \mathbb{C}^{M \times m}$. -/
theorem sampled_generator_perturbation_bound_frame {M : Type*} [Fintype M]
    {V : Matrix M m ℂ} (hV : Function.Injective V.mulVec) (H : Matrix M M ℂ)
    {ΔS : Matrix m m ℂ} (hΔ : ‖(V.mclachlanGram)⁻¹ * ΔS‖ < 1) (ΔH : Matrix m m ℂ) :
    IsUnit (V.mclachlanGram + ΔS) ∧
      ‖(V.mclachlanGram + ΔS)⁻¹ * (V.mclachlanProjOp H + ΔH) - V.mclachlanGenerator H‖ ≤
        sampledGeneratorPerturbationBound V.mclachlanGram (V.mclachlanProjOp H) ΔS ΔH := by
  rw [Matrix.mclachlanGenerator_def]
  exact sampled_generator_perturbation_bound (Matrix.isUnit_mclachlanGram hV) hΔ
    (V.mclachlanProjOp H) ΔH

/-- **Sampled-pencil coefficient trajectory perturbation bound**: when $S \succ 0$ is positive
definite, $H_K, \Delta S, \Delta H$ are Hermitian, and $\lVert S^{-1} \Delta S\rVert_2 < 1$,
solutions $c$ and $\widehat{c}$ of $i \dot{c} = G c$ and $i \dot{\widehat{c}} = \widehat{G}
\widehat{c}$ starting from the same initial state $c(0) = \widehat{c}(0)$ satisfy
$\lVert \widehat{c}(t) - c(t)\rVert_2 \le t \sqrt{\kappa(S)\kappa(\widehat{S})} \,
\lVert \widehat{G} - G\rVert_2 \, \lVert c(0)\rVert_2$ for all $t \ge 0$. -/
theorem sampled_coefficient_perturbation_bound {S H_K ΔS ΔH : Matrix m m ℂ}
    (hS : S.PosDef) (hHK : H_K.IsHermitian) (hΔS : ΔS.IsHermitian) (hΔH : ΔH.IsHermitian)
    (hΔ : ‖S⁻¹ * ΔS‖ < 1) {t : ℝ} (ht : 0 ≤ t) {c c_hat : ℝ → EuclideanSpace ℂ m}
    (hc0 : c 0 = c_hat 0)
    (hc : ∀ s : ℝ, ∃ dc, HasDerivAt c dc s ∧ Complex.I • dc = (S⁻¹ * H_K).toEuclideanLin (c s))
    (hc_hat : ∀ s : ℝ, ∃ dc_hat, HasDerivAt c_hat dc_hat s ∧
      Complex.I • dc_hat = ((S + ΔS)⁻¹ * (H_K + ΔH)).toEuclideanLin (c_hat s)) :
    ‖c_hat t - c t‖ ≤
      t * Real.sqrt (S.l2CondNumber * (S + ΔS).l2CondNumber) *
        ‖(S + ΔS)⁻¹ * (H_K + ΔH) - S⁻¹ * H_K‖ * ‖c 0‖ :=
  hS.norm_pencilODE_sub_le hHK hΔS hΔH hΔ ht hc0 hc hc_hat

/-- **Combined sampled-pencil perturbation bound**: substituting the generator discrepancy bound
into the propagated trajectory estimate bounds $\lVert \widehat{c}(t) - c(t)\rVert_2$ explicitly
in terms of $\lVert \Delta H\rVert_2$, $\lVert \Delta S\rVert_2$, and
$\kappa(S), \kappa(\widehat{S})$. -/
theorem sampled_coefficient_perturbation_bound_combined {S H_K ΔS ΔH : Matrix m m ℂ}
    (hS : S.PosDef) (hHK : H_K.IsHermitian) (hΔS : ΔS.IsHermitian) (hΔH : ΔH.IsHermitian)
    (hΔ : ‖S⁻¹ * ΔS‖ < 1) {t : ℝ} (ht : 0 ≤ t) {c c_hat : ℝ → EuclideanSpace ℂ m}
    (hc0 : c 0 = c_hat 0)
    (hc : ∀ s : ℝ, ∃ dc, HasDerivAt c dc s ∧ Complex.I • dc = (S⁻¹ * H_K).toEuclideanLin (c s))
    (hc_hat : ∀ s : ℝ, ∃ dc_hat, HasDerivAt c_hat dc_hat s ∧
      Complex.I • dc_hat = ((S + ΔS)⁻¹ * (H_K + ΔH)).toEuclideanLin (c_hat s)) :
    ‖c_hat t - c t‖ ≤
      t * Real.sqrt (S.l2CondNumber * (S + ΔS).l2CondNumber) *
        sampledGeneratorPerturbationBound S H_K ΔS ΔH * ‖c 0‖ := by
  have h1 := sampled_coefficient_perturbation_bound hS hHK hΔS hΔH hΔ ht hc0 hc hc_hat
  have h2 := (sampled_generator_perturbation_bound hS.isUnit hΔ H_K ΔH).2
  have hfac1 : 0 ≤ t * Real.sqrt (S.l2CondNumber * (S + ΔS).l2CondNumber) :=
    mul_nonneg ht (Real.sqrt_nonneg _)
  have hstep :
      t * Real.sqrt (S.l2CondNumber * (S + ΔS).l2CondNumber) *
          ‖(S + ΔS)⁻¹ * (H_K + ΔH) - S⁻¹ * H_K‖ * ‖c 0‖ ≤
        t * Real.sqrt (S.l2CondNumber * (S + ΔS).l2CondNumber) *
          sampledGeneratorPerturbationBound S H_K ΔS ΔH * ‖c 0‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hfac1) (norm_nonneg _)
  exact h1.trans hstep

/-- **Orthonormal-frame conditioning simplification**: when $V \in \mathbb{C}^{M \times m}$ has
orthonormal columns ($V^\dagger V = I_m$), the overlap matrix is $S_V = I_m$ with
$\lVert S_V^{-1}\rVert_2 \le 1$, eliminating overlap conditioning amplification so that
$\lVert (I_m + \Delta S)^{-1}(H_V + \Delta H) - H_V\rVert_2 \le
\frac{1}{1 - \lVert \Delta S\rVert_2}(\lVert \Delta H\rVert_2 + \lVert \Delta S\rVert_2
\lVert H_V\rVert_2)$ whenever $\lVert \Delta S\rVert_2 < 1$. -/
theorem orthonormal_frame_sampled_generator_perturbation_bound
    {M : Type*} [Fintype M]
    {V : Matrix M m ℂ} (horth : Vᴴ * V = 1) (H : Matrix M M ℂ)
    {ΔS : Matrix m m ℂ} (hΔ : ‖ΔS‖ < 1) (ΔH : Matrix m m ℂ) :
    IsUnit (1 + ΔS) ∧
      ‖(1 + ΔS)⁻¹ * (V.mclachlanProjOp H + ΔH) - V.mclachlanProjOp H‖ ≤
        (1 / (1 - ‖ΔS‖)) * (‖ΔH‖ + ‖ΔS‖ * ‖V.mclachlanProjOp H‖) := by
  have hS_eq : V.mclachlanGram = 1 := Matrix.mclachlanGram_of_conjTranspose_mul_self_eq_one horth
  have hV : Function.Injective V.mulVec :=
    Matrix.mulVec_injective_of_conjTranspose_mul_self_eq_one horth
  have hΔ' : ‖(V.mclachlanGram)⁻¹ * ΔS‖ < 1 := by
    rwa [hS_eq, inv_one, Matrix.one_mul]
  obtain ⟨hu, hbound⟩ := sampled_generator_perturbation_bound_frame hV H hΔ' ΔH
  rw [hS_eq] at hu
  refine ⟨hu, ?_⟩
  rw [Matrix.mclachlanGenerator_of_conjTranspose_mul_self_eq_one horth,
    sampledGeneratorPerturbationBound_def, hS_eq, inv_one, Matrix.one_mul, Matrix.one_mul] at hbound
  have hone_le : ‖(1 : Matrix m m ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  have hden_pos : 0 < 1 - ‖ΔS‖ := sub_pos.mpr hΔ
  have hnum_nonneg : 0 ≤ ‖ΔH‖ + ‖ΔS‖ * ‖V.mclachlanProjOp H‖ := by positivity
  exact hbound.trans <| mul_le_mul_of_nonneg_right
    ((div_le_div_iff_of_pos_right hden_pos).mpr hone_le) hnum_nonneg

end SampledPencilPerturbations

/-! ### 2. Total Layered Physical Error Decomposition (Section IV.C) -/

section LayeredErrorDecomposition

/-- Sampled reduced lifted state $\widehat{\Psi}_m(t) = V \widehat{c}(t) \in \mathbb{C}^M$. -/
noncomputable def sampledReducedState {M m : Type*} [Fintype m] [DecidableEq m]
    (V : Matrix M m ℂ) (c_hat : ℝ → EuclideanSpace ℂ m) (t : ℝ) :
    EuclideanSpace ℂ M :=
  V.toEuclideanLin (c_hat t)

/-- Definitional unfolding of `Papers.arxiv_2605_17996.sampledReducedState`. -/
theorem sampledReducedState_def {M m : Type*} [Fintype m] [DecidableEq m]
    (V : Matrix M m ℂ) (c_hat : ℝ → EuclideanSpace ℂ m) (t : ℝ) :
    sampledReducedState V c_hat t = V.toEuclideanLin (c_hat t) := rfl

@[simp, grind =]
theorem ofLp_sampledReducedState {M m : Type*} [Fintype m] [DecidableEq m]
    (V : Matrix M m ℂ) (c_hat : ℝ → EuclideanSpace ℂ m) (t : ℝ) :
    (sampledReducedState V c_hat t).ofLp = V *ᵥ (c_hat t).ofLp := rfl

/-- Fixed-frame McLachlan projection error $\varepsilon_{\mathrm{proj}}(t) = \delta_V(t)$. -/
noncomputable def projectionError {M m : Type*} [Fintype M] [DecidableEq M]
    [Fintype m] [DecidableEq m] (V : Matrix M m ℂ) (H : Matrix M M ℂ)
    (Ψ₀ : EuclideanSpace ℂ M) (Ψ_m : ℝ → EuclideanSpace ℂ M) (t : ℝ) : ℝ :=
  V.mclachlanCumulError H Ψ₀ Ψ_m t

/-- Definitional unfolding of `Papers.arxiv_2605_17996.projectionError`. -/
theorem projectionError_def {M m : Type*} [Fintype M] [DecidableEq M]
    [Fintype m] [DecidableEq m] (V : Matrix M m ℂ) (H : Matrix M M ℂ)
    (Ψ₀ : EuclideanSpace ℂ M) (Ψ_m : ℝ → EuclideanSpace ℂ M) (t : ℝ) :
    projectionError V H Ψ₀ Ψ_m t = V.mclachlanCumulError H Ψ₀ Ψ_m t := rfl

/-- Pencil-sampling error $\varepsilon_{\mathrm{sample}}(t) = \lVert V\rVert_2 \,
\lVert \widehat{c}(t) - c(t)\rVert_2$. -/
noncomputable def samplingError {M m : Type*} [Fintype M]
    [Fintype m] [DecidableEq m] (V : Matrix M m ℂ)
    (c c_hat : ℝ → EuclideanSpace ℂ m) (t : ℝ) : ℝ :=
  ‖V‖ * ‖c_hat t - c t‖

/-- Definitional unfolding of `Papers.arxiv_2605_17996.samplingError`. -/
theorem samplingError_def {M m : Type*} [Fintype M]
    [Fintype m] [DecidableEq m] (V : Matrix M m ℂ)
    (c c_hat : ℝ → EuclideanSpace ℂ m) (t : ℝ) :
    samplingError V c c_hat t = ‖V‖ * ‖c_hat t - c t‖ := rfl

/-- `samplingError` is everywhere nonnegative. -/
theorem samplingError_nonneg {M m : Type*} [Fintype M]
    [Fintype m] [DecidableEq m] (V : Matrix M m ℂ)
    (c c_hat : ℝ → EuclideanSpace ℂ m) (t : ℝ) :
    0 ≤ samplingError V c c_hat t :=
  mul_nonneg (norm_nonneg V) (norm_nonneg _)

/-- Recovered sampled approximation $\widetilde{u}_m(t) = \mathcal{I}_h R \widehat{\Psi}_m(t)
\in X$. -/
noncomputable def recoveredSampledApprox {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {N M m : Type*} [Fintype M] [DecidableEq M]
    [Fintype m] [DecidableEq m] (I_h : EuclideanSpace ℂ N →L[ℂ] X)
    (R : Matrix N M ℂ) (V : Matrix M m ℂ) (c_hat : ℝ → EuclideanSpace ℂ m) (t : ℝ) : X :=
  I_h (R.toEuclideanLin (sampledReducedState V c_hat t))

/-- Definitional unfolding of `Papers.arxiv_2605_17996.recoveredSampledApprox`. -/
theorem recoveredSampledApprox_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {N M m : Type*} [Fintype M] [DecidableEq M]
    [Fintype m] [DecidableEq m] (I_h : EuclideanSpace ℂ N →L[ℂ] X)
    (R : Matrix N M ℂ) (V : Matrix M m ℂ) (c_hat : ℝ → EuclideanSpace ℂ m) (t : ℝ) :
    recoveredSampledApprox I_h R V c_hat t =
      I_h (R.toEuclideanLin (sampledReducedState V c_hat t)) := rfl

/-- **Layered physical error bound**: for a continuous PDE trajectory $u(t) \in X$, bounded
spatial reconstruction $\mathcal{I}_h : \mathbb{C}^{N_h} \to X$, validated Schrödingerization
lift–recovery realization `IsLiftRealization u_h u₀ H J R T ε_lift`, full-column-rank frame
$V \in \mathbb{C}^{M \times m}$, exact reduced trajectory $\Psi_m(t) = V c(t)$ solving
$i \dot{\Psi}_m = P_V H \Psi_m$ with $\Psi_m(0) = P_V J u_0$, and sampled reduced trajectory
$\widehat{\Psi}_m(t) = V \widehat{c}(t)$, the total physical error on $[0, T]$ decomposes into
spatial discretization, lift–recovery, McLachlan projection, and pencil-sampling layers:
$\lVert u(t) - \widetilde{u}_m(t)\rVert_X \le \varepsilon_{\mathrm{space}}(h, t) +
\lVert \mathcal{I}_h\rVert_2 \bigl(\varepsilon_{\mathrm{lift}}(h, q, t) +
\lVert R\rVert_2 (\varepsilon_{\mathrm{proj}}(t) + \varepsilon_{\mathrm{sample}}(t))\bigr)$. -/
theorem layered_physical_error_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {N M m : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    [Fintype m] [DecidableEq m]
    (I_h : EuclideanSpace ℂ N →L[ℂ] X) (u : ℝ → X)
    {u_h : ℝ → EuclideanSpace ℂ N} {u₀ : EuclideanSpace ℂ N}
    {H : Matrix M M ℂ} {J : Matrix M N ℂ} {R : Matrix N M ℂ} {T : ℝ} {ε_lift : ℝ → ℝ}
    (hLift : IsLiftRealization u_h u₀ H J R T ε_lift)
    {V : Matrix M m ℂ} (hV : Function.Injective V.mulVec)
    {c c_hat : ℝ → EuclideanSpace ℂ m}
    (hΨ0 : reducedAnsatz V c 0 = (V.mclachlanRangeProj).toEuclideanLin (liftedInitialState J u₀))
    (hΨ : ∀ s : ℝ, ∃ dΨ : EuclideanSpace ℂ M, HasDerivAt (reducedAnsatz V c) dΨ s ∧
      Complex.I • dΨ =
        (V.mclachlanRangeProj).toEuclideanLin (H.toEuclideanLin (reducedAnsatz V c s)))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖u t - recoveredSampledApprox I_h R V c_hat t‖ ≤
      spaceDiscretizationError u I_h u_h t +
        ‖I_h‖ * (ε_lift t +
          ‖R‖ * (projectionError V H (liftedInitialState J u₀) (reducedAnsatz V c) t +
            samplingError V c c_hat t)) := by
  have hrec := fixed_frame_recovered_error_bound hLift hV hΨ0 hΨ ht
  have hproj_gap :
      ‖R.toEuclideanLin (reducedAnsatz V c t) -
          R.toEuclideanLin (sampledReducedState V c_hat t)‖ ≤
        ‖R‖ * samplingError V c c_hat t := by
    rw [← map_sub, reducedAnsatz_def, sampledReducedState_def, ← map_sub, samplingError_def]
    exact (R.l2_opNorm_mulVec (V.toEuclideanLin (c t - c_hat t))).trans
      (mul_le_mul_of_nonneg_left
        ((V.l2_opNorm_mulVec (c t - c_hat t)).trans_eq
          (by rw [norm_sub_rev])) (norm_nonneg R))
  have hdisc :
      ‖u_h t - R.toEuclideanLin (sampledReducedState V c_hat t)‖ ≤
        ε_lift t +
          ‖R‖ * (projectionError V H (liftedInitialState J u₀) (reducedAnsatz V c) t +
            samplingError V c c_hat t) := by
    have hsplit :
        u_h t - R.toEuclideanLin (sampledReducedState V c_hat t) =
          (u_h t - R.toEuclideanLin (reducedAnsatz V c t)) +
            (R.toEuclideanLin (reducedAnsatz V c t) -
              R.toEuclideanLin (sampledReducedState V c_hat t)) := by abel
    rw [hsplit, projectionError_def]
    have htri := norm_add_le (u_h t - R.toEuclideanLin (reducedAnsatz V c t))
      (R.toEuclideanLin (reducedAnsatz V c t) - R.toEuclideanLin (sampledReducedState V c_hat t))
    linarith [htri, hrec, hproj_gap]
  rw [recoveredSampledApprox_def]
  exact (norm_sub_reconstr_le_spaceDiscretizationError_add u I_h u_h
    (R.toEuclideanLin (sampledReducedState V c_hat t)) t).trans <|
    add_le_add_right (mul_le_mul_of_nonneg_left hdisc (norm_nonneg I_h)) _

/-- **End-to-end layered physical error bound with sampled-pencil perturbation**:
when $c$ and $\widehat{c}$ solve the exact and sampled reduced pencil ODEs from common initial
data $c(0) = \widehat{c}(0) = S_V^{-1} V^\dagger J u_0$ under Hermitian perturbations $\Delta S,
\Delta H$ with $\lVert S_V^{-1}\Delta S\rVert_2 < 1$, substituting
`sampled_coefficient_perturbation_bound_combined` bounds the sampling layer explicitly in terms
of $\kappa(S_V)$, $\kappa(S_V + \Delta S)$, $\lVert \Delta H\rVert_2$, and
$\lVert \Delta S\rVert_2$. -/
theorem layered_physical_error_bound_with_sampling
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {N M m : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    [Fintype m] [DecidableEq m]
    (I_h : EuclideanSpace ℂ N →L[ℂ] X) (u : ℝ → X)
    {u_h : ℝ → EuclideanSpace ℂ N} {u₀ : EuclideanSpace ℂ N}
    {H : Matrix M M ℂ} {J : Matrix M N ℂ} {R : Matrix N M ℂ} {T : ℝ} {ε_lift : ℝ → ℝ}
    (hLift : IsLiftRealization u_h u₀ H J R T ε_lift)
    {V : Matrix M m ℂ} (hV : Function.Injective V.mulVec)
    {ΔS ΔH : Matrix m m ℂ} (hΔS : ΔS.IsHermitian) (hΔH : ΔH.IsHermitian)
    (hΔ : ‖(V.mclachlanGram)⁻¹ * ΔS‖ < 1)
    {c c_hat : ℝ → EuclideanSpace ℂ m}
    (hc0 : c 0 = (V.mclachlanGram)⁻¹.toEuclideanLin (Vᴴ.toEuclideanLin (liftedInitialState J u₀)))
    (hc_hat0 : c 0 = c_hat 0)
    (hc : ∀ s : ℝ, ∃ dc, HasDerivAt c dc s ∧
      Complex.I • dc = (V.mclachlanGenerator H).toEuclideanLin (c s))
    (hc_hat : ∀ s : ℝ, ∃ dc_hat, HasDerivAt c_hat dc_hat s ∧
      Complex.I • dc_hat =
        ((V.mclachlanGram + ΔS)⁻¹ * (V.mclachlanProjOp H + ΔH)).toEuclideanLin (c_hat s))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    let S := V.mclachlanGram
    let H_K := V.mclachlanProjOp H
    ‖u t - recoveredSampledApprox I_h R V c_hat t‖ ≤
      spaceDiscretizationError u I_h u_h t +
        ‖I_h‖ * (ε_lift t +
          ‖R‖ * (projectionError V H (liftedInitialState J u₀) (reducedAnsatz V c) t +
            ‖V‖ * (t * Real.sqrt (S.l2CondNumber * (S + ΔS).l2CondNumber) *
              sampledGeneratorPerturbationBound S H_K ΔS ΔH * ‖c 0‖))) := by
  intro S H_K
  obtain ⟨hH, _, _⟩ := (isLiftRealization_iff _ _ _ _ _ _ _).mp hLift
  have hΨ0 : reducedAnsatz V c 0 =
      (V.mclachlanRangeProj).toEuclideanLin (liftedInitialState J u₀) := by
    rw [reducedAnsatz_def, hc0, PaperLib.Matrix.mclachlanRangeProj_def]
    apply WithLp.ofLp_injective 2
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hΨ : ∀ s : ℝ, ∃ dΨ : EuclideanSpace ℂ M, HasDerivAt (reducedAnsatz V c) dΨ s ∧
      Complex.I • dΨ =
        (V.mclachlanRangeProj).toEuclideanLin (H.toEuclideanLin (reducedAnsatz V c s)) :=
    fun s ↦ by
      obtain ⟨dc, hdc, hode⟩ := hc s
      refine ⟨V.toEuclideanLin dc, (hasDerivAt_reducedAnsatz V hdc).1, ?_⟩
      rw [← map_smul, hode, Matrix.mclachlanGenerator_def,
        PaperLib.Matrix.mclachlanProjOp_def, PaperLib.Matrix.mclachlanRangeProj_def,
        reducedAnsatz_def]
      apply WithLp.ofLp_injective 2
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hbase := layered_physical_error_bound I_h u hLift hV (c_hat := c_hat) hΨ0 hΨ ht
  have hc' : ∀ s : ℝ, ∃ dc, HasDerivAt c dc s ∧
      Complex.I • dc = (S⁻¹ * H_K).toEuclideanLin (c s) := by
    simpa [S, H_K, Matrix.mclachlanGenerator_def] using hc
  have hsamp := sampled_coefficient_perturbation_bound_combined
    (Matrix.posDef_mclachlanGram hV) (Matrix.isHermitian_mclachlanProjOp V hH) hΔS hΔH hΔ ht.1
    hc_hat0 hc' hc_hat
  have hsamp_err :
      samplingError V c c_hat t ≤
        ‖V‖ * (t * Real.sqrt (S.l2CondNumber * (S + ΔS).l2CondNumber) *
          sampledGeneratorPerturbationBound S H_K ΔS ΔH * ‖c 0‖) := by
    rw [samplingError_def]
    exact mul_le_mul_of_nonneg_left hsamp (norm_nonneg V)
  have hinner :
      projectionError V H (liftedInitialState J u₀) (reducedAnsatz V c) t +
          samplingError V c c_hat t ≤
        projectionError V H (liftedInitialState J u₀) (reducedAnsatz V c) t +
          ‖V‖ * (t * Real.sqrt (S.l2CondNumber * (S + ΔS).l2CondNumber) *
            sampledGeneratorPerturbationBound S H_K ΔS ΔH * ‖c 0‖) :=
    add_le_add_right hsamp_err _
  exact hbase.trans <| add_le_add_right
    (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left hinner (norm_nonneg R)) _)
      (norm_nonneg I_h)) _

/-- **Concrete layered physical error bound for 1D Schrödingerized backward diffusion**:
instantiating `layered_physical_error_bound` on `backwardDiffusionGen ν N_x h` and its warped-phase
Fourier lift decomposes the continuous error against `I_h` into `spaceDiscretizationError`,
`fourierModalLiftError`, `projectionError`, and `samplingError`. -/
theorem layered_physical_error_bound_backwardDiffusion_fourierLift
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {m : Type*} [Fintype m] [DecidableEq m]
    (ν : ℝ) (N_x : ℕ) (h : ℝ) (I_h : EuclideanSpace ℂ (Fin N_x) →L[ℂ] X) (u : ℝ → X)
    {Q : ℕ} (ξ : Fin Q → ℝ) {ψ : Fin Q → ℂ} (hψ : ψ ≠ 0)
    (r : Fin Q → ℂ) (u₀ : EuclideanSpace ℂ (Fin N_x))
    {V : Matrix (Fin N_x × Fin Q) m ℂ} (hV : Function.Injective V.mulVec)
    {c c_hat : ℝ → EuclideanSpace ℂ m}
    (hΨ0 : reducedAnsatz V c 0 =
      (V.mclachlanRangeProj).toEuclideanLin (liftedInitialState (fourierLiftInject N_x ψ) u₀))
    (hΨ : ∀ s : ℝ, ∃ dΨ : EuclideanSpace ℂ (Fin N_x × Fin Q),
      HasDerivAt (reducedAnsatz V c) dΨ s ∧
      Complex.I • dΨ = (V.mclachlanRangeProj).toEuclideanLin
        ((fourierLiftHamiltonian (backwardDiffusionGen ν N_x h) ξ).toEuclideanLin
          (reducedAnsatz V c s)))
    {t T : ℝ} (ht : t ∈ Set.Icc 0 T) :
    let H := fourierLiftHamiltonian (backwardDiffusionGen ν N_x h) ξ
    let Ψ₀ := liftedInitialState (fourierLiftInject N_x ψ) u₀
    ‖u t - recoveredSampledApprox I_h (fourierLiftRecover N_x r) V c_hat t‖ ≤
      spaceDiscretizationError u I_h (semidiscreteFlow (backwardDiffusionGen ν N_x h) u₀) t +
        ‖I_h‖ * (fourierModalLiftError ν N_x h ξ ψ r u₀ t +
          ‖fourierLiftRecover N_x r‖ *
            (projectionError V H Ψ₀ (reducedAnsatz V c) t + samplingError V c c_hat t)) :=
  layered_physical_error_bound I_h u
    (isLiftRealization_backwardDiffusion_fourierLift ν N_x h ξ hψ r u₀ T) hV hΨ0 hΨ ht

end LayeredErrorDecomposition

/-! ### 3. Spectral Eigenvalue Flooring of Ill-Conditioned Sampled Overlaps (Section VI.B) -/

section SpectralFlooringRegularization

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **Spectrally floored sampled-pencil perturbation bound**: when raw overlap estimates $S$ and
$\widehat{S} = S + \Delta S$ are Hermitian and regularized at eigenvalue floor $\tau > 0$ via
$S_\star = \mathrm{hermitianFloor}(S, \tau)$ and
$\widehat{S}_\star = \mathrm{hermitianFloor}(\widehat{S}, \tau)$, whenever
$\lVert S_\star^{-1}(\widehat{S}_\star - S_\star)\rVert_2 < 1$, both $S_\star$ and
$\widehat{S}_\star$ are positive definite with $\lVert S_\star^{-1}\rVert_2 \le \tau^{-1}$, and
reduced trajectories $c_\star, \widehat{c}_\star$ evolving from $c_\star(0) =
\widehat{c}_\star(0)$ satisfy the $\tau$-regularized generator and trajectory drift bounds. -/
theorem floored_sampled_pencil_perturbation_bound
    {S H_K ΔS ΔH : Matrix m m ℂ} (hS : S.IsHermitian) (hHK : H_K.IsHermitian)
    (hΔS : ΔS.IsHermitian) (hΔH : ΔH.IsHermitian) {τ : ℝ} (hτ : 0 < τ)
    (hΔ_star :
      ‖(S.hermitianFloor τ)⁻¹ * ((S + ΔS).hermitianFloor τ - S.hermitianFloor τ)‖ < 1)
    {t : ℝ} (ht : 0 ≤ t) {c_star c_hat_star : ℝ → EuclideanSpace ℂ m}
    (hc0 : c_star 0 = c_hat_star 0)
    (hc : ∀ s : ℝ, ∃ dc, HasDerivAt c_star dc s ∧
      Complex.I • dc = ((S.hermitianFloor τ)⁻¹ * H_K).toEuclideanLin (c_star s))
    (hc_hat : ∀ s : ℝ, ∃ dc_hat, HasDerivAt c_hat_star dc_hat s ∧
      Complex.I • dc_hat =
        (((S + ΔS).hermitianFloor τ)⁻¹ * (H_K + ΔH)).toEuclideanLin (c_hat_star s)) :
    let S_star := S.hermitianFloor τ
    let S_hat_star := (S + ΔS).hermitianFloor τ
    let ΔS_star := S_hat_star - S_star
    S_star.PosDef ∧ S_hat_star.PosDef ∧ ‖S_star⁻¹‖ ≤ τ⁻¹ ∧
      ‖S_hat_star⁻¹ * (H_K + ΔH) - S_star⁻¹ * H_K‖ ≤
        sampledGeneratorPerturbationBound S_star H_K ΔS_star ΔH ∧
      ‖c_hat_star t - c_star t‖ ≤
        t * Real.sqrt (S_star.l2CondNumber * S_hat_star.l2CondNumber) *
          sampledGeneratorPerturbationBound S_star H_K ΔS_star ΔH * ‖c_star 0‖ := by
  intro S_star S_hat_star ΔS_star
  have hS_star_pos : S_star.PosDef := hS.posDef_hermitianFloor hτ
  have hS_hat_herm : (S + ΔS).IsHermitian := hS.add hΔS
  have hΔS_star_herm : ΔS_star.IsHermitian :=
    (hS_hat_herm.isHermitian_hermitianFloor τ).sub (hS.isHermitian_hermitianFloor τ)
  have hsum_eq : S_star + ΔS_star = S_hat_star := add_sub_cancel S_star S_hat_star
  have hS_hat_star_pos : S_hat_star.PosDef := by
    rw [← hsum_eq]
    exact hS_star_pos.posDef_add_of_isHermitian_of_l2_opNorm_inv_mul_lt_one hΔS_star_herm hΔ_star
  have hgen := (sampled_generator_perturbation_bound hS_star_pos.isUnit hΔ_star H_K ΔH).2
  have hc_hat' : ∀ s : ℝ, ∃ dc_hat, HasDerivAt c_hat_star dc_hat s ∧
      Complex.I • dc_hat = ((S_star + ΔS_star)⁻¹ * (H_K + ΔH)).toEuclideanLin (c_hat_star s) := by
    simpa [hsum_eq] using hc_hat
  have htraj := sampled_coefficient_perturbation_bound_combined
    hS_star_pos hHK hΔS_star_herm hΔH hΔ_star ht hc0 hc hc_hat'
  rw [hsum_eq] at hgen htraj
  exact ⟨hS_star_pos, hS_hat_star_pos, hS.l2_opNorm_inv_hermitianFloor_le hτ, hgen, htraj⟩

/-- **Ill-conditioned overlap vs. spectral flooring regime separation**: for any relative
Frobenius tolerance $\varepsilon > 0$, there exist a positive-definite overlap matrix $S \succ 0$, a
Hermitian perturbation $\Delta S$, and a spectral floor $\tau > 0$ such that
$\lVert \Delta S\rVert_F < \varepsilon \lVert S\rVert_F$ and the raw preconditioned norm violates
the Neumann condition ($\lVert S^{-1} \Delta S\rVert_2 > 1$), whereas the spectrally floored
overlaps $S_\star = \mathrm{hermitianFloor}(S, \tau)$ and
$\widehat{S}_\star = \mathrm{hermitianFloor}(S + \Delta S, \tau)$ are positive definite and
restore $\lVert S_\star^{-1}(\widehat{S}_\star - S_\star)\rVert_2 < 1$. -/
theorem floored_regularization_regimes_benchmark {ε : ℝ} (hε : 0 < ε) :
    ∃ (S ΔS : Matrix (Fin 2) (Fin 2) ℂ) (τ : ℝ),
      0 < τ ∧ S.PosDef ∧ ΔS.IsHermitian ∧
      Real.sqrt (∑ i, ∑ j, ‖ΔS i j‖ ^ 2) < ε * Real.sqrt (∑ i, ∑ j, ‖S i j‖ ^ 2) ∧
      1 < ‖S⁻¹ * ΔS‖ ∧
      (S.hermitianFloor τ).PosDef ∧ ((S + ΔS).hermitianFloor τ).PosDef ∧
      ‖(S.hermitianFloor τ)⁻¹ * ((S + ΔS).hermitianFloor τ - S.hermitianFloor τ)‖ < 1 := by
  obtain ⟨S, ΔS, τ, hτ, hS_pos, hΔS_herm, hfrob, hraw, hfloored⟩ :=
    Matrix.exists_small_frobenius_large_precond_and_floored_lt_one_fin_two hε
  exact ⟨S, ΔS, τ, hτ, hS_pos, hΔS_herm, hfrob, hraw,
    hS_pos.isHermitian.posDef_hermitianFloor hτ,
    (hS_pos.isHermitian.add hΔS_herm).posDef_hermitianFloor hτ, hfloored⟩

end SpectralFlooringRegularization

end Papers.arxiv_2605_17996
