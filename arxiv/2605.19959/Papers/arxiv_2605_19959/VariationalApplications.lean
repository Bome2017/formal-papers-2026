module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Kamkari, Mohammad Sina Nabizadeh,
   Justin Solomon, "Learning Orthonormal Bases for Function Spaces", arXiv:2605.19959 (v1),
   https://arxiv.org/abs/2605.19959. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Papers.arxiv_2605_19959.Defs
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Variational Operator Applications: Functional PCA, Neural Tangent Kernels, and Koopman Dynamics

This module formalizes the infinite-dimensional variational operator applications and discrete
quadrature training objectives from Section 5 (`neurips_sections/theory2.tex`) and Appendix B
(`appendix/diagonalization-theory.tex`) of Kamkari, Nabizadeh, and Solomon (`arXiv:2605.19959v1`)
under standard Lean axioms:

1. **Functional PCA, trace-class covariance, mean-centering decoupling, and Algorithm 1**:
   `meanVec`, `covOp`, `inner_covOp_apply`, `covOp_selfAdjoint`, `covOp_posSemidef`,
   `covOp_mem_traceClass`, `operatorTrace_covOp`, `variationalDiagObjective_covOp`,
   `expected_sq_dist_eq_mean_plus_centered`, `algPcaMeanLoss`, `algPcaQuadratureObj`,
   `algPcaLine41Obj`, `algPcaMeanLoss_dataset_decomp`, `integral_algPcaMeanLoss_eq`,
   `algPcaQuadratureObj_le_mul`, and `exists_algPcaLine41Obj_ne_quadratureObj`.
2. **Neural Tangent Kernel (NTK) operator, trace identity, quadratic form, and Algorithm 2**:
   `ntkOp`, `ntkOp_ae_eq`, `ntkOp_ae_eq_integral_inner`, `ntkOp_selfAdjoint`, `ntkOp_posSemidef`,
   `ntkOp_mem_traceClass`, `operatorTrace_ntkOp`, `inner_ntkOp_eq_norm_sq_expectation`,
   `variationalDiagObjective_ntkOp`, `algNtkBatchGrad`, `algNtkObj`, and
   `algNtkObj_eq_double_sum`.
3. **Koopman operator and discrete-time energy conservation**:
   `koopmanOp`, `koopmanOp_ae_eq`, `norm_koopmanOp`, `inner_koopmanOp`,
   `koopmanOp_eq_of_basis_eq`, and `norm_iterate_of_mem_soHS`.

## Main declarations

- `Papers.«arxiv-2605.19959».meanVec`, `Papers.«arxiv-2605.19959».covOp`,
  `Papers.«arxiv-2605.19959».inner_covOp_apply`, `Papers.«arxiv-2605.19959».covOp_selfAdjoint`,
  `Papers.«arxiv-2605.19959».covOp_posSemidef`, `Papers.«arxiv-2605.19959».covOp_mem_traceClass`,
  `Papers.«arxiv-2605.19959».operatorTrace_covOp`,
  `Papers.«arxiv-2605.19959».expected_sq_dist_eq_mean_plus_centered`
- `Papers.«arxiv-2605.19959».algPcaMeanLoss`, `Papers.«arxiv-2605.19959».algPcaQuadratureObj`,
  `Papers.«arxiv-2605.19959».algPcaLine41Obj`,
  `Papers.«arxiv-2605.19959».algPcaMeanLoss_dataset_decomp`,
  `Papers.«arxiv-2605.19959».algPcaQuadratureObj_le_mul`,
  `Papers.«arxiv-2605.19959».exists_algPcaLine41Obj_ne_quadratureObj`
- `Papers.«arxiv-2605.19959».ntkOp`, `Papers.«arxiv-2605.19959».ntkOp_mem_traceClass`,
  `Papers.«arxiv-2605.19959».operatorTrace_ntkOp`,
  `Papers.«arxiv-2605.19959».inner_ntkOp_eq_norm_sq_expectation`,
  `Papers.«arxiv-2605.19959».algNtkBatchGrad`, `Papers.«arxiv-2605.19959».algNtkObj`,
  `Papers.«arxiv-2605.19959».algNtkObj_eq_double_sum`
- `Papers.«arxiv-2605.19959».koopmanOp`, `Papers.«arxiv-2605.19959».norm_koopmanOp`,
  `Papers.«arxiv-2605.19959».koopmanOp_eq_of_basis_eq`,
  `Papers.«arxiv-2605.19959».norm_iterate_of_mem_soHS`

## Source correspondence

- `neurips_sections/theory2.tex` (`\label{sec:variational}`, `\label{eq:unconstrained-pca}`,
  `\label{eq:koopman-training}`): `covOp`, `inner_covOp_apply`, `covOp_mem_traceClass`,
  `operatorTrace_covOp`, `variationalDiagObjective_covOp`, `koopmanOp`, `norm_koopmanOp`,
  `koopmanOp_eq_of_basis_eq`, `norm_iterate_of_mem_soHS`.
- `appendix/diagonalization-theory.tex` (`\label{appx:diagonalization-theory}`, `\label{alg:pca}`,
  `\label{appx:ntk-theory}`, `\label{alg:ntk}`): `meanVec`,
  `expected_sq_dist_eq_mean_plus_centered`, `algPcaMeanLoss`, `algPcaQuadratureObj`,
  `algPcaLine41Obj`, `algPcaMeanLoss_dataset_decomp`, `integral_algPcaMeanLoss_eq`,
  `algPcaQuadratureObj_le_mul`, `exists_algPcaLine41Obj_ne_quadratureObj`, `ntkOp`,
  `ntkOp_ae_eq_integral_inner`, `ntkOp_mem_traceClass`, `operatorTrace_ntkOp`,
  `inner_ntkOp_eq_norm_sq_expectation`, `ntkOp_selfAdjoint`, `ntkOp_posSemidef`,
  `algNtkBatchGrad`, `algNtkObj`, `algNtkObj_eq_double_sum`.

## Formalization notes

- **Algorithm 1, line 41 (`appendix/diagonalization-theory.tex`, `\label{alg:pca}`,
  `arXiv:2605.19959v1`)**: Line 41 writes the empirical PCA objective at scalar quadrature points
  $\hat{\Omega}$ as $\frac{1}{|\hat{\Omega}|} \sum_{\omega \in \hat{\Omega}}
  \langle X(\omega) - \nu_\psi(\omega), (Q_\theta \varphi_i)(\omega) \rangle^2$
  (`algPcaLine41Obj`), placing the quadrature average outside the square rather than estimating the
  squared $L^2(\Omega, \mu)$ inner product
  $\left(\frac{1}{|\hat{\Omega}|} \sum_{\omega \in \hat{\Omega}}
  (X(\omega) - \nu_\psi(\omega))\,(Q_\theta \varphi_i)(\omega)\right)^2$ (`algPcaQuadratureObj`)
  prescribed by Eq. 9 (`\label{eq:unconstrained-pca}`) and Appendix B Eq. 35. On `D = 2` uniform
  quadrature points with zero mean `ν = 0`, centered signal `X = ![1, -1]`, and unit-norm constant
  mode `q = ![1, 1]`, the quadrature inner product vanishes (`algPcaQuadratureObj ν X q = 0`)
  whereas `algPcaLine41Obj ν X q = 1` (`exists_algPcaLine41Obj_ne_quadratureObj`).
-/

public section

open Filter Finset MeasureTheory Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2605_19959

/-! ### 1. Functional PCA, Covariance Trace Identity, Mean-Centering, and Algorithm 1 -/

section FunctionalPCA

variable {Ω_X H : Type*} [MeasurableSpace Ω_X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Spatial mean vector $\mathbb{E}_{X \sim \mathbb{P}}[X] = \int X(\omega)\,d\mathbb{P}(\omega)$
of a Hilbert-space-valued random variable `X`. -/
noncomputable def meanVec (X : Ω_X → H) (ℙ : Measure Ω_X) : H := ∫ ω, X ω ∂ℙ

/-- Definitional expansion of `meanVec`. -/
theorem meanVec_def (X : Ω_X → H) (ℙ : Measure Ω_X) : meanVec X ℙ = ∫ ω, X ω ∂ℙ := by
  unfold meanVec; rfl

/-- Uncentered second-moment / covariance operator
$\mathcal{C} = \int (X(\omega) \otimes X(\omega))\,d\mathbb{P}(\omega)$ on `H`. -/
noncomputable def covOp (X : Ω_X → H) (ℙ : Measure Ω_X) : H →L[ℝ] H :=
  ∫ ω, InnerProductSpace.rankOne ℝ (X ω) (X ω) ∂ℙ

/-- Definitional expansion of `covOp`. -/
theorem covOp_def (X : Ω_X → H) (ℙ : Measure Ω_X) :
    covOp X ℙ = ∫ ω, InnerProductSpace.rankOne ℝ (X ω) (X ω) ∂ℙ := by
  unfold covOp; rfl

private lemma continuous_rankOne_diag :
    Continuous (fun x : H ↦ InnerProductSpace.rankOne ℝ x x) := by
  rw [continuous_iff_continuousAt]; intro x₀; rw [Metric.continuousAt_iff]; intro ε hε
  let δ : ℝ := min 1 (ε / (2 * ‖x₀‖ + 2))
  refine ⟨δ, lt_min zero_lt_one (div_pos hε (by positivity)), fun {x} hx ↦ ?_⟩
  rw [dist_eq_norm] at hx ⊢
  have hsplit : InnerProductSpace.rankOne ℝ x x - InnerProductSpace.rankOne ℝ x₀ x₀ =
      InnerProductSpace.rankOne ℝ (x - x₀) x + InnerProductSpace.rankOne ℝ x₀ (x - x₀) := by
    ext z; simp only [sub_apply, add_apply, InnerProductSpace.rankOne_apply, inner_sub_left,
      smul_sub, sub_smul]; abel
  have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 := by
    linarith [norm_le_insert' x x₀, min_le_left 1 (ε / (2 * ‖x₀‖ + 2))]
  have hδ_bound : δ * (2 * ‖x₀‖ + 2) ≤ ε :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
      (div_mul_cancel₀ ε (by positivity))
  calc
    ‖InnerProductSpace.rankOne ℝ x x - InnerProductSpace.rankOne ℝ x₀ x₀‖
      ≤ ‖InnerProductSpace.rankOne ℝ (x - x₀) x‖ +
          ‖InnerProductSpace.rankOne ℝ x₀ (x - x₀)‖ := by rw [hsplit]; exact norm_add_le _ _
    _ = ‖x - x₀‖ * (‖x‖ + ‖x₀‖) := by
        rw [InnerProductSpace.norm_rankOne, InnerProductSpace.norm_rankOne]; ring
    _ ≤ ‖x - x₀‖ * (2 * ‖x₀‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < δ * (2 * ‖x₀‖ + 2) := by nlinarith [norm_nonneg (x - x₀), norm_nonneg x₀]
    _ ≤ ε := hδ_bound

private lemma integrable_rankOne_self {X : Ω_X → H} {ℙ : Measure Ω_X}
    (hX_meas : AEStronglyMeasurable X ℙ) (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) ℙ) :
    Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ (X ω) (X ω)) ℙ := by
  refine hX.mono' (continuous_rankOne_diag.comp_aestronglyMeasurable hX_meas)
    (ae_of_all _ fun ω ↦ ?_)
  rw [InnerProductSpace.norm_rankOne, ← sq]

variable [CompleteSpace H]

/-- Action of `covOp X ℙ` on `f : H`:
$\mathcal{C} f = \int \langle X(\omega), f\rangle X(\omega)\,d\mathbb{P}(\omega)$. -/
theorem covOp_apply {X : Ω_X → H} {ℙ : Measure Ω_X}
    (hX_meas : AEStronglyMeasurable X ℙ) (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) ℙ) (f : H) :
    covOp X ℙ f = ∫ ω, ⟪X ω, f⟫_ℝ • X ω ∂ℙ :=
  ((ContinuousLinearMap.apply ℝ H f).integral_comp_comm
    (integrable_rankOne_self hX_meas hX)).symm

/-- **Functional PCA quadratic form (`neurips_sections/theory2.tex`, Eq. 9)**:
$\langle f, \mathcal{C} f \rangle = \int \langle X(\omega), f \rangle^2\,d\mathbb{P}(\omega)$. -/
theorem inner_covOp_apply {X : Ω_X → H} {ℙ : Measure Ω_X}
    (hX_meas : AEStronglyMeasurable X ℙ) (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) ℙ) (f : H) :
    ⟪f, covOp X ℙ f⟫_ℝ = ∫ ω, ⟪X ω, f⟫_ℝ ^ 2 ∂ℙ := by
  have hint : Integrable (fun ω ↦ ⟪X ω, f⟫_ℝ • X ω) ℙ :=
    (ContinuousLinearMap.apply ℝ H f).integrable_comp (integrable_rankOne_self hX_meas hX)
  rw [covOp_apply hX_meas hX f, ← integral_inner hint f]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only; rw [inner_smul_right, real_inner_comm f (X ω), sq]

/-- `covOp X ℙ` is self-adjoint. -/
theorem covOp_selfAdjoint (X : Ω_X → H) (ℙ : Measure Ω_X) : IsSelfAdjoint (covOp X ℙ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', covOp_def]
  let L : (H →L[ℝ] H) →ₗᵢ[ℝ] (H →L[ℝ] H) :=
    (ContinuousLinearMap.adjoint : (H →L[ℝ] H) ≃ₗᵢ[ℝ] (H →L[ℝ] H)).toLinearIsometry
  have hcomm := L.integral_comp_comm (fun ω ↦ InnerProductSpace.rankOne ℝ (X ω) (X ω)) (μ := ℙ)
  change L (∫ ω, InnerProductSpace.rankOne ℝ (X ω) (X ω) ∂ℙ) = _
  rw [← hcomm]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  change ContinuousLinearMap.adjoint (InnerProductSpace.rankOne ℝ (X ω) (X ω)) = _; simp

/-- `covOp X ℙ` is positive semidefinite (`ContinuousLinearMap.IsPositive`). -/
theorem covOp_posSemidef (X : Ω_X → H) (ℙ : Measure Ω_X) : (covOp X ℙ).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨covOp_selfAdjoint X ℙ, fun f ↦ ?_⟩
  rw [real_inner_comm]
  by_cases hint : Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ (X ω) (X ω)) ℙ
  · have happ : covOp X ℙ f = ∫ ω, ⟪X ω, f⟫_ℝ • X ω ∂ℙ :=
      ((ContinuousLinearMap.apply ℝ H f).integral_comp_comm hint).symm
    have hint_vec : Integrable (fun ω ↦ ⟪X ω, f⟫_ℝ • X ω) ℙ :=
      (ContinuousLinearMap.apply ℝ H f).integrable_comp hint
    rw [happ, ← integral_inner hint_vec f]
    refine integral_nonneg fun ω ↦ ?_
    dsimp only; rw [inner_smul_right, real_inner_comm f (X ω)]; exact mul_self_nonneg _
  · rw [covOp_def, integral_undef hint]; simp

omit [CompleteSpace H] in
private lemma hasSum_integral_inner_sq {X : Ω_X → H} {ℙ : Measure Ω_X}
    (φ : HilbertBasis ℕ ℝ H) (hX_meas : AEStronglyMeasurable X ℙ)
    (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) ℙ) :
    HasSum (fun i : ℕ ↦ ∫ ω, ⟪X ω, φ i⟫_ℝ ^ 2 ∂ℙ) (∫ ω, ‖X ω‖ ^ 2 ∂ℙ) := by
  have hparseval : ∀ ω : Ω_X, HasSum (fun i : ℕ ↦ ⟪X ω, φ i⟫_ℝ ^ 2) (‖X ω‖ ^ 2) := fun ω ↦ by
    simpa [real_inner_comm (φ _) (X ω), sq, real_inner_self_eq_norm_sq] using
      φ.hasSum_inner_mul_inner (X ω) (X ω)
  have hint_i : ∀ i : ℕ, Integrable (fun ω ↦ ⟪X ω, φ i⟫_ℝ ^ 2) ℙ := fun i ↦ by
    have hcont : Continuous (fun x : H ↦ ⟪x, φ i⟫_ℝ ^ 2) :=
      (continuous_id.inner continuous_const).pow 2
    refine hX.mono' (hcont.comp_aestronglyMeasurable hX_meas) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hcs : |⟪X ω, φ i⟫_ℝ| ≤ ‖X ω‖ * ‖φ i‖ := abs_real_inner_le_norm (X ω) (φ i)
    rw [φ.orthonormal.1 i, mul_one] at hcs
    exact sq_le_sq.mpr (by simpa [abs_norm] using hcs)
  have hlint : (∑' i : ℕ, ∫⁻ ω, ENNReal.ofReal (⟪X ω, φ i⟫_ℝ ^ 2) ∂ℙ) =
      ENNReal.ofReal (∫ ω, ‖X ω‖ ^ 2 ∂ℙ) := by
    rw [← lintegral_tsum fun i ↦ (hint_i i).aemeasurable.ennreal_ofReal,
      ofReal_integral_eq_lintegral_ofReal hX (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hparseval ω).summable,
      (hparseval ω).tsum_eq]
  have hsum_norm : Summable (fun i : ℕ ↦ ∫ ω, ‖⟪X ω, φ i⟫_ℝ ^ 2‖ ∂ℙ) := by
    have h_eq : ∀ i : ℕ, ENNReal.ofReal (∫ ω, ‖⟪X ω, φ i⟫_ℝ ^ 2‖ ∂ℙ) =
        ∫⁻ ω, ENNReal.ofReal (⟪X ω, φ i⟫_ℝ ^ 2) ∂ℙ := fun i ↦ by
      simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact ofReal_integral_eq_lintegral_ofReal (hint_i i) (ae_of_all _ fun _ ↦ sq_nonneg _)
    have hne_top : (∑' i : ℕ, ENNReal.ofReal (∫ ω, ‖⟪X ω, φ i⟫_ℝ ^ 2‖ ∂ℙ)) ≠ ⊤ := by
      simp_rw [h_eq]; rw [hlint]; exact ENNReal.ofReal_ne_top
    exact ENNReal.summable_toReal hne_top |>.congr fun i ↦
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)
  simpa [(hparseval _).tsum_eq] using hasSum_integral_of_summable_integral_norm hint_i hsum_norm

private lemma exists_hilbertSchmidt_samplingOp {X : Ω_X → H} {ℙ : Measure Ω_X}
    (φ : HilbertBasis ℕ ℝ H) (hX_meas : AEStronglyMeasurable X ℙ)
    (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) ℙ) :
    ∃ J : H →L[ℝ] Lp ℝ 2 ℙ, J.IsHilbertSchmidt ∧
      ContinuousLinearMap.adjoint J ∘L J = covOp X ℙ := by
  have hint_sq : ∀ f : H, Integrable (fun ω ↦ ⟪X ω, f⟫_ℝ ^ 2) ℙ := fun f ↦ by
    refine (hX.mul_const (‖f‖ ^ 2)).mono'
      (((continuous_id.inner continuous_const).pow 2).comp_aestronglyMeasurable hX_meas)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    exact sq_le_sq.mpr (by simpa [abs_mul, abs_norm] using abs_real_inner_le_norm (X ω) f)
  have hmem : ∀ f : H, MemLp (fun ω ↦ ⟪X ω, f⟫_ℝ) 2 ℙ := fun f ↦
    (memLp_two_iff_integrable_sq_norm
      ((continuous_id.inner continuous_const).comp_aestronglyMeasurable hX_meas)).mpr
      (by simpa [Real.norm_eq_abs, sq_abs] using hint_sq f)
  let J₀ : H →ₗ[ℝ] Lp ℝ 2 ℙ :=
    { toFun := fun f ↦ (hmem f).toLp (fun ω ↦ ⟪X ω, f⟫_ℝ)
      map_add' := fun f g ↦ by
        rw [← (hmem f).toLp_add (hmem g)]
        exact MemLp.toLp_congr (hmem (f + g)) ((hmem f).add (hmem g))
          (ae_of_all _ fun ω ↦ inner_add_right _ _ _)
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← (hmem f).toLp_const_smul c]
        exact MemLp.toLp_congr (hmem (c • f)) ((hmem f).const_smul c)
          (ae_of_all _ fun ω ↦ inner_smul_right _ _ _) }
  have hJ₀_sq : ∀ f : H, ‖J₀ f‖ ^ 2 = ∫ ω, ⟪X ω, f⟫_ℝ ^ 2 ∂ℙ := fun f ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hmem f).coeFn_toLp] with ω hω
    simp [J₀, hω, sq]
  let C₀ : ℝ := Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂ℙ)
  have hC₀_nonneg : 0 ≤ ∫ ω, ‖X ω‖ ^ 2 ∂ℙ := integral_nonneg fun _ ↦ sq_nonneg _
  let J : H →L[ℝ] Lp ℝ 2 ℙ := J₀.mkContinuous C₀ fun f ↦ by
    have hle : ‖J₀ f‖ ^ 2 ≤ (C₀ * ‖f‖) ^ 2 := by
      rw [hJ₀_sq f, mul_pow, Real.sq_sqrt hC₀_nonneg, ← integral_mul_const]
      refine integral_mono (hint_sq f) (hX.mul_const (‖f‖ ^ 2)) fun ω ↦ ?_
      dsimp only; rw [← mul_pow]
      exact sq_le_sq.mpr (by simpa [abs_mul, abs_norm] using abs_real_inner_le_norm (X ω) f)
    have hC₀_pos : 0 ≤ C₀ * ‖f‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg (J₀ f)]
  have hJ_hs : J.IsHilbertSchmidt := by
    rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top J φ,
      ContinuousLinearMap.hilbertSchmidtEnergy_def]
    have hsum := (hasSum_integral_inner_sq φ hX_meas hX).summable
    rw [show (∑' i : ℕ, ‖J (φ i)‖ₑ ^ 2) =
        ENNReal.ofReal (∑' i : ℕ, ∫ ω, ⟪X ω, φ i⟫_ℝ ^ 2 ∂ℙ) by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum]
      congr 1; ext i; rw [← hJ₀_sq (φ i), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; rfl]
    exact ENNReal.ofReal_ne_top
  refine ⟨J, hJ_hs, ?_⟩
  apply ContinuousLinearMap.ext; intro g; apply ext_inner_right ℝ; intro f
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
  have hint_vec : Integrable (fun ω ↦ ⟪X ω, g⟫_ℝ • X ω) ℙ :=
    (ContinuousLinearMap.apply ℝ H g).integrable_comp (integrable_rankOne_self hX_meas hX)
  rw [covOp_apply hX_meas hX g, real_inner_comm f, ← integral_inner hint_vec f]
  refine integral_congr_ae ?_
  filter_upwards [(hmem g).coeFn_toLp, (hmem f).coeFn_toLp] with ω hg hf
  change RCLike.re (inner ℝ (J g ω) (J f ω)) = ⟪f, ⟪X ω, g⟫_ℝ • X ω⟫_ℝ
  simp [J, J₀, hg, hf, inner_smul_right, real_inner_comm f (X ω), mul_comm]

/-- **Trace-class membership of the covariance operator (`neurips_sections/theory2.tex`, Eq. 9)**:
if `X` has finite second moment `∫ ω, ‖X ω‖ ^ 2 ∂ℙ < ∞` on a separable Hilbert space `H`
(witnessed by `φ : HilbertBasis ℕ ℝ H`), then `covOp X ℙ` is trace-class. -/
theorem covOp_mem_traceClass {X : Ω_X → H} {ℙ : Measure Ω_X}
    (φ : HilbertBasis ℕ ℝ H) (hX_meas : AEStronglyMeasurable X ℙ)
    (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) ℙ) :
    covOp X ℙ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
  rcases exists_hilbertSchmidt_samplingOp φ hX_meas hX with ⟨J, hJ, hJJ⟩
  rw [← hJJ]
  exact hJ.adjoint.comp_mem_traceClass hJ

/-- **Operator trace of the covariance operator (`neurips_sections/theory2.tex`, Eq. 9)**:
`(covOp X ℙ).operatorTrace = ∫ ω, ‖X ω‖ ^ 2 ∂ℙ`. -/
theorem operatorTrace_covOp {X : Ω_X → H} {ℙ : Measure Ω_X}
    (φ : HilbertBasis ℕ ℝ H) (hX_meas : AEStronglyMeasurable X ℙ)
    (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) ℙ) :
    (covOp X ℙ).operatorTrace = ∫ ω, ‖X ω‖ ^ 2 ∂ℙ := by
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
    (covOp_mem_traceClass φ hX_meas hX) φ]
  simp_rw [inner_covOp_apply hX_meas hX]
  exact (hasSum_integral_inner_sq φ hX_meas hX).tsum_eq

/-- Variational PCA objective identity (`neurips_sections/theory2.tex`, Eq. 9). -/
theorem variationalDiagObjective_covOp {X : Ω_X → H} {ℙ : Measure Ω_X}
    (hX_meas : AEStronglyMeasurable X ℙ) (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) ℙ)
    (p : ℕ → ℝ) (φ : HilbertBasis ℕ ℝ H) (Q : H →L[ℝ] H) :
    variationalDiagObjective p (covOp X ℙ) φ Q =
      ∑' i : ℕ, p i * ∫ ω, ⟪X ω, Q (φ i)⟫_ℝ ^ 2 ∂ℙ := by
  rw [variationalDiagObjective_def]; congr 1; ext i; rw [inner_covOp_apply hX_meas hX]

/-- **Mean-centering decoupling (`appendix/diagonalization-theory.tex`, Eqs. 35–36)**:
for any candidate spatial mean `ν : H`, $\mathbb{E}[\|\nu - X\|^2] = \|\nu - \mathbb{E}[X]\|^2 +
\mathbb{E}[\|X - \mathbb{E}[X]\|^2]$, decoupling mean estimation from basis optimization. -/
theorem expected_sq_dist_eq_mean_plus_centered {X : Ω_X → H} {ℙ : Measure Ω_X}
    [IsProbabilityMeasure ℙ] (hX_meas : AEStronglyMeasurable X ℙ)
    (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) ℙ) (ν : H) :
    ∫ ω, ‖ν - X ω‖ ^ 2 ∂ℙ =
      ‖ν - meanVec X ℙ‖ ^ 2 + ∫ ω, ‖X ω - meanVec X ℙ‖ ^ 2 ∂ℙ := by
  have hmem : MemLp X 2 ℙ := (memLp_two_iff_integrable_sq_norm hX_meas).mpr hX
  have hX1 : Integrable X ℙ := hmem.integrable one_le_two
  set μX := meanVec X ℙ
  have hcent_mem : MemLp (fun ω ↦ X ω - μX) 2 ℙ := hmem.sub (memLp_const μX)
  have hcent_sq : Integrable (fun ω ↦ ‖X ω - μX‖ ^ 2) ℙ :=
    (memLp_two_iff_integrable_sq_norm hcent_mem.aestronglyMeasurable).mp hcent_mem
  have hcent_int : Integrable (fun ω ↦ X ω - μX) ℙ := hX1.sub (integrable_const μX)
  have hcross_int : Integrable (fun ω ↦ 2 * ⟪ν - μX, X ω - μX⟫_ℝ) ℙ :=
    (hcent_int.const_inner (ν - μX)).const_mul 2
  have hsub_int : Integrable (fun ω ↦ ‖ν - μX‖ ^ 2 - 2 * ⟪ν - μX, X ω - μX⟫_ℝ) ℙ :=
    (integrable_const (‖ν - μX‖ ^ 2)).sub hcross_int
  have hexpand : (fun ω ↦ ‖ν - X ω‖ ^ 2) =
      fun ω ↦ (‖ν - μX‖ ^ 2 - 2 * ⟪ν - μX, X ω - μX⟫_ℝ) + ‖X ω - μX‖ ^ 2 := by
    ext ω; rw [show ν - X ω = (ν - μX) - (X ω - μX) by abel, norm_sub_sq_real]
  rw [hexpand, integral_add (f := fun ω ↦ ‖ν - μX‖ ^ 2 - 2 * ⟪ν - μX, X ω - μX⟫_ℝ)
      hsub_int hcent_sq, integral_sub (integrable_const _) hcross_int]
  have hcross_zero : ∫ ω, 2 * ⟪ν - μX, X ω - μX⟫_ℝ ∂ℙ = 0 := by
    rw [integral_const_mul, integral_inner hcent_int (ν - μX),
      integral_sub hX1 (integrable_const μX)]; simp [μX, meanVec_def]
  rw [hcross_zero, sub_zero, integral_const]; simp

/-- **Algorithm 1 discrete quadrature mean loss (`appendix/diagonalization-theory.tex`,
`\label{alg:pca}`, line 40)**:
$\mathcal{L}_{\mathrm{mean}}(\nu, X) = \frac{1}{D} \sum_{j=1}^D (\nu_j - X_j)^2$. -/
noncomputable def algPcaMeanLoss {D : ℕ} (ν X : Fin D → ℝ) : ℝ :=
  (1 / (D : ℝ)) * ∑ j : Fin D, (ν j - X j) ^ 2

/-- Definitional expansion of `algPcaMeanLoss`. -/
theorem algPcaMeanLoss_def {D : ℕ} (ν X : Fin D → ℝ) :
    algPcaMeanLoss ν X = (1 / (D : ℝ)) * ∑ j : Fin D, (ν j - X j) ^ 2 := by
  unfold algPcaMeanLoss; rfl

/-- **Algorithm 1 quadrature squared-projection PCA objective
(`neurips_sections/theory2.tex` Eq. 9 and `appendix/diagonalization-theory.tex` Eq. 35)**:
$\mathcal{J}_{\mathrm{PCA}}^{\mathrm{quad}}(\nu, X, q) =
\left(\frac{1}{D} \sum_{j=1}^D (X_j - \nu_j)\,q_j\right)^2$. -/
noncomputable def algPcaQuadratureObj {D : ℕ} (ν X q : Fin D → ℝ) : ℝ :=
  ((1 / (D : ℝ)) * ∑ j : Fin D, (X j - ν j) * q j) ^ 2

/-- Definitional expansion of `algPcaQuadratureObj`. -/
theorem algPcaQuadratureObj_def {D : ℕ} (ν X q : Fin D → ℝ) :
    algPcaQuadratureObj ν X q = ((1 / (D : ℝ)) * ∑ j : Fin D, (X j - ν j) * q j) ^ 2 := by
  unfold algPcaQuadratureObj; rfl

/-- **Algorithm 1 literal line-41 formula (`appendix/diagonalization-theory.tex`,
`\label{alg:pca}`, line 41)**:
$\frac{1}{D} \sum_{j=1}^D ((X_j - \nu_j)\,q_j)^2$, which averages pointwise squares rather than
squaring the quadrature inner product. -/
noncomputable def algPcaLine41Obj {D : ℕ} (ν X q : Fin D → ℝ) : ℝ :=
  (1 / (D : ℝ)) * ∑ j : Fin D, ((X j - ν j) * q j) ^ 2

/-- Definitional expansion of `algPcaLine41Obj`. -/
theorem algPcaLine41Obj_def {D : ℕ} (ν X q : Fin D → ℝ) :
    algPcaLine41Obj ν X q = (1 / (D : ℝ)) * ∑ j : Fin D, ((X j - ν j) * q j) ^ 2 := by
  unfold algPcaLine41Obj; rfl

/-- **Discrete dataset mean-centering identity for `algPcaMeanLoss`
(`appendix/diagonalization-theory.tex`, `\label{alg:pca}`, line 40)**: for a finite dataset
`X : Fin M → Fin D → ℝ` (`0 < M`) with empirical mean `μX j = (1 / M) * ∑ m, X m j`, the average
quadrature mean loss decomposes into `algPcaMeanLoss ν μX` plus the centered dataset variance. -/
theorem algPcaMeanLoss_dataset_decomp {M D : ℕ} (hM : 0 < M) (ν : Fin D → ℝ)
    (X : Fin M → Fin D → ℝ) :
    let μX : Fin D → ℝ := fun j ↦ (1 / (M : ℝ)) * ∑ m : Fin M, X m j
    (1 / (M : ℝ)) * (∑ m : Fin M, algPcaMeanLoss ν (X m)) =
      algPcaMeanLoss ν μX + (1 / (M : ℝ)) * ∑ m : Fin M, algPcaMeanLoss μX (X m) := by
  intro μX
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hj : ∀ j : Fin D, ∑ m : Fin M, (ν j - X m j) ^ 2 =
      (M : ℝ) * (ν j - μX j) ^ 2 + ∑ m : Fin M, (μX j - X m j) ^ 2 := fun j ↦ by
    have hsum_cent : ∑ m : Fin M, (μX j - X m j) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      dsimp only [μX]; field_simp [hM0]; ring
    calc
      ∑ m : Fin M, (ν j - X m j) ^ 2
        = ∑ m : Fin M,
            ((ν j - μX j) ^ 2 + 2 * (ν j - μX j) * (μX j - X m j) + (μX j - X m j) ^ 2) :=
          Finset.sum_congr rfl fun m _ ↦ by ring
      _ = (M : ℝ) * (ν j - μX j) ^ 2 + 2 * (ν j - μX j) * (∑ m : Fin M, (μX j - X m j)) +
            ∑ m : Fin M, (μX j - X m j) ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ = (M : ℝ) * (ν j - μX j) ^ 2 + ∑ m : Fin M, (μX j - X m j) ^ 2 := by
          rw [hsum_cent, mul_zero, add_zero]
  simp only [algPcaMeanLoss_def, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp_rw [hj, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  field_simp [hM0]

/-- **Expected quadrature mean-centering identity for `algPcaMeanLoss`** over a probability
measure `ℙ`. -/
theorem integral_algPcaMeanLoss_eq {D : ℕ} {X : Ω_X → Fin D → ℝ} {ℙ : Measure Ω_X}
    [IsProbabilityMeasure ℙ] (hX : ∀ j : Fin D, MemLp (fun ω ↦ X ω j) 2 ℙ) (ν : Fin D → ℝ) :
    let μX : Fin D → ℝ := fun j ↦ ∫ ω, X ω j ∂ℙ
    ∫ ω, algPcaMeanLoss ν (X ω) ∂ℙ =
      algPcaMeanLoss ν μX + ∫ ω, algPcaMeanLoss μX (X ω) ∂ℙ := by
  intro μX
  have hint1 : ∀ j : Fin D, Integrable (fun ω ↦ (ν j - X ω j) ^ 2) ℙ := fun j ↦ by
    have hm : MemLp (fun ω ↦ ν j - X ω j) 2 ℙ := (memLp_const (ν j)).sub (hX j)
    simpa [Real.norm_eq_abs, sq_abs] using hm.integrable_norm_pow two_ne_zero
  have hint2 : ∀ j : Fin D, Integrable (fun ω ↦ (μX j - X ω j) ^ 2) ℙ := fun j ↦ by
    have hm : MemLp (fun ω ↦ μX j - X ω j) 2 ℙ := (memLp_const (μX j)).sub (hX j)
    simpa [Real.norm_eq_abs, sq_abs] using hm.integrable_norm_pow two_ne_zero
  simp only [algPcaMeanLoss_def, integral_const_mul, integral_finsetSum _ fun j _ ↦ hint1 j,
    integral_finsetSum _ fun j _ ↦ hint2 j, ← mul_add]
  congr 1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := expected_sq_dist_eq_mean_plus_centered (X := fun ω ↦ X ω j) (ℙ := ℙ)
    (hX j).aestronglyMeasurable
    (by simpa [Real.norm_eq_abs, sq_abs] using (hX j).integrable_norm_pow two_ne_zero) (ν j)
  simp only [Real.norm_eq_abs, sq_abs, meanVec_def] at hj
  rw [hj]; congr 1
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only [μX]; ring)

/-- **Cauchy–Schwarz inequality for `algPcaQuadratureObj` (`appendix/diagonalization-theory.tex`,
`\label{alg:pca}`)**: the squared quadrature projection is bounded by the quadrature norm-squared
of `q` times `algPcaMeanLoss ν X` (provided `0 < D`, guarding division by `D`). -/
theorem algPcaQuadratureObj_le_mul {D : ℕ} (hD : 0 < D) (ν X q : Fin D → ℝ) :
    algPcaQuadratureObj ν X q ≤
      ((1 / (D : ℝ)) * ∑ j : Fin D, q j ^ 2) * algPcaMeanLoss ν X := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  rw [algPcaQuadratureObj_def, algPcaMeanLoss_def]
  have hcs : (∑ j : Fin D, (X j - ν j) * q j) ^ 2 ≤
      (∑ j : Fin D, (X j - ν j) ^ 2) * ∑ j : Fin D, q j ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ X j - ν j) q
  have hsymm : ∑ j : Fin D, (ν j - X j) ^ 2 = ∑ j : Fin D, (X j - ν j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsymm, mul_pow, mul_mul_mul_comm, ← sq (1 / (D : ℝ)), mul_comm (∑ j, q j ^ 2)]
  exact mul_le_mul_of_nonneg_left hcs (sq_pos_of_pos (one_div_pos.mpr hD_pos)).le

/-- **Counterexample separating `algPcaLine41Obj` from `algPcaQuadratureObj`
(`appendix/diagonalization-theory.tex`, `\label{alg:pca}`, line 41)**: on `D = 2` uniform
quadrature points with zero mean `ν = 0`, zero-mean signal `X = ![1, -1]`, and unit-quadrature-norm
basis evaluation `q = ![1, 1]`, `X - ν` is quadrature-orthogonal to `q` so
`algPcaQuadratureObj ν X q = 0`, whereas `algPcaLine41Obj ν X q = 1 ≠ 0`. -/
theorem exists_algPcaLine41Obj_ne_quadratureObj :
    ∃ ν X q : Fin 2 → ℝ,
      ν = 0 ∧
      (1 / (2 : ℝ)) * (∑ j : Fin 2, X j) = 0 ∧
      (1 / (2 : ℝ)) * (∑ j : Fin 2, q j ^ 2) = 1 ∧
      algPcaQuadratureObj ν X q = 0 ∧
      algPcaLine41Obj ν X q = 1 ∧
      algPcaLine41Obj ν X q ≠ algPcaQuadratureObj ν X q := by
  refine ⟨0, ![1, -1], ![1, 1], rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [algPcaQuadratureObj_def, algPcaLine41Obj_def, Fin.sum_univ_two]

end FunctionalPCA

/-! ### 2. Neural Tangent Kernel (NTK) Operator, Trace Identity, and Algorithm 2 -/

section NeuralTangentKernel

variable {Ω : Type*} [MeasurableSpace Ω] {P : ℕ}

/-- **Neural Tangent Kernel operator (`appendix/diagonalization-theory.tex`, Eq. 37)** on
$L^2(\Omega, \mu)$ induced by parameter-gradient features `g : Ω → EuclideanSpace ℝ (Fin P)`. -/
noncomputable def ntkOp (g : Ω → EuclideanSpace ℝ (Fin P)) (μ : Measure Ω)
    (hg : ∀ p : Fin P, MemLp (fun x ↦ g x p) 2 μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ∑ p : Fin P,
    InnerProductSpace.rankOne ℝ ((hg p).toLp (fun x ↦ g x p)) ((hg p).toLp (fun x ↦ g x p))

/-- Definitional expansion of `ntkOp`. -/
theorem ntkOp_def (g : Ω → EuclideanSpace ℝ (Fin P)) (μ : Measure Ω)
    (hg : ∀ p : Fin P, MemLp (fun x ↦ g x p) 2 μ) :
    ntkOp g μ hg = ∑ p : Fin P,
      InnerProductSpace.rankOne ℝ ((hg p).toLp (fun x ↦ g x p)) ((hg p).toLp (fun x ↦ g x p)) := by
  unfold ntkOp; rfl

private lemma inner_toLp_coord_eq_integral (g : Ω → EuclideanSpace ℝ (Fin P)) (μ : Measure Ω)
    (hg : ∀ p : Fin P, MemLp (fun x ↦ g x p) 2 μ) (p : Fin P) (f : Lp ℝ 2 μ) :
    ⟪(hg p).toLp (fun x ↦ g x p), f⟫_ℝ = ∫ y, g y p * f y ∂μ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [(hg p).coeFn_toLp] with y hy; simp [RCLike.inner_apply, hy, mul_comm]

private lemma lp_coeFn_finset_sum {ι : Type*} {μ : Measure Ω} (s : Finset ι)
    (F : ι → Lp ℝ 2 μ) : ⇑(∑ i ∈ s, F i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]; filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      rw [hx, Pi.zero_apply, Finset.sum_empty]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with x hx hsum
      rw [hx, Pi.add_apply, hsum, Finset.sum_insert ha]

private lemma integrable_finsetSum_vec {ι E : Type*} [NormedAddCommGroup E] {μ : Measure Ω}
    (s : Finset ι) {F : ι → Ω → E} (hF : ∀ i ∈ s, Integrable (F i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, F i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha_int : Integrable (F a) μ := hF a (Finset.mem_insert_self a s)
      have hs_int : Integrable (fun x ↦ ∑ i ∈ s, F i x) μ :=
        ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
      exact (ha_int.add hs_int).congr (ae_of_all _ fun x ↦ by simp [Finset.sum_insert ha])

/-- Pointwise a.e. action of `ntkOp` as a finite parameter sum
$(\kappa_\xi f)(x) = \sum_p \left(\int g_p(y) f(y)\,d\mu(y)\right) g_p(x)$. -/
theorem ntkOp_ae_eq (g : Ω → EuclideanSpace ℝ (Fin P)) (μ : Measure Ω)
    (hg : ∀ p : Fin P, MemLp (fun x ↦ g x p) 2 μ) (f : Lp ℝ 2 μ) :
    ⇑(ntkOp g μ hg f) =ᵐ[μ] fun x ↦ ∑ p : Fin P, (∫ y, g y p * f y ∂μ) * g x p := by
  rw [ntkOp_def, sum_apply]
  have hsum := lp_coeFn_finset_sum Finset.univ (fun p : Fin P ↦
    InnerProductSpace.rankOne ℝ ((hg p).toLp (fun x ↦ g x p)) ((hg p).toLp (fun x ↦ g x p)) f)
  have hcoord : ∀ᵐ x ∂μ, ∀ p : Fin P,
      ((InnerProductSpace.rankOne ℝ ((hg p).toLp (fun x ↦ g x p))
        ((hg p).toLp (fun x ↦ g x p)) f) : Ω → ℝ) x = (∫ y, g y p * f y ∂μ) * g x p := by
    rw [ae_all_iff]; intro p; rw [InnerProductSpace.rankOne_apply, inner_toLp_coord_eq_integral]
    filter_upwards [Lp.coeFn_smul (∫ y, g y p * f y ∂μ) ((hg p).toLp (fun x ↦ g x p)),
      (hg p).coeFn_toLp] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
  filter_upwards [hsum, hcoord] with x hx hp; rw [hx]; exact Finset.sum_congr rfl fun p _ ↦ hp p

/-- Integral-kernel representation (`appendix/diagonalization-theory.tex`, Eq. 37):
$(\kappa_\xi f)(x) = \int \langle g(x), g(y) \rangle f(y)\,d\mu(y)$ almost everywhere. -/
theorem ntkOp_ae_eq_integral_inner (g : Ω → EuclideanSpace ℝ (Fin P)) (μ : Measure Ω)
    (hg : ∀ p : Fin P, MemLp (fun x ↦ g x p) 2 μ) (f : Lp ℝ 2 μ) :
    ⇑(ntkOp g μ hg f) =ᵐ[μ] fun x ↦ ∫ y, ⟪g x, g y⟫_ℝ * f y ∂μ := by
  have hint_p : ∀ p : Fin P, Integrable (fun y ↦ g y p * f y) μ := fun p ↦
    (hg p).integrable_mul (Lp.memLp f)
  filter_upwards [ntkOp_ae_eq g μ hg f] with x hx
  have heq : (fun y ↦ ⟪g x, g y⟫_ℝ * f y) = fun y ↦ ∑ p : Fin P, g x p * (g y p * f y) := by
    ext y; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hx, heq, integral_finsetSum _ fun p _ ↦ (hint_p p).const_mul (g x p)]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [integral_const_mul, mul_comm]

/-- `ntkOp` is self-adjoint. -/
theorem ntkOp_selfAdjoint (g : Ω → EuclideanSpace ℝ (Fin P)) (μ : Measure Ω)
    (hg : ∀ p : Fin P, MemLp (fun x ↦ g x p) 2 μ) : IsSelfAdjoint (ntkOp g μ hg) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ntkOp_def, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by simp

/-- `ntkOp` is positive semidefinite (`ContinuousLinearMap.IsPositive`). -/
theorem ntkOp_posSemidef (g : Ω → EuclideanSpace ℝ (Fin P)) (μ : Measure Ω)
    (hg : ∀ p : Fin P, MemLp (fun x ↦ g x p) 2 μ) : (ntkOp g μ hg).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨ntkOp_selfAdjoint g μ hg, fun ϕ ↦ ?_⟩
  rw [ntkOp_def, sum_apply, sum_inner]
  refine Finset.sum_nonneg fun p _ ↦ ?_
  rw [InnerProductSpace.rankOne_apply, inner_smul_left, RCLike.conj_to_real]
  exact mul_self_nonneg _

private lemma operatorTrace_finset_sum {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (s : Finset ι) (T : ι → H →L[ℝ] H)
    (hT : ∀ i ∈ s, T i ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    (∑ i ∈ s, T i).operatorTrace = ∑ i ∈ s, (T i).operatorTrace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha_mem := hT a (Finset.mem_insert_self a s)
      have hs_mem := Submodule.sum_mem _ fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        ContinuousLinearMap.operatorTrace_add_of_mem_traceClass ha_mem hs_mem,
        ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)]

/-- **Trace-class membership of the NTK operator (`appendix/diagonalization-theory.tex`, Eq. 37)**:
`ntkOp g μ hg` is a finite sum of rank-1 operators on $L^2(\Omega, \mu)$ and therefore belongs to
the trace class. -/
theorem ntkOp_mem_traceClass (g : Ω → EuclideanSpace ℝ (Fin P)) (μ : Measure Ω)
    (hg : ∀ p : Fin P, MemLp (fun x ↦ g x p) 2 μ) :
    ntkOp g μ hg ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        (Lp ℝ 2 μ) (Lp ℝ 2 μ)).finiteSubmodule := by
  rw [ntkOp_def]
  exact Submodule.sum_mem _ fun p _ ↦ ContinuousLinearMap.rankOne_mem_traceClass _ _

/-- **Operator trace of the NTK operator (`appendix/diagonalization-theory.tex`, Eq. 37)**:
`(ntkOp g μ hg).operatorTrace = ∑ p : Fin P, ∫ x, g x p ^ 2 ∂μ`. -/
theorem operatorTrace_ntkOp (g : Ω → EuclideanSpace ℝ (Fin P)) (μ : Measure Ω)
    (hg : ∀ p : Fin P, MemLp (fun x ↦ g x p) 2 μ) :
    (ntkOp g μ hg).operatorTrace = ∑ p : Fin P, ∫ x, g x p ^ 2 ∂μ := by
  rw [ntkOp_def, operatorTrace_finset_sum _ _ fun p _ ↦
    ContinuousLinearMap.rankOne_mem_traceClass _ _]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [ContinuousLinearMap.operatorTrace_rankOne, inner_toLp_coord_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [(hg p).coeFn_toLp] with x hx
  rw [hx, sq]

/-- **NTK quadratic form identity (`appendix/diagonalization-theory.tex`, Eqs. 38–41)**:
$\langle \phi, \kappa_\xi \phi \rangle = \left\|\int \phi(x)\,g(x)\,d\mu(x)\right\|_2^2$. -/
theorem inner_ntkOp_eq_norm_sq_expectation (g : Ω → EuclideanSpace ℝ (Fin P)) (μ : Measure Ω)
    (hg : ∀ p : Fin P, MemLp (fun x ↦ g x p) 2 μ) (ϕ : Lp ℝ 2 μ) :
    ⟪ϕ, ntkOp g μ hg ϕ⟫_ℝ = ‖∫ x, ϕ x • g x ∂μ‖ ^ 2 := by
  have hint_coord : ∀ p : Fin P, Integrable (fun x ↦ ϕ x * g x p) μ := fun p ↦
    (Lp.memLp ϕ).integrable_mul (hg p)
  have hdecomp : (fun x ↦ ϕ x • g x) =
      fun x ↦ ∑ p : Fin P, (ϕ x * g x p) • EuclideanSpace.single p (1 : ℝ) := by
    ext x p; simp [Pi.single_apply]
  have hint_vec : Integrable (fun x ↦ ϕ x • g x) μ := by
    rw [hdecomp]; exact integrable_finsetSum_vec _ fun p _ ↦ (hint_coord p).smul_const _
  have hproj : ∀ p : Fin P, (∫ x, ϕ x • g x ∂μ) p = ∫ x, ϕ x * g x p ∂μ := fun p ↦ by
    simpa [EuclideanSpace.proj] using
      ((EuclideanSpace.proj p : EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ).integral_comp_comm hint_vec).symm
  rw [ntkOp_def, sum_apply, inner_sum, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [InnerProductSpace.rankOne_apply, inner_smul_right,
    real_inner_comm ((hg p).toLp (fun x ↦ g x p)) ϕ, inner_toLp_coord_eq_integral g μ hg p ϕ,
    hproj p, Real.norm_eq_abs, sq_abs,
    show (∫ y, g y p * ϕ y ∂μ) = ∫ x, ϕ x * g x p ∂μ from
      integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _), sq]

/-- Variational NTK objective identity (`appendix/diagonalization-theory.tex`, Eq. 42). -/
theorem variationalDiagObjective_ntkOp (g : Ω → EuclideanSpace ℝ (Fin P)) (μ : Measure Ω)
    (hg : ∀ p : Fin P, MemLp (fun x ↦ g x p) 2 μ) (p : ℕ → ℝ)
    (φ : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) (Q : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    variationalDiagObjective p (ntkOp g μ hg) φ Q =
      ∑' i : ℕ, p i * ‖∫ x, (Q (φ i)) x • g x ∂μ‖ ^ 2 := by
  rw [variationalDiagObjective_def]; congr 1; ext i; rw [inner_ntkOp_eq_norm_sq_expectation]

/-- **Algorithm 2 empirical batch gradient (`appendix/diagonalization-theory.tex`,
`\label{alg:ntk}`, line 90)**:
$v = \frac{1}{D} \sum_{j=1}^D q_j\,g_j \in \mathbb{R}^P$. -/
noncomputable def algNtkBatchGrad {D P : ℕ} (q : Fin D → ℝ)
    (g : Fin D → EuclideanSpace ℝ (Fin P)) : EuclideanSpace ℝ (Fin P) :=
  (1 / (D : ℝ)) • ∑ j : Fin D, q j • g j

/-- Definitional expansion of `algNtkBatchGrad`. -/
theorem algNtkBatchGrad_def {D P : ℕ} (q : Fin D → ℝ)
    (g : Fin D → EuclideanSpace ℝ (Fin P)) :
    algNtkBatchGrad q g = (1 / (D : ℝ)) • ∑ j : Fin D, q j • g j := by
  unfold algNtkBatchGrad; rfl

/-- **Algorithm 2 empirical NTK objective (`appendix/diagonalization-theory.tex`,
`\label{alg:ntk}`, line 91)**:
$\mathcal{J}_{\mathrm{NTK}}(q, g) = \|v\|_2^2 =
\left\|\frac{1}{D} \sum_{j=1}^D q_j\,g_j\right\|_2^2$. -/
noncomputable def algNtkObj {D P : ℕ} (q : Fin D → ℝ)
    (g : Fin D → EuclideanSpace ℝ (Fin P)) : ℝ :=
  ‖algNtkBatchGrad q g‖ ^ 2

/-- Definitional expansion of `algNtkObj`. -/
theorem algNtkObj_def {D P : ℕ} (q : Fin D → ℝ)
    (g : Fin D → EuclideanSpace ℝ (Fin P)) :
    algNtkObj q g = ‖algNtkBatchGrad q g‖ ^ 2 := by
  unfold algNtkObj; rfl

/-- **Algorithm 2 empirical NTK quadratic form (`appendix/diagonalization-theory.tex`,
`\label{alg:ntk}`, lines 90–91)**:
`algNtkObj q g = (1 / D) ^ 2 * ∑ j, ∑ k, q j * q k * ⟪g j, g k⟫_ℝ`. -/
theorem algNtkObj_eq_double_sum {D P : ℕ} (q : Fin D → ℝ)
    (g : Fin D → EuclideanSpace ℝ (Fin P)) :
    algNtkObj q g =
      (1 / (D : ℝ)) ^ 2 * ∑ j : Fin D, ∑ k : Fin D, q j * q k * ⟪g j, g k⟫_ℝ := by
  rw [algNtkObj_def, algNtkBatchGrad_def, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    ← real_inner_self_eq_norm_sq, sum_inner]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, mul_assoc]

end NeuralTangentKernel

/-! ### 3. Koopman Operator and Discrete-Time Energy Conservation -/

section Koopman

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Koopman operator (`neurips_sections/theory2.tex`, Eq. 10)** $\mathcal{U} f = f \circ \Psi$
on $L^2(\Omega, \mu)$ associated with a measure-preserving state transformation `Ψ : Ω → Ω`. -/
noncomputable def koopmanOp (Ψ : Ω → Ω) (hΨ : MeasurePreserving Ψ μ μ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (MeasureTheory.Lp.compMeasurePreservingₗᵢ ℝ Ψ hΨ).toContinuousLinearMap

/-- Definitional expansion of `koopmanOp`. -/
theorem koopmanOp_def (Ψ : Ω → Ω) (hΨ : MeasurePreserving Ψ μ μ) :
    koopmanOp Ψ hΨ = (MeasureTheory.Lp.compMeasurePreservingₗᵢ ℝ Ψ hΨ).toContinuousLinearMap := by
  unfold koopmanOp; rfl

/-- Almost-everywhere precomposition formula `koopmanOp Ψ hΨ f =ᵐ[μ] f ∘ Ψ`. -/
theorem koopmanOp_ae_eq (Ψ : Ω → Ω) (hΨ : MeasurePreserving Ψ μ μ) (f : Lp ℝ 2 μ) :
    ⇑(koopmanOp Ψ hΨ f) =ᵐ[μ] f ∘ Ψ := by
  rw [koopmanOp_def, LinearIsometry.coe_toContinuousLinearMap,
    MeasureTheory.Lp.compMeasurePreservingₗᵢ_apply]
  exact MeasureTheory.Lp.coeFn_compMeasurePreserving f hΨ

/-- `koopmanOp Ψ hΨ` preserves norms (`‖koopmanOp Ψ hΨ f‖ = ‖f‖`). -/
@[simp, grind =]
theorem norm_koopmanOp (Ψ : Ω → Ω) (hΨ : MeasurePreserving Ψ μ μ) (f : Lp ℝ 2 μ) :
    ‖koopmanOp Ψ hΨ f‖ = ‖f‖ := by
  rw [koopmanOp_def, LinearIsometry.coe_toContinuousLinearMap]
  exact (MeasureTheory.Lp.compMeasurePreservingₗᵢ ℝ Ψ hΨ).norm_map f

/-- `koopmanOp Ψ hΨ` preserves inner products. -/
@[simp, grind =]
theorem inner_koopmanOp (Ψ : Ω → Ω) (hΨ : MeasurePreserving Ψ μ μ) (f g : Lp ℝ 2 μ) :
    ⟪koopmanOp Ψ hΨ f, koopmanOp Ψ hΨ g⟫_ℝ = ⟪f, g⟫_ℝ := by
  rw [koopmanOp_def, LinearIsometry.coe_toContinuousLinearMap]
  exact (MeasureTheory.Lp.compMeasurePreservingₗᵢ ℝ Ψ hΨ).inner_map_map f g

/-- **Basis determination of the Koopman operator (`neurips_sections/theory2.tex`, Eq. 10)**:
equality of `Q` and `koopmanOp Ψ hΨ` on a `HilbertBasis` implies `Q = koopmanOp Ψ hΨ`. -/
theorem koopmanOp_eq_of_basis_eq {ι : Type*} (Ψ : Ω → Ω) (hΨ : MeasurePreserving Ψ μ μ)
    (φ : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (Q : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (h : ∀ i : ι, Q (φ i) = koopmanOp Ψ hΨ (φ i)) : Q = koopmanOp Ψ hΨ := by
  apply ContinuousLinearMap.ext; intro f
  have hQ : HasSum (fun i : ι ↦ (φ.repr f i) • Q (φ i)) (Q f) := by
    simpa only [map_smul] using Q.hasSum (φ.hasSum_repr f)
  have hU : HasSum (fun i : ι ↦ (φ.repr f i) • koopmanOp Ψ hΨ (φ i)) (koopmanOp Ψ hΨ f) := by
    simpa only [map_smul] using (koopmanOp Ψ hΨ).hasSum (φ.hasSum_repr f)
  rw [show (fun i : ι ↦ (φ.repr f i) • Q (φ i)) =
      fun i : ι ↦ (φ.repr f i) • koopmanOp Ψ hΨ (φ i) by ext i; rw [h i]] at hQ
  exact hQ.unique hU

/-- **Iterated norm conservation (`neurips_sections/theory2.tex`, line 59)**:
for every `Q ∈ soHS H` and `n : ℕ`, `‖(Q ^ n) f‖ ^ 2 = ‖f‖ ^ 2`. -/
theorem norm_iterate_of_mem_soHS {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Q : H →L[ℝ] H} (hQ : Q ∈ soHS H) (n : ℕ) (f : H) :
    ‖(Q ^ n) f‖ ^ 2 = ‖f‖ ^ 2 := by
  suffices hnorm : ∀ m : ℕ, ‖(Q ^ m) f‖ = ‖f‖ by rw [hnorm n]
  intro m; induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        norm_of_mem_soHS hQ, ih]

end Koopman

end Papers.arxiv_2605_19959
