module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noe Blassel, Louis Carillo, Shiva Darshan,
   Raphael Gastaldello, Alessandra Iacobucci, Elisa Marini, Regis Santet, Xiaocheng Shang,
   Gabriel Stoltz, Urbain Vaes, "Mathematical analysis and numerical methods for the computation
   of transport coefficients in molecular dynamics", arXiv:2605.10507v1,
   https://arxiv.org/abs/2605.10507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10507.LinearResponse
public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# NEMD Error Analysis and Synthetic Forcings (§4.1–§4.2)

This module formalizes Sections 4.1–4.2 (`\label{sec:NEMD_error_analysis}`,
`\label{sec:synthetic_forcings}`, lines 958–1128) of `arXiv:2605.10507`:

1. **Differential, vector, and weighted-adjoint primitives**: `nemdGrad`, `nemdHessian`,
   `nemdSqNorm`, `nemdDiffusionCov`, and `nemdWeightedAdjoint` (`nemdWeightedAdjoint_gibbs_eq`).
2. **NEMD error analysis and Talay–Tubaro expansion (§4.1)**: `nemdEstimator`,
   `finiteEtaResponse`, `nemdAsymptoticVar`, perturbed Poisson–Itô decomposition
   (`nemdItoPoissonRemainder_ae_eq`), finite-time bias (`nemd_finiteTime_bias_eq`,
   `nemd_finiteTime_bias_le`), Itô martingale variance (`nemd_martingale_sq_eq`), asymptotic
   variance scaling (`nemdAsymptoticVar_eq_integral_sqNorm`), `noneqOverdampedKernel`, and the
   Talay–Tubaro `O(Δt²)` linear-response bias bound (`talayTubaro_linearResponse_error_bound`,
   `talayTubaro_linearResponse_isBigO`).
3. **Synthetic forcings (§4.2)**: invariance under `L_extra* 1 = 0`
   (`synthetic_preserves_conjugateResponse`, `synthetic_preserves_linearResponse`), Class (1)
   divergence-free weighted drift `driftVecFieldOp` and Class (2) symmetric PSD weighted
   divergence `weightedDiffOp`.

## Formalization notes

* Equation at L1016 inserts a stray factor `\sqrt{2\gamma/\beta}` in front of the Itô integral;
  `nemdItoPoissonRemainder_ae_eq` proves the unscaled identity and
  `nemdItoPoisson_strayFactor_counterexample` witnesses the discrepancy when `2\gamma \neq \beta`.
* Equation at L1020 writes `v_{R,\eta} = 2 = \int \nabla \mathscr{R}_\eta^\top \sigma_\eta
  \sigma_\eta^\top \nabla \mathscr{R}_\eta \, d\pi_\eta = 2 \int R \mathscr{R}_\eta \, d\pi_\eta`
  with a stray `2 =`; `nemdAsymptoticVar_eq_integral_sqNorm` proves
  `2 ∫ R R_η dπ_η = ∫ |σ_ηᵀ ∇R_η|² dπ_η`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Asymptotics Matrix

namespace Papers.arxiv_2605_10507

/-! ### 1. Differential, Vector, Matrix, and Weighted-Adjoint Primitives -/

section Primitives

/-- Coordinate gradient vector `(∇f)(x) = (∂_i f(x))_{i < d}` on `Fin d → ℝ`. -/
noncomputable def nemdGrad {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ coordPartial i f x

lemma nemdGrad_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    nemdGrad f = fun x i ↦ coordPartial i f x := rfl

@[simp, grind =]
lemma nemdGrad_apply {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (i : Fin d) :
    nemdGrad f x i = coordPartial i f x := rfl

/-- Coordinate Hessian matrix `(∇²f)(x)_{i,j} = ∂_i ∂_j f(x)` on `Fin d → ℝ`. -/
noncomputable def nemdHessian {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ coordPartial i (coordPartial j f) x

lemma nemdHessian_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    nemdHessian f = fun x ↦ Matrix.of fun i j ↦ coordPartial i (coordPartial j f) x := rfl

@[simp, grind =]
lemma nemdHessian_apply {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (i j : Fin d) :
    nemdHessian f x i j = coordPartial i (coordPartial j f) x := rfl

/-- Euclidean squared norm `∑ k, (v k) ^ 2` on `Fin m → ℝ`. -/
noncomputable def nemdSqNorm {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m, (v k) ^ 2

lemma nemdSqNorm_def (m : ℕ) : nemdSqNorm (m := m) = fun v ↦ ∑ k : Fin m, (v k) ^ 2 := rfl

@[simp, grind =]
lemma nemdSqNorm_apply {m : ℕ} (v : Fin m → ℝ) :
    nemdSqNorm v = ∑ k : Fin m, (v k) ^ 2 := rfl

lemma nemdSqNorm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ nemdSqNorm v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma dotProduct_le_mul_sqNorm {m : ℕ} {c : ℝ} (hc : 0 < c) (u v : Fin m → ℝ) :
    2 * dotProduct u v ≤ c * nemdSqNorm u + c⁻¹ * nemdSqNorm v := by
  have hsq : 0 ≤ ∑ k : Fin m, (Real.sqrt c * u k - (Real.sqrt c)⁻¹ * v k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hexp : ∑ k : Fin m, (Real.sqrt c * u k - (Real.sqrt c)⁻¹ * v k) ^ 2 =
      c * nemdSqNorm u + c⁻¹ * nemdSqNorm v - 2 * dotProduct u v := by
    simp only [nemdSqNorm_apply, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc.le
    have h2 : ((Real.sqrt c)⁻¹) ^ 2 = c⁻¹ := by rw [inv_pow, h1]
    have h3 : Real.sqrt c * (Real.sqrt c)⁻¹ = 1 := mul_inv_cancel₀ hsc
    calc (Real.sqrt c * u k - (Real.sqrt c)⁻¹ * v k) ^ 2
        = (Real.sqrt c) ^ 2 * (u k) ^ 2 + ((Real.sqrt c)⁻¹) ^ 2 * (v k) ^ 2 -
            2 * (Real.sqrt c * (Real.sqrt c)⁻¹) * (u k * v k) := by ring
      _ = c * (u k) ^ 2 + c⁻¹ * (v k) ^ 2 - 2 * (u k * v k) := by rw [h1, h2, h3]; ring
  linarith

/-- Diffusion covariance matrix `σ(x) σ(x)ᵀ` associated with volatility `σ`. -/
noncomputable def nemdDiffusionCov {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  σ x * (σ x)ᵀ

lemma nemdDiffusionCov_def {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) :
    nemdDiffusionCov σ = fun x ↦ σ x * (σ x)ᵀ := rfl

@[simp, grind =]
lemma nemdDiffusionCov_apply {d m : ℕ} (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (x : Fin d → ℝ) :
    nemdDiffusionCov σ x = σ x * (σ x)ᵀ := rfl

/-- Formal `L²(ψ₀ dx)` adjoint `(∂_j^* f)(x) = -∂_j(f ψ₀)(x) / ψ₀(x)`. -/
noncomputable def nemdWeightedAdjoint {d : ℕ} (ψ₀ : (Fin d → ℝ) → ℝ) (j : Fin d)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  -(coordPartial j (fun y ↦ f y * ψ₀ y) x) / ψ₀ x

lemma nemdWeightedAdjoint_def {d : ℕ} (ψ₀ : (Fin d → ℝ) → ℝ) (j : Fin d)
    (f : (Fin d → ℝ) → ℝ) :
    nemdWeightedAdjoint ψ₀ j f = fun x ↦ -(coordPartial j (fun y ↦ f y * ψ₀ y) x) / ψ₀ x := rfl

@[simp, grind =]
lemma nemdWeightedAdjoint_apply {d : ℕ} (ψ₀ : (Fin d → ℝ) → ℝ) (j : Fin d)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    nemdWeightedAdjoint ψ₀ j f x = -(coordPartial j (fun y ↦ f y * ψ₀ y) x) / ψ₀ x := rfl

/-- Equivalence between `nemdWeightedAdjoint` and `posGibbsAdjoint` for `c * exp (-β V(x))`. -/
theorem nemdWeightedAdjoint_gibbs_eq {d : ℕ} {c β : ℝ} (hc : 0 < c) {V : (Fin d → ℝ) → ℝ}
    (hV : Differentiable ℝ V) (j : Fin d) {f : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (x : Fin d → ℝ) :
    nemdWeightedAdjoint (fun y ↦ c * Real.exp (-β * V y)) j f x =
      posGibbsAdjoint β V j f x := by
  have hV_upd : DifferentiableAt ℝ (fun t : ℝ ↦ V (Function.update x j t)) (x j) :=
    (hV _).comp (x j) (differentiable_update_coord x j (x j))
  have hf_upd : DifferentiableAt ℝ (fun t : ℝ ↦ f (Function.update x j t)) (x j) :=
    (hf _).comp (x j) (differentiable_update_coord x j (x j))
  have hexp_upd : HasDerivAt (fun t : ℝ ↦ c * Real.exp (-β * V (Function.update x j t)))
      (c * (Real.exp (-β * V (Function.update x j (x j))) *
        (-β * deriv (fun t : ℝ ↦ V (Function.update x j t)) (x j)))) (x j) :=
    ((hV_upd.hasDerivAt.const_mul (-β)).exp).const_mul c
  have hprod := hf_upd.hasDerivAt.mul hexp_upd
  rw [Function.update_eq_self] at hprod
  have hcp_f : deriv (fun t : ℝ ↦ f (Function.update x j t)) (x j) = coordPartial j f x :=
    (coordPartial_eq_deriv_update j f x).symm
  have hcp_V : deriv (fun t : ℝ ↦ V (Function.update x j t)) (x j) = coordPartial j V x :=
    (coordPartial_eq_deriv_update j V x).symm
  have hcp_prod : coordPartial j (fun y ↦ f y * (c * Real.exp (-β * V y))) x =
      coordPartial j f x * (c * Real.exp (-β * V x)) +
        f x * (c * (Real.exp (-β * V x) * (-β * coordPartial j V x))) := by
    rw [coordPartial_eq_deriv_update]
    simpa only [Pi.mul_def, hcp_f, hcp_V] using hprod.deriv
  have hden : c * Real.exp (-β * V x) ≠ 0 := (mul_pos hc (Real.exp_pos _)).ne'
  rw [nemdWeightedAdjoint_apply, posGibbsAdjoint_apply, hcp_prod]
  field_simp
  ring

lemma map_coe_timeMeasure_eq {t : ℝ} (ht : 0 ≤ t) :
    Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure t.toNNReal) = volume.restrict (Set.Ioc 0 t) := by
  rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc, Real.coe_toNNReal t ht]
  have emb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  rw [emb.map_comap, Measure.restrict_restrict emb.measurableSet_range, Set.inter_eq_right.mpr]
  rintro x ⟨hx, _⟩
  exact ⟨⟨x, hx.le⟩, rfl⟩

lemma integral_Ioc_nnvolume_eq_intervalIntegral {f : ℝ≥0 → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Set.Ioc 0 t.toNNReal, f s ∂nnvolume) = ∫ s in (0 : ℝ)..t, f s.toNNReal := by
  rw [intervalIntegral.integral_of_le ht, ← map_coe_timeMeasure_eq ht,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp only [Real.toNNReal_coe, timeMeasure_eq_nnvolume_restrict]

lemma integral_sum_itoIntegral_sq {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {b : ι → ℝ≥0 → Ω → ℝ} (hb : ∀ j, BrownianIntegrable ℱ P (b j)) (t : ℝ≥0) :
    ∫ ω, (∑ j : ι, (hW j).itoIntegral (b j) t ω) ^ 2 ∂P =
      ∫ p, (∑ j : ι, (b j p.1 p.2) ^ 2) ∂((timeMeasure t).prod P) := by
  have hsum : (fun ω ↦ (∑ j : ι, (hW j).itoIntegral (b j) t ω) ^ 2) =
      fun ω ↦ ∑ p : ι × ι, (hW p.1).itoIntegral (b p.1) t ω *
        (hW p.2).itoIntegral (b p.2) t ω := by
    ext ω; rw [sq, Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
  have hp_int (p : ι × ι) : Integrable (fun ω ↦
      (hW p.1).itoIntegral (b p.1) t ω * (hW p.2).itoIntegral (b p.2) t ω) P :=
    ((hW p.1).memLp_itoIntegral (hW_cont p.1) (hb p.1) t).integrable_mul
      ((hW p.2).memLp_itoIntegral (hW_cont p.2) (hb p.2) t)
  rw [hsum, integral_finsetSum Finset.univ fun p _ ↦ hp_int p, Fintype.sum_prod_type]
  have hdiag (j : ι) : ∑ k : ι,
      ∫ ω, (hW j).itoIntegral (b j) t ω * (hW k).itoIntegral (b k) t ω ∂P =
      ∫ p, (b j p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) := by
    rw [Finset.sum_eq_single j]
    · simp_rw [← sq]
      exact (hW j).integral_sq_itoIntegral (hW_cont j) (hb j) t
    · intro k _ hkj
      exact (isCrossOrthogonalBrownian_iff.mp hW_orth) j k hkj.symm (b j) (b k) (hb j) (hb k) t
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hdiag]
  exact (integral_finsetSum Finset.univ
    (f := fun (j : ι) (p : ℝ≥0 × Ω) ↦ (b j p.1 p.2) ^ 2) fun j _ ↦
    ((hb j).memLp_timeMeasure t).integrable_sq).symm

end Primitives

/-! ### 2. NEMD Error Analysis and Talay–Tubaro Expansion (§4.1) -/

section NEMDErrorAnalysis

/-- Continuous-time finite-horizon NEMD trajectory estimator `(η * t)⁻¹ ∫₀ᵗ R(x_s) ds`. -/
noncomputable def nemdEstimator {d : ℕ} (R : (Fin d → ℝ) → ℝ) (η t : ℝ)
    (x : ℝ → Fin d → ℝ) : ℝ :=
  (η * t)⁻¹ * ∫ s in (0 : ℝ)..t, R (x s)

lemma nemdEstimator_def {d : ℕ} (R : (Fin d → ℝ) → ℝ) (η t : ℝ) :
    nemdEstimator R η t = fun x ↦ (η * t)⁻¹ * ∫ s in (0 : ℝ)..t, R (x s) := rfl

@[simp, grind =]
lemma nemdEstimator_apply {d : ℕ} (R : (Fin d → ℝ) → ℝ) (η t : ℝ) (x : ℝ → Fin d → ℝ) :
    nemdEstimator R η t x = (η * t)⁻¹ * ∫ s in (0 : ℝ)..t, R (x s) := rfl

/-- Finite-forcing stationary linear-response quotient `α_η = η⁻¹ ∫ R dπ_η`. -/
noncomputable def finiteEtaResponse {d : ℕ} (π_η : Measure (Fin d → ℝ))
    (R : (Fin d → ℝ) → ℝ) (η : ℝ) : ℝ :=
  η⁻¹ * ∫ x, R x ∂π_η

lemma finiteEtaResponse_def {d : ℕ} (π_η : Measure (Fin d → ℝ)) (R : (Fin d → ℝ) → ℝ)
    (η : ℝ) :
    finiteEtaResponse π_η R η = η⁻¹ * ∫ x, R x ∂π_η := rfl

@[simp, grind =]
lemma finiteEtaResponse_apply {d : ℕ} (π_η : Measure (Fin d → ℝ)) (R : (Fin d → ℝ) → ℝ)
    (η : ℝ) :
    finiteEtaResponse π_η R η = η⁻¹ * ∫ x, R x ∂π_η := rfl

/-- Asymptotic variance `v_{R,η} = 2 ∫ R R_η dπ_η` of the time average of `R` under `π_η`. -/
noncomputable def nemdAsymptoticVar {d : ℕ} (π_η : Measure (Fin d → ℝ))
    (R R_η : (Fin d → ℝ) → ℝ) : ℝ :=
  2 * ∫ x, R x * R_η x ∂π_η

lemma nemdAsymptoticVar_def {d : ℕ} (π_η : Measure (Fin d → ℝ)) (R R_η : (Fin d → ℝ) → ℝ) :
    nemdAsymptoticVar π_η R R_η = 2 * ∫ x, R x * R_η x ∂π_η := rfl

@[simp, grind =]
lemma nemdAsymptoticVar_apply {d : ℕ} (π_η : Measure (Fin d → ℝ)) (R R_η : (Fin d → ℝ) → ℝ) :
    nemdAsymptoticVar π_η R R_η = 2 * ∫ x, R x * R_η x ∂π_η := rfl

/-- **Perturbed Poisson–Itô remainder decomposition**: when `Φ ∘ X` is a multi-Brownian Itô
process with generator drift `L_η Φ(X_s)` solving `-L_η Φ = R - ∫ R dπ_η` and diffusion
`(σ_η(X_s)ᵀ *ᵥ ∇Φ(X_s))_k`, `α̂_{η,t} - α_η` splits a.s. into boundary terms plus the Itô
martingale. -/
theorem nemdItoPoissonRemainder_ae_eq {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    {X : ℝ≥0 → Ω → Fin d → ℝ} {b_η : (Fin d → ℝ) → Fin d → ℝ}
    {σ_η : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {π_η : Measure (Fin d → ℝ)} {R Φ : (Fin d → ℝ) → ℝ} {η t : ℝ}
    (hη : η ≠ 0) (ht : 0 < t)
    (hpoisson : ∀ x, -multivariateDiffusionGenerator b_η (nemdDiffusionCov σ_η) Φ x =
      R x - ∫ y, R y ∂π_η)
    (hΦ_ito : IsMultiItoProcess ℱ W P hW (fun s ω ↦ Φ (X s ω)) (fun ω ↦ Φ (X 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator b_η (nemdDiffusionCov σ_η) Φ (X s ω))
      (fun k s ω ↦ ((σ_η (X s ω))ᵀ.mulVec (nemdGrad Φ (X s ω))) k)) :
    ∀ᵐ ω ∂P,
      nemdEstimator R η t (fun s ↦ X s.toNNReal ω) - finiteEtaResponse π_η R η =
        (Φ (X 0 ω) - Φ (X t.toNNReal ω)) / (η * t) +
          (η * t)⁻¹ * ∑ k : Fin m,
            (hW k).itoIntegral
              (fun s ω' ↦ ((σ_η (X s ω'))ᵀ.mulVec (nemdGrad Φ (X s ω'))) k)
              t.toNNReal ω := by
  have ht_nn : 0 ≤ t := ht.le
  have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht_nn
  have hηt : η * t ≠ 0 := mul_ne_zero hη ht.ne'
  have ha_prod : Integrable (Function.uncurry fun s ω ↦
      multivariateDiffusionGenerator b_η (nemdDiffusionCov σ_η) Φ (X s ω))
      ((timeMeasure t.toNNReal).prod P) :=
    (hΦ_ito.brownianIntegrable_drift.memLp_timeMeasure t.toNNReal).integrable one_le_two
  filter_upwards [hΦ_ito.ae_eq t.toNNReal, ha_prod.prod_left_ae] with ω hω h_int
  have hL_ii : IntervalIntegrable (fun s : ℝ ↦
      multivariateDiffusionGenerator b_η (nemdDiffusionCov σ_η) Φ (X s.toNNReal ω))
      volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_nn, IntegrableOn,
      ← map_coe_timeMeasure_eq ht_nn]
    refine NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mpr ?_
    simpa only [Function.comp_def, Real.toNNReal_coe] using
      (show Integrable (fun s : ℝ≥0 ↦
        multivariateDiffusionGenerator b_η (nemdDiffusionCov σ_η) Φ (X s ω))
        (timeMeasure t.toNNReal) from h_int)
  have hR_ii : IntervalIntegrable (fun s : ℝ ↦ R (X s.toNNReal ω)) volume 0 t := by
    have hrew : (fun s : ℝ ↦ R (X s.toNNReal ω)) =
        (fun s ↦ (∫ y, R y ∂π_η) -
          multivariateDiffusionGenerator b_η (nemdDiffusionCov σ_η) Φ (X s.toNNReal ω)) := by
      ext s; linarith [hpoisson (X s.toNNReal ω)]
    rw [hrew]; exact intervalIntegrable_const.sub hL_ii
  have hdrift : ∫ s in Set.Ioc 0 t.toNNReal,
      multivariateDiffusionGenerator b_η (nemdDiffusionCov σ_η) Φ (X s ω) ∂nnvolume =
      t * (∫ y, R y ∂π_η) - ∫ s in (0 : ℝ)..t, R (X s.toNNReal ω) := by
    have heq : (fun s : ℝ≥0 ↦
        multivariateDiffusionGenerator b_η (nemdDiffusionCov σ_η) Φ (X s ω)) =
        fun s ↦ (∫ y, R y ∂π_η) - R (X s ω) := by
      ext s; linarith [hpoisson (X s ω)]
    rw [heq, integral_Ioc_nnvolume_eq_intervalIntegral ht_nn,
      intervalIntegral.integral_sub intervalIntegrable_const hR_ii,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hω' : Φ (X t.toNNReal ω) = Φ (X 0 ω) +
      (t * (∫ y, R y ∂π_η) - ∫ s in (0 : ℝ)..t, R (X s.toNNReal ω)) +
      ∑ k : Fin m, (hW k).itoIntegral
        (fun s ω' ↦ ((σ_η (X s ω'))ᵀ.mulVec (nemdGrad Φ (X s ω'))) k) t.toNNReal ω := by
    simpa only [hdrift] using hω
  rw [nemdEstimator_apply, finiteEtaResponse_apply]
  have hdiff_R : ∫ s in (0 : ℝ)..t, R (X s.toNNReal ω) =
      t * (∫ y, R y ∂π_η) + (Φ (X 0 ω) - Φ (X t.toNNReal ω)) +
      ∑ k : Fin m, (hW k).itoIntegral
        (fun s ω' ↦ ((σ_η (X s ω'))ᵀ.mulVec (nemdGrad Φ (X s ω'))) k) t.toNNReal ω := by
    linarith
  rw [hdiff_R]; field_simp; ring

/-- **Exact finite-time NEMD bias identity**:
`E[α̂_{η,t}] - α_η = (E[Φ(X_0)] - E[Φ(X_t)]) / (η t)`. -/
theorem nemd_finiteTime_bias_eq {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W k s ω))
    {X : ℝ≥0 → Ω → Fin d → ℝ} {b_η : (Fin d → ℝ) → Fin d → ℝ}
    {σ_η : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {π_η : Measure (Fin d → ℝ)} {R Φ : (Fin d → ℝ) → ℝ} {η t : ℝ}
    (hη : η ≠ 0) (ht : 0 < t)
    (hpoisson : ∀ x, -multivariateDiffusionGenerator b_η (nemdDiffusionCov σ_η) Φ x =
      R x - ∫ y, R y ∂π_η)
    (hΦ_ito : IsMultiItoProcess ℱ W P hW (fun s ω ↦ Φ (X s ω)) (fun ω ↦ Φ (X 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator b_η (nemdDiffusionCov σ_η) Φ (X s ω))
      (fun k s ω ↦ ((σ_η (X s ω))ᵀ.mulVec (nemdGrad Φ (X s ω))) k)) :
    Integrable (fun ω ↦ nemdEstimator R η t (fun s ↦ X s.toNNReal ω)) P ∧
      (∫ ω, nemdEstimator R η t (fun s ↦ X s.toNNReal ω) ∂P) - finiteEtaResponse π_η R η =
        ((∫ ω, Φ (X 0 ω) ∂P) - ∫ ω, Φ (X t.toNNReal ω) ∂P) / (η * t) := by
  have hae := nemdItoPoissonRemainder_ae_eq hη ht hpoisson hΦ_ito
  let M : Ω → ℝ := fun ω ↦ ∑ k : Fin m,
    (hW k).itoIntegral
      (fun s ω' ↦ ((σ_η (X s ω'))ᵀ.mulVec (nemdGrad Φ (X s ω'))) k) t.toNNReal ω
  have hΦ0_int : Integrable (fun ω ↦ Φ (X 0 ω)) P := (hΦ_ito.memLp_X 0).integrable one_le_two
  have hΦt_int : Integrable (fun ω ↦ Φ (X t.toNNReal ω)) P :=
    (hΦ_ito.memLp_X t.toNNReal).integrable one_le_two
  have hM_int : Integrable M P :=
    integrable_finsetSum Finset.univ fun k _ ↦
      ((hW k).memLp_itoIntegral (hW_cont k) (hΦ_ito.brownianIntegrable_diff k)
        t.toNNReal).integrable one_le_two
  have hM_zero : ∫ ω, M ω ∂P = 0 := by
    simp only [M]
    rw [integral_finsetSum Finset.univ fun k _ ↦
      ((hW k).memLp_itoIntegral (hW_cont k) (hΦ_ito.brownianIntegrable_diff k)
        t.toNNReal).integrable one_le_two]
    exact Finset.sum_eq_zero fun k _ ↦
      (hW k).integral_itoIntegral_eq_zero (hW_cont k) (hΦ_ito.brownianIntegrable_diff k)
        t.toNNReal
  have hrhs_int : Integrable (fun ω ↦ (Φ (X 0 ω) - Φ (X t.toNNReal ω)) / (η * t) +
      (η * t)⁻¹ * M ω) P :=
    ((hΦ0_int.sub hΦt_int).div_const (η * t)).add (hM_int.const_mul (η * t)⁻¹)
  have hest_eq : (fun ω ↦ nemdEstimator R η t (fun s ↦ X s.toNNReal ω)) =ᵐ[P]
      fun ω ↦ finiteEtaResponse π_η R η +
        ((Φ (X 0 ω) - Φ (X t.toNNReal ω)) / (η * t) + (η * t)⁻¹ * M ω) :=
    hae.mono fun ω hω ↦ by linarith
  have hest_int : Integrable (fun ω ↦ nemdEstimator R η t (fun s ↦ X s.toNNReal ω)) P :=
    ((integrable_const _).add hrhs_int).congr hest_eq.symm
  refine ⟨hest_int, ?_⟩
  have h1 : ∫ ω, (nemdEstimator R η t (fun s ↦ X s.toNNReal ω) -
      finiteEtaResponse π_η R η) ∂P =
      ∫ ω, ((Φ (X 0 ω) - Φ (X t.toNNReal ω)) / (η * t) + (η * t)⁻¹ * M ω) ∂P :=
    integral_congr_ae hae
  rw [integral_sub hest_int (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_add (f := fun ω ↦ (Φ (X 0 ω) - Φ (X t.toNNReal ω)) / (η * t))
      (g := fun ω ↦ (η * t)⁻¹ * M ω)
      ((hΦ0_int.sub hΦt_int).div_const (η * t)) (hM_int.const_mul (η * t)⁻¹),
    integral_const_mul, hM_zero, mul_zero, add_zero] at h1
  rw [h1, integral_div,
    integral_sub (f := fun ω ↦ Φ (X 0 ω)) (g := fun ω ↦ Φ (X t.toNNReal ω)) hΦ0_int hΦt_int]

/-- **Finite-time NEMD bias bound**:
`|E[α̂_{η,t}] - α_η| ≤ (∫ |Φ(X_0)| dP + ∫ |Φ(X_t)| dP) / (|η| * t)`. -/
theorem nemd_finiteTime_bias_le {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W k s ω))
    {X : ℝ≥0 → Ω → Fin d → ℝ} {b_η : (Fin d → ℝ) → Fin d → ℝ}
    {σ_η : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    {π_η : Measure (Fin d → ℝ)} {R Φ : (Fin d → ℝ) → ℝ} {η t : ℝ}
    (hη : η ≠ 0) (ht : 0 < t)
    (hpoisson : ∀ x, -multivariateDiffusionGenerator b_η (nemdDiffusionCov σ_η) Φ x =
      R x - ∫ y, R y ∂π_η)
    (hΦ_ito : IsMultiItoProcess ℱ W P hW (fun s ω ↦ Φ (X s ω)) (fun ω ↦ Φ (X 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator b_η (nemdDiffusionCov σ_η) Φ (X s ω))
      (fun k s ω ↦ ((σ_η (X s ω))ᵀ.mulVec (nemdGrad Φ (X s ω))) k)) :
    |(∫ ω, nemdEstimator R η t (fun s ↦ X s.toNNReal ω) ∂P) - finiteEtaResponse π_η R η| ≤
      ((∫ ω, |Φ (X 0 ω)| ∂P) + ∫ ω, |Φ (X t.toNNReal ω)| ∂P) / (|η| * t) := by
  have heq := (nemd_finiteTime_bias_eq hW_cont hη ht hpoisson hΦ_ito).2
  rw [heq, abs_div, abs_mul, abs_of_pos ht]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (abs_nonneg η) ht.le)
  calc |((∫ ω, Φ (X 0 ω) ∂P) - ∫ ω, Φ (X t.toNNReal ω) ∂P)|
      ≤ |∫ ω, Φ (X 0 ω) ∂P| + |∫ ω, Φ (X t.toNNReal ω) ∂P| := abs_sub _ _
    _ ≤ (∫ ω, |Φ (X 0 ω)| ∂P) + ∫ ω, |Φ (X t.toNNReal ω)| ∂P := by
        gcongr
        · simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω ↦ Φ (X 0 ω))
        · simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω ↦ Φ (X t.toNNReal ω))

/-- **Exact Itô martingale variance identity** for the NEMD estimator. -/
theorem nemd_martingale_sq_eq {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ k : Fin m, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun s ↦ W k s ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X : ℝ≥0 → Ω → Fin d → ℝ} {b_η : (Fin d → ℝ) → Fin d → ℝ}
    {σ_η : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {Φ : (Fin d → ℝ) → ℝ} (η t : ℝ)
    (hΦ_ito : IsMultiItoProcess ℱ W P hW (fun s ω ↦ Φ (X s ω)) (fun ω ↦ Φ (X 0 ω))
      (fun s ω ↦ multivariateDiffusionGenerator b_η (nemdDiffusionCov σ_η) Φ (X s ω))
      (fun k s ω ↦ ((σ_η (X s ω))ᵀ.mulVec (nemdGrad Φ (X s ω))) k)) :
    ∫ ω, ((η * t)⁻¹ * ∑ k : Fin m,
        (hW k).itoIntegral
          (fun s ω' ↦ ((σ_η (X s ω'))ᵀ.mulVec (nemdGrad Φ (X s ω'))) k)
          t.toNNReal ω) ^ 2 ∂P =
      (η ^ 2 * t ^ 2)⁻¹ * ∫ p,
        nemdSqNorm ((σ_η (X p.1 p.2))ᵀ.mulVec (nemdGrad Φ (X p.1 p.2)))
        ∂((timeMeasure t.toNNReal).prod P) := by
  have hrew : (fun ω ↦ ((η * t)⁻¹ * ∑ k : Fin m, (hW k).itoIntegral
      (fun s ω' ↦ ((σ_η (X s ω'))ᵀ.mulVec (nemdGrad Φ (X s ω'))) k) t.toNNReal ω) ^ 2) =
      fun ω ↦ (η ^ 2 * t ^ 2)⁻¹ * (∑ k : Fin m, (hW k).itoIntegral
        (fun s ω' ↦ ((σ_η (X s ω'))ᵀ.mulVec (nemdGrad Φ (X s ω'))) k) t.toNNReal ω) ^ 2 := by
    ext ω; ring
  rw [hrew, integral_const_mul,
    integral_sum_itoIntegral_sq hW_cont hW_orth hΦ_ito.brownianIntegrable_diff t.toNNReal]
  rfl

/-- Diagonal carré du champ: `Γ_{L}(f, f)(x) = ½ |σ(x)ᵀ ∇f(x)|²`. -/
theorem bilinearCarreDuChamp_diffusionCov_self {d m : ℕ} (b : (Fin d → ℝ) → Fin d → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : Fin d → ℝ) :
    bilinearCarreDuChamp (multivariateDiffusionGenerator b (nemdDiffusionCov σ)) f f x =
      (1 / 2 : ℝ) * nemdSqNorm ((σ x)ᵀ.mulVec (nemdGrad f x)) := by
  rw [bilinearCarreDuChamp_multivariateDiffusionGenerator_self b (nemdDiffusionCov σ) hf x]
  congr 1
  simp only [nemdDiffusionCov_apply, Matrix.mul_apply, Matrix.transpose_apply, nemdSqNorm_apply,
    Matrix.mulVec, dotProduct, nemdGrad_apply]
  have h1 : ∀ i j : Fin d, (∑ k : Fin m, σ x i k * σ x j k) *
      coordPartial i f x * coordPartial j f x =
      ∑ k : Fin m, (σ x i k * coordPartial i f x) * (σ x j k * coordPartial j f x) := by
    intro i j; rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  calc ∑ i : Fin d, ∑ j : Fin d,
        (∑ k : Fin m, σ x i k * σ x j k) * coordPartial i f x * coordPartial j f x
      = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin m,
          (σ x i k * coordPartial i f x) * (σ x j k * coordPartial j f x) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h1 i j
    _ = ∑ i : Fin d, ∑ k : Fin m, ∑ j : Fin d,
          (σ x i k * coordPartial i f x) * (σ x j k * coordPartial j f x) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : Fin m, ∑ i : Fin d, ∑ j : Fin d,
          (σ x i k * coordPartial i f x) * (σ x j k * coordPartial j f x) := Finset.sum_comm
    _ = ∑ k : Fin m, (∑ i : Fin d, σ x i k * coordPartial i f x) ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_mul_sum, sq]

/-- **Centered asymptotic variance scaling identity**:
`2 ∫ (R - ∫ R dπ_η) R_η dπ_η = ∫ |σ_ηᵀ ∇R_η|² dπ_η`. -/
theorem nemdAsymptoticVar_centered_eq_integral_sqNorm {d m : ℕ}
    {π_η : Measure (Fin d → ℝ)} {b_η : (Fin d → ℝ) → Fin d → ℝ}
    {σ_η : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {R R_η : (Fin d → ℝ) → ℝ}
    (hRη : ContDiff ℝ 2 R_η)
    (hpoisson : ∀ x, -multivariateDiffusionGenerator b_η (nemdDiffusionCov σ_η) R_η x =
      R x - ∫ y, R y ∂π_η)
    (hinv_sq : ∫ x, multivariateDiffusionGenerator b_η (nemdDiffusionCov σ_η) (R_η ^ 2) x ∂π_η =
      0)
    (hint1 : Integrable (fun x ↦ (R x - ∫ y, R y ∂π_η) * R_η x) π_η)
    (hint2 : Integrable (fun x ↦ nemdSqNorm ((σ_η x)ᵀ.mulVec (nemdGrad R_η x))) π_η) :
    2 * ∫ x, (R x - ∫ y, R y ∂π_η) * R_η x ∂π_η =
      ∫ x, nemdSqNorm ((σ_η x)ᵀ.mulVec (nemdGrad R_η x)) ∂π_η := by
  let L := multivariateDiffusionGenerator b_η (nemdDiffusionCov σ_η)
  have hfun : (fun x ↦ L (R_η ^ 2) x) =
      fun x ↦ -2 * ((R x - ∫ y, R y ∂π_η) * R_η x) +
        nemdSqNorm ((σ_η x)ᵀ.mulVec (nemdGrad R_η x)) := by
    ext x
    have h1 := bilinearCarreDuChamp_self_eq L R_η x
    have h2 := bilinearCarreDuChamp_diffusionCov_self b_η σ_η hRη x
    have h3 : -L R_η x = R x - ∫ y, R y ∂π_η := hpoisson x
    dsimp only [L] at h1 h2 h3 ⊢
    rw [← h3]
    linarith
  rw [show (fun x ↦ multivariateDiffusionGenerator b_η (nemdDiffusionCov σ_η) (R_η ^ 2) x) =
      fun x ↦ L (R_η ^ 2) x from rfl, hfun,
    integral_add (hint1.const_mul (-2)) hint2, integral_const_mul] at hinv_sq
  linarith

/-- **Asymptotic variance scaling identity** for centered Poisson solutions:
`2 ∫ R R_η dπ_η = ∫ |σ_ηᵀ ∇R_η|² dπ_η`. -/
theorem nemdAsymptoticVar_eq_integral_sqNorm {d m : ℕ}
    {π_η : Measure (Fin d → ℝ)} {b_η : (Fin d → ℝ) → Fin d → ℝ}
    {σ_η : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {R R_η : (Fin d → ℝ) → ℝ}
    (hRη : ContDiff ℝ 2 R_η)
    (hpoisson : ∀ x, -multivariateDiffusionGenerator b_η (nemdDiffusionCov σ_η) R_η x =
      R x - ∫ y, R y ∂π_η)
    (hinv_sq : ∫ x, multivariateDiffusionGenerator b_η (nemdDiffusionCov σ_η) (R_η ^ 2) x ∂π_η =
      0)
    (hcenter : ∫ x, R_η x ∂π_η = 0)
    (hint_R : Integrable (fun x ↦ R x * R_η x) π_η) (hint_Rη : Integrable R_η π_η)
    (hint2 : Integrable (fun x ↦ nemdSqNorm ((σ_η x)ᵀ.mulVec (nemdGrad R_η x))) π_η) :
    nemdAsymptoticVar π_η R R_η =
      ∫ x, nemdSqNorm ((σ_η x)ᵀ.mulVec (nemdGrad R_η x)) ∂π_η := by
  have hint1 : Integrable (fun x ↦ (R x - ∫ y, R y ∂π_η) * R_η x) π_η := by
    have hrew : (fun x ↦ (R x - ∫ y, R y ∂π_η) * R_η x) =
        fun x ↦ R x * R_η x - (∫ y, R y ∂π_η) * R_η x := by ext x; ring
    rw [hrew]; exact hint_R.sub (hint_Rη.const_mul _)
  have hmain := nemdAsymptoticVar_centered_eq_integral_sqNorm hRη hpoisson hinv_sq hint1 hint2
  have hsplit : ∫ x, (R x - ∫ y, R y ∂π_η) * R_η x ∂π_η = ∫ x, R x * R_η x ∂π_η := by
    have hrew : (fun x ↦ (R x - ∫ y, R y ∂π_η) * R_η x) =
        fun x ↦ R x * R_η x - (∫ y, R y ∂π_η) * R_η x := by ext x; ring
    rw [hrew, integral_sub hint_R (hint_Rη.const_mul _), integral_const_mul, hcenter, mul_zero,
      sub_zero]
  rw [nemdAsymptoticVar_apply, ← hsplit, hmain]

/-- **Erratum witness on L1016 (stray `\sqrt{2\gamma/\beta}` prefactor)**: in the 1D
overdamped Ornstein–Uhlenbeck system (`V(x) = x^2 / 2`, `σ = √(2/β)`, `b(x) = -x`, `R(x) = x`,
`R_η(x) = x`), the Itô diffusion coefficient in `nemdItoPoissonRemainder_ae_eq` is
`σᵀ ∇R_η = √(2/β)`, whose squared norm under the Gaussian invariant measure `N(0, β⁻¹)` equals
`2/β = 2 ∫ R R_η dπ_η`; multiplying the Itô term by `\sqrt{2\gamma/\beta}` scales the quadratic
variation / martingale second moment by `2γ / β`, matching L1020 iff `2γ = β`. -/
theorem nemdItoPoisson_strayFactor_counterexample {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ)
    (hne : 2 * γ ≠ β) :
    let π := gaussianRefMeasure (Fin 1) β⁻¹.toNNReal
    let σ : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun _ ↦ Matrix.of fun _ _ ↦ Real.sqrt (2 / β)
    let R : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0
    (nemdAsymptoticVar π R R = 2 * β⁻¹) ∧
      (∫ x, nemdSqNorm ((σ x)ᵀ.mulVec (nemdGrad R x)) ∂π = 2 * β⁻¹) ∧
      ((Real.sqrt (2 * γ / β)) ^ 2 *
          ∫ x, nemdSqNorm ((σ x)ᵀ.mulVec (nemdGrad R x)) ∂π ≠
        nemdAsymptoticVar π R R) := by
  intro π σ R
  have hβ_coe : ((β⁻¹.toNNReal : ℝ≥0) : ℝ) = β⁻¹ := Real.coe_toNNReal β⁻¹ (inv_pos.mpr hβ).le
  have hvar : ∫ x : Fin 1 → ℝ, (x 0) ^ 2 ∂π = β⁻¹ := by
    simpa only [π, hβ_coe] using integral_eval_sq_gaussianRefMeasure (ι := Fin 1) β⁻¹.toNNReal 0
  have hgrad (x : Fin 1 → ℝ) : nemdGrad R x 0 = 1 := by
    rw [nemdGrad_apply, coordPartial_eq_deriv_update]
    have hfun : (fun t : ℝ ↦ R (Function.update x 0 t)) = fun t ↦ t := funext fun t ↦ by simp [R]
    rw [hfun, deriv_id'']
  have hsqnorm (x : Fin 1 → ℝ) : nemdSqNorm ((σ x)ᵀ.mulVec (nemdGrad R x)) = 2 / β := by
    rw [nemdSqNorm_apply, Fin.sum_univ_one]
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_one, σ,
      Matrix.of_apply, hgrad x, mul_one]
    rw [Real.sq_sqrt (div_nonneg zero_le_two hβ.le)]
  have hI1 : nemdAsymptoticVar π R R = 2 * β⁻¹ := by
    rw [nemdAsymptoticVar_apply]; simp only [R, ← sq, hvar]
  have hI2 : ∫ x, nemdSqNorm ((σ x)ᵀ.mulVec (nemdGrad R x)) ∂π = 2 * β⁻¹ := by
    simp_rw [hsqnorm, integral_const, probReal_univ, smul_eq_mul, one_mul, div_eq_mul_inv]
  refine ⟨hI1, hI2, ?_⟩
  rw [hI1, hI2, Real.sq_sqrt (div_nonneg (by positivity) hβ.le)]
  intro heq
  have h2β : (2 * β⁻¹ : ℝ) ≠ 0 := by positivity
  have h1 := mul_right_cancel₀ h2β (heq.trans (one_mul (2 * β⁻¹)).symm)
  exact hne ((div_eq_one_iff_eq hβ.ne').mp h1)

/-- One-step Euler–Maruyama map `q ↦ q - Δt (∇V(q) + η F(q)) + √(2 Δt / β) g`. -/
noncomputable def noneqOverdampedStep {d : ℕ} (gradV F : (Fin d → ℝ) → Fin d → ℝ)
    (β η dt : ℝ) (q g : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ q i - dt * (gradV q i + η * F q i) + Real.sqrt (2 * dt / β) * g i

lemma noneqOverdampedStep_def {d : ℕ} (gradV F : (Fin d → ℝ) → Fin d → ℝ) (β η dt : ℝ) :
    noneqOverdampedStep gradV F β η dt =
      fun q g i ↦ q i - dt * (gradV q i + η * F q i) + Real.sqrt (2 * dt / β) * g i := rfl

@[simp, grind =]
lemma noneqOverdampedStep_apply {d : ℕ} (gradV F : (Fin d → ℝ) → Fin d → ℝ) (β η dt : ℝ)
    (q g : Fin d → ℝ) (i : Fin d) :
    noneqOverdampedStep gradV F β η dt q g i =
      q i - dt * (gradV q i + η * F q i) + Real.sqrt (2 * dt / β) * g i := rfl

/-- Markov transition kernel of the nonequilibrium overdamped Euler–Maruyama discretization. -/
noncomputable def noneqOverdampedKernel {d : ℕ} (gradV F : (Fin d → ℝ) → Fin d → ℝ)
    (hgradV : Measurable gradV) (hF : Measurable F) (β η dt : ℝ) :
    Kernel (Fin d → ℝ) (Fin d → ℝ) where
  toFun q := (gaussianRefMeasure (Fin d) 1).map (noneqOverdampedStep gradV F β η dt q)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hm_step : Measurable (Function.uncurry (noneqOverdampedStep gradV F β η dt)) := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      have hq : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.1 i) :=
        (measurable_pi_apply i).comp measurable_fst
      have hgV : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ gradV p.1 i) :=
        (measurable_pi_apply i).comp (hgradV.comp measurable_fst)
      have hFp : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ F p.1 i) :=
        (measurable_pi_apply i).comp (hF.comp measurable_fst)
      have hg : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.2 i) :=
        (measurable_pi_apply i).comp measurable_snd
      exact (hq.sub (measurable_const.mul (hgV.add (measurable_const.mul hFp)))).add
        (measurable_const.mul hg)
    have hs_eq : (fun q ↦ ((gaussianRefMeasure (Fin d) 1).map
        (noneqOverdampedStep gradV F β η dt q)) s) =
        fun q ↦ gaussianRefMeasure (Fin d) 1
          (Prod.mk q ⁻¹' (Function.uncurry (noneqOverdampedStep gradV F β η dt) ⁻¹' s)) := by
      ext q
      have hgm : Measurable (noneqOverdampedStep gradV F β η dt q) :=
        hm_step.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hgm hs]; rfl
    rw [hs_eq]
    exact measurable_measure_prodMk_left (hs.preimage hm_step)

instance isMarkovKernel_noneqOverdampedKernel {d : ℕ} (gradV F : (Fin d → ℝ) → Fin d → ℝ)
    (hgradV : Measurable gradV) (hF : Measurable F) (β η dt : ℝ) :
    IsMarkovKernel (noneqOverdampedKernel gradV F hgradV hF β η dt) where
  isProbabilityMeasure q := by
    have hgm : Measurable (noneqOverdampedStep gradV F β η dt q) :=
      measurable_pi_iff.mpr fun i ↦
        (measurable_const.sub (measurable_const.mul
          (measurable_const.add measurable_const))).add
            (measurable_const.mul (measurable_pi_apply i))
    exact ⟨by rw [noneqOverdampedKernel, Kernel.coe_mk, Measure.map_apply hgm .univ,
      Set.preimage_univ, measure_univ]⟩

/-- **Two-parameter Talay–Tubaro linear-response error bound**:
`|α_{Δt} - (α + Δt ∫ R f_{1,1} dν)| ≤ K Δt²`. -/
theorem talayTubaro_linearResponse_error_bound {d : ℕ}
    {ν_fam : ℝ → ℝ → Measure (Fin d → ℝ)} {ν : Measure (Fin d → ℝ)}
    {R f₀₁ f₁₀ f₁₁ : (Fin d → ℝ) → ℝ} {rem : ℝ → ℝ → ℝ}
    {α Δt K η₀ α_dt : ℝ} (hη₀ : 0 < η₀)
    (hintR : Integrable R ν) (hint₀₁ : Integrable (fun q ↦ R q * f₀₁ q) ν)
    (hint₁₀ : Integrable (fun q ↦ R q * f₁₀ q) ν) (hint₁₁ : Integrable (fun q ↦ R q * f₁₁ q) ν)
    (hα : ∫ q, R q * f₀₁ q ∂ν = α)
    (hexp : ∀ η, |η| ≤ η₀ → ∫ q, R q ∂(ν_fam η Δt) =
      ∫ q, R q * (1 + η * f₀₁ q + Δt * f₁₀ q + η * Δt * f₁₁ q) ∂ν + rem η Δt)
    (hrem : ∀ η, 0 < η → η ≤ η₀ → |rem η Δt - rem 0 Δt| ≤ K * η * (η + Δt ^ 2))
    (hlim : Tendsto (fun η ↦ η⁻¹ * ((∫ q, R q ∂(ν_fam η Δt)) - ∫ q, R q ∂(ν_fam 0 Δt)))
      (𝓝[>] (0 : ℝ)) (𝓝 α_dt)) :
    |α_dt - (α + Δt * ∫ q, R q * f₁₁ q ∂ν)| ≤ K * Δt ^ 2 := by
  let target : ℝ := α + Δt * ∫ q, R q * f₁₁ q ∂ν
  have hdiff_id : ∀ η : ℝ, η ≠ 0 → |η| ≤ η₀ →
      η⁻¹ * ((∫ q, R q ∂(ν_fam η Δt)) - ∫ q, R q ∂(ν_fam 0 Δt)) - target =
        η⁻¹ * (rem η Δt - rem 0 Δt) := by
    intro η hη hη_le
    have hsplit (η' : ℝ) : ∫ q, R q * (1 + η' * f₀₁ q + Δt * f₁₀ q + η' * Δt * f₁₁ q) ∂ν =
        (∫ q, R q ∂ν) + η' * (∫ q, R q * f₀₁ q ∂ν) + Δt * (∫ q, R q * f₁₀ q ∂ν) +
          η' * Δt * (∫ q, R q * f₁₁ q ∂ν) := by
      have hfun : (fun q ↦ R q * (1 + η' * f₀₁ q + Δt * f₁₀ q + η' * Δt * f₁₁ q)) =
          fun q ↦ (R q + η' * (R q * f₀₁ q)) + (Δt * (R q * f₁₀ q) + η' * Δt * (R q * f₁₁ q)) :=
        funext fun q ↦ by ring
      rw [hfun,
        integral_add (f := fun q ↦ R q + η' * (R q * f₀₁ q))
          (g := fun q ↦ Δt * (R q * f₁₀ q) + η' * Δt * (R q * f₁₁ q))
          (hintR.add (hint₀₁.const_mul η'))
          ((hint₁₀.const_mul Δt).add (hint₁₁.const_mul (η' * Δt))),
        integral_add (f := R) (g := fun q ↦ η' * (R q * f₀₁ q)) hintR (hint₀₁.const_mul η'),
        integral_add (f := fun q ↦ Δt * (R q * f₁₀ q)) (g := fun q ↦ η' * Δt * (R q * f₁₁ q))
          (hint₁₀.const_mul Δt) (hint₁₁.const_mul (η' * Δt)),
        integral_const_mul, integral_const_mul, integral_const_mul]
      ring
    rw [hexp η hη_le, hexp 0 (by simpa [abs_zero] using hη₀.le), hsplit η, hsplit 0]
    simp only [zero_mul, add_zero, hα, target]; field_simp [hη]; ring
  have hbd_ev : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      |η⁻¹ * ((∫ q, R q ∂(ν_fam η Δt)) - ∫ q, R q ∂(ν_fam 0 Δt)) - target| ≤
        K * (η + Δt ^ 2) := by
    filter_upwards [Ioo_mem_nhdsGT hη₀] with η hη
    have hη_abs : |η| ≤ η₀ := by rw [abs_of_pos hη.1]; exact hη.2.le
    rw [hdiff_id η hη.1.ne' hη_abs, abs_mul, abs_inv, abs_of_pos hη.1]
    calc η⁻¹ * |rem η Δt - rem 0 Δt|
        ≤ η⁻¹ * (K * η * (η + Δt ^ 2)) :=
          mul_le_mul_of_nonneg_left (hrem η hη.1 hη.2.le) (inv_nonneg.mpr hη.1.le)
      _ = K * (η + Δt ^ 2) := by field_simp [hη.1.ne']
  have hlim_rhs : Tendsto (fun η : ℝ ↦ K * (η + Δt ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 (K * Δt ^ 2)) := by
    have ht0 : Tendsto (fun η : ℝ ↦ η) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [zero_add] using (ht0.add_const (Δt ^ 2)).const_mul K
  exact le_of_tendsto_of_tendsto ((hlim.sub_const target).abs) hlim_rhs hbd_ev

/-- **Asymptotic `O(Δt²)` Talay–Tubaro corollary**. -/
theorem talayTubaro_linearResponse_isBigO {d : ℕ}
    {ν_fam : ℝ → ℝ → Measure (Fin d → ℝ)} {ν : Measure (Fin d → ℝ)}
    {R f₀₁ f₁₀ f₁₁ : (Fin d → ℝ) → ℝ} {rem : ℝ → ℝ → ℝ}
    {α K η₀ Δt₀ : ℝ} {α_dt : ℝ → ℝ}
    (hη₀ : 0 < η₀) (hΔt₀ : 0 < Δt₀)
    (hintR : Integrable R ν) (hint₀₁ : Integrable (fun q ↦ R q * f₀₁ q) ν)
    (hint₁₀ : Integrable (fun q ↦ R q * f₁₀ q) ν) (hint₁₁ : Integrable (fun q ↦ R q * f₁₁ q) ν)
    (hα : ∫ q, R q * f₀₁ q ∂ν = α)
    (hexp : ∀ η Δt', |η| ≤ η₀ → 0 < Δt' → Δt' ≤ Δt₀ → ∫ q, R q ∂(ν_fam η Δt') =
      ∫ q, R q * (1 + η * f₀₁ q + Δt' * f₁₀ q + η * Δt' * f₁₁ q) ∂ν + rem η Δt')
    (hrem : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ →
      ∀ η, 0 < η → η ≤ η₀ → |rem η Δt - rem 0 Δt| ≤ K * η * (η + Δt ^ 2))
    (hlim : ∀ Δt, 0 < Δt → Δt ≤ Δt₀ →
      Tendsto (fun η ↦ η⁻¹ * ((∫ q, R q ∂(ν_fam η Δt)) - ∫ q, R q ∂(ν_fam 0 Δt)))
        (𝓝[>] (0 : ℝ)) (𝓝 (α_dt Δt))) :
    (fun Δt ↦ α_dt Δt - (α + Δt * ∫ q, R q * f₁₁ q ∂ν)) =O[𝓝[>] (0 : ℝ)]
      fun Δt ↦ Δt ^ 2 := by
  refine Asymptotics.isBigO_iff.mpr ⟨K, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hΔt₀] with Δt hΔt
  have hbd := talayTubaro_linearResponse_error_bound hη₀ hintR hint₀₁ hint₁₀ hint₁₁ hα
    (fun η hη ↦ hexp η Δt hη hΔt.1 hΔt.2.le)
    (hrem Δt hΔt.1 hΔt.2.le) (hlim Δt hΔt.1 hΔt.2.le)
  simpa only [Real.norm_eq_abs, abs_sq, sq_abs] using hbd

end NEMDErrorAnalysis

/-! ### 3. Synthetic Forcings (§4.2 General Theory) -/

section SyntheticForcings

/-- Synthetic perturbed generator `L_{η,a} = L₀ + η (L̃ + a L_extra)`. -/
noncomputable def syntheticGenerator {E : Type*} (L₀ Ltilde Lextra : (E → ℝ) → E → ℝ)
    (η a : ℝ) (φ : E → ℝ) (x : E) : ℝ :=
  L₀ φ x + η * (Ltilde φ x + a * Lextra φ x)

lemma syntheticGenerator_def {E : Type*} (L₀ Ltilde Lextra : (E → ℝ) → E → ℝ)
    (η a : ℝ) (φ : E → ℝ) :
    syntheticGenerator L₀ Ltilde Lextra η a φ =
      fun x ↦ L₀ φ x + η * (Ltilde φ x + a * Lextra φ x) := rfl

@[simp, grind =]
lemma syntheticGenerator_apply {E : Type*} (L₀ Ltilde Lextra : (E → ℝ) → E → ℝ)
    (η a : ℝ) (φ : E → ℝ) (x : E) :
    syntheticGenerator L₀ Ltilde Lextra η a φ x =
      L₀ φ x + η * (Ltilde φ x + a * Lextra φ x) := rfl

/-- **Conjugate response invariance**: whenever `∫ L_extra φ dπ = 0` on `𝒟`, adding `a L_extra`
preserves the conjugate response `S = L̃* 1`. -/
theorem synthetic_preserves_conjugateResponse {E : Type*} [MeasurableSpace E]
    {π : Measure E} {Ltilde Lextra : (E → ℝ) → E → ℝ} {S : E → ℝ} {𝒟 : Set (E → ℝ)}
    (hS : ∀ φ ∈ 𝒟, Integrable (Ltilde φ) π ∧ ∫ x, Ltilde φ x ∂π = ∫ x, φ x * S x ∂π)
    (hExtra : ∀ φ ∈ 𝒟, Integrable (Lextra φ) π ∧ ∫ x, Lextra φ x ∂π = 0) (a : ℝ) :
    ∀ φ ∈ 𝒟, ∫ x, (Ltilde φ x + a * Lextra φ x) ∂π = ∫ x, φ x * S x ∂π := by
  intro φ hφ
  rw [integral_add (hS φ hφ).1 ((hExtra φ hφ).1.const_mul a), integral_const_mul,
    (hExtra φ hφ).2, mul_zero, add_zero, (hS φ hφ).2]

/-- **Linear response invariance**: `ψ₁` solving `-∫ (L₀ φ) ψ₁ dπ = ∫ φ S dπ` remains the
first-order response density under `L̃ + a L_extra`. -/
theorem synthetic_preserves_linearResponse {E : Type*} [MeasurableSpace E]
    {π : Measure E} {L₀ Ltilde Lextra : (E → ℝ) → E → ℝ} {S ψ₁ : E → ℝ} {𝒟 : Set (E → ℝ)}
    (hS : ∀ φ ∈ 𝒟, Integrable (Ltilde φ) π ∧ ∫ x, Ltilde φ x ∂π = ∫ x, φ x * S x ∂π)
    (hExtra : ∀ φ ∈ 𝒟, Integrable (Lextra φ) π ∧ ∫ x, Lextra φ x ∂π = 0)
    (hψ₁ : ∀ φ ∈ 𝒟, -∫ x, L₀ φ x * ψ₁ x ∂π = ∫ x, φ x * S x ∂π) (a : ℝ) :
    ∀ φ ∈ 𝒟, -∫ x, L₀ φ x * ψ₁ x ∂π = ∫ x, (Ltilde φ x + a * Lextra φ x) ∂π := by
  intro φ hφ
  rw [hψ₁ φ hφ, synthetic_preserves_conjugateResponse hS hExtra a φ hφ]

/-- First-order drift differential operator `(G · ∇φ)(x) = ∑ i, G_i(x) ∂_i φ(x)`. -/
noncomputable def driftVecFieldOp {d : ℕ} (G : (Fin d → ℝ) → Fin d → ℝ)
    (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, G x i * coordPartial i φ x

lemma driftVecFieldOp_def {d : ℕ} (G : (Fin d → ℝ) → Fin d → ℝ) (φ : (Fin d → ℝ) → ℝ) :
    driftVecFieldOp G φ = fun x ↦ ∑ i : Fin d, G x i * coordPartial i φ x := rfl

@[simp, grind =]
lemma driftVecFieldOp_apply {d : ℕ} (G : (Fin d → ℝ) → Fin d → ℝ)
    (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    driftVecFieldOp G φ x = ∑ i : Fin d, G x i * coordPartial i φ x := rfl

/-- **Class (1) synthetic forcing**: a divergence-free weighted drift `∇ · (G ψ₀) = 0` satisfies
`L_extra* 1 = 0` against `volume.withDensity (fun x ↦ ENNReal.ofReal (ψ₀ x))`. -/
theorem integral_driftVecFieldOp_withDensity_eq_zero {d : ℕ}
    {G : (Fin d → ℝ) → Fin d → ℝ} {ψ₀ φ : (Fin d → ℝ) → ℝ}
    (hψ₀_nn : ∀ x, 0 ≤ ψ₀ x) (hψ₀_meas : Measurable ψ₀)
    (hG : Differentiable ℝ G) (hψ₀ : Differentiable ℝ ψ₀) (hφ : Differentiable ℝ φ)
    (hdiv : ∀ x, ∑ i : Fin d, coordPartial i (fun y ↦ G y i * ψ₀ y) x = 0)
    (hint_prod : ∀ i : Fin d, Integrable (fun x ↦ G x i * ψ₀ x * φ x) volume)
    (hint_div : ∀ i : Fin d,
      Integrable (fun x ↦ coordPartial i (fun y ↦ G y i * ψ₀ y) x * φ x) volume)
    (hint_grad : ∀ i : Fin d, Integrable (fun x ↦ G x i * ψ₀ x * coordPartial i φ x) volume) :
    ∫ x, driftVecFieldOp G φ x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (ψ₀ x))) = 0 := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (ψ₀ x)) := hψ₀_meas.ennreal_ofReal
  have hlt : ∀ᵐ x ∂volume, ENNReal.ofReal (ψ₀ x) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hm hlt]
  have hsmul : (fun x ↦ (ENNReal.ofReal (ψ₀ x)).toReal • driftVecFieldOp G φ x) =
      fun x ↦ ∑ i : Fin d, G x i * ψ₀ x * coordPartial i φ x := by
    ext x; rw [smul_eq_mul, ENNReal.toReal_ofReal (hψ₀_nn x), driftVecFieldOp_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsmul, integral_finsetSum Finset.univ fun i _ ↦ hint_grad i]
  have hcp (i : Fin d) : coordPartial i (fun y ↦ G y i * ψ₀ y * φ y) =
      fun x ↦ coordPartial i (fun y ↦ G y i * ψ₀ y) x * φ x +
        G x i * ψ₀ x * coordPartial i φ x := by
    ext x
    exact coordPartial_mul i ((differentiableAt_pi.mp (hG x) i).mul (hψ₀ x)) (hφ x)
  have hcoord (i : Fin d) : ∫ x, coordPartial i (fun y ↦ G y i * ψ₀ y * φ y) x = 0 := by
    refine integral_coordPartial_eq_zero i (fun x ↦ ?_) (hint_prod i) ?_
    · have hGi : Differentiable ℝ (fun y ↦ G y i) := fun y ↦ differentiableAt_pi.mp (hG y) i
      exact ((hGi.mul hψ₀).mul hφ).comp (differentiable_update_coord x i)
    · rw [hcp i]; exact (hint_div i).add (hint_grad i)
  have hsum_zero : ∑ i : Fin d, ∫ x, coordPartial i (fun y ↦ G y i * ψ₀ y * φ y) x = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hcoord i
  have hexpand (i : Fin d) : ∫ x, coordPartial i (fun y ↦ G y i * ψ₀ y * φ y) x =
      (∫ x, coordPartial i (fun y ↦ G y i * ψ₀ y) x * φ x) +
        ∫ x, G x i * ψ₀ x * coordPartial i φ x := by
    rw [hcp i, integral_add (hint_div i) (hint_grad i)]
  simp_rw [hexpand, Finset.sum_add_distrib] at hsum_zero
  have hdiv_int : ∑ i : Fin d, ∫ x, coordPartial i (fun y ↦ G y i * ψ₀ y) x * φ x = 0 := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_div i]
    have hz : (fun x ↦ ∑ i : Fin d, coordPartial i (fun y ↦ G y i * ψ₀ y) x * φ x) =
        fun _ ↦ 0 := by ext x; rw [← Finset.sum_mul, hdiv x, zero_mul]
    rw [hz, integral_zero]
  linarith

/-- Gibbs divergence characterization: for `ψ₀(x) = c * exp(-β V(x))` (`c > 0`),
`∑ i, ∂_i(G_i ψ₀) = 0 ↔ ∑ i, ∂_i G_i - β ∑ i, G_i ∂_i V = 0`. -/
theorem gibbsWeightedDiv_eq_zero_iff {d : ℕ} {c β : ℝ} (hc : 0 < c) {V : (Fin d → ℝ) → ℝ}
    {G : (Fin d → ℝ) → Fin d → ℝ} (hV : Differentiable ℝ V) (hG : Differentiable ℝ G)
    (x : Fin d → ℝ) :
    (∑ i : Fin d, coordPartial i (fun y ↦ G y i * (c * Real.exp (-β * V y))) x = 0) ↔
      (∑ i : Fin d, coordPartial i (fun y ↦ G y i) x -
        β * ∑ i : Fin d, G x i * coordPartial i V x = 0) := by
  have hterm (i : Fin d) :
      coordPartial i (fun y ↦ G y i * (c * Real.exp (-β * V y))) x =
        (coordPartial i (fun y ↦ G y i) x - β * (G x i * coordPartial i V x)) *
          (c * Real.exp (-β * V x)) := by
    have heq : coordPartial i (fun y ↦ G y i * (c * Real.exp (-β * V y))) x =
        -nemdWeightedAdjoint (fun y ↦ c * Real.exp (-β * V y)) i (fun y ↦ G y i) x *
          (c * Real.exp (-β * V x)) := by
      have hden : c * Real.exp (-β * V x) ≠ 0 := (mul_pos hc (Real.exp_pos _)).ne'
      rw [nemdWeightedAdjoint_apply, neg_div, neg_neg, div_mul_cancel₀ _ hden]
    rw [heq, nemdWeightedAdjoint_gibbs_eq hc hV i (fun y ↦ differentiableAt_pi.mp (hG y) i) x,
      posGibbsAdjoint_apply]
    ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hpos : c * Real.exp (-β * V x) ≠ 0 := (mul_pos hc (Real.exp_pos _)).ne'
  rw [mul_eq_zero, eq_false hpos, or_false]

/-- Second-order weighted divergence operator `-∑_{i,j} ∂_j^* (D_{ij} ∂_i φ)`. -/
noncomputable def weightedDiffOp {d : ℕ} (ψ₀ : (Fin d → ℝ) → ℝ)
    (D : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  -∑ i : Fin d, ∑ j : Fin d, nemdWeightedAdjoint ψ₀ j (fun y ↦ D y i j * coordPartial i φ y) x

lemma weightedDiffOp_def {d : ℕ} (ψ₀ : (Fin d → ℝ) → ℝ)
    (D : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (φ : (Fin d → ℝ) → ℝ) :
    weightedDiffOp ψ₀ D φ = fun x ↦ -∑ i : Fin d, ∑ j : Fin d,
      nemdWeightedAdjoint ψ₀ j (fun y ↦ D y i j * coordPartial i φ y) x := rfl

@[simp, grind =]
lemma weightedDiffOp_apply {d : ℕ} (ψ₀ : (Fin d → ℝ) → ℝ)
    (D : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    weightedDiffOp ψ₀ D φ x = -∑ i : Fin d, ∑ j : Fin d,
      nemdWeightedAdjoint ψ₀ j (fun y ↦ D y i j * coordPartial i φ y) x := rfl

private lemma weightedDiffOp_mul_density {d : ℕ} {ψ₀ : (Fin d → ℝ) → ℝ} (hψ₀ : ∀ x, 0 < ψ₀ x)
    (D : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    ψ₀ x * weightedDiffOp ψ₀ D φ x =
      ∑ i : Fin d, ∑ j : Fin d,
        coordPartial j (fun y ↦ D y i j * coordPartial i φ y * ψ₀ y) x := by
  have hne : ψ₀ x ≠ 0 := (hψ₀ x).ne'
  rw [weightedDiffOp_apply, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nemdWeightedAdjoint_apply]; field_simp

/-- **Class (2) synthetic forcing (`L_extra* 1 = 0`)**. -/
theorem integral_weightedDiffOp_withDensity_eq_zero {d : ℕ} {ψ₀ : (Fin d → ℝ) → ℝ}
    {D : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {φ : (Fin d → ℝ) → ℝ}
    (hψ₀_pos : ∀ x, 0 < ψ₀ x) (hψ₀_meas : Measurable ψ₀)
    (hdiff : ∀ i j : Fin d, Differentiable ℝ (fun y ↦ D y i j * coordPartial i φ y * ψ₀ y))
    (hint0 : ∀ i j : Fin d, Integrable (fun y ↦ D y i j * coordPartial i φ y * ψ₀ y) volume)
    (hint1 : ∀ i j : Fin d,
      Integrable (fun y ↦ coordPartial j (fun z ↦ D z i j * coordPartial i φ z * ψ₀ z) y)
        volume) :
    ∫ x, weightedDiffOp ψ₀ D φ x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (ψ₀ x))) = 0 := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (ψ₀ x)) := hψ₀_meas.ennreal_ofReal
  have hlt : ∀ᵐ x ∂volume, ENNReal.ofReal (ψ₀ x) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hm hlt]
  have hrew : (fun x ↦ (ENNReal.ofReal (ψ₀ x)).toReal • weightedDiffOp ψ₀ D φ x) =
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
        coordPartial j (fun y ↦ D y i j * coordPartial i φ y * ψ₀ y) x := by
    ext x; rw [smul_eq_mul, ENNReal.toReal_ofReal (hψ₀_pos x).le,
      weightedDiffOp_mul_density hψ₀_pos D φ x]
  rw [hrew, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint1 i j]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint1 i j]
  exact Finset.sum_eq_zero fun j _ ↦ integral_coordPartial_eq_zero j
    (fun x ↦ (hdiff i j).comp (differentiable_update_coord x j)) (hint0 i j) (hint1 i j)

private lemma integral_weightedDiffOp_mul_eq_neg_dirichlet {d : ℕ} {ψ₀ : (Fin d → ℝ) → ℝ}
    {D : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {φ χ : (Fin d → ℝ) → ℝ}
    (hψ₀_pos : ∀ x, 0 < ψ₀ x) (hψ₀_meas : Measurable ψ₀)
    (hF : ∀ i j : Fin d, Differentiable ℝ (fun y ↦ D y i j * coordPartial i φ y * ψ₀ y))
    (hχ : Differentiable ℝ χ)
    (hFG : ∀ i j : Fin d, Integrable (fun y ↦ (D y i j * coordPartial i φ y * ψ₀ y) * χ y) volume)
    (hdFG : ∀ i j : Fin d, Integrable (fun y ↦
      coordPartial j (fun z ↦ D z i j * coordPartial i φ z * ψ₀ z) y * χ y) volume)
    (hFdG : ∀ i j : Fin d, Integrable (fun y ↦
      (D y i j * coordPartial i φ y * ψ₀ y) * coordPartial j χ y) volume) :
    ∫ x, weightedDiffOp ψ₀ D φ x * χ x
        ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (ψ₀ x))) =
      -∑ i : Fin d, ∑ j : Fin d,
        ∫ x, D x i j * coordPartial i φ x * coordPartial j χ x
          ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (ψ₀ x))) := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (ψ₀ x)) := hψ₀_meas.ennreal_ofReal
  have hlt : ∀ᵐ x ∂volume, ENNReal.ofReal (ψ₀ x) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hm hlt]
  have hrewL : (fun x ↦ (ENNReal.ofReal (ψ₀ x)).toReal • (weightedDiffOp ψ₀ D φ x * χ x)) =
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
        coordPartial j (fun y ↦ D y i j * coordPartial i φ y * ψ₀ y) x * χ x := by
    ext x; rw [smul_eq_mul, ENNReal.toReal_ofReal (hψ₀_pos x).le, ← mul_assoc,
      weightedDiffOp_mul_density hψ₀_pos D φ x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
  rw [hrewL, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hdFG i j]
  have hterm (i j : Fin d) :
      ∫ x, coordPartial j (fun y ↦ D y i j * coordPartial i φ y * ψ₀ y) x * χ x =
        -∫ x, D x i j * coordPartial i φ x * coordPartial j χ x
          ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (ψ₀ x))) := by
    rw [integral_coordPartial_mul_eq_neg j (hF i j) hχ (hFG i j) (hdFG i j) (hFdG i j),
      integral_withDensity_eq_integral_toReal_smul hm hlt]
    congr 1; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hψ₀_pos x).le]; ring
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hdFG _ j, hterm, Finset.sum_neg_distrib]

/-- **Class (2) `L²(π)`-symmetry** when `D(x)` is symmetric. -/
theorem integral_weightedDiffOp_mul_eq_symm {d : ℕ} {ψ₀ : (Fin d → ℝ) → ℝ}
    {D : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {φ χ : (Fin d → ℝ) → ℝ}
    (hψ₀_pos : ∀ x, 0 < ψ₀ x) (hψ₀_meas : Measurable ψ₀) (hD_symm : ∀ x, (D x).IsSymm)
    (hF : ∀ i j : Fin d, Differentiable ℝ (fun y ↦ D y i j * coordPartial i φ y * ψ₀ y))
    (hG : ∀ i j : Fin d, Differentiable ℝ (fun y ↦ D y i j * coordPartial i χ y * ψ₀ y))
    (hφ : Differentiable ℝ φ) (hχ : Differentiable ℝ χ)
    (hFG1 : ∀ i j : Fin d, Integrable (fun y ↦ (D y i j * coordPartial i φ y * ψ₀ y) * χ y) volume)
    (hdFG1 : ∀ i j : Fin d, Integrable (fun y ↦
      coordPartial j (fun z ↦ D z i j * coordPartial i φ z * ψ₀ z) y * χ y) volume)
    (hFdG1 : ∀ i j : Fin d, Integrable (fun y ↦
      (D y i j * coordPartial i φ y * ψ₀ y) * coordPartial j χ y) volume)
    (hFG2 : ∀ i j : Fin d, Integrable (fun y ↦ (D y i j * coordPartial i χ y * ψ₀ y) * φ y) volume)
    (hdFG2 : ∀ i j : Fin d, Integrable (fun y ↦
      coordPartial j (fun z ↦ D z i j * coordPartial i χ z * ψ₀ z) y * φ y) volume)
    (hFdG2 : ∀ i j : Fin d, Integrable (fun y ↦
      (D y i j * coordPartial i χ y * ψ₀ y) * coordPartial j φ y) volume) :
    ∫ x, weightedDiffOp ψ₀ D φ x * χ x
        ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (ψ₀ x))) =
      ∫ x, φ x * weightedDiffOp ψ₀ D χ x
        ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (ψ₀ x))) := by
  have hL := integral_weightedDiffOp_mul_eq_neg_dirichlet hψ₀_pos hψ₀_meas hF hχ hFG1 hdFG1 hFdG1
  have hR := integral_weightedDiffOp_mul_eq_neg_dirichlet hψ₀_pos hψ₀_meas hG hφ hFG2 hdFG2 hFdG2
  have hcomm : (fun x ↦ φ x * weightedDiffOp ψ₀ D χ x) = fun x ↦ weightedDiffOp ψ₀ D χ x * φ x :=
    funext fun x ↦ mul_comm _ _
  rw [hL, hcomm, hR]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
    integral_congr_ae (.of_forall fun x ↦ ?_)
  have hs : D x i j = D x j i := (hD_symm x).apply j i
  dsimp only; rw [hs]; ring

/-- **Class (2) nonpositive Dirichlet form** when `D(x)` is positive semidefinite. -/
theorem integral_mul_weightedDiffOp_nonpos {d : ℕ} {ψ₀ : (Fin d → ℝ) → ℝ}
    {D : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {φ : (Fin d → ℝ) → ℝ}
    (hψ₀_pos : ∀ x, 0 < ψ₀ x) (hψ₀_meas : Measurable ψ₀) (hD_psd : ∀ x, (D x).PosSemidef)
    (hF : ∀ i j : Fin d, Differentiable ℝ (fun y ↦ D y i j * coordPartial i φ y * ψ₀ y))
    (hφ : Differentiable ℝ φ)
    (hFG : ∀ i j : Fin d, Integrable (fun y ↦ (D y i j * coordPartial i φ y * ψ₀ y) * φ y) volume)
    (hdFG : ∀ i j : Fin d, Integrable (fun y ↦
      coordPartial j (fun z ↦ D z i j * coordPartial i φ z * ψ₀ z) y * φ y) volume)
    (hFdG : ∀ i j : Fin d, Integrable (fun y ↦
      (D y i j * coordPartial i φ y * ψ₀ y) * coordPartial j φ y) volume) :
    ∫ x, φ x * weightedDiffOp ψ₀ D φ x
        ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (ψ₀ x))) ≤ 0 := by
  have hcomm : (fun x ↦ φ x * weightedDiffOp ψ₀ D φ x) = fun x ↦ weightedDiffOp ψ₀ D φ x * φ x :=
    funext fun x ↦ mul_comm _ _
  rw [hcomm, integral_weightedDiffOp_mul_eq_neg_dirichlet hψ₀_pos hψ₀_meas hF hφ hFG hdFG hFdG,
    neg_nonpos]
  let π := volume.withDensity (fun x ↦ ENNReal.ofReal (ψ₀ x))
  have hint_π (i j : Fin d) :
      Integrable (fun x ↦ D x i j * coordPartial i φ x * coordPartial j φ x) π := by
    have hm : Measurable (fun x ↦ ENNReal.ofReal (ψ₀ x)) := hψ₀_meas.ennreal_ofReal
    have hlt : ∀ᵐ x ∂volume, ENNReal.ofReal (ψ₀ x) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    rw [integrable_withDensity_iff hm hlt]
    refine (hFdG i j).congr (.of_forall fun x ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hψ₀_pos x).le]; ring
  have hsum_eq' : (∑ i : Fin d, ∑ j : Fin d,
      ∫ x, D x i j * coordPartial i φ x * coordPartial j φ x ∂π) =
      ∫ x, (∑ i : Fin d, ∑ j : Fin d,
        D x i j * coordPartial i φ x * coordPartial j φ x) ∂π := by
    simp_rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_π _ j]
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_π i j]
  rw [show ∑ i : Fin d, ∑ j : Fin d,
      ∫ x, D x i j * coordPartial i φ x * coordPartial j φ x
        ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (ψ₀ x))) =
      ∫ x, (∑ i : Fin d, ∑ j : Fin d,
        D x i j * coordPartial i φ x * coordPartial j φ x) ∂π from hsum_eq']
  refine integral_nonneg fun x ↦ ?_
  have hquad := (hD_psd x).dotProduct_mulVec_nonneg (nemdGrad φ x)
  simp only [star_trivial, dotProduct, Matrix.mulVec, nemdGrad_apply] at hquad
  have heq : (∑ i : Fin d, ∑ j : Fin d, D x i j * coordPartial i φ x * coordPartial j φ x) =
      ∑ i : Fin d, coordPartial i φ x * ∑ j : Fin d, D x i j * coordPartial j φ x := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact hquad

end SyntheticForcings

end Papers.arxiv_2605_10507
