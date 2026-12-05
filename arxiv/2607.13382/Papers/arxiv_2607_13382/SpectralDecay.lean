module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Linghu, Yangshuai Wang,
   "Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs",
   arXiv:2607.13382, https://arxiv.org/abs/2607.13382. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_13382/README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyellipseDecay.EffectiveDim
public import Papers.arxiv_2607_13382.FeatureAnalyticity
public import Papers.arxiv_2607_13382.OperatorLimit

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Stretched-Exponential Spectral Decay and Ridge Effective Dimension

Formalizes stretched-exponential singular-value decay of continuum residual-kernel and covariance
operators on Bernstein polyellipses, polylogarithmic bounds on the ridge effective dimension, end
to-end specialization to constant-coefficient sine random features, and a concrete continuous-domain
non-vacuity witness on `[0, 1] ⊂ ℝ¹` from Section 4.2 and Appendix A of Linghu and Wang (2026)
under standard Lean axioms.

## Main declarations

- Spectral decay: `spectral_decay_of_polyellipse`, `spectral_decay_residualCovOp_of_polyellipse`.
- Ridge effective dimension: `operatorEffectiveDim`, `operatorEffectiveDim_def`,
  `operatorEffectiveDim_nonneg`, `operatorEffectiveDim_bound_of_polyellipse`,
  `spectral_decay_and_effectiveDim_sin`.
- Non-vacuity witness: `exists_constCoeff_sin_spectral_decay_witness`.

## Source correspondence

Section 4.2 (`\label{sec:effdim}`, lines 759–812) and Appendix A (`\label{app:kernel}`,
lines 1268–1320) of Jiale Linghu and Yangshuai Wang, "Residual-Christoffel Sampling for Random
Feature Collocation of Linear PDEs", arXiv:2607.13382 (2026-07-15, CC0 1.0),
`body.tex`: `\label{thm:decay}`,
`\eqref{eq:spectral-decay-bound}`,
`\eqref{eq:operator-effective-dimension-bound}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13382

open MeasureTheory Filter TauCeti
open scoped InnerProductSpace ENNReal NNReal Topology Matrix

/-! ### 1. Spectral Decay and Ridge Effective Dimension -/

section SpectralDecayAndEffectiveDim

/-- **Stretched-exponential spectral decay**: if `Ω` lies in a Cartesian box `[a_box, b_box]` and
`residualKernel ζ ρ (·, x')` extends holomorphically and boundedly by `C_k` to
`bernsteinPolyellipse a_box b_box ρ_ell`, then `σ_0(T) ≤ C₁` and
`σ_j(T) ≤ C₁ * exp(-c₁ * (j + 1)^{1/d})` for all `j : ℕ`. -/
theorem spectral_decay_of_polyellipse {Θ : Type*} [MeasurableSpace Θ] {d : ℕ} (hd : 1 ≤ d)
    (a_box b_box : Fin d → ℝ) (hab : ∀ i, a_box i < b_box i)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : Ω ⊆ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a_box i) (b_box i)})
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (hμΩ : μ Ωᶜ = 0)
    (ζ : Θ → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : Measure Θ)
    (hk : MemLp (Function.uncurry (residualKernel ζ ρ)) 2 (μ.prod μ))
    {ρ_ell C_k : ℝ} (hρ_ell : 1 < ρ_ell) (hCk : 0 < C_k)
    (hanalytic : ∀ x' ∈ Ω, ∃ F : (Fin d → ℂ) → ℂ,
      DifferentiableOn ℂ F (Complex.bernsteinPolyellipse a_box b_box ρ_ell) ∧
        (∀ x ∈ Ω, F (Complex.ofRealVec x) = (residualKernel ζ ρ x x' : ℂ)) ∧
        (∀ ξ ∈ Complex.bernsteinPolyellipse a_box b_box ρ_ell, ‖F ξ‖ ≤ C_k)) :
    let T := residualKernelOp ζ ρ hk
    let C₁ : ℝ := ((ρ_ell + 1) / (ρ_ell - 1)) ^ d * C_k * ρ_ell
    let c₁ : ℝ := Real.log ρ_ell / 3
    0 < C₁ ∧ 0 < c₁ ∧ (T.singularValue 0 : ℝ) ≤ C₁ ∧
      ∀ j : ℕ, (T.singularValue j : ℝ) ≤ C₁ * Real.exp (-c₁ * ((j + 1 : ℕ) : ℝ) ^ ((d : ℝ)⁻¹)) := by
  intro T C₁ c₁
  have hdec := MeasureTheory.singularValue_le_exp_neg_rpow_of_polyellipse hd a_box b_box hab Ω hΩ
    μ hμΩ hk hρ_ell hCk hanalytic
  have hT_eq : T = hilbertSchmidtIntegralCLM (hk.toLp (Function.uncurry (residualKernel ζ ρ))) :=
    residualKernelOp_def ζ ρ hk
  rw [hT_eq]
  exact ⟨hdec.1, hdec.2.1, (hdec.2.2 0).trans (mul_le_of_le_one_right hdec.1.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hdec.2.1.le)
      (by positivity)))), hdec.2.2⟩

/-- Stretched-exponential spectral decay for `residualCovOp` under `‖ζ_θ‖² ≤ R_ζ`. -/
theorem spectral_decay_residualCovOp_of_polyellipse {Θ : Type*} [MeasurableSpace Θ] {d : ℕ}
    (hd : 1 ≤ d) (a_box b_box : Fin d → ℝ) (hab : ∀ i, a_box i < b_box i)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : Ω ⊆ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a_box i) (b_box i)})
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (hμΩ : μ Ωᶜ = 0)
    (ζ : Θ → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : Measure Θ) [IsProbabilityMeasure ρ]
    (hζ_meas : AEStronglyMeasurable (Function.uncurry ζ) (ρ.prod μ))
    (hζ : ∀ θ, MemLp (ζ θ) 2 μ) {R_ζ : ℝ}
    (hRζ : ∀ᵐ θ ∂ρ, ‖(hζ θ).toLp (ζ θ)‖ ^ 2 ≤ R_ζ)
    {ρ_ell C_k : ℝ} (hρ_ell : 1 < ρ_ell) (hCk : 0 < C_k)
    (hanalytic : ∀ x' ∈ Ω, ∃ F : (Fin d → ℂ) → ℂ,
      DifferentiableOn ℂ F (Complex.bernsteinPolyellipse a_box b_box ρ_ell) ∧
        (∀ x ∈ Ω, F (Complex.ofRealVec x) = (residualKernel ζ ρ x x' : ℂ)) ∧
        (∀ ξ ∈ Complex.bernsteinPolyellipse a_box b_box ρ_ell, ‖F ξ‖ ≤ C_k)) :
    let T := residualCovOp (fun θ ↦ (hζ θ).toLp (ζ θ)) ρ
    let C₁ : ℝ := ((ρ_ell + 1) / (ρ_ell - 1)) ^ d * C_k * ρ_ell
    let c₁ : ℝ := Real.log ρ_ell / 3
    0 < C₁ ∧ 0 < c₁ ∧ (T.singularValue 0 : ℝ) ≤ C₁ ∧
      ∀ j : ℕ, (T.singularValue j : ℝ) ≤ C₁ * Real.exp (-c₁ * ((j + 1 : ℕ) : ℝ) ^ ((d : ℝ)⁻¹)) := by
  have hk := memLp_uncurry_residualKernel hζ_meas hζ hRζ
  simpa only [residualKernelOp_eq_residualCovOp hζ_meas hζ hRζ hk] using
    spectral_decay_of_polyellipse hd a_box b_box hab Ω hΩ μ hμΩ ζ ρ hk hρ_ell hCk hanalytic

/-- Ridge effective dimension `d_eff(T, ℓ) = ∑_{j=0}^∞ σ_j(T) / (σ_j(T) + ℓ)`. -/
noncomputable def operatorEffectiveDim {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : H →L[ℝ] H) (ℓ : ℝ) : ℝ :=
  ∑' j : ℕ, (T.singularValue j : ℝ) / ((T.singularValue j : ℝ) + ℓ)

theorem operatorEffectiveDim_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (ℓ : ℝ) : operatorEffectiveDim T ℓ =
      ∑' j : ℕ, (T.singularValue j : ℝ) / ((T.singularValue j : ℝ) + ℓ) := by rfl

/-- Nonnegativity of `operatorEffectiveDim T ℓ` for `0 ≤ ℓ`. -/
theorem operatorEffectiveDim_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : 0 ≤ operatorEffectiveDim T ℓ := by
  rw [operatorEffectiveDim_def]
  exact tsum_nonneg fun _ ↦ div_nonneg (NNReal.coe_nonneg _) (add_nonneg (NNReal.coe_nonneg _) hℓ)

/-- **Polylogarithmic ridge effective dimension**: for `0 < ℓ ≤ C₁`, `T + ℓ I` is invertible and
`operatorEffectiveDim T ℓ = (T ∘L R).operatorTrace ≤ C₂ * (1 + log(C₁ / ℓ))^d`. -/
theorem operatorEffectiveDim_bound_of_polyellipse {Θ : Type*} [MeasurableSpace Θ] {d : ℕ}
    (hd : 1 ≤ d) (a_box b_box : Fin d → ℝ) (hab : ∀ i, a_box i < b_box i)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : Ω ⊆ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a_box i) (b_box i)})
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (hμΩ : μ Ωᶜ = 0)
    (ζ : Θ → EuclideanSpace ℝ (Fin d) → ℝ) (ρ : Measure Θ) [IsProbabilityMeasure ρ]
    (hζ_meas : AEStronglyMeasurable (Function.uncurry ζ) (ρ.prod μ))
    (hζ : ∀ θ, MemLp (ζ θ) 2 μ) {R_ζ : ℝ}
    (hRζ : ∀ᵐ θ ∂ρ, ‖(hζ θ).toLp (ζ θ)‖ ^ 2 ≤ R_ζ)
    {ρ_ell C_k : ℝ} (hρ_ell : 1 < ρ_ell) (hCk : 0 < C_k)
    (hanalytic : ∀ x' ∈ Ω, ∃ F : (Fin d → ℂ) → ℂ,
      DifferentiableOn ℂ F (Complex.bernsteinPolyellipse a_box b_box ρ_ell) ∧
        (∀ x ∈ Ω, F (Complex.ofRealVec x) = (residualKernel ζ ρ x x' : ℂ)) ∧
        (∀ ξ ∈ Complex.bernsteinPolyellipse a_box b_box ρ_ell, ‖F ξ‖ ≤ C_k)) :
    let T := residualCovOp (fun θ ↦ (hζ θ).toLp (ζ θ)) ρ
    let C₁ : ℝ := ((ρ_ell + 1) / (ρ_ell - 1)) ^ d * C_k * ρ_ell
    T.IsPositive ∧ T.nuclearENorm < ⊤ ∧
      ∃ C₂ > 0, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ C₁ →
        Summable (fun j : ℕ ↦ (T.singularValue j : ℝ) / ((T.singularValue j : ℝ) + ℓ)) ∧
        ∃ R : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
          (T + ℓ • ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) ∘L R = ContinuousLinearMap.id ℝ _ ∧
          R ∘L (T + ℓ • ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) = ContinuousLinearMap.id ℝ _ ∧
          (T ∘L R).IsPositive ∧ (T ∘L R).nuclearENorm < ⊤ ∧
          operatorEffectiveDim T ℓ = (T ∘L R).operatorTrace ∧
          operatorEffectiveDim T ℓ ≤ C₂ * (1 + Real.log (C₁ / ℓ)) ^ d := by
  intro T C₁
  have hk := memLp_uncurry_residualKernel hζ_meas hζ hRζ
  have heq := residualKernelOp_eq_residualCovOp hζ_meas hζ hRζ hk
  have hζL2_meas := aestronglyMeasurable_toLp_of_aestronglyMeasurable_uncurry hζ_meas hζ
  have hζL2_int := integrable_norm_sq_of_ae_le hζL2_meas hRζ
  have hT_pos := isPositive_residualCovOp hζL2_meas hζL2_int
  have hT_pos_k : (hilbertSchmidtIntegralCLM
      (hk.toLp (Function.uncurry (residualKernel ζ ρ)))).IsPositive := by
    rw [← residualKernelOp_def ζ ρ hk, heq]; exact hT_pos
  obtain ⟨_, C₂, hC₂_pos, hdim⟩ := MeasureTheory.operatorTrace_comp_inv_le_log_pow_of_polyellipse
    hd a_box b_box hab Ω hΩ μ hμΩ hk hρ_ell hCk hanalytic hT_pos_k
  obtain ⟨C₂', _, htsum⟩ := MeasureTheory.tsum_singularValue_div_add_le_log_pow_of_polyellipse
    hd a_box b_box hab Ω hΩ μ hμΩ hk hρ_ell hCk hanalytic
  refine ⟨hT_pos, nuclearENorm_residualCovOp_lt_top hζL2_meas hζL2_int, max C₂ C₂',
    lt_of_lt_of_le hC₂_pos (le_max_left _ _), fun ℓ hℓ0 hℓ1 ↦ ?_⟩
  obtain ⟨R, hTR, hRT, hTR_pos, hTR_fin, htrace_eq, htrace_le⟩ := hdim ℓ hℓ0 hℓ1
  have heq' : hilbertSchmidtIntegralCLM (hk.toLp (Function.uncurry (residualKernel ζ ρ))) = T :=
    (residualKernelOp_def ζ ρ hk).symm.trans heq
  rw [heq'] at hTR hRT hTR_pos hTR_fin htrace_eq htrace_le
  have hsum := (htsum ℓ hℓ0 hℓ1).1; rw [heq'] at hsum
  refine ⟨hsum, R, hTR, hRT, hTR_pos, hTR_fin, htrace_eq.symm, ?_⟩
  rw [operatorEffectiveDim_def, ← htrace_eq]
  exact htrace_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg ((one_le_div hℓ0).mpr hℓ1))) d))

/-- End-to-end stretched-exponential spectral decay and polylogarithmic ridge effective dimension
for constant-coefficient differential operators applied to sine random features under any boundedly
supported parameter distribution `ρ`. -/
theorem spectral_decay_and_effectiveDim_sin {d : ℕ} (hd : 1 ≤ d)
    (a_box b_box : Fin d → ℝ) (hab : ∀ i, a_box i < b_box i)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : Ω ⊆ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a_box i) (b_box i)})
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (hμΩ : μ Ωᶜ = 0)
    (ρ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure ρ]
    (hsupp_bdd : Bornology.IsBounded ρ.support) {ρ_ell : ℝ} (hρ_ell : 1 < ρ_ell)
    (a_op : (Fin d → ℕ) → ℝ) (S : Finset (Fin d → ℕ)) :
    let ζ := constCoeffResidualFeature a_op S Real.sin
    ∃ (hζ : ∀ θ, MemLp (ζ θ) 2 μ) (C₁ C₂ : ℝ),
      let T := residualCovOp (fun θ ↦ (hζ θ).toLp (ζ θ)) ρ
      let c₁ : ℝ := Real.log ρ_ell / 3
      0 < C₁ ∧ 0 < C₂ ∧ 0 < c₁ ∧ T.IsPositive ∧ T.nuclearENorm < ⊤ ∧
        (T.singularValue 0 : ℝ) ≤ C₁ ∧
        (∀ j : ℕ, (T.singularValue j : ℝ) ≤
          C₁ * Real.exp (-c₁ * ((j + 1 : ℕ) : ℝ) ^ ((d : ℝ)⁻¹))) ∧
        (∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ C₁ →
          operatorEffectiveDim T ℓ ≤ C₂ * (1 + Real.log (C₁ / ℓ)) ^ d) := by
  intro ζ
  have hsin_cd : ∀ α ∈ S, ContDiff ℝ (∑ i : Fin d, α i) Real.sin := fun _ _ ↦
    Real.contDiff_sin.of_le le_top
  have hζ : ∀ θ, MemLp (ζ θ) 2 μ :=
    constCoeffResidualFeature_memLp a_box b_box hΩ hμΩ a_op S hsin_cd
  have hζ_cont := constCoeffResidualFeature_continuous a_op S hsin_cd
  obtain ⟨C_ζ, hCζ_nn, hCζ⟩ :=
    constCoeffResidualFeature_bound_on_box a_box b_box hΩ a_op S hsin_cd hsupp_bdd
  have hRζ : ∀ᵐ θ ∂ρ, ‖(hζ θ).toLp (ζ θ)‖ ^ 2 ≤ C_ζ ^ 2 :=
    (ae_iff.mpr (Measure.measure_compl_support (μ := ρ))).mono fun θ hθ ↦ by
      have hb := eLpNorm_le_of_ae_bound (p := 2) (hζ θ).aestronglyMeasurable
        ((ae_iff.mpr hμΩ).mono fun x hx ↦ by simpa only [Real.norm_eq_abs] using hCζ θ hθ x hx)
      rw [measure_univ, ENNReal.one_rpow, one_mul] at hb
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [Lp.norm_toLp]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hCζ_nn)
  obtain ⟨C_k, hCk_pos, hanalytic⟩ :=
    sin_residualKernel_analytic a_box b_box hab Ω hΩ hsupp_bdd hρ_ell a_op S
  have hdec := spectral_decay_residualCovOp_of_polyellipse hd a_box b_box hab Ω hΩ μ hμΩ ζ ρ
    hζ_cont.aestronglyMeasurable hζ hRζ hρ_ell hCk_pos hanalytic
  obtain ⟨hT_pos, hT_fin, C₂, hC₂_pos, hdim⟩ := operatorEffectiveDim_bound_of_polyellipse hd
    a_box b_box hab Ω hΩ μ hμΩ ζ ρ hζ_cont.aestronglyMeasurable hζ hRζ hρ_ell hCk_pos hanalytic
  refine ⟨hζ, ((ρ_ell + 1) / (ρ_ell - 1)) ^ d * C_k * ρ_ell, C₂, hdec.1, hC₂_pos, hdec.2.1,
    hT_pos, hT_fin, hdec.2.2.1, hdec.2.2.2, fun ℓ hℓ0 hℓ1 ↦ ?_⟩
  obtain ⟨_, _, _, _, _, _, htrace_le⟩ := (hdim ℓ hℓ0 hℓ1).2
  exact htrace_le

/-! ### 2. Continuous-Domain Non-Vacuity Witness -/

/-- **Concrete continuous-domain non-vacuity witness** on `[0, 1] ⊂ ℝ¹` with `σ = Real.sin`,
`L u = ∂_x u`, and `ρ = δ_{(1, 0)}`, simultaneously witnessing `T ≠ 0` and all hypotheses and
conclusions of `operator_limit_prob_bound_of_support`,
`spectral_decay_residualCovOp_of_polyellipse`, and `operatorEffectiveDim_bound_of_polyellipse`. -/
theorem exists_constCoeff_sin_spectral_decay_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
    let emb : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := (volume.restrict (Set.Icc (0 : ℝ) 1)).map emb
    let w₀ : EuclideanSpace ℝ (Fin 1) := emb 1
    let ρ : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) := Measure.dirac (w₀, (0 : ℝ))
    let S : Finset (Fin 1 → ℕ) := {fun _ ↦ 1}
    let a_op : (Fin 1 → ℕ) → ℝ := fun _ ↦ 1
    let ζ := constCoeffResidualFeature a_op S Real.sin
    ∃ (_ : IsProbabilityMeasure μ) (hζ : ∀ θ, MemLp (ζ θ) 2 μ),
      μ Ωᶜ = 0 ∧
      let ζL2 := fun θ ↦ (hζ θ).toLp (ζ θ)
      let T := residualCovOp ζL2 ρ
      T ≠ 0 ∧ 0 < ‖T‖ ∧ T.IsPositive ∧ T.nuclearENorm < ⊤ ∧
        (∀ δ ε_op : ℝ, 0 < δ → 0 < ε_op → ∀ M : ℕ,
          featureNormSqSup ζL2 ρ * T.operatorTrace / (δ * ε_op ^ 2 * ‖T‖ ^ 2) ≤ (M : ℝ) →
          1 - δ ≤ (Measure.pi fun _ : Fin M ↦ ρ).real {θs |
            ‖(M : ℝ)⁻¹ • sampleCovOp (ζL2 ∘ θs) - T‖ ≤ ε_op * ‖T‖ ∧
            ∀ j : ℕ, |paddedEigenval0 (l2FeatureGram (ζL2 ∘ θs)) j / M -
              (T.singularValue j : ℝ)| ≤ ε_op * ‖T‖}) ∧
        (∃ C₁ C₂ c₁ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < c₁ ∧ (T.singularValue 0 : ℝ) ≤ C₁ ∧
          (∀ j : ℕ, (T.singularValue j : ℝ) ≤ C₁ * Real.exp (-c₁ * ((j + 1 : ℕ) : ℝ))) ∧
          (∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ C₁ →
            operatorEffectiveDim T ℓ ≤ C₂ * (1 + Real.log (C₁ / ℓ)))) := by
  intro Ω emb μ w₀ ρ S a_op ζ
  let a_box : Fin 1 → ℝ := fun _ ↦ 0; let b_box : Fin 1 → ℝ := fun _ ↦ 1
  let μ₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμ₁_univ : μ₁ Set.univ = 1 := by simp [μ₁, Real.volume_Icc]
  let _ : IsProbabilityMeasure μ₁ := ⟨hμ₁_univ⟩
  have hemb_meas : Measurable emb := ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)).measurable
  have hμ_univ : μ Set.univ = 1 := by
    rw [Measure.map_apply hemb_meas MeasurableSet.univ]; simp [μ₁]
  let instProbμ : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hΩ_meas : MeasurableSet Ω := by
    rw [show Ω = ⋂ i : Fin 1, (fun x : EuclideanSpace ℝ (Fin 1) ↦ x i) ⁻¹' Set.Icc 0 1 by
      ext x; simp [Ω]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Icc.preimage
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) i).measurable
  have hμΩ : μ Ωᶜ = 0 := by
    rw [Measure.map_apply hemb_meas hΩ_meas.compl,
      show emb ⁻¹' Ωᶜ = (Set.Icc (0 : ℝ) 1)ᶜ from by ext t; simp [Ω, emb],
      measure_compl measurableSet_Icc (measure_ne_top _ _), measure_univ]
    have hIcc : μ₁ (Set.Icc (0 : ℝ) 1) = 1 := by simp [μ₁]
    rw [hIcc]; norm_num
  have hab : ∀ i : Fin 1, a_box i < b_box i := fun _ ↦ zero_lt_one
  have hΩ_sub : Ω ⊆ {x : EuclideanSpace ℝ (Fin 1) | ∀ i, x i ∈ Set.Icc (a_box i) (b_box i)} :=
    fun _ hx ↦ hx
  have hsin_cd : ∀ α ∈ S, ContDiff ℝ (∑ i : Fin 1, α i) Real.sin := fun _ _ ↦
    Real.contDiff_sin.of_le le_top
  have hζ : ∀ θ, MemLp (ζ θ) 2 μ :=
    constCoeffResidualFeature_memLp a_box b_box hΩ_sub hμΩ a_op S hsin_cd
  let ζL2 := fun θ ↦ (hζ θ).toLp (ζ θ); let T := residualCovOp ζL2 ρ
  have hζ_cont := constCoeffResidualFeature_continuous a_op S hsin_cd
  have hζL2_meas := aestronglyMeasurable_toLp_of_aestronglyMeasurable_uncurry (ρ := ρ)
    hζ_cont.aestronglyMeasurable hζ
  have hsupp_bdd : Bornology.IsBounded ρ.support :=
    Bornology.isBounded_singleton.subset (Measure.support_subset_of_isClosed
      (isClosed_singleton (x := (w₀, (0 : ℝ)))) (by
        rw [mem_ae_iff, show ρ = Measure.dirac (w₀, (0 : ℝ)) from rfl,
          Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]; simp))
  obtain ⟨C_ζ, hCζ_nn, hCζ⟩ :=
    constCoeffResidualFeature_bound_on_box a_box b_box hΩ_sub a_op S hsin_cd hsupp_bdd
  have hnorm_le_C : ∀ θ ∈ ρ.support, ‖ζL2 θ‖ ≤ C_ζ := fun θ hθ ↦ by
    have hb := eLpNorm_le_of_ae_bound (p := 2) (hζ θ).aestronglyMeasurable
      ((ae_iff.mpr hμΩ).mono fun x hx ↦ by simpa only [Real.norm_eq_abs] using hCζ θ hθ x hx)
    rw [instProbμ.measure_univ, ENNReal.one_rpow, one_mul] at hb
    dsimp only [ζL2]; rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq (ENNReal.toReal_ofReal hCζ_nn)
  have hRζ : ∀ᵐ θ ∂ρ, ‖ζL2 θ‖ ^ 2 ≤ C_ζ ^ 2 :=
    (ae_iff.mpr (Measure.measure_compl_support (μ := ρ))).mono fun θ hθ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hnorm_le_C θ hθ) 2
  have hbdd_supp : BddAbove ((fun θ ↦ ‖ζL2 θ‖ ^ 2) '' ρ.support) :=
    ⟨C_ζ ^ 2, fun _ ⟨θ, hθ, h⟩ ↦ h ▸ pow_le_pow_left₀ (norm_nonneg _) (hnorm_le_C θ hθ) 2⟩
  have hT_ne0 : T ≠ 0 := by
    have hcos_pos : ∀ x ∈ Ω, Real.cos (1 : ℝ) ≤ ζ (w₀, 0) x := fun x hx ↦ by
      have hval : ζ (w₀, 0) x = Real.cos (x 0) := by
        dsimp only [ζ]
        rw [constCoeffResidualFeature_def, constCoeffDiffOp_singleLayerFeature a_op S hsin_cd]
        have hdot : ⟪w₀, x⟫_ℝ + 0 = x 0 := by
          simp [w₀, emb, PiLp.inner_apply, RCLike.inner_apply]
        simp [S, a_op, w₀, emb, hdot, iteratedDeriv_one, Real.deriv_sin]
      rw [hval]; have hx0 := hx 0
      exact Real.strictAntiOn_cos.antitoneOn ⟨hx0.1, hx0.2.trans (by linarith [Real.pi_gt_three])⟩
        ⟨zero_le_one, (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ Real.pi)⟩ hx0.2
    have hcos1_pos : 0 < Real.cos (1 : ℝ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have hu_pos : 0 < ‖ζL2 (w₀, 0)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def (ζL2 (w₀, 0)) (ζL2 (w₀, 0))]
      have hmin : (Real.cos 1) ^ 2 ≤ ∫ x, ⟪ζL2 (w₀, 0) x, ζL2 (w₀, 0) x⟫_ℝ ∂μ := by
        rw [← show ∫ _ : EuclideanSpace ℝ (Fin 1), (Real.cos 1) ^ 2 ∂μ = (Real.cos 1) ^ 2 from
          by simp]
        refine integral_mono_ae (integrable_const _) (L2.integrable_inner _ _) ?_
        filter_upwards [(hζ (w₀, 0)).coeFn_toLp, ae_iff.mpr hμΩ] with x hx_ae hxΩ
        rw [hx_ae, RCLike.inner_apply, conj_trivial, ← sq]
        exact pow_le_pow_left₀ hcos1_pos.le (hcos_pos x hxΩ) 2
      exact lt_of_lt_of_le (sq_pos_of_pos hcos1_pos) hmin
    have hTu : T (ζL2 (w₀, 0)) = ‖ζL2 (w₀, 0)‖ ^ 2 • ζL2 (w₀, 0) :=
      residualCovOp_apply_dirac_self ζL2 (w₀, 0)
    intro hT0
    rcases smul_eq_zero.mp (by rw [← hTu, hT0, zero_apply] :
        (‖ζL2 (w₀, 0)‖ ^ 2 : ℝ) • ζL2 (w₀, 0) = 0) with h | h
    · exact hu_pos.ne' h
    · rw [h, norm_zero, zero_pow two_ne_zero] at hu_pos; exact lt_irrefl _ hu_pos
  obtain ⟨C_k, hCk_pos, hanalytic⟩ := sin_residualKernel_analytic a_box b_box hab Ω hΩ_sub hsupp_bdd
    (by norm_num : (1 : ℝ) < 2) a_op S
  have hdec := spectral_decay_residualCovOp_of_polyellipse (by omega : 1 ≤ 1) a_box b_box hab Ω
    hΩ_sub μ hμΩ ζ ρ hζ_cont.aestronglyMeasurable hζ hRζ (by norm_num : (1 : ℝ) < 2)
    hCk_pos hanalytic
  obtain ⟨hT_pos, hT_fin, C₂, hC₂_pos, hdim⟩ := operatorEffectiveDim_bound_of_polyellipse
    (by omega : 1 ≤ 1) a_box b_box hab Ω hΩ_sub μ hμΩ ζ ρ hζ_cont.aestronglyMeasurable hζ hRζ
    (by norm_num : (1 : ℝ) < 2) hCk_pos hanalytic
  refine ⟨instProbμ, hζ, hμΩ, hT_ne0, norm_pos_iff.mpr hT_ne0, hT_pos, hT_fin,
    fun δ ε_op hδ hε M hM ↦
      operator_limit_prob_bound_of_support hζL2_meas hbdd_supp hT_ne0 hε hδ hM,
    ((2 + 1 : ℝ) / (2 - 1)) ^ 1 * C_k * 2, C₂, Real.log 2 / 3, hdec.1, hC₂_pos, hdec.2.1,
    hdec.2.2.1, fun j ↦ by simpa using hdec.2.2.2 j, fun ℓ hℓ0 hℓ1 ↦ ?_⟩
  obtain ⟨_, _, _, _, _, _, htrace_le⟩ := (hdim ℓ hℓ0 hℓ1).2
  simpa using htrace_le

end SpectralDecayAndEffectiveDim

end Papers.arxiv_2607_13382
