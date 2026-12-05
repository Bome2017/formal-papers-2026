module

/-
Source paper attribution (adapted work):
- Title: Goal-oriented learning of stochastic dynamical systems using error bounds on path-space
  observables
- Authors: Joanna Zou, Han Cheng Lie, Youssef Marzouk
- Copyright: Copyright (c) 2026 Joanna Zou, Han Cheng Lie, Youssef Marzouk (retained under
  CC BY 4.0)
- Source: https://arxiv.org/abs/2603.20467 (arXiv:2603.20467v2)
- License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer of Warranties: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0).
- Adaptation Notice: AI-generated Lean 4 formalization adapted from the source preprint.
  No endorsement by or affiliation with the original authors or copyright holders is implied.
-/

public import PaperLib.Probability.StochasticCalculus.GirsanovDifferentiation
public import PaperLib.Statistics.Estimation.ScoreFunctionGradient
public import Papers.arxiv_2603_20467.Defs

import PaperLib.Probability.StochasticCalculus.IndepGirsanov.Novikov
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.MultiExponentialCLT
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Process.Stopping

/-!
# Fréchet Derivatives, Score-Function Estimators, and Goal-Oriented Loss Gradients

This module formalizes Section 3.3 (Conditions 3.6–3.8, Proposition 3.9, Proposition 3.10),
Appendix A (Lemma A.1), and Appendix B (Lemma B.1, Corollary B.2, and Gibbs–Boltzmann
specialization) of J. Zou, H. C. Lie, and Y. Marzouk, *Goal-oriented learning of stochastic
dynamical systems using error bounds on path-space observables* (`arXiv:2603.20467v2`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_20467

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix RealInnerProductSpace

/-! ### Appendix A.3 & Proposition 3.9: Path-Space Observable Derivatives -/

private lemma multiItoQuadVar_girsanovIntegrand_le {Ω : Type*} {m n : ℕ}
    {σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ} {α : ℝ}
    (hEll : EllipticityCondition σ α) {u : StateSpace m → StateSpace m} {M : ℝ}
    (hu : ∀ y, ‖u y‖ ≤ M) (Y : ℝ≥0 → Ω → StateSpace m) (t : ℝ≥0) (ω : Ω) :
    multiItoQuadVar (girsanovIntegrand σ u Y) t ω ≤ α⁻¹ ^ 2 * M ^ 2 * (t : ℝ) := by
  classical
  rw [multiItoQuadVar_apply]
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦
    IntegrableOn (fun s ↦ (girsanovIntegrand σ u Y j s ω) ^ 2) (Ioc 0 t) TauCeti.nnvolume
  have hsum : ∑ j : Fin n, itoQuadVar (girsanovIntegrand σ u Y j) t ω =
      ∑ j ∈ S, ∫ s in Ioc 0 t, (girsanovIntegrand σ u Y j s ω) ^ 2 ∂TauCeti.nnvolume := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_congr rfl fun j _ ↦ itoQuadVar_apply _ _ _
    · intro j _ hj
      rw [itoQuadVar_apply]
      have hnot : ¬ IntegrableOn (fun s ↦ (girsanovIntegrand σ u Y j s ω) ^ 2)
          (Ioc 0 t) TauCeti.nnvolume := by simpa [S] using hj
      exact integral_undef hnot
  rw [hsum, ← integral_finsetSum S fun j hj ↦ (Finset.mem_filter.mp hj).2]
  calc ∫ s in Ioc 0 t, ∑ j ∈ S, (girsanovIntegrand σ u Y j s ω) ^ 2 ∂TauCeti.nnvolume
      ≤ ∫ _ in Ioc 0 t, α⁻¹ ^ 2 * M ^ 2 ∂TauCeti.nnvolume := by
        refine setIntegral_mono_on
          (integrable_finsetSum S fun j hj ↦ (Finset.mem_filter.mp hj).2)
          (integrableOn_const (by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_ne_top))
          measurableSet_Ioc fun s _ ↦ ?_
        calc ∑ j ∈ S, (girsanovIntegrand σ u Y j s ω) ^ 2
            ≤ ∑ j : Fin n, (girsanovIntegrand σ u Y j s ω) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
          _ = dotProduct (u (Y s ω)).ofLp ((diffusionCov σ (Y s ω)).pinv *ᵥ (u (Y s ω)).ofLp) := by
              simpa only [girsanovIntegrand_apply, diffusionCov_apply] using
                MeasureTheory.norm_pinv_mulVec_sq_eq_dotProduct (σ (Y s ω)) (u (Y s ω)).ofLp
          _ ≤ α⁻¹ ^ 2 * ‖u (Y s ω)‖ ^ 2 :=
              (((ellipticityCondition_iff σ α).mp hEll).2 (Y s ω) (u (Y s ω))).2
          _ ≤ α⁻¹ ^ 2 * M ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hu _) 2) (sq_nonneg _)
    _ = α⁻¹ ^ 2 * M ^ 2 * (t : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, TauCeti.nnvolume_Ioc, tsub_zero,
          ENNReal.coe_toReal, mul_comm]

/-- **Lemma A.1** (`lem:Frechet`, `A_Appendix.tex:13-22`): Fréchet derivative of a path-space
observable with respect to bounded drift perturbations in a real normed space `V`. -/
theorem hasFDerivAt_pathObservable_drift {V Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {m n : ℕ} {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ} {α : ℝ} (hEll : EllipticityCondition σ α)
    {Y : ℝ≥0 → Ω → StateSpace m} (eval : V →ₗ[ℝ] (StateSpace m → StateSpace m))
    (hEval_bd : ∀ v y, ‖eval v y‖ ≤ ‖v‖)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hτ_exp : ∃ lam₀ > 0, Integrable (fun ω ↦ Real.exp (lam₀ * (τ ω : ℝ))) P)
    (hloc : ∀ v j, TauCeti.LocallyBrownianIntegrable ℱ P (girsanovIntegrand σ (eval v) Y j))
    {φ : Ω → ℝ} (hφ : MemLp φ 2 P) :
    ∃ L : V →L[ℝ] ℝ,
      (∀ v, L v = ∫ ω, φ ω * girsanovMartingale hB σ (eval v) Y (τ ω) ω ∂P) ∧
      HasFDerivAt
        (fun v : V ↦
          ∫ ω, φ ω * indepStochasticExp hB (girsanovIntegrand σ (eval v) Y) (τ ω) ω ∂P) L 0 := by
  have hα : 0 ≤ α⁻¹ := inv_nonneg.mpr ((ellipticityCondition_iff σ α).mp hEll).1.le
  have hadd : ∀ v w j s ω,
      girsanovIntegrand σ (eval (v + w)) Y j s ω =
        girsanovIntegrand σ (eval v) Y j s ω + girsanovIntegrand σ (eval w) Y j s ω := by
    intro v w j s ω
    simp only [girsanovIntegrand_apply, map_add, Pi.add_apply, WithLp.ofLp_add, Matrix.mulVec_add]
  have hsmul : ∀ (c : ℝ) v j s ω,
      girsanovIntegrand σ (eval (c • v)) Y j s ω = c * girsanovIntegrand σ (eval v) Y j s ω := by
    intro c v j s ω
    simp only [girsanovIntegrand_apply, map_smul, Pi.smul_apply, WithLp.ofLp_smul,
      Matrix.mulVec_smul, smul_eq_mul]
  have hqv : ∀ v, ∀ᵐ ω ∂P,
      multiItoQuadVar (girsanovIntegrand σ (eval v) Y) (τ ω) ω ≤
        α⁻¹ ^ 2 * ‖v‖ ^ 2 * (τ ω : ℝ) := fun v ↦
    .of_forall fun ω ↦ multiItoQuadVar_girsanovIntegrand_le hEll (hEval_bd v) Y (τ ω) ω
  obtain ⟨L, hL_apply, hL_deriv⟩ :=
    ProbabilityTheory.hasFDerivAt_integral_mul_indepStochasticExp hB hc hτ hτ_exp hadd hsmul hloc
      hα hqv hφ
  exact ⟨L, fun v ↦ by simpa only [girsanovMartingale_apply] using hL_apply v, hL_deriv⟩

/-- **Proposition 3.9** (`prop:gradobs`, Fréchet form, `03_GoalOrientedLearning.tex:153-160`,
`A_Appendix.tex:67-88`): chain-rule Fréchet differentiability of the parametric path-space
observable `μ̃(θ) = E^x_{θ₀}[φ_τ ℰ_τ(σ⁺(b̃_θ - b̃_{θ₀}))]` at `θ₀`. -/
theorem hasFDerivAt_pathObservable_param {V Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {d m n : ℕ} {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ} {α : ℝ} (hEll : EllipticityCondition σ α)
    {Y : ℝ≥0 → Ω → StateSpace m} (eval : V →ₗ[ℝ] (StateSpace m → StateSpace m))
    (hEval_bd : ∀ v y, ‖eval v y‖ ≤ ‖v‖)
    {bTilde : EuclideanSpace ℝ (Fin d) → V} {θ₀ : EuclideanSpace ℝ (Fin d)}
    {Db : EuclideanSpace ℝ (Fin d) →L[ℝ] V} (hb_diff : HasFDerivAt bTilde Db θ₀)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hτ_exp : ∃ lam₀ > 0, Integrable (fun ω ↦ Real.exp (lam₀ * (τ ω : ℝ))) P)
    (hloc : ∀ v j, TauCeti.LocallyBrownianIntegrable ℱ P (girsanovIntegrand σ (eval v) Y j))
    {φ : Ω → ℝ} (hφ : MemLp φ 2 P) :
    ∃ L : V →L[ℝ] ℝ,
      (∀ v, L v = ∫ ω, φ ω * girsanovMartingale hB σ (eval v) Y (τ ω) ω ∂P) ∧
      HasFDerivAt
        (fun θ : EuclideanSpace ℝ (Fin d) ↦
          ∫ ω, φ ω * indepStochasticExp hB
            (girsanovIntegrand σ (eval (bTilde θ - bTilde θ₀)) Y) (τ ω) ω ∂P)
        (L.comp Db) θ₀ := by
  obtain ⟨L, hL_apply, hL_deriv⟩ :=
    hasFDerivAt_pathObservable_drift hB hc hEll eval hEval_bd hτ hτ_exp hloc hφ
  have hsub : HasFDerivAt (fun θ ↦ bTilde θ - bTilde θ₀) Db θ₀ :=
    (hasFDerivAt_sub_const_iff (bTilde θ₀)).mpr hb_diff
  have h0 : HasFDerivAt
      (fun v : V ↦ ∫ ω, φ ω * indepStochasticExp hB (girsanovIntegrand σ (eval v) Y) (τ ω) ω ∂P)
      L (bTilde θ₀ - bTilde θ₀) := by rw [sub_self]; exact hL_deriv
  have hcomp : HasFDerivAt
      ((fun v : V ↦ ∫ ω, φ ω * indepStochasticExp hB (girsanovIntegrand σ (eval v) Y) (τ ω) ω ∂P) ∘
        fun θ ↦ bTilde θ - bTilde θ₀)
      (L.comp Db) θ₀ := h0.comp θ₀ hsub
  exact ⟨L, hL_apply, hcomp⟩

/-- **Proposition 3.9** (`prop:gradobs`, eq. `eq:partial`, `03_GoalOrientedLearning.tex:153-160`,
`A_Appendix.tex:67-88`): partial derivative and gradient coordinate formulas for the parametric
path-space observable `μ̃(θ)`. -/
theorem partialDeriv_pathObservable_eq_expectation_mul_martingale
    {V Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {d m n : ℕ} {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ} {α : ℝ} (hEll : EllipticityCondition σ α)
    {Y : ℝ≥0 → Ω → StateSpace m} (eval : V →ₗ[ℝ] (StateSpace m → StateSpace m))
    (hEval_bd : ∀ v y, ‖eval v y‖ ≤ ‖v‖)
    {bTilde : EuclideanSpace ℝ (Fin d) → V} {θ₀ : EuclideanSpace ℝ (Fin d)}
    {Db : EuclideanSpace ℝ (Fin d) →L[ℝ] V} (hb_diff : HasFDerivAt bTilde Db θ₀)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hτ_exp : ∃ lam₀ > 0, Integrable (fun ω ↦ Real.exp (lam₀ * (τ ω : ℝ))) P)
    (hloc : ∀ v j, TauCeti.LocallyBrownianIntegrable ℱ P (girsanovIntegrand σ (eval v) Y j))
    {φ : Ω → ℝ} (hφ : MemLp φ 2 P) (i : Fin d) :
    let μTilde := fun θ : EuclideanSpace ℝ (Fin d) ↦
      ∫ ω, φ ω * indepStochasticExp hB
        (girsanovIntegrand σ (eval (bTilde θ - bTilde θ₀)) Y) (τ ω) ω ∂P
    fderiv ℝ μTilde θ₀ (EuclideanSpace.single i 1) =
        ∫ ω, φ ω * girsanovMartingale hB σ (eval (Db (EuclideanSpace.single i 1))) Y (τ ω) ω ∂P ∧
      (gradient μTilde θ₀).ofLp i =
        ∫ ω, φ ω *
          girsanovMartingale hB σ (eval (Db (EuclideanSpace.single i 1))) Y (τ ω) ω ∂P := by
  intro μTilde
  obtain ⟨L, hL_apply, hμ_deriv⟩ :=
    hasFDerivAt_pathObservable_param hB hc hEll eval hEval_bd hb_diff hτ hτ_exp hloc hφ
  have hfderiv : fderiv ℝ μTilde θ₀ (EuclideanSpace.single i 1) =
      ∫ ω, φ ω * girsanovMartingale hB σ (eval (Db (EuclideanSpace.single i 1))) Y (τ ω) ω ∂P := by
    rw [hμ_deriv.fderiv, ContinuousLinearMap.comp_apply, hL_apply]
  have hgrad_coord : (gradient μTilde θ₀).ofLp i =
      fderiv ℝ μTilde θ₀ (EuclideanSpace.single i 1) := by
    have hinner := hμ_deriv.hasGradientAt.fderiv_apply (y := EuclideanSpace.single i 1)
    rw [hμ_deriv.hasGradientAt.gradient, hinner, EuclideanSpace.inner_single_right, one_mul,
      starRingEnd_apply, star_trivial]
  exact ⟨hfderiv, hgrad_coord.trans hfderiv⟩

/-! ### Appendix B: Score-Function Estimators -/

/-- **Lemma B.1** (`lem:scorefunc`, eq. `eq:scorefuncest`, `A_Appendix.tex`):
score-function gradient estimator on `StateSpace m` with Lebesgue measure. -/
theorem scoreFunction_gradient_estimator {d m : ℕ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} {s : Set (EuclideanSpace ℝ (Fin d))} (hs : s ∈ 𝓝 θ₀)
    {g ρ : EuclideanSpace ℝ (Fin d) → StateSpace m → ℝ}
    {g' ρ' : EuclideanSpace ℝ (Fin d) → StateSpace m → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (h_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun y ↦ g θ y * ρ θ y) volume)
    (h_int : Integrable (fun y ↦ g θ₀ y * ρ θ₀ y) volume)
    (h_deriv_meas : AEStronglyMeasurable (fun y ↦ g θ₀ y • ρ' θ₀ y + ρ θ₀ y • g' θ₀ y) volume)
    {bound : StateSpace m → ℝ} (h_bound_int : Integrable bound volume)
    (h_bound : ∀ᵐ y ∂volume, ∀ θ ∈ s, ‖g θ y • ρ' θ y + ρ θ y • g' θ y‖ ≤ bound y)
    (h_diff : ∀ᵐ y ∂volume, ∀ θ ∈ s,
      HasFDerivAt (fun t ↦ g t y) (g' θ y) θ ∧ HasFDerivAt (fun t ↦ ρ t y) (ρ' θ y) θ)
    (h_pos : ∀ᵐ y ∂volume, 0 < ρ θ₀ y) :
    gradient (fun θ ↦ ∫ y, g θ y * ρ θ y ∂volume) θ₀ =
      ∫ y, (ρ θ₀ y) • (g θ₀ y • gradient (fun t ↦ Real.log (ρ t y)) θ₀ +
        gradient (fun t ↦ g t y) θ₀) ∂volume :=
  MeasureTheory.gradient_integral_mul_density hs h_meas h_int h_deriv_meas h_bound_int h_bound
    h_diff h_pos

/-- **Corollary B.2** (`corr:scorefunc`, eq. `eq:scorefuncest_gibbs`,
`A_Appendix.tex`): Gibbs–Boltzmann score-function gradient formula on `StateSpace m`. -/
theorem gibbsBoltzmann_scoreFunction_gradient {d m : ℕ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} {s : Set (EuclideanSpace ℝ (Fin d))} (hs : s ∈ 𝓝 θ₀)
    (β : ℝ) {g V : EuclideanSpace ℝ (Fin d) → StateSpace m → ℝ}
    {g' V' : EuclideanSpace ℝ (Fin d) → StateSpace m → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (h_g_meas : ∀ᶠ θ in 𝓝 θ₀,
      AEStronglyMeasurable (fun y ↦ g θ y * Real.exp (-β * V θ y)) volume)
    (h_g_deriv_meas : AEStronglyMeasurable (fun y ↦
      g θ₀ y • ((-β * Real.exp (-β * V θ₀ y)) • V' θ₀ y) +
        Real.exp (-β * V θ₀ y) • g' θ₀ y) volume)
    {boundG₀ boundG₁ : StateSpace m → ℝ}
    (h_boundG₀_int : Integrable boundG₀ volume) (h_boundG₁_int : Integrable boundG₁ volume)
    (h_boundG₀ : ∀ᵐ y ∂volume, ∀ θ ∈ s, |g θ y * Real.exp (-β * V θ y)| ≤ boundG₀ y)
    (h_boundG₁ : ∀ᵐ y ∂volume, ∀ θ ∈ s,
      ‖g θ y • ((-β * Real.exp (-β * V θ y)) • V' θ y) +
        Real.exp (-β * V θ y) • g' θ y‖ ≤ boundG₁ y)
    (h_g_diff : ∀ᵐ y ∂volume, ∀ θ ∈ s, HasFDerivAt (fun t ↦ g t y) (g' θ y) θ)
    (h_V_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun y ↦ Real.exp (-β * V θ y)) volume)
    (h_V_int : Integrable (fun y ↦ Real.exp (-β * V θ₀ y)) volume)
    (h_V'_meas : ∀ θ ∈ s, AEStronglyMeasurable
      (fun y ↦ (-β * Real.exp (-β * V θ y)) • V' θ y) volume)
    {boundV : StateSpace m → ℝ} (h_boundV_int : Integrable boundV volume)
    (h_boundV : ∀ᵐ y ∂volume, ∀ θ ∈ s, ‖(-β * Real.exp (-β * V θ y)) • V' θ y‖ ≤ boundV y)
    (h_V_diff : ∀ᵐ y ∂volume, ∀ θ ∈ s, HasFDerivAt (fun t ↦ V t y) (V' θ y) θ)
    (hZ₀ : 0 < ∫ y, Real.exp (-β * V θ₀ y) ∂volume) :
    gradient (fun θ ↦ ∫ y, g θ y * (Real.exp (-β * V θ y) /
        ∫ z, Real.exp (-β * V θ z) ∂volume) ∂volume) θ₀ =
      ∫ y, (Real.exp (-β * V θ₀ y) / ∫ z, Real.exp (-β * V θ₀ z) ∂volume) •
        (gradient (fun t ↦ g t y) θ₀ - (β * g θ₀ y) •
          (gradient (fun t ↦ V t y) θ₀ -
            ∫ z, (Real.exp (-β * V θ₀ z) / ∫ w, Real.exp (-β * V θ₀ w) ∂volume) •
              gradient (fun t ↦ V t z) θ₀ ∂volume)) ∂volume :=
  MeasureTheory.gradient_gibbsExpectation hs β h_g_meas h_g_deriv_meas h_boundG₀_int h_boundG₁_int
    h_boundG₀ h_boundG₁ h_g_diff h_V_meas h_V_int h_V'_meas h_boundV_int h_boundV h_V_diff hZ₀

/-! ### Proposition 3.10: Gradients of Relative Entropy Rates, Second Moment, and GO Losses -/

private noncomputable def pinvSqSub {d m n : ℕ}
    (b : StateSpace m → StateSpace m)
    (bTilde : EuclideanSpace ℝ (Fin d) → StateSpace m → StateSpace m)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (y : StateSpace m) : ℝ :=
  ∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde θ y).ofLp) j ^ 2

private lemma hasFDerivAt_pinvSqSub {d m n : ℕ}
    {bTilde : EuclideanSpace ℝ (Fin d) → StateSpace m → StateSpace m}
    {θ : EuclideanSpace ℝ (Fin d)} {y : StateSpace m}
    {L : EuclideanSpace ℝ (Fin d) →L[ℝ] StateSpace m}
    (hy : HasFDerivAt (fun t ↦ bTilde t y) L θ) (b : StateSpace m → StateSpace m)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ) :
    HasFDerivAt (fun t ↦ pinvSqSub b bTilde σ t y)
      ((2 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 ((Matrix.of fun i k ↦ (L (EuclideanSpace.single k 1)).ofLp i)ᵀ *ᵥ
          ((diffusionCov σ y).pinv *ᵥ ((bTilde θ y).ofLp - (b y).ofLp))))) θ := by
  have h1 := (MeasureTheory.hasFDerivAt_half_sq_norm_pinv_sub hy (b y) (σ y)).const_mul (2 : ℝ)
  have heq : (fun t ↦ (2 : ℝ) * ((1 / 2 : ℝ) *
      ∑ j : Fin n, ((σ y).pinv *ᵥ ((b y).ofLp - (bTilde t y).ofLp)) j ^ 2)) =
      fun t ↦ pinvSqSub b bTilde σ t y := by
    ext t; simp only [pinvSqSub, WithLp.ofLp_sub]; ring
  rw [heq] at h1; simpa only [diffusionCov_apply] using h1

private lemma gradient_pinvSqSub {d m n : ℕ}
    (b : StateSpace m → StateSpace m)
    (bTilde : EuclideanSpace ℝ (Fin d) → StateSpace m → StateSpace m)
    (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin d)} {L : EuclideanSpace ℝ (Fin d) →L[ℝ] StateSpace m}
    (y : StateSpace m) (hy : HasFDerivAt (fun t ↦ bTilde t y) L θ₀) :
    gradient (fun t ↦ pinvSqSub b bTilde σ t y) θ₀ =
      (2 : ℝ) • WithLp.toLp 2 ((driftJacobian bTilde θ₀ y)ᵀ *ᵥ
        ((diffusionCov σ y).pinv *ᵥ (bTilde θ₀ y - b y).ofLp)) := by
  have h1 := (hasFDerivAt_pinvSqSub hy b σ).hasGradientAt
  have h2 : ((toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      ((2 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 ((Matrix.of fun i k ↦ (L (EuclideanSpace.single k 1)).ofLp i)ᵀ *ᵥ
          ((diffusionCov σ y).pinv *ᵥ ((bTilde θ₀ y).ofLp - (b y).ofLp)))))) =
      (2 : ℝ) • WithLp.toLp 2 ((driftJacobian bTilde θ₀ y)ᵀ *ᵥ
        ((diffusionCov σ y).pinv *ᵥ (bTilde θ₀ y - b y).ofLp)) := by
    rw [map_smul, LinearIsometryEquiv.symm_apply_apply, WithLp.ofLp_sub]
    congr 3; ext i k; simp [driftJacobian_apply, hy.fderiv]
  exact h1.gradient.trans h2

private lemma gradient_half_integral_eq {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θ₀ : EuclideanSpace ℝ (Fin d)}
    (h_diff : DifferentiableAt ℝ F θ₀) :
    gradient (fun θ ↦ (1 / 2 : ℝ) * F θ) θ₀ = (1 / 2 : ℝ) • gradient F θ₀ := by
  rw [(h_diff.hasFDerivAt.const_mul (1 / 2 : ℝ)).hasGradientAt.gradient,
    h_diff.hasGradientAt.gradient]
  exact map_smul (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (1 / 2 : ℝ) (fderiv ℝ F θ₀)

/-- **Proposition 3.10** (eq. `eq:rerf_grad`, `03_GoalOrientedLearning.tex:184-187`):
gradient of the forward relative entropy rate `∇_θ ℋ(P^x ‖ P̃^x_θ)`. -/
theorem gradient_forwardRelativeEntropyRate {d m n : ℕ}
    {b : StateSpace m → StateSpace m}
    {bTilde : EuclideanSpace ℝ (Fin d) → StateSpace m → StateSpace m}
    {σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ}
    {piMeas : Measure (StateSpace m)}
    {θ₀ : EuclideanSpace ℝ (Fin d)} {s : Set (EuclideanSpace ℝ (Fin d))} (hs : s ∈ 𝓝 θ₀)
    {L : EuclideanSpace ℝ (Fin d) → StateSpace m →
      EuclideanSpace ℝ (Fin d) →L[ℝ] StateSpace m}
    (h_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun y ↦
      ∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde θ y).ofLp) j ^ 2) piMeas)
    (h_int : Integrable (fun y ↦
      ∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde θ₀ y).ofLp) j ^ 2) piMeas)
    (h_deriv_meas : AEStronglyMeasurable (fun y ↦
      (2 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 ((Matrix.of fun i k ↦
          (L θ₀ y (EuclideanSpace.single k 1)).ofLp i)ᵀ *ᵥ
            ((diffusionCov σ y).pinv *ᵥ ((bTilde θ₀ y).ofLp - (b y).ofLp))))) piMeas)
    {bound : StateSpace m → ℝ} (h_bound_int : Integrable bound piMeas)
    (h_bound : ∀ᵐ y ∂piMeas, ∀ θ ∈ s,
      ‖(2 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 ((Matrix.of fun i k ↦
          (L θ y (EuclideanSpace.single k 1)).ofLp i)ᵀ *ᵥ
            ((diffusionCov σ y).pinv *ᵥ ((bTilde θ y).ofLp - (b y).ofLp))))‖ ≤ bound y)
    (h_diff : ∀ᵐ y ∂piMeas, ∀ θ ∈ s, HasFDerivAt (fun t ↦ bTilde t y) (L θ y) θ) :
    gradient (fun θ ↦ relativeEntropyRate b (bTilde θ) σ piMeas) θ₀ =
      ∫ y, WithLp.toLp 2 ((driftJacobian bTilde θ₀ y)ᵀ *ᵥ
        ((diffusionCov σ y).pinv *ᵥ (bTilde θ₀ y - b y).ofLp)) ∂piMeas := by
  let g' : EuclideanSpace ℝ (Fin d) → StateSpace m →
      StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := fun θ y ↦
    (2 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 ((Matrix.of fun i k ↦ (L θ y (EuclideanSpace.single k 1)).ofLp i)ᵀ *ᵥ
        ((diffusionCov σ y).pinv *ᵥ ((bTilde θ y).ofLp - (b y).ofLp))))
  have hg_diff : ∀ᵐ y ∂piMeas, ∀ θ ∈ s,
      HasFDerivAt (fun t ↦ pinvSqSub b bTilde σ t y) (g' θ y) θ :=
    h_diff.mono fun y hy θ hθ ↦ hasFDerivAt_pinvSqSub (hy θ hθ) b σ
  have h_int_deriv := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := piMeas)
    hs h_meas h_int h_deriv_meas h_bound h_bound_int hg_diff
  have hrer : (fun θ ↦ relativeEntropyRate b (bTilde θ) σ piMeas) =
      fun θ ↦ (1 / 2 : ℝ) * ∫ y, pinvSqSub b bTilde σ θ y ∂piMeas := by
    ext θ; rw [relativeEntropyRate_def]; rfl
  have h_half : HasFDerivAt (fun θ ↦ (1 / 2 : ℝ) * ∫ y, pinvSqSub b bTilde σ θ y ∂piMeas)
      ((1 / 2 : ℝ) • ∫ y, g' θ₀ y ∂piMeas) θ₀ := by
    simpa only [pinvSqSub] using h_int_deriv.const_mul (1 / 2 : ℝ)
  rw [hrer, h_half.hasGradientAt.gradient]
  let dualInv : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearEquiv
  change dualInv ((1 / 2 : ℝ) • ∫ y, g' θ₀ y ∂piMeas) = _
  rw [map_smul, ← dualInv.integral_comp_comm (μ := piMeas), ← integral_smul]
  refine integral_congr_ae (h_diff.mono fun y hy ↦ ?_)
  have hy0 := (hy θ₀ (mem_of_mem_nhds hs)).fderiv
  simp only [dualInv, g', LinearIsometryEquiv.coe_toContinuousLinearEquiv, map_smul,
    LinearIsometryEquiv.symm_apply_apply, smul_smul, WithLp.ofLp_sub]
  rw [show (1 / 2 : ℝ) * 2 = 1 from by norm_num, one_smul]
  congr 2; ext i; simp [driftJacobian_apply, hy0]

/-- **Proposition 3.10** (eq. `eq:rerr_grad`, `03_GoalOrientedLearning.tex`,
`A_Appendix.tex`): gradient of the reverse relative entropy rate
`∇_θ ℋ(P̃^x_θ ‖ P^x)` for invariant density `π̃_θ`. -/
theorem gradient_reverseRelativeEntropyRate {d m n : ℕ}
    {b : StateSpace m → StateSpace m}
    {bTilde : EuclideanSpace ℝ (Fin d) → StateSpace m → StateSpace m}
    {σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ}
    {piTilde : EuclideanSpace ℝ (Fin d) → StateSpace m → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} {s : Set (EuclideanSpace ℝ (Fin d))} (hs : s ∈ 𝓝 θ₀)
    {piTilde' : EuclideanSpace ℝ (Fin d) → StateSpace m → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {L : EuclideanSpace ℝ (Fin d) → StateSpace m →
      EuclideanSpace ℝ (Fin d) →L[ℝ] StateSpace m}
    (h_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun y ↦
      (∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde θ y).ofLp) j ^ 2) * piTilde θ y) volume)
    (h_int : Integrable (fun y ↦
      (∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde θ₀ y).ofLp) j ^ 2) * piTilde θ₀ y) volume)
    (h_deriv_meas : AEStronglyMeasurable (fun y ↦
      (∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde θ₀ y).ofLp) j ^ 2) • piTilde' θ₀ y +
        piTilde θ₀ y • ((2 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin d))
          (WithLp.toLp 2 ((Matrix.of fun i k ↦
            (L θ₀ y (EuclideanSpace.single k 1)).ofLp i)ᵀ *ᵥ
              ((diffusionCov σ y).pinv *ᵥ ((bTilde θ₀ y).ofLp - (b y).ofLp)))))) volume)
    {bound : StateSpace m → ℝ} (h_bound_int : Integrable bound volume)
    (h_bound : ∀ᵐ y ∂volume, ∀ θ ∈ s,
      ‖(∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde θ y).ofLp) j ^ 2) • piTilde' θ y +
        piTilde θ y • ((2 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin d))
          (WithLp.toLp 2 ((Matrix.of fun i k ↦
            (L θ y (EuclideanSpace.single k 1)).ofLp i)ᵀ *ᵥ
              ((diffusionCov σ y).pinv *ᵥ ((bTilde θ y).ofLp - (b y).ofLp)))))‖ ≤ bound y)
    (h_diff : ∀ᵐ y ∂volume, ∀ θ ∈ s,
      HasFDerivAt (fun t ↦ bTilde t y) (L θ y) θ ∧
      HasFDerivAt (fun t ↦ piTilde t y) (piTilde' θ y) θ)
    (h_pos : ∀ᵐ y ∂volume, 0 < piTilde θ₀ y) :
    gradient (fun θ ↦ (1 / 2 : ℝ) *
        ∫ y, (∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde θ y).ofLp) j ^ 2) * piTilde θ y ∂volume)
        θ₀ =
      (1 / 2 : ℝ) • ∫ y, (piTilde θ₀ y) •
        ((∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde θ₀ y).ofLp) j ^ 2) •
          gradient (fun θ ↦ Real.log (piTilde θ y)) θ₀ +
          (2 : ℝ) • WithLp.toLp 2 ((driftJacobian bTilde θ₀ y)ᵀ *ᵥ
            ((diffusionCov σ y).pinv *ᵥ (bTilde θ₀ y - b y).ofLp))) ∂volume := by
  let g' : EuclideanSpace ℝ (Fin d) → StateSpace m →
      StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := fun θ y ↦
    (2 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 ((Matrix.of fun i k ↦ (L θ y (EuclideanSpace.single k 1)).ofLp i)ᵀ *ᵥ
        ((diffusionCov σ y).pinv *ᵥ ((bTilde θ y).ofLp - (b y).ofLp))))
  have h_pair : ∀ᵐ y ∂volume, ∀ θ ∈ s,
      HasFDerivAt (fun t ↦ pinvSqSub b bTilde σ t y) (g' θ y) θ ∧
      HasFDerivAt (fun t ↦ piTilde t y) (piTilde' θ y) θ :=
    h_diff.mono fun y hy θ hθ ↦ ⟨hasFDerivAt_pinvSqSub (hy θ hθ).1 b σ, (hy θ hθ).2⟩
  have h_fderiv := MeasureTheory.hasFDerivAt_integral_mul_density
    (g := pinvSqSub b bTilde σ) (ρ := piTilde) (g' := g') (ρ' := piTilde')
    hs h_meas h_int h_deriv_meas h_bound_int h_bound h_pair h_pos
  have h_score := scoreFunction_gradient_estimator
    (g := pinvSqSub b bTilde σ) (ρ := piTilde) (g' := g') (ρ' := piTilde')
    hs h_meas h_int h_deriv_meas h_bound_int h_bound h_pair h_pos
  have h_eq : (fun θ ↦ (1 / 2 : ℝ) *
      ∫ y, (∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde θ y).ofLp) j ^ 2) * piTilde θ y ∂volume) =
      fun θ ↦ (1 / 2 : ℝ) * ∫ y, pinvSqSub b bTilde σ θ y * piTilde θ y ∂volume := rfl
  rw [h_eq, gradient_half_integral_eq h_fderiv.differentiableAt, h_score]
  congr 1
  refine integral_congr_ae (h_diff.mono fun y hy ↦ ?_)
  dsimp only
  rw [gradient_pinvSqSub b bTilde σ y (hy θ₀ (mem_of_mem_nhds hs)).1]
  rfl

private lemma differentiableAt_gibbs_expectation_aux {d m : ℕ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} {s : Set (EuclideanSpace ℝ (Fin d))} (hs : s ∈ 𝓝 θ₀)
    (β : ℝ) {g V : EuclideanSpace ℝ (Fin d) → StateSpace m → ℝ}
    {g' V' : EuclideanSpace ℝ (Fin d) → StateSpace m → StrongDual ℝ (EuclideanSpace ℝ (Fin d))}
    (h_g_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun y ↦ g θ y * Real.exp (-β * V θ y)) volume)
    (h_g_deriv_meas : AEStronglyMeasurable (fun y ↦
      g θ₀ y • ((-β * Real.exp (-β * V θ₀ y)) • V' θ₀ y) + Real.exp (-β * V θ₀ y) • g' θ₀ y) volume)
    {boundG₀ boundG₁ : StateSpace m → ℝ}
    (h_boundG₀_int : Integrable boundG₀ volume) (h_boundG₁_int : Integrable boundG₁ volume)
    (h_boundG₀ : ∀ᵐ y ∂volume, ∀ θ ∈ s, |g θ y * Real.exp (-β * V θ y)| ≤ boundG₀ y)
    (h_boundG₁ : ∀ᵐ y ∂volume, ∀ θ ∈ s,
      ‖g θ y • ((-β * Real.exp (-β * V θ y)) • V' θ y) + Real.exp (-β * V θ y) • g' θ y‖ ≤
        boundG₁ y)
    (h_g_diff : ∀ᵐ y ∂volume, ∀ θ ∈ s, HasFDerivAt (fun t ↦ g t y) (g' θ y) θ)
    (h_V_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun y ↦ Real.exp (-β * V θ y)) volume)
    (h_V_int : Integrable (fun y ↦ Real.exp (-β * V θ₀ y)) volume)
    (h_V'_meas : ∀ θ ∈ s,
      AEStronglyMeasurable (fun y ↦ (-β * Real.exp (-β * V θ y)) • V' θ y) volume)
    {boundV : StateSpace m → ℝ} (h_boundV_int : Integrable boundV volume)
    (h_boundV : ∀ᵐ y ∂volume, ∀ θ ∈ s, ‖(-β * Real.exp (-β * V θ y)) • V' θ y‖ ≤ boundV y)
    (h_V_diff : ∀ᵐ y ∂volume, ∀ θ ∈ s, HasFDerivAt (fun t ↦ V t y) (V' θ y) θ)
    (hZ₀ : 0 < ∫ y, Real.exp (-β * V θ₀ y) ∂volume) :
    DifferentiableAt ℝ (fun θ ↦ ∫ y, g θ y *
      (Real.exp (-β * V θ y) / ∫ z, Real.exp (-β * V θ z) ∂volume) ∂volume) θ₀ := by
  let Z : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦ ∫ z, Real.exp (-β * V θ z) ∂volume
  have hθ₀ : θ₀ ∈ s := mem_of_mem_nhds hs
  have hZ_cont : ContinuousAt Z θ₀ :=
    (MeasureTheory.hasFDerivAt_gibbsPartition hs β h_V_meas h_V_int (h_V'_meas θ₀ hθ₀)
      h_boundV_int h_boundV h_V_diff).continuousAt
  rcases Metric.mem_nhds_iff.1 (Filter.inter_mem hs
    (h_g_meas.and (h_V_meas.and (hZ_cont.eventually (Ici_mem_nhds (half_lt_self hZ₀)))))) with
    ⟨r, hr_pos, hr⟩
  have hr_sub : Metric.ball θ₀ r ⊆ s := fun _ hθ ↦ (hr hθ).1
  have hZ_int_ball : ∀ θ ∈ Metric.ball θ₀ r, Integrable (fun z ↦ Real.exp (-β * V θ z)) volume :=
    fun θ hθ ↦ by
    have h_lip : ∀ᵐ z ∂volume, LipschitzOnWith (Real.nnabs (boundV z))
        (fun t ↦ Real.exp (-β * V t z)) (Metric.ball θ₀ r) := by
      filter_upwards [h_V_diff, h_boundV] with z hz_diff hz_bound
      refine (convex_ball θ₀ r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (fun t ht ↦ (((hz_diff t (hr_sub ht)).const_mul (-β)).exp).hasFDerivWithinAt) fun t ht ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs, smul_smul, mul_comm]
      exact (hz_bound t (hr_sub ht)).trans (le_abs_self _)
    refine (h_V_int.norm.add (h_boundV_int.norm.mul_const ‖θ - θ₀‖)).mono' (hr hθ).2.2.1 ?_
    filter_upwards [h_lip] with z hz
    calc ‖Real.exp (-β * V θ z)‖
        ≤ ‖Real.exp (-β * V θ₀ z)‖ + ‖Real.exp (-β * V θ z) - Real.exp (-β * V θ₀ z)‖ :=
          norm_le_insert' _ _
      _ ≤ ‖Real.exp (-β * V θ₀ z)‖ + ‖boundV z‖ * ‖θ - θ₀‖ := by
          gcongr; simpa [Real.norm_eq_abs] using hz.norm_sub_le hθ (Metric.mem_ball_self hr_pos)
  have hZ_diff : ∀ θ ∈ Metric.ball θ₀ r,
      HasFDerivAt Z (∫ y, (-β * Real.exp (-β * V θ y)) • V' θ y ∂volume) θ := fun θ hθ ↦
    MeasureTheory.hasFDerivAt_gibbsPartition (Metric.isOpen_ball.mem_nhds hθ) β
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hθ) fun _ ht ↦ (hr ht).2.2.1)
      (hZ_int_ball θ hθ) (h_V'_meas θ (hr_sub hθ)) h_boundV_int
      (h_boundV.mono fun _ hy t ht ↦ hy t (hr_sub ht))
        (h_V_diff.mono fun _ hy t ht ↦ hy t (hr_sub ht))
  let ρ : EuclideanSpace ℝ (Fin d) → StateSpace m → ℝ := fun θ y ↦ Real.exp (-β * V θ y) / Z θ
  let ρ' : EuclideanSpace ℝ (Fin d) → StateSpace m → StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    fun θ y ↦ (Z θ)⁻¹ • ((-β * Real.exp (-β * V θ y)) • V' θ y) -
      (Real.exp (-β * V θ y) / Z θ ^ 2) • ∫ z, (-β * Real.exp (-β * V θ z)) • V' θ z ∂volume
  have h_rho_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun y ↦ g θ y * ρ θ y) volume := by
    filter_upwards [h_g_meas] with θ hθ
    rw [show (fun y ↦ g θ y * ρ θ y) = fun y ↦ (Z θ)⁻¹ * (g θ y * Real.exp (-β * V θ y)) from
      funext fun y ↦ by simp [ρ, div_eq_mul_inv, mul_comm, mul_assoc]]
    exact hθ.const_mul _
  have h_rho_int : Integrable (fun y ↦ g θ₀ y * ρ θ₀ y) volume := by
    rw [show (fun y ↦ g θ₀ y * ρ θ₀ y) = fun y ↦ (Z θ₀)⁻¹ * (g θ₀ y * Real.exp (-β * V θ₀ y))
      from funext fun y ↦ by simp [ρ, div_eq_mul_inv, mul_comm, mul_assoc]]
    exact (h_boundG₀_int.mono' (hr (Metric.mem_ball_self hr_pos)).2.1
      (h_boundG₀.mono fun y hy ↦ by simpa [Real.norm_eq_abs] using hy θ₀ hθ₀)).const_mul _
  have h_deriv_eq (θ : EuclideanSpace ℝ (Fin d)) (y : StateSpace m) :
      g θ y • ρ' θ y + ρ θ y • g' θ y =
        (Z θ)⁻¹ • (g θ y • ((-β * Real.exp (-β * V θ y)) • V' θ y) +
          Real.exp (-β * V θ y) • g' θ y) -
        ((g θ y * Real.exp (-β * V θ y)) / Z θ ^ 2) • ∫ z,
          (-β * Real.exp (-β * V θ z)) • V' θ z ∂volume := by
    dsimp [ρ, ρ']; ext v; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring
  have h_deriv_meas : AEStronglyMeasurable (fun y ↦ g θ₀ y • ρ' θ₀ y +
    ρ θ₀ y • g' θ₀ y) volume := by
    rw [show (fun y ↦ g θ₀ y • ρ' θ₀ y + ρ θ₀ y • g' θ₀ y) =
      ((Z θ₀)⁻¹ • fun y ↦ g θ₀ y • ((-β * Real.exp (-β * V θ₀ y)) • V' θ₀ y) +
        Real.exp (-β * V θ₀ y) • g' θ₀ y) -
      (fun y ↦ ((g θ₀ y * Real.exp (-β * V θ₀ y)) / Z θ₀ ^ 2) •
        ∫ z, (-β * Real.exp (-β * V θ₀ z)) • V' θ₀ z ∂volume) from funext (h_deriv_eq θ₀)]
    have hg_div : AEStronglyMeasurable
        (fun y ↦ (g θ₀ y * Real.exp (-β * V θ₀ y)) / Z θ₀ ^ 2) volume := by
      simpa only [div_eq_mul_inv,
        mul_comm] using (hr (Metric.mem_ball_self hr_pos)).2.1.const_mul (Z θ₀ ^ 2)⁻¹
    exact (h_g_deriv_meas.const_smul (Z θ₀)⁻¹).sub (hg_div.smul_const _)
  let bound : StateSpace m → ℝ := fun y ↦
    (Z θ₀ / 2)⁻¹ * boundG₁ y + (boundG₀ y / (Z θ₀ / 2) ^ 2) * ∫ z, ‖boundV z‖ ∂volume
  have h_bound_int : Integrable bound volume :=
    (h_boundG₁_int.const_mul _).add ((h_boundG₀_int.div_const _).mul_const _)
  have h_bound : ∀ᵐ y ∂volume, ∀ θ ∈ Metric.ball θ₀ r, ‖g θ y • ρ' θ y + ρ θ y • g' θ y‖ ≤
    bound y := by
    have hZ'_le : ∀ θ ∈ Metric.ball θ₀ r,
        ‖∫ z, (-β * Real.exp (-β * V θ z)) • V' θ z ∂volume‖ ≤ ∫ z, ‖boundV z‖ ∂volume := fun θ hθ ↦
      (norm_integral_le_integral_norm _).trans (integral_mono_ae
        (h_boundV_int.mono' (h_V'_meas θ (hr_sub hθ))
          (h_boundV.mono fun _ hz ↦ hz θ (hr_sub hθ))).norm
        h_boundV_int.norm (h_boundV.mono fun _ hz ↦ (hz θ (hr_sub hθ)).trans (le_abs_self _)))
    filter_upwards [h_boundG₀, h_boundG₁] with y hy₀ hy₁ θ hθ
    have hZ_half : 0 < Z θ₀ / 2 := half_pos hZ₀
    have hZθ : 0 < Z θ := hZ_half.trans_le (hr hθ).2.2.2
    rw [h_deriv_eq θ y]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hZθ.le),
      Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (Z θ))]
    exact add_le_add
      (mul_le_mul (inv_anti₀ hZ_half (hr hθ).2.2.2) (hy₁ θ (hr_sub hθ)) (norm_nonneg _)
        (inv_nonneg.mpr hZ_half.le))
      (mul_le_mul (div_le_div₀ ((abs_nonneg _).trans (hy₀ θ (hr_sub hθ))) (hy₀ θ (hr_sub hθ))
        (sq_pos_of_pos hZ_half) (pow_le_pow_left₀ hZ_half.le (hr hθ).2.2.2 2))
        (hZ'_le θ hθ) (norm_nonneg _)
          (div_nonneg ((abs_nonneg _).trans (hy₀ θ (hr_sub hθ))) (sq_nonneg _)))
  have h_pair_diff : ∀ᵐ y ∂volume, ∀ θ ∈ Metric.ball θ₀ r,
      HasFDerivAt (fun t ↦ g t y) (g' θ y) θ ∧ HasFDerivAt (fun t ↦ ρ t y) (ρ' θ y) θ := by
    filter_upwards [h_g_diff, h_V_diff] with y hgy hVy θ hθ
    refine ⟨hgy θ (hr_sub hθ), ?_⟩
    have hZθ_ne : Z θ ≠ 0 := (half_pos hZ₀ |>.trans_le (hr hθ).2.2.2).ne'
    have h_num : HasFDerivAt (fun t ↦ Real.exp (-β * V t y))
      ((-β * Real.exp (-β * V θ y)) • V' θ y) θ := by
      have h1 := ((hVy θ (hr_sub hθ)).const_mul (-β)).exp
      rwa [smul_smul, mul_comm (Real.exp (-β * V θ y)) (-β)] at h1
    refine (h_num.mul ((hasDerivAt_inv hZθ_ne).comp_hasFDerivAt θ (hZ_diff θ hθ))).congr_fderiv ?_
    ext v; simp only [ρ', add_apply, sub_apply, smul_apply, smul_eq_mul, Function.comp_apply]; ring
  exact (MeasureTheory.hasFDerivAt_integral_mul_density (Metric.ball_mem_nhds θ₀ hr_pos)
    h_rho_meas h_rho_int h_deriv_meas h_bound_int h_bound h_pair_diff
    (ae_of_all volume fun y ↦ div_pos (Real.exp_pos _) hZ₀)).differentiableAt

/-- **Appendix B Gibbs–Boltzmann specialization** (`A_Appendix.tex`):
gradient of the reverse relative entropy rate for Gibbs–Boltzmann invariant density
`π̃_θ(y) = exp(-β V_θ(y)) / Z_θ`. -/
theorem gradient_reverseRelativeEntropyRate_gibbs {d m n : ℕ}
    {b : StateSpace m → StateSpace m} {bTilde : EuclideanSpace ℝ (Fin d) → StateSpace m →
      StateSpace m}
    {σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} {s : Set (EuclideanSpace ℝ (Fin d))} (hs : s ∈ 𝓝 θ₀)
    (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → StateSpace m → ℝ)
    {L : EuclideanSpace ℝ (Fin d) → StateSpace m → EuclideanSpace ℝ (Fin d) →L[ℝ] StateSpace m}
    {V' : EuclideanSpace ℝ (Fin d) → StateSpace m → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (h_g_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun y ↦
      (∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde θ y).ofLp) j ^ 2) * Real.exp (-β * V θ y)) volume)
    (h_g_deriv_meas : AEStronglyMeasurable (fun y ↦
      (∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde θ₀ y).ofLp) j ^ 2) •
        ((-β * Real.exp (-β * V θ₀ y)) • V' θ₀ y) +
      Real.exp (-β * V θ₀ y) • ((2 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin d))
        (WithLp.toLp 2 ((Matrix.of fun i k ↦ (L θ₀ y (EuclideanSpace.single k 1)).ofLp i)ᵀ *ᵥ
          ((diffusionCov σ y).pinv *ᵥ ((bTilde θ₀ y).ofLp - (b y).ofLp)))))) volume)
    {boundG₀ boundG₁ : StateSpace m → ℝ}
    (h_boundG₀_int : Integrable boundG₀ volume) (h_boundG₁_int : Integrable boundG₁ volume)
    (h_boundG₀ : ∀ᵐ y ∂volume, ∀ θ ∈ s,
      |(∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde θ y).ofLp) j ^ 2) * Real.exp (-β * V θ y)| ≤
        boundG₀ y)
    (h_boundG₁ : ∀ᵐ y ∂volume, ∀ θ ∈ s,
      ‖(∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde θ y).ofLp) j ^ 2) •
          ((-β * Real.exp (-β * V θ y)) • V' θ y) +
        Real.exp (-β * V θ y) • ((2 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin d))
          (WithLp.toLp 2 ((Matrix.of fun i k ↦ (L θ y (EuclideanSpace.single k 1)).ofLp i)ᵀ *ᵥ
            ((diffusionCov σ y).pinv *ᵥ ((bTilde θ y).ofLp - (b y).ofLp)))))‖ ≤ boundG₁ y)
    (h_b_diff : ∀ᵐ y ∂volume, ∀ θ ∈ s, HasFDerivAt (fun t ↦ bTilde t y) (L θ y) θ)
    (h_V_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun y ↦ Real.exp (-β * V θ y)) volume)
    (h_V_int : Integrable (fun y ↦ Real.exp (-β * V θ₀ y)) volume)
    (h_V'_meas : ∀ θ ∈ s,
      AEStronglyMeasurable (fun y ↦ (-β * Real.exp (-β * V θ y)) • V' θ y) volume)
    {boundV : StateSpace m → ℝ} (h_boundV_int : Integrable boundV volume)
    (h_boundV : ∀ᵐ y ∂volume, ∀ θ ∈ s, ‖(-β * Real.exp (-β * V θ y)) • V' θ y‖ ≤ boundV y)
    (h_V_diff : ∀ᵐ y ∂volume, ∀ θ ∈ s, HasFDerivAt (fun t ↦ V t y) (V' θ y) θ)
    (hZ₀ : 0 < ∫ y, Real.exp (-β * V θ₀ y) ∂volume) :
    gradient (fun θ ↦ (1 / 2 : ℝ) *
        ∫ y, (∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde θ y).ofLp) j ^ 2) *
          (Real.exp (-β * V θ y) / ∫ z, Real.exp (-β * V θ z) ∂volume) ∂volume) θ₀ =
      (1 / 2 : ℝ) • ∫ y, (Real.exp (-β * V θ₀ y) / ∫ z, Real.exp (-β * V θ₀ z) ∂volume) •
        (-(β * ∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde θ₀ y).ofLp) j ^ 2) •
          (gradient (fun t ↦ V t y) θ₀ -
            ∫ z, (Real.exp (-β * V θ₀ z) / ∫ w, Real.exp (-β * V θ₀ w) ∂volume) •
              gradient (fun t ↦ V t z) θ₀ ∂volume) +
          (2 : ℝ) • WithLp.toLp 2 ((driftJacobian bTilde θ₀ y)ᵀ *ᵥ
            ((diffusionCov σ y).pinv *ᵥ (bTilde θ₀ y - b y).ofLp))) ∂volume := by
  let g' : EuclideanSpace ℝ (Fin d) → StateSpace m → StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    fun θ y ↦ (2 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 ((Matrix.of fun i k ↦ (L θ y (EuclideanSpace.single k 1)).ofLp i)ᵀ *ᵥ
        ((diffusionCov σ y).pinv *ᵥ ((bTilde θ y).ofLp - (b y).ofLp))))
  have hg_diff : ∀ᵐ y ∂volume, ∀ θ ∈ s, HasFDerivAt (fun t ↦ pinvSqSub b bTilde σ t y) (g' θ y) θ :=
    h_b_diff.mono fun y hy θ hθ ↦ hasFDerivAt_pinvSqSub (hy θ hθ) b σ
  have h_gibbs := gibbsBoltzmann_scoreFunction_gradient (g := pinvSqSub b bTilde σ) (g' := g')
    hs β h_g_meas h_g_deriv_meas h_boundG₀_int h_boundG₁_int h_boundG₀ h_boundG₁ hg_diff
    h_V_meas h_V_int h_V'_meas h_boundV_int h_boundV h_V_diff hZ₀
  have h_diff_gibbs := differentiableAt_gibbs_expectation_aux (g := pinvSqSub b bTilde σ)
    (g' := g') hs β h_g_meas h_g_deriv_meas h_boundG₀_int h_boundG₁_int h_boundG₀ h_boundG₁
    hg_diff h_V_meas h_V_int h_V'_meas h_boundV_int h_boundV h_V_diff hZ₀
  have h_eq : (fun θ ↦ (1 / 2 : ℝ) *
      ∫ y, (∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde θ y).ofLp) j ^ 2) *
        (Real.exp (-β * V θ y) / ∫ z, Real.exp (-β * V θ z) ∂volume) ∂volume) =
      fun θ ↦ (1 / 2 : ℝ) * ∫ y, pinvSqSub b bTilde σ θ y *
        (Real.exp (-β * V θ y) / ∫ z, Real.exp (-β * V θ z) ∂volume) ∂volume := rfl
  rw [h_eq, gradient_half_integral_eq h_diff_gibbs, h_gibbs]
  congr 1
  refine integral_congr_ae (h_b_diff.mono fun y hy ↦ ?_)
  dsimp only
  rw [gradient_pinvSqSub b bTilde σ y (hy θ₀ (mem_of_mem_nhds hs)), sub_eq_neg_add, neg_smul]
  rfl

private lemma exp_sub_quad_mul_le {m q C : ℝ} (hq : q ≤ C) :
    Real.exp m ≤ Real.exp C * ((1 / 2 : ℝ) * Real.exp (2 * m - 2 * q) + 1 / 2) := by
  have h1 := two_mul_le_add_sq (Real.exp (m - q)) 1
  have h2 : Real.exp m = Real.exp q * Real.exp (m - q) := by rw [← Real.exp_add]; congr 1; ring
  have hsq1 : Real.exp (m - q) ^ 2 = Real.exp (2 * m - 2 * q) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hle_half : Real.exp (m - q) ≤ (1 / 2 : ℝ) * Real.exp (2 * m - 2 * q) + 1 / 2 := by
    linarith [show (1 : ℝ) ^ 2 = 1 from one_pow 2]
  calc Real.exp m = Real.exp q * Real.exp (m - q) := h2
    _ ≤ Real.exp C * Real.exp (m - q) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hq) (Real.exp_pos _).le
    _ ≤ Real.exp C * ((1 / 2 : ℝ) * Real.exp (2 * m - 2 * q) + 1 / 2) :=
        mul_le_mul_of_nonneg_left hle_half (Real.exp_pos _).le

private lemma memLp_multiLocalItoIntegral_of_quadVar_le
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {H : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, TauCeti.LocallyBrownianIntegrable ℱ P (H i))
    (T : ℝ≥0) {C : ℝ} (hQM : ∀ᵐ ω ∂P, multiItoQuadVar H T ω ≤ C) :
    MemLp (multiLocalItoIntegral hB H T) 2 P := by
  have hsm : StronglyMeasurable (multiLocalItoIntegral hB H T) :=
    ((hB.isStronglyPredictable_multiLocalItoIntegral H).stronglyAdapted T).mono (ℱ.le T)
  have hexp_pos := hB.integral_exp_multiLocalItoIntegral_sub_half_quadVar_le_one hc hH 2 T
  have hexp_neg := hB.integral_exp_multiLocalItoIntegral_sub_half_quadVar_le_one hc
    (fun i ↦ (hH i).const_mul (-1)) 2 T
  have hneg_M := (hB.multiLocalItoIntegral_const_mul_indist hc (-1) hH).ae_eq_eval T
  have hneg_Q : multiItoQuadVar (fun i t ω ↦ -1 * H i t ω) T = multiItoQuadVar H T := by
    ext ω; simp [multiItoQuadVar_apply]
  have h_pt : ∀ᵐ ω ∂P, (multiLocalItoIntegral hB H T ω) ^ 2 ≤
      2 * (Real.exp C * ((1 / 2 : ℝ) *
        Real.exp (2 * multiLocalItoIntegral hB H T ω - 2 ^ 2 / 2 * multiItoQuadVar H T ω) +
        (1 / 2 : ℝ) * Real.exp (2 * multiLocalItoIntegral hB (fun i t ω ↦ -1 * H i t ω) T ω -
          2 ^ 2 / 2 * multiItoQuadVar (fun i t ω ↦ -1 * H i t ω) T ω) + 1)) := by
    filter_upwards [hQM, hneg_M] with ω hq hnm
    have hpow := Real.pow_div_factorial_le_exp |multiLocalItoIntegral hB H T ω| (abs_nonneg _) 2
    rw [Nat.factorial_two, Nat.cast_ofNat, div_le_iff₀ two_pos, sq_abs] at hpow
    have h22 : (2 : ℝ) ^ 2 / 2 = 2 := by norm_num
    have h_plus : Real.exp (multiLocalItoIntegral hB H T ω) ≤ Real.exp C * ((1 / 2 : ℝ) *
        Real.exp (2 * multiLocalItoIntegral hB H T ω -
          2 ^ 2 / 2 * multiItoQuadVar H T ω) + 1 / 2) := by
      rw [h22]; exact exp_sub_quad_mul_le hq
    have h_minus : Real.exp (-multiLocalItoIntegral hB H T ω) ≤ Real.exp C * ((1 / 2 : ℝ) *
        Real.exp (2 * multiLocalItoIntegral hB (fun i t ω ↦ -1 * H i t ω) T ω -
          2 ^ 2 / 2 * multiItoQuadVar (fun i t ω ↦ -1 * H i t ω) T ω) + 1 / 2) := by
      rw [h22, hneg_Q, show (fun i t ω ↦ -1 * H i t ω) = fun i t ω ↦ (-1 : ℝ) * H i t ω from rfl,
        hnm, show (2 : ℝ) * (-1 * multiLocalItoIntegral hB H T ω) =
          2 * (-multiLocalItoIntegral hB H T ω) from by ring]
      exact exp_sub_quad_mul_le (m := -multiLocalItoIntegral hB H T ω) hq
    have hexp_le : Real.exp |multiLocalItoIntegral hB H T ω| ≤
        Real.exp (multiLocalItoIntegral hB H T ω) + Real.exp (-multiLocalItoIntegral hB H T ω) := by
      rcases abs_choice (multiLocalItoIntegral hB H T ω) with h | h
      · rw [h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [h]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    linarith
  have hsq : Integrable (fun ω ↦ (multiLocalItoIntegral hB H T ω) ^ 2) P :=
    ((((hexp_pos.1.const_mul (1 / 2 : ℝ)).add (hexp_neg.1.const_mul (1 / 2 : ℝ))).add
      (integrable_const 1)).const_mul (Real.exp C)).const_mul 2 |>.mono'
        (hsm.pow 2).aestronglyMeasurable
        (h_pt.mono fun ω hω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω)
  exact (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr hsq

/-- **Proposition 3.10** (eq. `eq:2momentgrad`, `03_GoalOrientedLearning.tex`,
`A_Appendix.tex`): gradient of the second moment of a finite-horizon path-space
observable in terms of the `d`-dimensional Jacobian martingale `jacobianMartingale`. -/
theorem gradient_secondMoment_observable {V Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {d m n : ℕ} {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ} {α : ℝ} (hEll : EllipticityCondition σ α)
    {Y : ℝ≥0 → Ω → StateSpace m} (eval : V →ₗ[ℝ] (StateSpace m → StateSpace m))
    (hEval_bd : ∀ v y, ‖eval v y‖ ≤ ‖v‖)
    {bTilde : EuclideanSpace ℝ (Fin d) → V} {θ₀ : EuclideanSpace ℝ (Fin d)}
    {Db : EuclideanSpace ℝ (Fin d) →L[ℝ] V} (hb_diff : HasFDerivAt bTilde Db θ₀) (T : ℝ≥0)
    (hloc : ∀ v j, TauCeti.LocallyBrownianIntegrable ℱ P (girsanovIntegrand σ (eval v) Y j))
    {φ : Ω → ℝ} (hφ : MemLp (fun ω ↦ φ ω ^ 2) 2 P) :
    let secondMoment := fun θ : EuclideanSpace ℝ (Fin d) ↦
      ∫ ω, φ ω ^ 2 * indepStochasticExp hB
        (girsanovIntegrand σ (eval (bTilde θ - bTilde θ₀)) Y) T ω ∂P
    (∀ i : Fin d, (gradient secondMoment θ₀).ofLp i =
        (∫ ω, (φ ω ^ 2) •
          jacobianMartingale hB σ (fun θ y ↦ eval (bTilde θ) y) θ₀ Y T ω ∂P).ofLp i) ∧
    gradient secondMoment θ₀ =
      ∫ ω, (φ ω ^ 2) • jacobianMartingale hB σ (fun θ y ↦ eval (bTilde θ) y) θ₀ Y T ω ∂P := by
  intro secondMoment
  let τ : Ω → ℝ≥0 := fun _ ↦ T
  have hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℝ≥0)) := isStoppingTime_const ℱ T
  have hτ_exp : ∃ lam₀ > 0, Integrable (fun ω ↦ Real.exp (lam₀ * (τ ω : ℝ))) P :=
    ⟨1, zero_lt_one, by simpa only [τ] using integrable_const (Real.exp (1 * (T : ℝ)))⟩
  have hcoord (i : Fin d) : (gradient secondMoment θ₀).ofLp i =
      ∫ ω, φ ω ^ 2 * girsanovMartingale hB σ (eval (Db (EuclideanSpace.single i 1))) Y T ω ∂P :=
    (partialDeriv_pathObservable_eq_expectation_mul_martingale hB hc hEll eval hEval_bd hb_diff
      hτ hτ_exp hloc hφ i).2
  have hDb_fn (i : Fin d) :
      (fun y ↦ fderiv ℝ (fun θ ↦ eval (bTilde θ) y) θ₀ (EuclideanSpace.single i 1)) =
        eval (Db (EuclideanSpace.single i 1)) := by
    funext y
    let evy : V →ₗ[ℝ] StateSpace m :=
      { toFun := fun v ↦ eval v y, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
    have hevy : HasFDerivAt (fun θ ↦ eval (bTilde θ) y)
        ((evy.mkContinuous 1 fun v ↦ (one_mul ‖v‖).symm ▸ hEval_bd v y).comp Db) θ₀ :=
      (evy.mkContinuous 1 fun v ↦ (one_mul ‖v‖).symm ▸ hEval_bd v y).hasFDerivAt.comp θ₀ hb_diff
    exact congrArg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] StateSpace m ↦
      f (EuclideanSpace.single i 1)) hevy.fderiv
  have hM_int (i : Fin d) : Integrable (fun ω ↦ ((φ ω ^ 2) •
      jacobianMartingale hB σ (fun θ y ↦ eval (bTilde θ) y) θ₀ Y T ω).ofLp i) P := by
    have hL2 : MemLp (multiLocalItoIntegral hB
        (girsanovIntegrand σ (eval (Db (EuclideanSpace.single i 1))) Y) T) 2 P :=
      memLp_multiLocalItoIntegral_of_quadVar_le hB hc (hloc (Db (EuclideanSpace.single i 1))) T
        (.of_forall fun ω ↦ multiItoQuadVar_girsanovIntegrand_le hEll (hEval_bd _) Y T ω)
    refine (hφ.integrable_mul hL2).congr (.of_forall fun ω ↦ ?_)
    simp [smul_eq_mul, hDb_fn i]
  have heval_int (i : Fin d) : (gradient secondMoment θ₀).ofLp i = (∫ ω, (φ ω ^ 2) •
      jacobianMartingale hB σ (fun θ y ↦ eval (bTilde θ) y) θ₀ Y T ω ∂P).ofLp i := by
    rw [MeasureTheory.eval_integral_piLp hM_int i, hcoord i]
    exact integral_congr_ae (.of_forall fun ω ↦ by simp [smul_eq_mul, hDb_fn i])
  exact ⟨heval_int, by ext i; exact heval_int i⟩

/-- Bridge identity expressing the reverse relative entropy rate w.r.t. a Lebesgue density
`volume.withDensity (fun y ↦ ENNReal.ofReal (piTilde y))` as a density-weighted integral. -/
theorem relativeEntropyRate_withDensity_eq {m n : ℕ}
    (b bTilde : StateSpace m → StateSpace m) (σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ)
    {piTilde : StateSpace m → ℝ}
    (hpi_meas : AEStronglyMeasurable piTilde volume) (hpi_nn : ∀ᵐ y ∂volume, 0 ≤ piTilde y) :
    relativeEntropyRate b bTilde σ (volume.withDensity (fun y ↦ ENNReal.ofReal (piTilde y))) =
      (1 / 2 : ℝ) *
        ∫ y, (∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde y).ofLp) j ^ 2) * piTilde y ∂volume := by
  rw [relativeEntropyRate_def]
  have hwd : (∫ y, ∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde y).ofLp) j ^ 2
      ∂volume.withDensity fun y ↦ ENNReal.ofReal (piTilde y)) =
      ∫ y, (ENNReal.ofReal (piTilde y)).toReal •
        ∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde y).ofLp) j ^ 2 ∂volume :=
    integral_withDensity_eq_integral_toReal_smul₀
      (ENNReal.measurable_ofReal.comp_aemeasurable hpi_meas.aemeasurable)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
      (fun y ↦ ∑ j : Fin n, ((σ y).pinv *ᵥ (b y - bTilde y).ofLp) j ^ 2)
  rw [hwd]; congr 1
  exact integral_congr_ae (hpi_nn.mono fun y hy ↦ by dsimp only; rw [ENNReal.toReal_ofReal hy,
    smul_eq_mul, mul_comm])

private lemma gradient_goLoss_product {d : ℕ} (T Mφ : ℝ)
    {secondMoment rer : EuclideanSpace ℝ (Fin d) → ℝ} {θ₀ : EuclideanSpace ℝ (Fin d)}
    (h2 : DifferentiableAt ℝ secondMoment θ₀) (hH : DifferentiableAt ℝ rer θ₀) :
    gradient (fun θ ↦ T * ((Mφ + secondMoment θ) * rer θ)) θ₀ =
      T • (rer θ₀ • gradient secondMoment θ₀ + (Mφ + secondMoment θ₀) • gradient rer θ₀) := by
  have h1 := (hasFDerivAt_const_add_iff Mφ).mpr h2.hasGradientAt.hasFDerivAt
  have hprod : HasFDerivAt (fun θ ↦ (Mφ + secondMoment θ) * rer θ)
      (toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((Mφ + secondMoment θ₀) • gradient rer θ₀ + rer θ₀ • gradient secondMoment θ₀)) θ₀ := by
    refine (h1.mul hH.hasGradientAt.hasFDerivAt).congr_fderiv ?_
    ext v; simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, add_comm]
  rw [(hprod.const_mul T).hasGradientAt.gradient, map_smul, LinearIsometryEquiv.symm_apply_apply,
    add_comm]

/-- **Proposition 3.10** (eq. `eq:golossf_grad`, `03_GoalOrientedLearning.tex:178-182`):
product-rule gradient of the forward goal-oriented loss `ℒ^GO(θ)`. -/
theorem gradient_forwardGOLoss {d m n : ℕ} (T Mφ : ℝ)
    {secondMoment : EuclideanSpace ℝ (Fin d) → ℝ} {b : StateSpace m → StateSpace m}
    {bTilde : EuclideanSpace ℝ (Fin d) → StateSpace m → StateSpace m}
    {σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ} {piMeas : Measure (StateSpace m)}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (h2 : DifferentiableAt ℝ secondMoment θ₀)
    (hH : DifferentiableAt ℝ (fun θ ↦ relativeEntropyRate b (bTilde θ) σ piMeas) θ₀) :
    gradient (forwardGOLoss T Mφ secondMoment b bTilde σ piMeas) θ₀ =
      T • (relativeEntropyRate b (bTilde θ₀) σ piMeas • gradient secondMoment θ₀ +
        (Mφ + secondMoment θ₀) • gradient (fun θ ↦ relativeEntropyRate b (bTilde θ) σ piMeas) θ₀)
          := by
  have h_eq : forwardGOLoss T Mφ secondMoment b bTilde σ piMeas =
      fun θ ↦ T * ((Mφ + secondMoment θ) * relativeEntropyRate b (bTilde θ) σ piMeas) := by
    ext θ; rw [forwardGOLoss_eq_mul_relativeEntropyRate, mul_assoc]
  rw [h_eq]; exact gradient_goLoss_product T Mφ h2 hH

/-- **Proposition 3.10** (eq. `eq:golossr_grad`, `03_GoalOrientedLearning.tex:188-192`):
product-rule gradient of the reverse goal-oriented loss `ℒ←^GO(θ)`. -/
theorem gradient_reverseGOLoss {d m n : ℕ} (T Mφ : ℝ)
    {secondMoment : EuclideanSpace ℝ (Fin d) → ℝ} {b : StateSpace m → StateSpace m}
    {bTilde : EuclideanSpace ℝ (Fin d) → StateSpace m → StateSpace m}
    {σ : StateSpace m → Matrix (Fin m) (Fin n) ℝ}
    {piTilde : EuclideanSpace ℝ (Fin d) → Measure (StateSpace m)}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (h2 : DifferentiableAt ℝ secondMoment θ₀)
    (hH : DifferentiableAt ℝ (fun θ ↦ relativeEntropyRate b (bTilde θ) σ (piTilde θ)) θ₀) :
    gradient (reverseGOLoss T Mφ secondMoment b bTilde σ piTilde) θ₀ =
      T • (relativeEntropyRate b (bTilde θ₀) σ (piTilde θ₀) • gradient secondMoment θ₀ +
        (Mφ + secondMoment θ₀) •
          gradient (fun θ ↦ relativeEntropyRate b (bTilde θ) σ (piTilde θ)) θ₀) := by
  have h_eq : reverseGOLoss T Mφ secondMoment b bTilde σ piTilde =
      fun θ ↦ T * ((Mφ + secondMoment θ) * relativeEntropyRate b (bTilde θ) σ (piTilde θ)) := by
    ext θ; rw [reverseGOLoss_eq_mul_relativeEntropyRate, mul_assoc]
  rw [h_eq]; exact gradient_goLoss_product T Mφ h2 hH

/-! ### Section 3.3 / Appendix A.3: Non-Degenerate Canonical Witness -/

private noncomputable def witnessEval : ℝ →ₗ[ℝ] (StateSpace 1 → StateSpace 1) where
  toFun v _ := WithLp.toLp 2 (fun _ : Fin 1 ↦ v)
  map_add' _ _ := by ext _ _; simp
  map_smul' _ _ := by ext _ _; simp

private noncomputable def witnessSigma : StateSpace 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1

private noncomputable def witnessY : ℝ≥0 → MultiWienerSpace (Fin 1) → StateSpace 1 :=
  fun t ω ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ multiWienerCoord 0 t ω)

private noncomputable def witnessPiMeas : Measure (StateSpace 1) :=
  Measure.map (fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) (gaussianReal 0 1)

private noncomputable def witnessPiTilde : EuclideanSpace ℝ (Fin 1) → Measure (StateSpace 1) :=
  fun θ ↦ Measure.map (fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) (gaussianReal (θ 0) 1)

private noncomputable def witnessTheta0 : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

private lemma witness_hEll : EllipticityCondition witnessSigma 1 :=
  (ellipticityCondition_iff witnessSigma 1).mpr ⟨zero_lt_one, fun _ z ↦
    ⟨by simp [witnessSigma, dotProduct, mul_self_nonneg], by rw [EuclideanSpace.norm_sq_eq]; simp
      [witnessSigma, dotProduct, Real.norm_eq_abs, sq]⟩⟩

private lemma witness_hEval_bd (v : ℝ) (y : StateSpace 1) : ‖witnessEval v y‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  simp [witnessEval, Real.norm_eq_abs, sq_abs]

private lemma witness_hloc (v : ℝ) (j : Fin 1) :
    TauCeti.LocallyBrownianIntegrable (multiWienerFiltration (Fin 1)) (multiWienerMeasure (Fin 1))
      (girsanovIntegrand witnessSigma (witnessEval v) witnessY j) := by
  rw [show girsanovIntegrand witnessSigma (witnessEval v) witnessY j =
    fun _ _ ↦ v from by ext _ _; simp [girsanovIntegrand_apply, witnessSigma, witnessEval]]
  exact ((TauCeti.brownianIntegrable_const_iff (P := multiWienerMeasure (Fin 1))).mpr
    ⟨stronglyMeasurable_const, memLp_const v⟩).locallyBrownianIntegrable

private noncomputable def witnessSecondMoment : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦
  ∫ ω, multiWienerCoord (0 : Fin 1) 1 ω ^ 2 *
    indepStochasticExp isFilteredIndepPreBrownian_multiWienerCoord
      (girsanovIntegrand witnessSigma (witnessEval (θ 0 - 1)) witnessY) 1 ω
    ∂multiWienerMeasure (Fin 1)

private lemma witness_L :
    ∃ L : ℝ →L[ℝ] ℝ,
      (∀ v, L v = ∫ ω, multiWienerCoord (0 : Fin 1) 1 ω *
        girsanovMartingale isFilteredIndepPreBrownian_multiWienerCoord
          witnessSigma (witnessEval v) witnessY 1 ω ∂multiWienerMeasure (Fin 1)) ∧
      HasFDerivAt
        (fun v : ℝ ↦ ∫ ω, multiWienerCoord (0 : Fin 1) 1 ω *
          indepStochasticExp isFilteredIndepPreBrownian_multiWienerCoord
            (girsanovIntegrand witnessSigma (witnessEval v) witnessY) 1 ω
            ∂multiWienerMeasure (Fin 1)) L 0 ∧
      L 1 = 1 ∧
      (gradient (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ∫ ω, multiWienerCoord (0 : Fin 1) 1 ω *
        indepStochasticExp isFilteredIndepPreBrownian_multiWienerCoord
          (girsanovIntegrand witnessSigma (witnessEval (θ 0 - 1)) witnessY) 1 ω
          ∂multiWienerMeasure (Fin 1)) witnessTheta0).ofLp 0 = 1 := by
  have hc : ∀ j : Fin 1, ∀ᵐ ω ∂multiWienerMeasure (Fin 1),
      Continuous (fun t ↦ multiWienerCoord j t ω) :=
    fun j ↦ .of_forall (continuous_multiWienerCoord j)
  have hτ : IsStoppingTime (multiWienerFiltration (Fin 1))
      (fun (_ : MultiWienerSpace (Fin 1)) ↦ ((1 : ℝ≥0) : WithTop ℝ≥0)) :=
    isStoppingTime_const (multiWienerFiltration (Fin 1)) 1
  have hτ_exp : ∃ lam₀ > 0, Integrable (fun (_ : MultiWienerSpace (Fin 1)) ↦
      Real.exp (lam₀ * ((1 : ℝ≥0) : ℝ))) (multiWienerMeasure (Fin 1)) :=
    ⟨1, zero_lt_one, integrable_const _⟩
  have hlaw : HasLaw (fun ω : MultiWienerSpace (Fin 1) ↦ multiWienerCoord 0 1 ω)
      (gaussianReal 0 1) (multiWienerMeasure (Fin 1)) :=
    (isFilteredIndepPreBrownian_multiWienerCoord.coord_isFilteredPreBrownianReal 0).hasLaw_eval 1
  have hφ : MemLp (fun ω : MultiWienerSpace (Fin 1) ↦ multiWienerCoord 0 1 ω) 2
      (multiWienerMeasure (Fin 1)) := hlaw.memLp (memLp_id_gaussianReal 2)
  obtain ⟨L, hL_apply, hL_deriv⟩ :=
    hasFDerivAt_pathObservable_drift isFilteredIndepPreBrownian_multiWienerCoord hc
      witness_hEll witnessEval witness_hEval_bd hτ hτ_exp witness_hloc hφ
  have hL1 : L 1 = 1 := by
    rw [hL_apply 1]
    have hM1 : girsanovMartingale isFilteredIndepPreBrownian_multiWienerCoord
        witnessSigma (witnessEval 1) witnessY 1 =ᵐ[multiWienerMeasure (Fin 1)]
        fun ω ↦ multiWienerCoord 0 1 ω := by
      filter_upwards
        [((isFilteredIndepPreBrownian_multiWienerCoord.coord_isFilteredPreBrownianReal
          0).localItoIntegral_one_indist (hc 0)).ae_eq_eval 1] with ω hω
      rw [girsanovMartingale_apply, multiLocalItoIntegral_apply, Fin.sum_univ_one,
        show girsanovIntegrand witnessSigma (witnessEval 1) witnessY = fun _ _ _ ↦ (1 : ℝ) from by
          ext _ _ _; simp [girsanovIntegrand_apply, witnessSigma, witnessEval]]
      exact hω
    have hae : (fun ω ↦ multiWienerCoord 0 1 ω *
        girsanovMartingale isFilteredIndepPreBrownian_multiWienerCoord
          witnessSigma (witnessEval 1) witnessY 1 ω) =ᵐ[multiWienerMeasure (Fin 1)]
        fun ω ↦ multiWienerCoord 0 1 ω ^ 2 :=
      hM1.mono fun ω hω ↦ by dsimp only; rw [hω, sq]
    rw [integral_congr_ae hae,
      ← integral_map hlaw.aemeasurable (continuous_pow 2).measurable.aestronglyMeasurable,
        hlaw.map_eq]
    have hvar := variance_eq_integral (μ := gaussianReal 0 1) (X := id) aemeasurable_id
    simp only [variance_id_gaussianReal, id_eq, integral_id_gaussianReal, sub_zero] at hvar
    simpa using hvar.symm
  have hb_diff : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) witnessTheta0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hpd := (partialDeriv_pathObservable_eq_expectation_mul_martingale
    isFilteredIndepPreBrownian_multiWienerCoord hc witness_hEll witnessEval witness_hEval_bd
    hb_diff hτ hτ_exp witness_hloc hφ 0).2
  have hDb0 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
      (EuclideanSpace.single 0 1) = 1 := by simp
  have hθ0_eval : witnessTheta0 0 = 1 := rfl
  refine ⟨L, hL_apply, hL_deriv, hL1, ?_⟩
  simpa only [hDb0, hθ0_eval] using hpd.trans (hL_apply 1 ▸ hL1)

private lemma witness_secondMoment_diff : DifferentiableAt ℝ witnessSecondMoment witnessTheta0 := by
  have hc : ∀ j : Fin 1, ∀ᵐ ω ∂multiWienerMeasure (Fin 1),
      Continuous (fun t ↦ multiWienerCoord j t ω) :=
    fun j ↦ .of_forall (continuous_multiWienerCoord j)
  have hτ : IsStoppingTime (multiWienerFiltration (Fin 1))
      (fun (_ : MultiWienerSpace (Fin 1)) ↦ ((1 : ℝ≥0) : WithTop ℝ≥0)) :=
    isStoppingTime_const (multiWienerFiltration (Fin 1)) 1
  have hτ_exp : ∃ lam₀ > 0, Integrable (fun (_ : MultiWienerSpace (Fin 1)) ↦
      Real.exp (lam₀ * ((1 : ℝ≥0) : ℝ))) (multiWienerMeasure (Fin 1)) :=
    ⟨1, zero_lt_one, integrable_const _⟩
  have hlaw : HasLaw (fun ω : MultiWienerSpace (Fin 1) ↦ multiWienerCoord 0 1 ω)
      (gaussianReal 0 1) (multiWienerMeasure (Fin 1)) :=
    (isFilteredIndepPreBrownian_multiWienerCoord.coord_isFilteredPreBrownianReal 0).hasLaw_eval 1
  have hφ2 : MemLp (fun ω : MultiWienerSpace (Fin 1) ↦ multiWienerCoord 0 1 ω ^ 2) 2
      (multiWienerMeasure (Fin 1)) := by
    refine (memLp_two_iff_integrable_sq ((continuous_pow 2).comp_aestronglyMeasurable
      hlaw.aemeasurable.aestronglyMeasurable)).mpr ?_
    have h4 : Integrable (fun ω : MultiWienerSpace (Fin 1) ↦
        ‖multiWienerCoord 0 1 ω‖ ^ (4 : ℝ≥0∞).toReal) (multiWienerMeasure (Fin 1)) :=
      (hlaw.memLp (memLp_id_gaussianReal 4)).integrable_norm_rpow (by norm_num) (by norm_num)
    refine h4.congr (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
      show |multiWienerCoord 0 1 ω| ^ 4 = (multiWienerCoord 0 1 ω ^ 2) ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]]
  have hb_diff : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) witnessTheta0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
  have hθ0_eval : witnessTheta0 0 = 1 := rfl
  obtain ⟨_, _, h2_deriv⟩ := hasFDerivAt_pathObservable_param
    isFilteredIndepPreBrownian_multiWienerCoord hc witness_hEll witnessEval witness_hEval_bd
    hb_diff hτ hτ_exp witness_hloc hφ2
  have h2 := h2_deriv.differentiableAt
  rw [hθ0_eval] at h2
  exact h2

private lemma witness_rer_eq (μ : Measure (StateSpace 1)) [IsProbabilityMeasure μ]
    (θ : EuclideanSpace ℝ (Fin 1)) :
    relativeEntropyRate (fun _ ↦ 0) (fun y ↦ witnessEval (θ 0) y) witnessSigma μ =
      (1 / 2 : ℝ) * (EuclideanSpace.proj 0 θ) ^ 2 := by
  rw [relativeEntropyRate_def, show (fun y : StateSpace 1 ↦ ∑ j : Fin 1,
    ((witnessSigma y).pinv *ᵥ ((0 : StateSpace 1) - witnessEval (θ 0) y).ofLp) j ^ 2) =
      fun _ ↦ (EuclideanSpace.proj 0 θ) ^ 2 from by ext y; simp [witnessSigma, witnessEval],
    integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma witness_rer_grad_ne_zero :
    gradient (fun θ : EuclideanSpace ℝ (Fin 1) ↦
      relativeEntropyRate (fun _ ↦ 0) (fun y ↦ witnessEval (θ 0) y)
        witnessSigma witnessPiMeas) witnessTheta0 ≠ 0 := by
  have hpiM : IsProbabilityMeasure witnessPiMeas := by rw [witnessPiMeas]; infer_instance
  have hgrad : HasGradientAt (fun θ : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 2 : ℝ) * (EuclideanSpace.proj 0 θ) ^ 2)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) witnessTheta0 := by
    have hfd : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) * (EuclideanSpace.proj 0 θ) ^ 2)
        (toDual ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
        witnessTheta0 := by
      refine ((((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
        (x := witnessTheta0)).pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      have hDb1 : (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) witnessTheta0 = 1 :=
        by simp [witnessTheta0]
      ext v
      simp only [hDb1, Nat.reduceSub, pow_one, smul_apply, smul_eq_mul, toDual_apply_apply,
        EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul,
          EuclideanSpace.proj]
      norm_num; ring
    have hgrad' := hfd.hasGradientAt
    rwa [LinearIsometryEquiv.symm_apply_apply] at hgrad'
  rw [funext (witness_rer_eq witnessPiMeas), hgrad.gradient]
  intro hzero; simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hzero

/-- Unconditional non-degenerate witness verifying the joint hypotheses and conclusions of
`hasFDerivAt_pathObservable_drift`, `partialDeriv_pathObservable_eq_expectation_mul_martingale`,
`gradient_forwardGOLoss`, and `gradient_reverseGOLoss` on a 1D linear drift family over
`multiWienerMeasure (Fin 1)`. -/
theorem exists_goalOriented_gradient_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 1 → ℝ≥0 → Ω → ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
      (σ : StateSpace 1 → Matrix (Fin 1) (Fin 1) ℝ) (eval : ℝ →ₗ[ℝ] (StateSpace 1 → StateSpace 1))
      (b : StateSpace 1 → StateSpace 1) (bTilde : EuclideanSpace ℝ (Fin 1) → ℝ)
      (piMeas : Measure (StateSpace 1)) (piTilde : EuclideanSpace ℝ (Fin 1) →
        Measure (StateSpace 1))
      (Y : ℝ≥0 → Ω → StateSpace 1) (φ : Ω → ℝ) (θ₀ : EuclideanSpace ℝ (Fin 1))
      (L : ℝ →L[ℝ] ℝ) (secondMoment : EuclideanSpace ℝ (Fin 1) → ℝ),
      Nontrivial Ω ∧ EllipticityCondition σ 1 ∧ IsProbabilityMeasure piMeas ∧
      (∀ θ, IsProbabilityMeasure (piTilde θ)) ∧
      (∀ v, L v = ∫ ω, φ ω * girsanovMartingale hB σ (eval v) Y 1 ω ∂P) ∧
      HasFDerivAt
        (fun v : ℝ ↦ ∫ ω, φ ω * indepStochasticExp hB (girsanovIntegrand σ (eval v) Y) 1 ω ∂P) L 0 ∧
      L 1 = 1 ∧
      (gradient (fun θ ↦ ∫ ω, φ ω * indepStochasticExp hB
        (girsanovIntegrand σ (eval (bTilde θ - bTilde θ₀)) Y) 1 ω ∂P) θ₀).ofLp 0 = 1 ∧
      gradient (forwardGOLoss 1 1 secondMoment b (fun θ y ↦ eval (bTilde θ) y) σ piMeas) θ₀ =
        (1 : ℝ) • (relativeEntropyRate b (fun y ↦ eval (bTilde θ₀) y) σ piMeas •
            gradient secondMoment θ₀ +
          (1 + secondMoment θ₀) • gradient (fun θ ↦
            relativeEntropyRate b (fun y ↦ eval (bTilde θ) y) σ piMeas) θ₀) ∧
      gradient (reverseGOLoss 1 1 secondMoment b (fun θ y ↦ eval (bTilde θ) y) σ piTilde) θ₀ =
        (1 : ℝ) • (relativeEntropyRate b (fun y ↦ eval (bTilde θ₀) y) σ (piTilde θ₀) •
            gradient secondMoment θ₀ +
          (1 + secondMoment θ₀) • gradient (fun θ ↦
            relativeEntropyRate b (fun y ↦ eval (bTilde θ) y) σ (piTilde θ)) θ₀) ∧
      gradient (fun θ ↦ relativeEntropyRate b (fun y ↦ eval (bTilde θ) y) σ piMeas) θ₀ ≠ 0 := by
  obtain ⟨L, hL_apply, hL_deriv, hL1, hcoord⟩ := witness_L
  have hpiM : IsProbabilityMeasure witnessPiMeas := by rw [witnessPiMeas]; infer_instance
  have hpiT : ∀ θ, IsProbabilityMeasure (witnessPiTilde θ) := fun θ ↦ by
    rw [witnessPiTilde]; infer_instance
  have hrer_f_diff : DifferentiableAt ℝ (fun θ : EuclideanSpace ℝ (Fin 1) ↦
      relativeEntropyRate (fun _ ↦ 0) (fun y ↦ witnessEval (θ 0) y)
        witnessSigma witnessPiMeas) witnessTheta0 :=
    (funext (witness_rer_eq witnessPiMeas)) ▸
      (((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).differentiableAt.pow 2).const_mul
        (1 / 2 : ℝ))
  have hrer_r_diff : DifferentiableAt ℝ (fun θ : EuclideanSpace ℝ (Fin 1) ↦
      relativeEntropyRate (fun _ ↦ 0) (fun y ↦ witnessEval (θ 0) y)
        witnessSigma (witnessPiTilde θ)) witnessTheta0 :=
    (funext fun θ ↦ witness_rer_eq (witnessPiTilde θ) θ) ▸
      (((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).differentiableAt.pow 2).const_mul
        (1 / 2 : ℝ))
  have hθ0 : (witnessTheta0 : EuclideanSpace ℝ (Fin 1)) 0 = 1 := rfl
  refine ⟨_, _, _, inferInstance, _, _, isFilteredIndepPreBrownian_multiWienerCoord, witnessSigma,
    witnessEval, fun _ ↦ 0, fun θ ↦ θ 0, witnessPiMeas, witnessPiTilde, witnessY,
    fun ω ↦ multiWienerCoord 0 1 ω, witnessTheta0, L, witnessSecondMoment,
    inferInstance, witness_hEll, hpiM, hpiT, hL_apply, hL_deriv, hL1, ?_, ?_, ?_,
    witness_rer_grad_ne_zero⟩
  · simpa only [hθ0] using hcoord
  · simpa only [hθ0] using gradient_forwardGOLoss 1 1 witness_secondMoment_diff hrer_f_diff
  · simpa only [hθ0] using gradient_reverseGOLoss 1 1 witness_secondMoment_diff hrer_r_diff

end Papers.arxiv_2603_20467

