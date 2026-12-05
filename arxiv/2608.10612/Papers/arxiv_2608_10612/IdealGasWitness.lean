module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.IdealGasLiouville

/-!
# Monatomic Ideal-Gas (`Φ = 0`, `γ = 5 / 3`) Local-Equilibrium Witness

Genuine non-vacuous `PhaseConfig` (`PointConfig (Space3 × Space3)`) realization of
`IsLocalEquilibrium` and Theorem 1.1 (`localEquilibrium_weak_euler`,
`localEquilibrium_strong_euler`, `theorem_1_1_euler_closure`) for the free ideal gas (`Φ = 0`,
Poisson–Maxwellian Gibbs equilibrium measure `idealGasGibbsMeasure`, and free-streaming dynamics
`idealGasFreeFlow`).

## Main declarations

* `Papers.«arxiv-2608.10612».idealGas_isLocalEquilibrium`:
  verification of `IsLocalEquilibrium` for constant states `(ρ₀, u₀, e₀) ∈ idealGasDomain`.
* `Papers.«arxiv-2608.10612».idealGas_localEquilibrium_euler_witness`:
  concrete non-vacuous witness instantiating `theorem_1_1_euler_closure` at `(1, 0, 3 / 2)`.

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`, Section 1.2, lines 237–378).
-/

public section

noncomputable section

open Bornology CompressibleEuler Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

private def idealGasFreeFlowEquiv' (τ : ℝ) : PhaseConfig ≃ᵐ PhaseConfig where
  toFun := idealGasFreeFlow τ
  invFun := idealGasFreeFlow (-τ)
  left_inv ω := by rw [← idealGasFreeFlow_add, add_neg_cancel, idealGasFreeFlow_zero]
  right_inv ω := by rw [← idealGasFreeFlow_add, neg_add_cancel, idealGasFreeFlow_zero]
  measurable_toFun := measurable_idealGasFreeFlow τ
  measurable_invFun := measurable_idealGasFreeFlow (-τ)

private def phaseConfigShiftEquiv' (y : Space3) : PhaseConfig ≃ᵐ PhaseConfig where
  toFun := phaseConfigShift y
  invFun := phaseConfigShift (-y)
  left_inv ω := by rw [← phaseConfigShift_add, add_neg_cancel, phaseConfigShift_zero]
  right_inv ω := by rw [← phaseConfigShift_add, neg_add_cancel, phaseConfigShift_zero]
  measurable_toFun := measurable_phaseConfigShift y
  measurable_invFun := measurable_phaseConfigShift (-y)

/-- Every constant thermodynamic state `(ρ₀, u₀, e₀) ∈ idealGasDomain` yields a genuine stationary
`PhaseConfig` local-equilibrium realization (`IsLocalEquilibrium`). -/
theorem idealGas_isLocalEquilibrium {ρ₀ : ℝ} {u₀ : Space3} {e₀ : ℝ}
    (hΩ : idealGasDomain (ρ₀, u₀, e₀)) :
    IsLocalEquilibrium (fun _ ↦ idealGasGibbsMeasure ρ₀ u₀ e₀) (fun _ ↦ idealGasFreeFlow)
      (fun _ ↦ phaseConfigLiouville (fun _ ↦ 0)) (fun _ ↦ phaseConfigShift) idealGasGibbsMeasure
      IsSmoothLocalObservable ballParticleCount ballKineticEnergy
      (fun _ _ ↦ ρ₀) (fun _ _ ↦ u₀) (fun _ _ ↦ e₀) := by
  have hρ : 0 < ρ₀ := ((idealGasDomain_iff _).mp hΩ).1
  have hA : 0 < idealGasTempInv ρ₀ u₀ e₀ := idealGasTempInv_pos hΩ
  let A := idealGasTempInv ρ₀ u₀ e₀
  let P := idealGasGibbsMeasure ρ₀ u₀ e₀
  have hP_eq : P = poissonConfigMeasure ρ₀.toNNReal (idealGasRefMeasure A u₀) :=
    idealGasGibbsMeasure_def ρ₀ u₀ e₀
  rw [isLocalEquilibrium_iff]
  refine ⟨fun _ _ ↦ isProbabilityMeasure_idealGasGibbsMeasure _ _ _, ?_, continuousOn_const,
    ?_, ?_⟩
  · intro _ _ _ _ g hg τ _
    have hg_int : Integrable g P := by
      rw [hP_eq]; exact idealGas_isSmoothLocalObservable_integrable hA u₀ hρ.le hg
    have hLg_int : Integrable (phaseConfigLiouville (fun _ ↦ 0) g) P := by
      rw [hP_eq]; exact idealGas_phaseConfigLiouville_integrable hA u₀ hρ.le hg
    have hmpτ : MeasurePreserving (idealGasFreeFlowEquiv' τ) P P := by
      rw [hP_eq]; exact measurePreserving_idealGasFreeFlow hA u₀ ρ₀.toNNReal τ
    have hconst : (fun s : ℝ ↦ ∫ ω, g (idealGasFreeFlow s ω) ∂P) = fun _ ↦ ∫ ω, g ω ∂P :=
      funext fun s ↦ by
        rw [hP_eq]
        have hmp : MeasurePreserving (idealGasFreeFlowEquiv' s)
            (poissonConfigMeasure ρ₀.toNNReal (idealGasRefMeasure A u₀))
            (poissonConfigMeasure ρ₀.toNNReal (idealGasRefMeasure A u₀)) :=
          measurePreserving_idealGasFreeFlow hA u₀ ρ₀.toNNReal s
        exact hmp.integral_comp' g
    have hL0 : ∫ ω, phaseConfigLiouville (fun _ ↦ 0) g (idealGasFreeFlow τ ω) ∂P = 0 := by
      rw [hP_eq]
      have hmp : MeasurePreserving (idealGasFreeFlowEquiv' τ)
          (poissonConfigMeasure ρ₀.toNNReal (idealGasRefMeasure A u₀))
          (poissonConfigMeasure ρ₀.toNNReal (idealGasRefMeasure A u₀)) :=
        measurePreserving_idealGasFreeFlow hA u₀ ρ₀.toNNReal τ
      rw [show (fun ω ↦ phaseConfigLiouville (fun _ ↦ 0) g (idealGasFreeFlow τ ω)) =
          fun ω ↦ phaseConfigLiouville (fun _ ↦ 0) g (idealGasFreeFlowEquiv' τ ω) from rfl,
        hmp.integral_comp' (phaseConfigLiouville (fun _ ↦ 0) g)]
      exact idealGas_phaseConfigLiouville_integral_eq_zero hA u₀ hρ.le hg
    refine ⟨(hmpτ.integrable_comp_emb (idealGasFreeFlowEquiv' τ).measurableEmbedding).mpr hg_int,
      (hmpτ.integrable_comp_emb (idealGasFreeFlowEquiv' τ).measurableEmbedding).mpr hLg_int, ?_⟩
    rw [hconst, hL0, neg_zero]
    exact hasDerivAt_const τ _
  · intro t _ x g hg
    have hg_int : Integrable g P := by
      rw [hP_eq]; exact idealGas_isSmoothLocalObservable_integrable hA u₀ hρ.le hg
    have hconst : (fun ε : ℝ ↦
        ∫ ω, g (phaseConfigShift (ε⁻¹ • x) (idealGasFreeFlow (ε⁻¹ * t) ω)) ∂P) =
        fun _ ↦ ∫ ω, g ω ∂P := funext fun ε ↦ by
      rw [hP_eq]
      have hmp : MeasurePreserving
          ((idealGasFreeFlowEquiv' (ε⁻¹ * t)).trans (phaseConfigShiftEquiv' (ε⁻¹ • x)))
          (poissonConfigMeasure ρ₀.toNNReal (idealGasRefMeasure A u₀))
          (poissonConfigMeasure ρ₀.toNNReal (idealGasRefMeasure A u₀)) :=
        (measurePreserving_phaseConfigShift hA u₀ ρ₀.toNNReal (ε⁻¹ • x)).comp
          (measurePreserving_idealGasFreeFlow hA u₀ ρ₀.toNNReal (ε⁻¹ * t))
      exact hmp.integral_comp' g
    refine ⟨fun ε _ ↦ ?_, hg_int, ?_⟩
    · have hmp : MeasurePreserving
          ((idealGasFreeFlowEquiv' (ε⁻¹ * t)).trans (phaseConfigShiftEquiv' (ε⁻¹ • x))) P P := by
        rw [hP_eq]
        exact (measurePreserving_phaseConfigShift hA u₀ ρ₀.toNNReal (ε⁻¹ • x)).comp
          (measurePreserving_idealGasFreeFlow hA u₀ ρ₀.toNNReal (ε⁻¹ * t))
      exact (hmp.integrable_comp_emb ((idealGasFreeFlowEquiv' (ε⁻¹ * t)).trans
        (phaseConfigShiftEquiv' (ε⁻¹ • x))).measurableEmbedding).mpr hg_int
    · rw [hconst]
      exact tendsto_const_nhds
  · intro t _
    refine ⟨(∫⁻ ω : PhaseConfig,
        (ballParticleCount 0 ω ^ 2 + ballKineticEnergy 0 ω ^ 2) ∂P).toNNReal,
      fun ε _ z τ _ ↦ ?_⟩
    dsimp only [P, A]
    rw [idealGasGibbsMeasure_def]
    have hL2 := idealGas_L2_integrable hA u₀ hρ.le z τ
    rw [ENNReal.coe_toNNReal hL2.2.ne]
    simpa only [← latticePt3_def] using hL2.1.le

/-- Concrete non-vacuous `PhaseConfig` witness at `(ρ₀, u₀, e₀) = (1, 0, 3 / 2)` verifying
`idealGasDomain`, `IsGibbsPhaseMeasure`, `IsLocalEquilibrium`, and Theorem 1.1
(`localEquilibrium_weak_euler` and `theorem_1_1_euler_closure`) for `Φ = 0`. -/
theorem idealGas_localEquilibrium_euler_witness :
    let ρ : ℝ → Space3 → ℝ := fun _ _ ↦ (1 : ℝ)
    let u : ℝ → Space3 → Space3 := fun _ _ ↦ (0 : Space3)
    let e : ℝ → Space3 → ℝ := fun _ _ ↦ (3 / 2 : ℝ)
    let μ : ℝ → Measure PhaseConfig := fun _ ↦ idealGasGibbsMeasure 1 0 (3 / 2)
    let T : ℝ → ℝ → PhaseConfig → PhaseConfig := fun _ ↦ idealGasFreeFlow
    (idealGasDomain (1, 0, (3 / 2 : ℝ)) ∧
      idealGasPressure 1 0 (3 / 2 : ℝ) = 1 ∧
      idealGasTempInv 1 0 (3 / 2 : ℝ) = (1 / 2 : ℝ)) ∧
    IsLocalEquilibrium μ T (fun _ ↦ phaseConfigLiouville (fun _ ↦ 0)) (fun _ ↦ phaseConfigShift)
      idealGasGibbsMeasure IsSmoothLocalObservable ballParticleCount ballKineticEnergy ρ u e ∧
    (∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → ∀ {φ : Space3 → ℝ}, ContDiff ℝ 1 φ →
      HasCompactSupport φ →
      ((∫ x : Space3, φ x * ρ t₂ x) - ∫ x : Space3, φ x * ρ t₁ x =
        ∫ s in t₁..t₂, ∫ x : Space3, ∑ α : Fin 3,
          fderiv ℝ φ x (EuclideanSpace.single α 1) * (ρ s x * u s x α)) ∧
      (∀ β : Fin 3,
        (∫ x : Space3, φ x * (ρ t₂ x * u t₂ x β)) - ∫ x : Space3, φ x * (ρ t₁ x * u t₁ x β) =
          ∫ s in t₁..t₂, ∫ x : Space3, ∑ α : Fin 3,
            fderiv ℝ φ x (EuclideanSpace.single α 1) *
              (ρ s x * u s x α * u s x β +
                if α = β then idealGasPressure (ρ s x) (u s x) (e s x) else 0)) ∧
      ((∫ x : Space3, φ x * e t₂ x) - ∫ x : Space3, φ x * e t₁ x =
        ∫ s in t₁..t₂, ∫ x : Space3, ∑ α : Fin 3,
          fderiv ℝ φ x (EuclideanSpace.single α 1) *
            ((e s x + idealGasPressure (ρ s x) (u s x) (e s x)) * u s x α))) ∧
    (∀ {t : ℝ}, 0 < t → ∀ x : Space3,
      let ρt := deriv (fun (τ : ℝ) ↦ ρ τ x) t
      let gradRho := fun α ↦
        deriv (fun (r : ℝ) ↦ ρ t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)
      let uFn := fun α ↦ u t x α
      let ut := fun β ↦ deriv (fun (τ : ℝ) ↦ u τ x β) t
      let du := fun β α ↦
        deriv (fun (r : ℝ) ↦ u t (x + r • EuclideanSpace.single α (1 : ℝ)) β) (0 : ℝ)
      let gradP := fun α ↦ deriv (fun (r : ℝ) ↦ idealGasPressure
        (ρ t (x + r • EuclideanSpace.single α (1 : ℝ)))
        (u t (x + r • EuclideanSpace.single α (1 : ℝ)))
        (e t (x + r • EuclideanSpace.single α (1 : ℝ)))) (0 : ℝ)
      let E := fun s y ↦ e s y / ρ s y
      let Et := deriv (fun (τ : ℝ) ↦ E τ x) t
      let gradE := fun α ↦
        deriv (fun (r : ℝ) ↦ E t (x + r • EuclideanSpace.single α (1 : ℝ))) (0 : ℝ)
      let e_int := fun s y ↦ e s y - (1 / 2 : ℝ) * ρ s y * ‖u s y‖ ^ 2
      let e_int_t := deriv (fun (τ : ℝ) ↦ e_int τ x) t
      let e_int_flux := fun α ↦ deriv (fun (r : ℝ) ↦
        e_int t (x + r • EuclideanSpace.single α (1 : ℝ)) *
          u t (x + r • EuclideanSpace.single α (1 : ℝ)) α) (0 : ℝ)
      multiDMassResidual (ρ t x) ρt uFn gradRho du = 0 ∧
      (∀ β : Fin 3, multiDMomentumResidual (ρ t x) ρt uFn ut gradRho gradP du β = 0) ∧
      (∀ β : Fin 3, ut β + (∑ α : Fin 3, uFn α * du β α) + gradP β / ρ t x = 0) ∧
      multiDEnergyResidual (ρ t x) (E t x) (idealGasPressure (ρ t x) (u t x) (e t x))
        ρt Et uFn gradRho gradE gradP du = 0 ∧
      e_int_t + (∑ α : Fin 3, e_int_flux α) +
        idealGasPressure (ρ t x) (u t x) (e t x) * (∑ α : Fin 3, du α α) = 0) := by
  intro ρ u e μ T
  have hdom : idealGasDomain (1, 0, (3 / 2 : ℝ)) := by
    rw [idealGasDomain_iff]; norm_num
  have hP_val : idealGasPressure 1 0 (3 / 2 : ℝ) = 1 := by
    rw [idealGasPressure_def]; norm_num
  have hA_val : idealGasTempInv 1 0 (3 / 2 : ℝ) = (1 / 2 : ℝ) := by
    rw [idealGasTempInv_def]; norm_num
  have hLE := idealGas_isLocalEquilibrium hdom
  have hT_meas : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ τ ≥ 0, AEMeasurable (T ε τ) (μ ε) := fun _ _ τ _ ↦
    (measurable_idealGasFreeFlow τ).aemeasurable
  refine ⟨⟨hdom, hP_val, hA_val⟩, hLE, fun {t₁ t₂} ht₁ ht₁₂ {φ} hφ hφc ↦ ?_, fun ht x ↦ ?_⟩
  · dsimp only [ρ, u, e]
    exact localEquilibrium_weak_euler isFiniteRangeSmoothPotential_zero idealGas_isGibbsPhaseMeasure
      (fun _ _ _ ↦ hdom) hLE hT_meas ht₁ ht₁₂ hφ hφc
  · dsimp only [ρ, u, e]
    exact theorem_1_1_euler_closure isFiniteRangeSmoothPotential_zero idealGas_isGibbsPhaseMeasure
      (fun _ _ _ ↦ hdom) hLE hT_meas contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const ht x

end Papers.arxiv_2608_10612
