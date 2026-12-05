module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawit Kiros Redie, Reza Arablouei, Stefan
   Werner, "SA-PEF: Step-Ahead Partial Error Feedback for Efficient Federated Learning",
   arXiv:2601.20738 (v1), https://arxiv.org/abs/2601.20738. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20738.Descent

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Full-Participation Stationary-Point Convergence Guarantees for SA-PEF

Unrolled multi-round residual-energy bounds, the general decaying-stepsize convergence rate, the
sharp constant-stepsize stationary-point bound, hyperparameter monotonicity, and an intended-domain
joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` from `arXiv:2601.20738v1`.

## Main declarations

* `sum_linear_residual_recursion_le`, `sum_sapef_residual_energy_le`: unrolled finite-horizon sum
  of contracting residual energies across $R$ communication rounds.
* `weighted_grad_norm_sum_le`, `effectiveErrorTheta`, `absorbed_weighted_grad_norm_sum_le`,
  `weighted_grad_norm_sum_of_theta_le_half`, `stepWeightSum`, `stepWeightRatio`,
  `one_le_stepWeightRatio`, `avg_grad_norm_sq_decaying_stepsize_le`: weighted gradient-norm bound,
  error absorption under $\Theta \le 1/2$, and general decaying-stepsize convergence rate.
* `constTheta`, `stationary_point_bound_const_stepsize_le`,
  `stationary_point_bound_const_stepsize_eta_le_one`: constant-stepsize stationary-point bounds.
* `rhoFactor_mono_stepsize`, `rhoFactor_mono_delta`, `constTheta_mono_eta0`, `constTheta_mono_emax`,
  `constTheta_mono_rho_max`, `exists_intended_domain_const_stepsize_instance`: monotonicity and
  intended-domain joint non-vacuity on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

From `iclr2026_conference.tex` (`arXiv:2601.20738v1`):
* Appendix A.1.2 (lines 964–1039): `sum_sapef_residual_energy_le`,
  `weighted_grad_norm_sum_le`, `effectiveErrorTheta`, `absorbed_weighted_grad_norm_sum_le`,
  `avg_grad_norm_sq_decaying_stepsize_le`.
* Theorem 1 (lines 308–343) and Appendix A.1.3 (lines 1040–1060): `constTheta`,
  `stationary_point_bound_const_stepsize_le`, `stationary_point_bound_const_stepsize_eta_le_one`.
* Appendix A.3 (lines 1595–1601): `rhoFactor_mono_*`, `constTheta_mono_*`.

## Formalization notes

When Appendix A.1.3 (lines 1043–1058) and Theorem 1 (lines 324–342) specialize the
valid decaying-stepsize rate (lines 1025–1036) to $\eta_r \equiv \eta_0$, the displayed formula
places $(1 - 1/\delta)$ on the uncompressed drift terms $V_0, H_0$, multiplies $C_\sigma, C_\nu$ a
second time by $\eta_0^2 L^2 T$ and $\eta_0^2 L^2 T^2$, and drops $\eta$ in three drift terms.
`stationary_point_bound_const_stepsize_le` proves the exact specialization of lines 1025–1036; see
`README.md#formalization-notes`.
-/

public section
noncomputable section
open Filter Finset MeasureTheory Metric Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2601_20738

/-! ### Section 1: Multi-Round Unrolled Residual Energy Sum -/

section ResidualEnergySum

/-- Unrolled finite-horizon sum of a contracting nonnegative scalar sequence: if $E_r \ge 0$,
$0 \le \rho < 1$, $F_r \ge 0$ for $r < R$, and $E_{r+1} \le \rho E_r + F_r$ whenever $r + 1 < R$,
then $\sum_{r=0}^{R-1} E_r \le \frac{E_0}{1 - \rho} + \frac{1}{1 - \rho}\sum_{r=0}^{R-1} F_r$. -/
theorem sum_linear_residual_recursion_le {E F : ℕ → ℝ} {ρ : ℝ} {R : ℕ}
    (hE : ∀ r : ℕ, 0 ≤ E r) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hstep : ∀ r : ℕ, r + 1 < R → E (r + 1) ≤ ρ * E r + F r) (hF : ∀ r : ℕ, r < R → 0 ≤ F r) :
    ∑ r ∈ Finset.range R, E r ≤ E 0 / (1 - ρ) + (1 / (1 - ρ)) * ∑ r ∈ Finset.range R, F r := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  cases R with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    exact div_nonneg (hE 0) h1ρ.le
  | succ m =>
    have hsum_step : ∑ r ∈ Finset.range m, E (r + 1) ≤
        ρ * (∑ r ∈ Finset.range m, E r) + ∑ r ∈ Finset.range m, F r :=
      (Finset.sum_le_sum fun r hr ↦ hstep r (Nat.succ_lt_succ (Finset.mem_range.mp hr))).trans_eq
        (by rw [Finset.sum_add_distrib, ← Finset.mul_sum])
    have hE_mono : ∑ r ∈ Finset.range m, E r ≤ ∑ r ∈ Finset.range (m + 1), E r := by
      rw [Finset.sum_range_succ]; linarith [hE m]
    have hF_mono : ∑ r ∈ Finset.range m, F r ≤ ∑ r ∈ Finset.range (m + 1), F r := by
      rw [Finset.sum_range_succ]; linarith [hF m (Nat.lt_succ_self m)]
    have hshift : ∑ r ∈ Finset.range (m + 1), E r = E 0 + ∑ r ∈ Finset.range m, E (r + 1) := by
      rw [Finset.sum_range_succ', add_comm]
    have hlin : (1 - ρ) * (∑ r ∈ Finset.range (m + 1), E r) ≤
        E 0 + ∑ r ∈ Finset.range (m + 1), F r := by
      nlinarith [mul_le_mul_of_nonneg_left hE_mono hρ0]
    have hdiv : ∑ r ∈ Finset.range (m + 1), E r ≤
        (E 0 + ∑ r ∈ Finset.range (m + 1), F r) / (1 - ρ) := (le_div_iff₀ h1ρ).mpr (by linarith)
    exact hdiv.trans_eq (by ring)

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ}
  [mΩ : MeasurableSpace Ω] {ℱ : ℕ → Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Multi-round unrolled residual-energy sum for SA-PEF**: across $R$ rounds with $e_0^{(k)} = 0$,
$\delta \ge 1$, $\rho_{\max} < 1$, and $\rho_r(\delta, \alpha_r, \eta_r L T) \le \rho_{\max}$,
$\sum_{r=0}^{R-1} \int \bar{E}_r \, d\mu \le \frac{1 - 1/\delta}{1 - \rho_{\max}} \sum_{r=0}^{R-1}
\left(B_r^{(\nabla)} + B_r^{(\nu, \sigma)}\right)$. -/
theorem sum_sapef_residual_energy_le
    {L σ β ν δ ρ_max : ℝ} {T R : ℕ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E}
    {ξ : ℕ → Fin K → ℕ → Ω → E} {C : ℕ → Fin K → Ω → E → E} {α ηLoc : ℕ → ℝ} {η : ℝ} {w₀ : E}
    (hK : 0 < K) (hT : 1 ≤ T) (hδ : 1 ≤ δ) (hρ_max : ρ_max < 1)
    (hη0 : ∀ r ∈ Finset.range R, 0 ≤ ηLoc r)
    (hηLT : ∀ r ∈ Finset.range R, ηLoc r * L * (T : ℝ) ≤ 1 / 8)
    (hρ_le : ∀ r ∈ Finset.range R, rhoFactor δ (α r) (ηLoc r * L * (T : ℝ)) ≤ ρ_max)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hℱ : ∀ r : ℕ, (ℱ r) T ≤ (ℱ (r + 1)) 0)
    (hξ : ∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r)) (hHet : IsGradientDissimilar gradF β ν)
    (hC : ∀ r : ℕ, ∀ k : Fin K,
      IsRandomContractiveCompressor δ ((ℱ r) T) ((ℱ (r + 1)) 0) μ (C r k)) :
    ∑ r ∈ Finset.range R,
        (∫ ω, avgResidualEnergy (sapefResidual gradF ξ C α ηLoc η T w₀ r) ω ∂μ) ≤
      ((1 - 1 / δ) / (1 - ρ_max)) * ∑ r ∈ Finset.range R,
        (residGradForcing L β (ηLoc r) T
            (∫ ω, ‖globalGrad gradF (sapefModel gradF ξ C α ηLoc η T w₀ r ω)‖ ^ 2 ∂μ) +
          residNoiseForcing L σ ν (ηLoc r) T) := by
  cases R with
  | zero => simp
  | succ m =>
    have h1δ : 0 ≤ 1 - 1 / δ := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hδ)).mpr hδ)
    have h0 : 0 ≤ rhoFactor δ (α 0) (ηLoc 0 * L * (T : ℝ)) := by rw [rhoFactor_def]; positivity
    have hρ0 : 0 ≤ ρ_max := h0.trans (hρ_le 0 (Finset.mem_range.mpr (Nat.zero_lt_succ m)))
    let Er : ℕ → ℝ := fun r ↦
      ∫ ω, avgResidualEnergy (sapefResidual gradF ξ C α ηLoc η T w₀ r) ω ∂μ
    let Fr : ℕ → ℝ := fun r ↦ (1 - 1 / δ) * (residGradForcing L β (ηLoc r) T
      (∫ ω, ‖globalGrad gradF (sapefModel gradF ξ C α ηLoc η T w₀ r ω)‖ ^ 2 ∂μ) +
      residNoiseForcing L σ ν (ηLoc r) T)
    have hEr_nonneg : ∀ r : ℕ, 0 ≤ Er r := fun _ ↦
      integral_nonneg fun ω ↦ avgResidualEnergy_nonneg _ ω
    have hEr0 : Er 0 = 0 := by simp [Er]
    have hFr_nonneg : ∀ r : ℕ, r < m + 1 → 0 ≤ Fr r := fun r _ ↦
      mul_nonneg h1δ (add_nonneg (residGradForcing_nonneg (integral_nonneg fun _ ↦ sq_nonneg _))
        (residNoiseForcing_nonneg L σ ν (ηLoc r) T))
    have hstep : ∀ r : ℕ, r + 1 < m + 1 → Er (r + 1) ≤ ρ_max * Er r + Fr r := fun r hr ↦ by
      have hmem : r ∈ Finset.range (m + 1) :=
        Finset.mem_range.mpr (Nat.lt_trans (Nat.lt_succ_self r) hr)
      have hrec : Er (r + 1) ≤ rhoFactor δ (α r) (ηLoc r * L * (T : ℝ)) * Er r + Fr r := by
        dsimp only [Er, Fr]; rw [sapefResidual_succ]
        exact residual_energy_recursion_le hK hT hδ hf (hξ r) hHet (hC r)
          (stronglyMeasurable_sapefModel hf hℱ hξ hC r) (memLp_sapefModel hf hℱ hξ hC r)
          (stronglyMeasurable_sapefResidual hf hℱ hξ hC r) (memLp_sapefResidual hf hℱ hξ hC r)
          (α r) (hη0 r hmem) (hηLT r hmem)
      exact hrec.trans (add_le_add
        (mul_le_mul_of_nonneg_right (hρ_le r hmem) (hEr_nonneg r)) (le_refl _))
    have hunroll := sum_linear_residual_recursion_le hEr_nonneg hρ0 hρ_max hstep hFr_nonneg
    rw [hEr0, zero_div, zero_add] at hunroll
    exact hunroll.trans_eq (by dsimp only [Fr]; rw [← Finset.mul_sum]; ring)

end ResidualEnergySum

/-! ### Section 2: General Convergence Rate for Decaying Step-Sizes -/

section DecayingStepsize

/-- Effective residual-absorption constant
$\Theta := \frac{16}{\eta} \frac{\mathcal{E}_{\max}}{1 - \rho_{\max}}
\left(1 - \frac{1}{\delta}\right) \beta^2 d_{\max}$. -/
noncomputable def effectiveErrorTheta (η E_max ρ_max δ β d_max : ℝ) : ℝ :=
  (16 / η) * (E_max / (1 - ρ_max)) * (1 - 1 / δ) * β ^ 2 * d_max
/-- Defining equation for `effectiveErrorTheta`. -/
theorem effectiveErrorTheta_def (η E_max ρ_max δ β d_max : ℝ) :
    effectiveErrorTheta η E_max ρ_max δ β d_max =
      (16 / η) * (E_max / (1 - ρ_max)) * (1 - 1 / δ) * β ^ 2 * d_max := by rfl
/-- `effectiveErrorTheta` vanishes when $\mathcal{E}_{\max} = 0$. -/
@[simp, grind =] theorem effectiveErrorTheta_zero_emax (η ρ_max δ β d_max : ℝ) :
    effectiveErrorTheta η 0 ρ_max δ β d_max = 0 := by simp [effectiveErrorTheta]
/-- `effectiveErrorTheta` vanishes under lossless communication ($\delta = 1$). -/
@[simp, grind =] theorem effectiveErrorTheta_delta_one (η E_max ρ_max β d_max : ℝ) :
    effectiveErrorTheta η E_max ρ_max 1 β d_max = 0 := by simp [effectiveErrorTheta]

/-- Sum of inner-loop effective step weights $S_R := \sum_{r=0}^{R-1} \eta_r T$. -/
noncomputable def stepWeightSum (ηLoc : ℕ → ℝ) (T R : ℕ) : ℝ :=
  ∑ r ∈ Finset.range R, ηLoc r * (T : ℝ)
/-- Defining equation for `stepWeightSum`. -/
theorem stepWeightSum_def (ηLoc : ℕ → ℝ) (T R : ℕ) :
    stepWeightSum ηLoc T R = ∑ r ∈ Finset.range R, ηLoc r * (T : ℝ) := by rfl
/-- `stepWeightSum` over zero rounds is zero. -/
@[simp, grind =] theorem stepWeightSum_zero (ηLoc : ℕ → ℝ) (T : ℕ) :
    stepWeightSum ηLoc T 0 = 0 := by simp [stepWeightSum]

/-- Ratio $\phi_R := S_R / (R q_{\min})$ comparing total step weight $S_R$ against $q_{\min}$. -/
noncomputable def stepWeightRatio (ηLoc : ℕ → ℝ) (T R : ℕ) (q_min : ℝ) : ℝ :=
  stepWeightSum ηLoc T R / ((R : ℝ) * q_min)
/-- Defining equation for `stepWeightRatio`. -/
theorem stepWeightRatio_def (ηLoc : ℕ → ℝ) (T R : ℕ) (q_min : ℝ) :
    stepWeightRatio ηLoc T R q_min = stepWeightSum ηLoc T R / ((R : ℝ) * q_min) := by rfl
/-- `stepWeightRatio` over zero rounds is zero. -/
@[simp, grind =] theorem stepWeightRatio_zero (ηLoc : ℕ → ℝ) (T : ℕ) (q_min : ℝ) :
    stepWeightRatio ηLoc T 0 q_min = 0 := by simp [stepWeightRatio]

/-- Whenever $R > 0$, $q_{\min} > 0$, and $q_{\min} \le \eta_r T$ for all $0 \le r < R$, the total
weight $S_R$ is strictly positive and the weight ratio satisfies $1 \le \phi_R$. -/
theorem one_le_stepWeightRatio {ηLoc : ℕ → ℝ} {T R : ℕ} {q_min : ℝ}
    (hR : 0 < R) (hq_min : 0 < q_min) (hq_le : ∀ r ∈ Finset.range R, q_min ≤ ηLoc r * (T : ℝ)) :
    0 < stepWeightSum ηLoc T R ∧ 1 ≤ stepWeightRatio ηLoc T R q_min := by
  have hRq_pos : 0 < (R : ℝ) * q_min := mul_pos (Nat.cast_pos.mpr hR) hq_min
  have hsum_ge : (R : ℝ) * q_min ≤ stepWeightSum ηLoc T R := by
    rw [stepWeightSum_def]; exact (by simp [Finset.sum_const, nsmul_eq_mul] :
      (R : ℝ) * q_min = ∑ _r ∈ Finset.range R, q_min).trans_le (Finset.sum_le_sum hq_le)
  exact ⟨hRq_pos.trans_le hsum_ge, stepWeightRatio_def ηLoc T R q_min ▸
    (one_le_div hRq_pos).mpr hsum_ge⟩

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ}
  [mΩ : MeasurableSpace Ω] {ℱ : ℕ → Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {L σ β ν δ : ℝ} {T R : ℕ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E}
  {ξ : ℕ → Fin K → ℕ → Ω → E} {C : ℕ → Fin K → Ω → E → E} {α ηLoc : ℕ → ℝ} {η : ℝ} {w₀ : E}

/-- **Weighted gradient-norm sum bound**: under the per-round descent conditions and boundedness
below of `globalObj f`, $\sum_{r=0}^{R-1} \eta_r T \int \|\nabla f(w_r)\|^2 \, d\mu \le
\frac{16}{\eta}(f(w_0) - f^\star) + \frac{16}{\eta}\sum_{r=0}^{R-1}\left(E_r \int \bar{E}_r \, d\mu
+ V_r \sigma^2 + H_r \nu^2\right)$. -/
theorem weighted_grad_norm_sum_le (hK : 0 < K) (hT : 1 ≤ T) (hL : 0 < L) (hη : 0 < η)
    (hη_pos : ∀ r ∈ Finset.range R, 0 < ηLoc r)
    (hηLT : ∀ r ∈ Finset.range R, ηLoc r * L * (T : ℝ) ≤ 1 / 8)
    (hcond1 : ∀ r ∈ Finset.range R, 18 * β ^ 2 * (ηLoc r * L * (T : ℝ)) ^ 2 ≤ 1 / 8)
    (hη_le : ∀ r ∈ Finset.range R, η ≤ 1 / (256 * β ^ 2 * L * ηLoc r * (T : ℝ)))
    (hbdd : BddBelow (Set.range (globalObj f))) (hℱ : ∀ r : ℕ, (ℱ r) T ≤ (ℱ (r + 1)) 0)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : ∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r)) (hHet : IsGradientDissimilar gradF β ν)
    (hC : ∀ r : ℕ, ∀ k : Fin K,
      IsRandomContractiveCompressor δ ((ℱ r) T) ((ℱ (r + 1)) 0) μ (C r k)) :
    ∑ r ∈ Finset.range R, ηLoc r * (T : ℝ) *
        (∫ ω, ‖globalGrad gradF (sapefModel gradF ξ C α ηLoc η T w₀ r ω)‖ ^ 2 ∂μ) ≤
      (16 / η) * (globalObj f w₀ - globalObjInf f) + (16 / η) * ∑ r ∈ Finset.range R,
        (descentResidCoeff L η (α r) (ηLoc r) T *
            (∫ ω, avgResidualEnergy (sapefResidual gradF ξ C α ηLoc η T w₀ r) ω ∂μ) +
          descentVarCoeff K L η (ηLoc r) T * σ ^ 2 + descentHetCoeff L η (ηLoc r) T * ν ^ 2) := by
  let G : ℕ → ℝ := fun r ↦ ∫ ω, ‖globalGrad gradF (sapefModel gradF ξ C α ηLoc η T w₀ r ω)‖ ^ 2 ∂μ
  let Rem : ℕ → ℝ := fun r ↦ descentResidCoeff L η (α r) (ηLoc r) T *
      (∫ ω, avgResidualEnergy (sapefResidual gradF ξ C α ηLoc η T w₀ r) ω ∂μ) +
    descentVarCoeff K L η (ηLoc r) T * σ ^ 2 + descentHetCoeff L η (ηLoc r) T * ν ^ 2
  have htele := telescoped_sapef_descent_le (R := R) (w₀ := w₀) (α := α)
    hK hT hη.le hη_pos hηLT hf hℱ hξ hHet hC
  have hint_fxR := integrable_globalObj_comp hK hf
    (memLp_sapefVirtualIterate (α := α) (ηLoc := ηLoc) (η := η) (w₀ := w₀) hf hℱ hξ hC R)
  have hinf_le : globalObjInf f ≤
      ∫ ω, globalObj f (sapefVirtualIterate gradF ξ C α ηLoc η T w₀ R ω) ∂μ :=
    (by simp [integral_const] : globalObjInf f = ∫ _ω, globalObjInf f ∂μ).trans_le
      (integral_mono (integrable_const _) hint_fxR fun _ ↦ globalObjInf_le hbdd _)
  have hsum_desc : ∑ r ∈ Finset.range R, (descentGradCoeff L β η (ηLoc r) T * G r + Rem r) ≤
      -(η / 16) * (∑ r ∈ Finset.range R, ηLoc r * (T : ℝ) * G r) +
        ∑ r ∈ Finset.range R, Rem r := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun r hr ↦ ?_
    have hA := descentGradCoeff_le hL hη.le (hη_pos r hr) hT
      (isGradientDissimilar_iff.mp hHet).1 (hcond1 r hr) (hη_le r hr)
    linarith [mul_le_mul_of_nonneg_right hA (integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ G r)]
  have htele' : (∫ ω, globalObj f (sapefVirtualIterate gradF ξ C α ηLoc η T w₀ R ω) ∂μ) -
      globalObj f w₀ ≤ ∑ r ∈ Finset.range R, (descentGradCoeff L β η (ηLoc r) T * G r + Rem r) :=
    htele.trans_eq (Finset.sum_congr rfl fun _ _ ↦ by dsimp only [G, Rem]; ring)
  have hscaled : (η / 16) * (∑ r ∈ Finset.range R, ηLoc r * (T : ℝ) * G r) ≤
      (globalObj f w₀ - globalObjInf f) + ∑ r ∈ Finset.range R, Rem r := by linarith
  have hmul := mul_le_mul_of_nonneg_left hscaled (by positivity : 0 ≤ 16 / η)
  have hcancel : (16 / η) * (η / 16) = 1 := by field_simp [hη.ne']
  rwa [← mul_assoc, hcancel, one_mul, mul_add] at hmul

/-- **Residual-absorbed weighted gradient-norm inequality**: substituting the unrolled residual
sum into `weighted_grad_norm_sum_le` and absorbing the gradient forcing contribution via $\Theta$
yields $(1 - \Theta) \sum_{r=0}^{R-1} \eta_r T \int \|\nabla f(w_r)\|^2 \, d\mu \le
\frac{16}{\eta}\left[(f(w_0) - f^\star) + \frac{\mathcal{E}_{\max}}{1 - \rho_{\max}}
\left(1 - \frac{1}{\delta}\right)\sum_{r=0}^{R-1} B_r^{(\nu, \sigma)} + \sum_{r=0}^{R-1} V_r
\sigma^2 + \sum_{r=0}^{R-1} H_r \nu^2\right]$. -/
theorem absorbed_weighted_grad_norm_sum_le {E_max ρ_max d_max : ℝ}
    (hK : 0 < K) (hT : 1 ≤ T) (hδ : 1 ≤ δ) (hL : 0 < L) (hη : 0 < η)
    (hη_pos : ∀ r ∈ Finset.range R, 0 < ηLoc r)
    (hηLT : ∀ r ∈ Finset.range R, ηLoc r * L * (T : ℝ) ≤ 1 / 8)
    (hcond1 : ∀ r ∈ Finset.range R, 18 * β ^ 2 * (ηLoc r * L * (T : ℝ)) ^ 2 ≤ 1 / 8)
    (hη_le : ∀ r ∈ Finset.range R, η ≤ 1 / (256 * β ^ 2 * L * ηLoc r * (T : ℝ)))
    (hE_max0 : 0 ≤ E_max) (hρ_max : ρ_max < 1)
    (hE_le : ∀ r ∈ Finset.range R, descentResidCoeff L η (α r) (ηLoc r) T ≤ E_max)
    (hρ_le : ∀ r ∈ Finset.range R, rhoFactor δ (α r) (ηLoc r * L * (T : ℝ)) ≤ ρ_max)
    (hd_le : ∀ r ∈ Finset.range R,
      8 * ηLoc r * (T : ℝ) + 288 * L ^ 2 * ηLoc r ^ 3 * (T : ℝ) ^ 3 ≤ d_max)
    (hbdd : BddBelow (Set.range (globalObj f))) (hℱ : ∀ r : ℕ, (ℱ r) T ≤ (ℱ (r + 1)) 0)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : ∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r)) (hHet : IsGradientDissimilar gradF β ν)
    (hC : ∀ r : ℕ, ∀ k : Fin K,
      IsRandomContractiveCompressor δ ((ℱ r) T) ((ℱ (r + 1)) 0) μ (C r k)) :
    (1 - effectiveErrorTheta η E_max ρ_max δ β d_max) *
        (∑ r ∈ Finset.range R, ηLoc r * (T : ℝ) *
          (∫ ω, ‖globalGrad gradF (sapefModel gradF ξ C α ηLoc η T w₀ r ω)‖ ^ 2 ∂μ)) ≤
      (16 / η) * ((globalObj f w₀ - globalObjInf f) + (E_max / (1 - ρ_max)) * (1 - 1 / δ) *
        (∑ r ∈ Finset.range R, residNoiseForcing L σ ν (ηLoc r) T) +
        (∑ r ∈ Finset.range R, descentVarCoeff K L η (ηLoc r) T * σ ^ 2) +
        (∑ r ∈ Finset.range R, descentHetCoeff L η (ηLoc r) T * ν ^ 2)) := by
  have h1δ : 0 ≤ 1 - 1 / δ := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hδ)).mpr hδ)
  have h1ρ : 0 < 1 - ρ_max := sub_pos.mpr hρ_max
  let G : ℕ → ℝ := fun r ↦ ∫ ω, ‖globalGrad gradF (sapefModel gradF ξ C α ηLoc η T w₀ r ω)‖ ^ 2 ∂μ
  let Ebar : ℕ → ℝ := fun r ↦ ∫ ω, avgResidualEnergy (sapefResidual gradF ξ C α ηLoc η T w₀ r) ω ∂μ
  have hw_grad := weighted_grad_norm_sum_le hK hT hL hη hη_pos hηLT hcond1 hη_le
    hbdd hℱ hf hξ hHet hC (w₀ := w₀) (α := α)
  have hdecouple : ∑ r ∈ Finset.range R, descentResidCoeff L η (α r) (ηLoc r) T * Ebar r ≤
      E_max * ∑ r ∈ Finset.range R, Ebar r := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun r hr ↦
      mul_le_mul_of_nonneg_right (hE_le r hr) (integral_nonneg fun _ ↦ avgResidualEnergy_nonneg _ _)
  have hres_sum := sum_sapef_residual_energy_le (w₀ := w₀) (η := η)
    hK hT hδ hρ_max (fun r hr ↦ (hη_pos r hr).le) hηLT hρ_le hf hℱ hξ hHet hC
  have hforc_grad : ∑ r ∈ Finset.range R, residGradForcing L β (ηLoc r) T (G r) ≤
      β ^ 2 * d_max * ∑ r ∈ Finset.range R, ηLoc r * (T : ℝ) * G r := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr ↦ ?_; rw [residGradForcing_eq_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd_le r hr) (sq_nonneg β))
      (mul_nonneg (mul_nonneg (hη_pos r hr).le (Nat.cast_nonneg T))
        (integral_nonneg fun _ ↦ sq_nonneg _))
  have hcoeff_pos : 0 ≤ (16 / η) * (E_max / (1 - ρ_max)) * (1 - 1 / δ) := by positivity
  have h1 := hdecouple.trans (mul_le_mul_of_nonneg_left hres_sum hE_max0)
  rw [Finset.sum_add_distrib] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 16 / η)
  have h3 := mul_le_mul_of_nonneg_left hforc_grad hcoeff_pos
  have hrew : (16 / η) * (E_max * (((1 - 1 / δ) / (1 - ρ_max)) *
      ((∑ r ∈ Finset.range R, residGradForcing L β (ηLoc r) T (G r)) +
        (∑ r ∈ Finset.range R, residNoiseForcing L σ ν (ηLoc r) T)))) =
      (16 / η) * (E_max / (1 - ρ_max)) * (1 - 1 / δ) *
        (∑ r ∈ Finset.range R, residGradForcing L β (ηLoc r) T (G r)) +
      (16 / η) * ((E_max / (1 - ρ_max)) * (1 - 1 / δ) *
        (∑ r ∈ Finset.range R, residNoiseForcing L σ ν (ηLoc r) T)) := by ring
  rw [effectiveErrorTheta_def]
  dsimp only [G, Ebar] at h2 h3 hrew; simp only [Finset.sum_add_distrib] at hw_grad; linarith

/-- Under the small-error regime $\Theta \le 1/2$, absorbing $\Theta$ doubles the multiplicative
constant from $16/\eta$ to $32/\eta$. -/
theorem weighted_grad_norm_sum_of_theta_le_half {E_max ρ_max d_max : ℝ}
    (hK : 0 < K) (hT : 1 ≤ T) (hδ : 1 ≤ δ) (hL : 0 < L) (hη : 0 < η)
    (hη_pos : ∀ r ∈ Finset.range R, 0 < ηLoc r)
    (hηLT : ∀ r ∈ Finset.range R, ηLoc r * L * (T : ℝ) ≤ 1 / 8)
    (hcond1 : ∀ r ∈ Finset.range R, 18 * β ^ 2 * (ηLoc r * L * (T : ℝ)) ^ 2 ≤ 1 / 8)
    (hη_le : ∀ r ∈ Finset.range R, η ≤ 1 / (256 * β ^ 2 * L * ηLoc r * (T : ℝ)))
    (hE_max0 : 0 ≤ E_max) (hρ_max : ρ_max < 1)
    (hE_le : ∀ r ∈ Finset.range R, descentResidCoeff L η (α r) (ηLoc r) T ≤ E_max)
    (hρ_le : ∀ r ∈ Finset.range R, rhoFactor δ (α r) (ηLoc r * L * (T : ℝ)) ≤ ρ_max)
    (hd_le : ∀ r ∈ Finset.range R,
      8 * ηLoc r * (T : ℝ) + 288 * L ^ 2 * ηLoc r ^ 3 * (T : ℝ) ^ 3 ≤ d_max)
    (hΘ : effectiveErrorTheta η E_max ρ_max δ β d_max ≤ 1 / 2)
    (hbdd : BddBelow (Set.range (globalObj f))) (hℱ : ∀ r : ℕ, (ℱ r) T ≤ (ℱ (r + 1)) 0)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : ∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r)) (hHet : IsGradientDissimilar gradF β ν)
    (hC : ∀ r : ℕ, ∀ k : Fin K,
      IsRandomContractiveCompressor δ ((ℱ r) T) ((ℱ (r + 1)) 0) μ (C r k)) :
    ∑ r ∈ Finset.range R, ηLoc r * (T : ℝ) *
        (∫ ω, ‖globalGrad gradF (sapefModel gradF ξ C α ηLoc η T w₀ r ω)‖ ^ 2 ∂μ) ≤
      (32 / η) * ((globalObj f w₀ - globalObjInf f) + (E_max / (1 - ρ_max)) * (1 - 1 / δ) *
        (∑ r ∈ Finset.range R, residNoiseForcing L σ ν (ηLoc r) T) +
        (∑ r ∈ Finset.range R, descentVarCoeff K L η (ηLoc r) T * σ ^ 2) +
        (∑ r ∈ Finset.range R, descentHetCoeff L η (ηLoc r) T * ν ^ 2)) := by
  have habs := absorbed_weighted_grad_norm_sum_le hK hT hδ hL hη hη_pos hηLT hcond1 hη_le
    hE_max0 hρ_max hE_le hρ_le hd_le hbdd hℱ hf hξ hHet hC (w₀ := w₀)
  set Sgrad : ℝ := ∑ r ∈ Finset.range R,
    ηLoc r * (T : ℝ) * (∫ ω, ‖globalGrad gradF (sapefModel gradF ξ C α ηLoc η T w₀ r ω)‖ ^ 2 ∂μ)
  set Srhs : ℝ := (globalObj f w₀ - globalObjInf f) + (E_max / (1 - ρ_max)) * (1 - 1 / δ) *
    (∑ r ∈ Finset.range R, residNoiseForcing L σ ν (ηLoc r) T) +
    (∑ r ∈ Finset.range R, descentVarCoeff K L η (ηLoc r) T * σ ^ 2) +
    (∑ r ∈ Finset.range R, descentHetCoeff L η (ηLoc r) T * ν ^ 2)
  have hSgrad0 : 0 ≤ Sgrad := Finset.sum_nonneg fun r hr ↦ mul_nonneg
    (mul_nonneg (hη_pos r hr).le (Nat.cast_nonneg T)) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hcomb : (1 / 2) * Sgrad ≤ (16 / η) * Srhs :=
    (mul_le_mul_of_nonneg_right (by linarith) hSgrad0).trans habs
  have h32 : (32 / η) * Srhs = 2 * ((16 / η) * Srhs) := by ring
  linarith

/-- **General stationary-point convergence rate for decaying inner-loop step-sizes**: for $R > 0$,
$q_{\min} > 0$, and $q_{\min} \le \eta_r T$ across $0 \le r < R$, with $S_R = \sum_{r=0}^{R-1}
\eta_r T$ and $\phi_R = \frac{S_R}{R q_{\min}} \ge 1$,
$\frac{1}{R}\sum_{r=0}^{R-1}\int \|\nabla f(w_r)\|^2 \, d\mu \le \phi_R \frac{32}{\eta S_R}\Big[
(f(w_0) - f^\star) + \sum_{r=0}^{R-1} V_r \sigma^2 + \sum_{r=0}^{R-1} H_r \nu^2 +
\frac{\mathcal{E}_{\max}}{1 - \rho_{\max}}\left(1 - \frac{1}{\delta}\right)\sum_{r=0}^{R-1}
(4 \eta_r^2 T + 96 L^2 \eta_r^4 T^3)\sigma^2 +
\frac{\mathcal{E}_{\max}}{1 - \rho_{\max}}\left(1 - \frac{1}{\delta}\right)\sum_{r=0}^{R-1}
(8 \eta_r^2 T^2 + 1344 L^2 \eta_r^4 T^4)\nu^2\Big]$. -/
theorem avg_grad_norm_sq_decaying_stepsize_le {E_max ρ_max d_max q_min : ℝ}
    (hK : 0 < K) (hT : 1 ≤ T) (hR : 0 < R) (hδ : 1 ≤ δ) (hL : 0 < L) (hη : 0 < η)
    (hq_min : 0 < q_min) (hq_le : ∀ r ∈ Finset.range R, q_min ≤ ηLoc r * (T : ℝ))
    (hη_pos : ∀ r ∈ Finset.range R, 0 < ηLoc r)
    (hηLT : ∀ r ∈ Finset.range R, ηLoc r * L * (T : ℝ) ≤ 1 / 8)
    (hcond1 : ∀ r ∈ Finset.range R, 18 * β ^ 2 * (ηLoc r * L * (T : ℝ)) ^ 2 ≤ 1 / 8)
    (hη_le : ∀ r ∈ Finset.range R, η ≤ 1 / (256 * β ^ 2 * L * ηLoc r * (T : ℝ)))
    (hE_max0 : 0 ≤ E_max) (hρ_max : ρ_max < 1)
    (hE_le : ∀ r ∈ Finset.range R, descentResidCoeff L η (α r) (ηLoc r) T ≤ E_max)
    (hρ_le : ∀ r ∈ Finset.range R, rhoFactor δ (α r) (ηLoc r * L * (T : ℝ)) ≤ ρ_max)
    (hd_le : ∀ r ∈ Finset.range R,
      8 * ηLoc r * (T : ℝ) + 288 * L ^ 2 * ηLoc r ^ 3 * (T : ℝ) ^ 3 ≤ d_max)
    (hΘ : effectiveErrorTheta η E_max ρ_max δ β d_max ≤ 1 / 2)
    (hbdd : BddBelow (Set.range (globalObj f))) (hℱ : ∀ r : ℕ, (ℱ r) T ≤ (ℱ (r + 1)) 0)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : ∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r)) (hHet : IsGradientDissimilar gradF β ν)
    (hC : ∀ r : ℕ, ∀ k : Fin K,
      IsRandomContractiveCompressor δ ((ℱ r) T) ((ℱ (r + 1)) 0) μ (C r k)) :
    (R : ℝ)⁻¹ * (∑ r ∈ Finset.range R,
        ∫ ω, ‖globalGrad gradF (sapefModel gradF ξ C α ηLoc η T w₀ r ω)‖ ^ 2 ∂μ) ≤
      stepWeightRatio ηLoc T R q_min * (32 / (η * stepWeightSum ηLoc T R)) *
        ((globalObj f w₀ - globalObjInf f) +
          (∑ r ∈ Finset.range R, descentVarCoeff K L η (ηLoc r) T * σ ^ 2) +
          (∑ r ∈ Finset.range R, descentHetCoeff L η (ηLoc r) T * ν ^ 2) +
          (E_max / (1 - ρ_max)) * (1 - 1 / δ) * (∑ r ∈ Finset.range R,
            (4 * ηLoc r ^ 2 * (T : ℝ) + 96 * L ^ 2 * ηLoc r ^ 4 * (T : ℝ) ^ 3) * σ ^ 2) +
          (E_max / (1 - ρ_max)) * (1 - 1 / δ) * (∑ r ∈ Finset.range R,
            (8 * ηLoc r ^ 2 * (T : ℝ) ^ 2 + 1344 * L ^ 2 * ηLoc r ^ 4 * (T : ℝ) ^ 4) * ν ^ 2)) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  obtain ⟨hS_pos, _⟩ := one_le_stepWeightRatio hR hq_min hq_le
  have hw := weighted_grad_norm_sum_of_theta_le_half hK hT hδ hL hη hη_pos hηLT hcond1 hη_le
    hE_max0 hρ_max hE_le hρ_le hd_le hΘ hbdd hℱ hf hξ hHet hC (w₀ := w₀)
  let G : ℕ → ℝ := fun r ↦ ∫ ω, ‖globalGrad gradF (sapefModel gradF ξ C α ηLoc η T w₀ r ω)‖ ^ 2 ∂μ
  have hcmp : q_min * (∑ r ∈ Finset.range R, G r) ≤
      ∑ r ∈ Finset.range R, ηLoc r * (T : ℝ) * G r := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun r hr ↦
      mul_le_mul_of_nonneg_right (hq_le r hr) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hdiv : (R : ℝ)⁻¹ * (∑ r ∈ Finset.range R, G r) ≤
      ((R : ℝ) * q_min)⁻¹ * (∑ r ∈ Finset.range R, ηLoc r * (T : ℝ) * G r) := by
    have hmul := mul_le_mul_of_nonneg_left hcmp (inv_nonneg.mpr (mul_pos hRpos hq_min).le)
    have hleft : ((R : ℝ) * q_min)⁻¹ * q_min = (R : ℝ)⁻¹ := by field_simp [hRpos.ne', hq_min.ne']
    rwa [← mul_assoc, hleft] at hmul
  have hforc_eq : (∑ r ∈ Finset.range R, residNoiseForcing L σ ν (ηLoc r) T) =
      (∑ r ∈ Finset.range R,
        (4 * ηLoc r ^ 2 * (T : ℝ) + 96 * L ^ 2 * ηLoc r ^ 4 * (T : ℝ) ^ 3) * σ ^ 2) +
      (∑ r ∈ Finset.range R,
        (8 * ηLoc r ^ 2 * (T : ℝ) ^ 2 + 1344 * L ^ 2 * ηLoc r ^ 4 * (T : ℝ) ^ 4) * ν ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [residNoiseForcing_def]; ring
  refine (hdiv.trans (mul_le_mul_of_nonneg_left hw
    (inv_nonneg.mpr (mul_pos hRpos hq_min).le))).trans_eq ?_
  rw [hforc_eq, stepWeightRatio_def]
  have hcoeff : ((R : ℝ) * q_min)⁻¹ * (32 / η) =
      (stepWeightSum ηLoc T R / ((R : ℝ) * q_min)) * (32 / (η * stepWeightSum ηLoc T R)) := by
    field_simp [hRpos.ne', hq_min.ne', hη.ne', hS_pos.ne']
  rw [← mul_assoc, hcoeff]; ring

end DecayingStepsize

/-! ### Section 3: Constant Inner-Loop Stepsize Stationary-Point Bound -/

section ConstantStepsize

/-- Effective residual-absorption constant under constant inner-loop stepsize $\eta_0$:
$\Theta := \frac{16}{\eta}\frac{\mathcal{E}_{\max}}{1 - \rho_{\max}}
\left(1 - \frac{1}{\delta}\right) \beta^2\left(8 \eta_0 T + 288 L^2 \eta_0^3 T^3\right)$. -/
noncomputable def constTheta (L β δ η η₀ E_max ρ_max : ℝ) (T : ℕ) : ℝ :=
  (16 / η) * (E_max / (1 - ρ_max)) * (1 - 1 / δ) * β ^ 2 *
    (8 * η₀ * (T : ℝ) + 288 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 3)
/-- Defining equation for `constTheta`. -/
theorem constTheta_def (L β δ η η₀ E_max ρ_max : ℝ) (T : ℕ) :
    constTheta L β δ η η₀ E_max ρ_max T =
      (16 / η) * (E_max / (1 - ρ_max)) * (1 - 1 / δ) * β ^ 2 *
        (8 * η₀ * (T : ℝ) + 288 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 3) := by rfl
/-- `constTheta` vanishes when $\mathcal{E}_{\max} = 0$. -/
@[simp, grind =] theorem constTheta_zero_emax (L β δ η η₀ ρ_max : ℝ) (T : ℕ) :
    constTheta L β δ η η₀ 0 ρ_max T = 0 := by simp [constTheta]
/-- `constTheta` vanishes under lossless communication ($\delta = 1$). -/
@[simp, grind =] theorem constTheta_delta_one (L β η η₀ E_max ρ_max : ℝ) (T : ℕ) :
    constTheta L β 1 η η₀ E_max ρ_max T = 0 := by simp [constTheta]
/-- Exact representation of `constTheta` as `effectiveErrorTheta` at $d_{\max} = 8\eta_0 T +
288 L^2 \eta_0^3 T^3$. -/
theorem constTheta_eq_effectiveErrorTheta (L β δ η η₀ E_max ρ_max : ℝ) (T : ℕ) :
    constTheta L β δ η η₀ E_max ρ_max T =
      effectiveErrorTheta η E_max ρ_max δ β
        (8 * η₀ * (T : ℝ) + 288 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 3) := by
  rw [constTheta_def, effectiveErrorTheta_def]

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ}
  [mΩ : MeasurableSpace Ω] {ℱ : ℕ → Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Sharp stationary-point convergence bound for SA-PEF with constant inner-loop stepsize**:
specializing the decaying-stepsize guarantee to $\eta_r \equiv \eta_0$ across $R \ge 1$ rounds with
$s_0 = \eta_0 L T \le 1/8$, $18\beta^2 s_0^2 \le 1/8$, $\eta \le \frac{1}{256\beta^2 L \eta_0 T}$,
$\rho_{\max} < 1$, and $\Theta \le 1/2$ yields
$\frac{1}{R}\sum_{r=0}^{R-1}\int \|\nabla f(w_r)\|^2 \, d\mu \le
\frac{32(f(w_0) - f^\star)}{\eta \eta_0 T R} + \frac{128 L \eta \eta_0 \sigma^2}{K} +
32(6 + 96 L \eta \eta_0 T)\eta_0^2 L^2 T \sigma^2 +
32(84 + 1344 L \eta \eta_0 T)\eta_0^2 L^2 T^2 \nu^2 +
\left(1 - \frac{1}{\delta}\right)\frac{32}{\eta}\frac{\mathcal{E}_{\max}}{1 - \rho_{\max}}
\left[(4\eta_0 + 96 L^2 \eta_0^3 T^2)\sigma^2 +
(8\eta_0 T + 1344 L^2 \eta_0^3 T^3)\nu^2\right]$. -/
theorem stationary_point_bound_const_stepsize_le
    {L σ β ν δ E_max ρ_max : ℝ} {T R : ℕ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E}
    {ξ : ℕ → Fin K → ℕ → Ω → E} {C : ℕ → Fin K → Ω → E → E} {α : ℕ → ℝ} {η η₀ : ℝ} {w₀ : E}
    (hK : 0 < K) (hT : 1 ≤ T) (hR : 1 ≤ R) (hδ : 1 ≤ δ) (hL : 0 < L) (hη : 0 < η) (hη₀ : 0 < η₀)
    (hs₀ : η₀ * L * (T : ℝ) ≤ 1 / 8) (hcond1 : 18 * β ^ 2 * (η₀ * L * (T : ℝ)) ^ 2 ≤ 1 / 8)
    (hη_le : η ≤ 1 / (256 * β ^ 2 * L * η₀ * (T : ℝ))) (hE_max0 : 0 ≤ E_max)
    (hE_le : ∀ r ∈ Finset.range R, descentResidCoeff L η (α r) η₀ T ≤ E_max) (hρ_max : ρ_max < 1)
    (hρ_le : ∀ r ∈ Finset.range R, rhoFactor δ (α r) (η₀ * L * (T : ℝ)) ≤ ρ_max)
    (hΘ : constTheta L β δ η η₀ E_max ρ_max T ≤ 1 / 2) (hbdd : BddBelow (Set.range (globalObj f)))
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hℱ : ∀ r : ℕ, (ℱ r) T ≤ (ℱ (r + 1)) 0)
    (hξ : ∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r)) (hHet : IsGradientDissimilar gradF β ν)
    (hC : ∀ r : ℕ, ∀ k : Fin K,
      IsRandomContractiveCompressor δ ((ℱ r) T) ((ℱ (r + 1)) 0) μ (C r k)) :
    (R : ℝ)⁻¹ * (∑ r ∈ Finset.range R,
        ∫ ω, ‖globalGrad gradF (sapefModel gradF ξ C α (fun _ ↦ η₀) η T w₀ r ω)‖ ^ 2 ∂μ) ≤
      32 * (globalObj f w₀ - globalObjInf f) / (η * η₀ * (T : ℝ) * (R : ℝ)) +
      128 * L * η * η₀ * σ ^ 2 / (K : ℝ) +
      32 * (6 + 96 * L * η * η₀ * (T : ℝ)) * η₀ ^ 2 * L ^ 2 * (T : ℝ) * σ ^ 2 +
      32 * (84 + 1344 * L * η * η₀ * (T : ℝ)) * η₀ ^ 2 * L ^ 2 * (T : ℝ) ^ 2 * ν ^ 2 +
      (1 - 1 / δ) * (32 / η) * (E_max / (1 - ρ_max)) *
        ((4 * η₀ + 96 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 2) * σ ^ 2 +
          (8 * η₀ * (T : ℝ) + 1344 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 3) * ν ^ 2) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hq : 0 < η₀ * (T : ℝ) := mul_pos hη₀ hTpos
  rw [constTheta_eq_effectiveErrorTheta] at hΘ
  have hdec := avg_grad_norm_sq_decaying_stepsize_le (ηLoc := fun _ ↦ η₀) (q_min := η₀ * (T : ℝ))
    (d_max := 8 * η₀ * (T : ℝ) + 288 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 3) hK hT hR hδ hL hη hq
    (fun _ _ ↦ le_refl _) (fun _ _ ↦ hη₀) (fun _ _ ↦ hs₀) (fun _ _ ↦ hcond1) (fun _ _ ↦ hη_le)
    hE_max0 hρ_max hE_le hρ_le (fun _ _ ↦ le_refl _) hΘ hbdd hℱ hf hξ hHet hC (w₀ := w₀)
  refine hdec.trans_eq ?_
  have hS : stepWeightSum (fun _ ↦ η₀) T R = (R : ℝ) * (η₀ * (T : ℝ)) := by
    rw [stepWeightSum_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hφ : stepWeightRatio (fun _ ↦ η₀) T R (η₀ * (T : ℝ)) = 1 := by
    rw [stepWeightRatio_def, hS, div_self (mul_pos hRpos hq).ne']
  rw [hφ, hS, one_mul]; simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    descentVarCoeff_def, descentHetCoeff_def]
  have h1ρ : 1 - ρ_max ≠ 0 := (sub_pos.mpr hρ_max).ne'
  field_simp [hη.ne', hη₀.ne', hTpos.ne', hRpos.ne', hKpos.ne', h1ρ, (zero_lt_one.trans_le hδ).ne']
  ring

/-- Constant-stepsize stationary-point bound under the outer-stepsize normalization $\eta \le 1$. -/
theorem stationary_point_bound_const_stepsize_eta_le_one
    {L σ β ν δ E_max ρ_max : ℝ} {T R : ℕ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E}
    {ξ : ℕ → Fin K → ℕ → Ω → E} {C : ℕ → Fin K → Ω → E → E} {α : ℕ → ℝ} {η η₀ : ℝ} {w₀ : E}
    (hK : 0 < K) (hT : 1 ≤ T) (hR : 1 ≤ R) (hδ : 1 ≤ δ)
    (hL : 0 < L) (hη : 0 < η) (hη1 : η ≤ 1) (hη₀ : 0 < η₀)
    (hs₀ : η₀ * L * (T : ℝ) ≤ 1 / 8) (hcond1 : 18 * β ^ 2 * (η₀ * L * (T : ℝ)) ^ 2 ≤ 1 / 8)
    (hη_le : η ≤ 1 / (256 * β ^ 2 * L * η₀ * (T : ℝ))) (hE_max0 : 0 ≤ E_max)
    (hE_le : ∀ r ∈ Finset.range R, descentResidCoeff L η (α r) η₀ T ≤ E_max) (hρ_max : ρ_max < 1)
    (hρ_le : ∀ r ∈ Finset.range R, rhoFactor δ (α r) (η₀ * L * (T : ℝ)) ≤ ρ_max)
    (hΘ : constTheta L β δ η η₀ E_max ρ_max T ≤ 1 / 2) (hbdd : BddBelow (Set.range (globalObj f)))
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hℱ : ∀ r : ℕ, (ℱ r) T ≤ (ℱ (r + 1)) 0)
    (hξ : ∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r)) (hHet : IsGradientDissimilar gradF β ν)
    (hC : ∀ r : ℕ, ∀ k : Fin K,
      IsRandomContractiveCompressor δ ((ℱ r) T) ((ℱ (r + 1)) 0) μ (C r k)) :
    (R : ℝ)⁻¹ * (∑ r ∈ Finset.range R,
        ∫ ω, ‖globalGrad gradF (sapefModel gradF ξ C α (fun _ ↦ η₀) η T w₀ r ω)‖ ^ 2 ∂μ) ≤
      32 * (globalObj f w₀ - globalObjInf f) / (η * η₀ * (T : ℝ) * (R : ℝ)) +
      128 * L * η₀ * σ ^ 2 / (K : ℝ) +
      32 * (6 + 96 * L * η₀ * (T : ℝ)) * η₀ ^ 2 * L ^ 2 * (T : ℝ) * σ ^ 2 +
      32 * (84 + 1344 * L * η₀ * (T : ℝ)) * η₀ ^ 2 * L ^ 2 * (T : ℝ) ^ 2 * ν ^ 2 +
      (1 - 1 / δ) * (32 / η) * (E_max / (1 - ρ_max)) *
        ((4 * η₀ + 96 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 2) * σ ^ 2 +
          (8 * η₀ * (T : ℝ) + 1344 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 3) * ν ^ 2) := by
  have hmain := stationary_point_bound_const_stepsize_le hK hT hR hδ hL hη hη₀ hs₀ hcond1 hη_le
    hE_max0 hE_le hρ_max hρ_le hΘ hbdd hf hℱ hξ hHet hC (w₀ := w₀)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h1 : 128 * L * η * η₀ * σ ^ 2 / (K : ℝ) ≤ 128 * L * η₀ * σ ^ 2 / (K : ℝ) :=
    div_le_div_of_nonneg_right (by nlinarith [show 0 ≤ 128 * L * η₀ * σ ^ 2 by positivity]) hKpos.le
  have h2 : 32 * (6 + 96 * L * η * η₀ * (T : ℝ)) * η₀ ^ 2 * L ^ 2 * (T : ℝ) * σ ^ 2 ≤
      32 * (6 + 96 * L * η₀ * (T : ℝ)) * η₀ ^ 2 * L ^ 2 * (T : ℝ) * σ ^ 2 := by
    nlinarith [show 0 ≤ 32 * (96 * L * η₀ * (T : ℝ)) * η₀ ^ 2 * L ^ 2 * (T : ℝ) * σ ^ 2 by
      positivity]
  have h3 : 32 * (84 + 1344 * L * η * η₀ * (T : ℝ)) * η₀ ^ 2 * L ^ 2 * (T : ℝ) ^ 2 * ν ^ 2 ≤
      32 * (84 + 1344 * L * η₀ * (T : ℝ)) * η₀ ^ 2 * L ^ 2 * (T : ℝ) ^ 2 * ν ^ 2 := by
    nlinarith [show 0 ≤ 32 * (1344 * L * η₀ * (T : ℝ)) * η₀ ^ 2 * L ^ 2 * (T : ℝ) ^ 2 * ν ^ 2 by
      positivity]
  linarith

end ConstantStepsize

/-! ### Section 4: Hyperparameter Monotonicity and Intended-Domain Joint Non-Vacuity -/

section MonotonicityAndNonVacuity

/-- For $\delta \ge 1$, the residual contraction factor $\rho_r(\delta, \alpha_r, s)$ is monotone
nondecreasing in the effective inner stepsize $s \ge 0$. -/
theorem rhoFactor_mono_stepsize {δ s₁ s₂ : ℝ} (α_r : ℝ)
    (hδ : 1 ≤ δ) (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    rhoFactor δ α_r s₁ ≤ rhoFactor δ α_r s₂ := by
  have : 0 ≤ 1 - 1 / δ := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hδ)).mpr hδ)
  rw [rhoFactor_def, rhoFactor_def]; gcongr
/-- The residual contraction factor $\rho_r(\delta, \alpha_r, s_r)$ is monotone nondecreasing in
the compression parameter $\delta > 0$. -/
theorem rhoFactor_mono_delta {δ₁ δ₂ : ℝ} (α_r s_r : ℝ) (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) :
    rhoFactor δ₁ α_r s_r ≤ rhoFactor δ₂ α_r s_r := by rw [rhoFactor_def, rhoFactor_def]; gcongr
/-- For $\delta \ge 1$, $\eta > 0$, $\mathcal{E}_{\max} \ge 0$, and $\rho_{\max} < 1$, `constTheta`
is monotone nondecreasing in the inner stepsize $\eta_0 \ge 0$. -/
theorem constTheta_mono_eta0 {L δ η E_max ρ_max η₁ η₂ : ℝ} (β : ℝ) (T : ℕ)
    (hδ : 1 ≤ δ) (hη : 0 < η) (hE : 0 ≤ E_max) (hρ : ρ_max < 1) (hη₁ : 0 ≤ η₁) (h12 : η₁ ≤ η₂) :
    constTheta L β δ η η₁ E_max ρ_max T ≤ constTheta L β δ η η₂ E_max ρ_max T := by
  have : 0 ≤ 1 - 1 / δ := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hδ)).mpr hδ)
  have : 0 ≤ 1 - ρ_max := (sub_pos.mpr hρ).le
  rw [constTheta_def, constTheta_def]; gcongr
/-- For $\delta \ge 1$, $\eta > 0$, $\eta_0 \ge 0$, and $\rho_{\max} < 1$, `constTheta` is monotone
nondecreasing in $\mathcal{E}_{\max}$. -/
theorem constTheta_mono_emax {L δ η η₀ ρ_max E₁ E₂ : ℝ} (β : ℝ) (T : ℕ)
    (hδ : 1 ≤ δ) (hη : 0 < η) (hη₀ : 0 ≤ η₀) (hρ : ρ_max < 1) (h12 : E₁ ≤ E₂) :
    constTheta L β δ η η₀ E₁ ρ_max T ≤ constTheta L β δ η η₀ E₂ ρ_max T := by
  have : 0 ≤ 1 - 1 / δ := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hδ)).mpr hδ)
  have : 0 ≤ 1 - ρ_max := (sub_pos.mpr hρ).le
  rw [constTheta_def, constTheta_def]; gcongr
/-- For $\delta \ge 1$, $\eta > 0$, $\eta_0 \ge 0$, $\mathcal{E}_{\max} \ge 0$, and $\rho_1 \le
\rho_2 < 1$, `constTheta` is monotone nondecreasing in $\rho_{\max}$. -/
theorem constTheta_mono_rho_max {L δ η η₀ E_max ρ₁ ρ₂ : ℝ} (β : ℝ) (T : ℕ)
    (hδ : 1 ≤ δ) (hη : 0 < η) (hη₀ : 0 ≤ η₀) (hE : 0 ≤ E_max) (h12 : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ < 1) :
    constTheta L β δ η η₀ E_max ρ₁ T ≤ constTheta L β δ η η₀ E_max ρ₂ T := by
  have : 0 ≤ 1 - 1 / δ := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hδ)).mpr hδ)
  have : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂
  rw [constTheta_def, constTheta_def]; gcongr

private lemma hasLipschitzGrad_shifted_half_norm_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : E) :
    TauCeti.HasLipschitzGrad 1 (fun x : E ↦ ‖x - c‖ ^ 2 / 2) (fun x : E ↦ x - c) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hcomp := ((TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt (x - c)).comp x
      ((hasFDerivAt_id x).sub_const c)
    rw [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] at hcomp; exact hcomp
  · rw [sub_sub_sub_cancel_right, one_mul]
private lemma stronglyMeasurable_bool {E : Type*} [NormedAddCommGroup E] (v : Bool → E) :
    StronglyMeasurable v := by
  have heq : v = Set.indicator {true} (fun _ ↦ v true) +
      Set.indicator {false} (fun _ ↦ v false) := by ext b; cases b <;> simp
  rw [heq]; exact ((stronglyMeasurable_const : StronglyMeasurable fun _ : Bool ↦ v true).indicator
    trivial).add ((stronglyMeasurable_const : StronglyMeasurable fun _ : Bool ↦ v false).indicator
      trivial)
private noncomputable def nvMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
private instance instIsProbabilityMeasureNvMeasure : IsProbabilityMeasure nvMeasure where
  measure_univ := by
    simp only [nvMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]; exact ENNReal.inv_two_add_inv_two
private lemma integral_nvMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (g : Bool → F) :
    ∫ b, g b ∂nvMeasure = (1 / 2 : ℝ) • g true + (1 / 2 : ℝ) • g false := by
  rw [nvMeasure, integral_add_measure (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]
private noncomputable def nvRoundFiltration :
    ℕ → Filtration ℕ (inferInstance : MeasurableSpace Bool)
  | 0 => { seq := fun | 0 => ⊥ | _ + 1 => Bool.instMeasurableSpace
           mono' := fun i j hij ↦ by
             cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; exact le_rfl]
           le' := fun i ↦ by cases i with | zero => exact bot_le | succ _ => exact le_rfl }
  | _ + 1 =>
    { seq := fun _ ↦ Bool.instMeasurableSpace, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
private noncomputable def nvUnit0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
private lemma norm_nvUnit0_sq : ‖nvUnit0‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [nvUnit0]
private lemma norm_nvUnit0 : ‖nvUnit0‖ = 1 := by nlinarith [norm_nvUnit0_sq, norm_nonneg nvUnit0]
private noncomputable def nvNoise (r : ℕ) (k : Fin 2) (t : ℕ) (b : Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  if r = 0 ∧ k = 0 ∧ t = 0 then (if b then nvUnit0 else -nvUnit0) else 0
private lemma isLocalStochasticNoise_nvNoise (r : ℕ) :
    IsLocalStochasticNoise (nvRoundFiltration r) nvMeasure 1 (nvNoise r) := by
  cases r with
  | succ m =>
    have hzero : nvNoise (m + 1) = 0 := by ext k t b; simp [nvNoise]
    rw [hzero]; exact isLocalStochasticNoise_zero (nvRoundFiltration (m + 1)) nvMeasure zero_le_one
  | zero =>
    have hmemLp : ∀ k : Fin 2, ∀ t : ℕ, MemLp (nvNoise 0 k t) 2 nvMeasure := fun k t ↦
      MemLp.of_bound (stronglyMeasurable_bool (nvNoise 0 k t)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun b ↦ by
          by_cases h : k = 0 ∧ t = 0 <;> cases b <;> simp [nvNoise, h, norm_nvUnit0])
    rw [isLocalStochasticNoise_iff]
    refine ⟨zero_le_one, fun k ↦ ?_, hmemLp, fun k t ↦ ?_, fun t k₁ k₂ hne ↦ ?_⟩
    · by_cases hk : k = 0
      · subst hk; rw [MeasureTheory.isMartingaleDifference_iff]
        refine ⟨fun n ↦ stronglyMeasurable_bool (nvNoise 0 0 n),
          fun n ↦ (hmemLp 0 n).integrable one_le_two, fun n ↦ ?_⟩
        cases n with
        | zero =>
          change nvMeasure[nvNoise 0 0 0 | ⊥] =ᵐ[nvMeasure] 0; rw [condExp_bot]
          exact Filter.Eventually.of_forall fun _ ↦ by
            rw [integral_nvMeasure]; simp [nvNoise, smul_neg]
        | succ m =>
          have hz : nvNoise 0 0 (m + 1) = 0 := by ext b; simp [nvNoise]
          rw [hz, condExp_zero]
      · have hz : nvNoise 0 k = 0 := by ext n b; simp [nvNoise, hk]
        rw [hz]; exact MeasureTheory.isMartingaleDifference_zero (nvRoundFiltration 0) nvMeasure
    · by_cases h : k = 0 ∧ t = 0
      · rcases h with ⟨rfl, rfl⟩
        have hconst : (fun ω : Bool ↦ ‖nvNoise 0 0 0 ω‖ ^ 2) = fun _ ↦ (1 : ℝ) ^ 2 := by
          ext b; cases b <;> simp [nvNoise, norm_nvUnit0_sq]
        rw [hconst, condExp_const ((nvRoundFiltration 0).le 0) ((1 : ℝ) ^ 2)]
      · have hz : (fun ω : Bool ↦ ‖nvNoise 0 k t ω‖ ^ 2) = 0 := by ext b; simp [nvNoise, h]
        rw [hz, condExp_zero]; exact Filter.Eventually.of_forall fun _ ↦ by norm_num
    · have hzero_pt : ∀ ω : Bool, ⟪nvNoise 0 k₁ t ω, nvNoise 0 k₂ t ω⟫ = 0 := fun ω ↦ by
        by_cases hk₁ : k₁ = 0
        · simp [nvNoise, show k₂ ≠ 0 from hk₁ ▸ hne.symm]
        · simp [nvNoise, hk₁]
      simp [hzero_pt]

/-- **Intended-domain joint non-vacuity of `stationary_point_bound_const_stepsize_le`**: on
`EuclideanSpace ℝ (Fin 2)` with $K = 2$ clients, $T = 2$ local steps, $R = 2$ rounds, canonical
Top-$1$ sparsification `Optimization.topKApply (Fin 2) 1` ($\delta = 2 > 1$), interior step-ahead
$\alpha_r = 1/100 \in (0, 1)$, genuinely heterogeneous smooth client objectives ($\nu = 1 > 0$,
`gradF 0 ≠ gradF 1`), and nontrivial martingale-difference noise ($\sigma = 1 > 0$), all hypotheses
of `stationary_point_bound_const_stepsize_le` hold simultaneously. -/
theorem exists_intended_domain_const_stepsize_instance :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (ℱ : ℕ → Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradF : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ξ : ℕ → Fin 2 → ℕ → Bool → EuclideanSpace ℝ (Fin 2))
      (C : ℕ → Fin 2 → Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (α : ℕ → ℝ) (L σ β ν δ η η₀ E_max ρ_max : ℝ) (w₀ : EuclideanSpace ℝ (Fin 2)),
      1 < δ ∧ 0 < σ ∧ 0 < ν ∧ 0 < α 0 ∧ α 0 < 1 ∧ gradF 0 ≠ gradF 1 ∧
      ∫ ω, ‖ξ 0 0 0 ω‖ ^ 2 ∂μ = σ ^ 2 ∧ 0 < L ∧ 0 < η ∧ η ≤ 1 ∧ 0 < η₀ ∧
      η₀ * L * (2 : ℝ) ≤ 1 / 8 ∧ 18 * β ^ 2 * (η₀ * L * (2 : ℝ)) ^ 2 ≤ 1 / 8 ∧
      η ≤ 1 / (256 * β ^ 2 * L * η₀ * (2 : ℝ)) ∧ 0 ≤ E_max ∧
      (∀ r ∈ Finset.range 2, descentResidCoeff L η (α r) η₀ 2 ≤ E_max) ∧ ρ_max < 1 ∧
      (∀ r ∈ Finset.range 2, rhoFactor δ (α r) (η₀ * L * (2 : ℝ)) ≤ ρ_max) ∧
      constTheta L β δ η η₀ E_max ρ_max 2 ≤ 1 / 2 ∧ BddBelow (Set.range (globalObj f)) ∧
      (∀ k : Fin 2, TauCeti.HasLipschitzGrad L (f k) (gradF k)) ∧
      (∀ r : ℕ, (ℱ r) 2 ≤ (ℱ (r + 1)) 0) ∧ (∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r)) ∧
      IsGradientDissimilar gradF β ν ∧
      (∀ r : ℕ, ∀ k : Fin 2,
        IsRandomContractiveCompressor δ ((ℱ r) 2) ((ℱ (r + 1)) 0) μ (C r k)) ∧
      (2 : ℝ)⁻¹ * (∑ r ∈ Finset.range 2,
          ∫ ω, ‖globalGrad gradF (sapefModel gradF ξ C α (fun _ ↦ η₀) η 2 w₀ r ω)‖ ^ 2 ∂μ) ≤
        32 * (globalObj f w₀ - globalObjInf f) / (η * η₀ * (2 : ℝ) * (2 : ℝ)) +
        128 * L * η * η₀ * σ ^ 2 / (2 : ℝ) +
        32 * (6 + 96 * L * η * η₀ * (2 : ℝ)) * η₀ ^ 2 * L ^ 2 * (2 : ℝ) * σ ^ 2 +
        32 * (84 + 1344 * L * η * η₀ * (2 : ℝ)) * η₀ ^ 2 * L ^ 2 * (2 : ℝ) ^ 2 * ν ^ 2 +
        (1 - 1 / δ) * (32 / η) * (E_max / (1 - ρ_max)) *
          ((4 * η₀ + 96 * L ^ 2 * η₀ ^ 3 * (2 : ℝ) ^ 2) * σ ^ 2 +
            (8 * η₀ * (2 : ℝ) + 1344 * L ^ 2 * η₀ ^ 3 * (2 : ℝ) ^ 3) * ν ^ 2) := by
  let shiftVec : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![nvUnit0, -nvUnit0]
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun k x ↦ ‖x - shiftVec k‖ ^ 2 / 2
  let gradF : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun k x ↦ x - shiftVec k
  let C : ℕ → Fin 2 → Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ _ x ↦ Optimization.topKApply (Fin 2) 1 x
  let α : ℕ → ℝ := fun _ ↦ 1 / 100
  have hℱ : ∀ r : ℕ, (nvRoundFiltration r) 2 ≤ (nvRoundFiltration (r + 1)) 0 :=
    fun r ↦ by cases r <;> exact le_rfl
  have hf : ∀ k : Fin 2, TauCeti.HasLipschitzGrad 1 (f k) (gradF k) :=
    fun k ↦ hasLipschitzGrad_shifted_half_norm_sq (shiftVec k)
  have hbdd : BddBelow (Set.range (globalObj f)) := by
    refine ⟨0, ?_⟩; rintro _ ⟨w, rfl⟩; rw [globalObj_apply]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ by dsimp only [f]; positivity)
  have hgradF_ne : gradF 0 ≠ gradF 1 := fun heq ↦ by
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (congrFun heq 0)
    simp [gradF, shiftVec, nvUnit0] at hcoord; norm_num at hcoord
  have hHet : IsGradientDissimilar gradF 1 1 := by
    rw [isGradientDissimilar_iff]
    refine ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
    have hglob : globalGrad gradF x = x := by
      rw [globalGrad_apply, Fin.sum_univ_two]; dsimp only [gradF, shiftVec]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_neg_eq_add]
      ext i; simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [hglob, Fin.sum_univ_two]; dsimp only [gradF, shiftVec]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_neg_eq_add]
    rw [norm_sub_sq_real, norm_add_sq_real, norm_nvUnit0_sq]; norm_num; linarith
  have hdetC : IsDetContractiveCompressor 2 (Optimization.topKApply (Fin 2) 1) := by
    simpa using isDetContractiveCompressor_topKApply (d := 2) (k := 1) le_rfl (by decide)
  have hC : ∀ r : ℕ, ∀ k : Fin 2, IsRandomContractiveCompressor 2
      ((nvRoundFiltration r) 2) ((nvRoundFiltration (r + 1)) 0) nvMeasure (C r k) := fun r _ ↦
    hdetC.isRandomContractiveCompressor_of_measurable (Optimization.measurable_topKApply (Fin 2) 1)
      (hℱ r) ((nvRoundFiltration (r + 1)).le 0) nvMeasure
  have hξ_var : ∫ ω, ‖nvNoise 0 0 0 ω‖ ^ 2 ∂nvMeasure = (1 : ℝ) ^ 2 := by
    rw [integral_nvMeasure]; simp [nvNoise, norm_nvUnit0_sq]; norm_num
  have hE_le : ∀ r ∈ Finset.range 2,
      descentResidCoeff 1 (1 / 1000) (α r) (1 / 200) 2 ≤ 11 / 1000000 := fun _ _ ↦ by
    rw [descentResidCoeff_def]; dsimp only [α]; norm_num
  have hρ_le : ∀ r ∈ Finset.range 2,
      rhoFactor 2 (α r) ((1 / 200 : ℝ) * 1 * (2 : ℝ)) ≤ 9802 / 10000 := fun _ _ ↦ by
    rw [rhoFactor_def]; dsimp only [α]; norm_num
  have hΘ : constTheta 1 1 2 (1 / 1000) (1 / 200) (11 / 1000000) (9802 / 10000) 2 ≤ 1 / 2 := by
    rw [constTheta_def]; norm_num
  refine ⟨nvMeasure, instIsProbabilityMeasureNvMeasure, nvRoundFiltration, f, gradF, nvNoise, C, α,
    1, 1, 1, 1, 2, 1 / 1000, 1 / 200, 11 / 1000000, 9802 / 10000, 0,
    by norm_num, by norm_num, by norm_num, by dsimp only [α]; norm_num,
    by dsimp only [α]; norm_num, hgradF_ne, hξ_var,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hE_le, by norm_num, hρ_le, hΘ, hbdd, hf, hℱ, isLocalStochasticNoise_nvNoise,
    hHet, hC, stationary_point_bound_const_stepsize_le (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hE_le (by norm_num) hρ_le hΘ hbdd hf hℱ
      isLocalStochasticNoise_nvNoise hHet hC⟩

end MonotonicityAndNonVacuity

end Papers.arxiv_2601_20738
end
