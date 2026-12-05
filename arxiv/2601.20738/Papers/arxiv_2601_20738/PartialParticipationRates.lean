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

public import Papers.arxiv_2601_20738.PartialParticipationDescent
public import Papers.arxiv_2601_20738.Convergence

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Partial-Participation Residual Absorption, Convergence Rates, and Monotonicity for SA-PEF

Formalization of multi-round residual-energy unrolling (`sum_ppSapef_residual_energy_le`),
residual absorption (`ppEffectiveErrorTheta`, `ppConstTheta`), decaying- and constant-stepsize
stationary-point convergence bounds for both normalized (`ppNormSapefModel`) and unmodified
(`ppSapefModel`) partial participation, and monotonicity of `ppRhoFactor` and `ppConstTheta` in
stepsize, contraction strength $\delta$, and participation rate $p = m/K$ from `arXiv:2601.20738v1`
(Remark `\label{rem:pp}`, Appendix A.3, and Appendix C) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_20738.ppEffectiveErrorTheta`,
  `Papers.arxiv_2601_20738.ppConstTheta`: partial-participation residual-absorption constants.
* `Papers.arxiv_2601_20738.sum_ppSapef_residual_energy_le`: multi-round unrolled residual-energy
  bound under partial participation.
* `Papers.arxiv_2601_20738.avg_grad_norm_sq_ppNorm_decaying_stepsize_le`,
  `Papers.arxiv_2601_20738.avg_grad_norm_sq_ppSapef_decaying_stepsize_le`: decaying-stepsize
  partial-participation convergence rates.
* `Papers.arxiv_2601_20738.stationary_point_bound_ppNorm_const_stepsize_le`,
  `Papers.arxiv_2601_20738.stationary_point_bound_ppNorm_const_stepsize_eta_le_one`,
  `Papers.arxiv_2601_20738.stationary_point_bound_ppSapef_const_stepsize_le`: constant-stepsize
  stationary-point bounds under partial participation.
* `Papers.arxiv_2601_20738.ppRhoFactor_mono_stepsize`,
  `Papers.arxiv_2601_20738.ppRhoFactor_mono_delta`,
  `Papers.arxiv_2601_20738.ppRhoFactor_antitone_participationRate`,
  `Papers.arxiv_2601_20738.ppConstTheta_mono_eta0`,
  `Papers.arxiv_2601_20738.ppConstTheta_scaled_antitone_participationRate`: monotonicity of PP
  contraction and error-absorption constants.

## Source correspondence

From `iclr2026_conference.tex` (`arXiv:2601.20738v1`):
* `\label{rem:pp}` (lines 352–363), Appendix A.3 (lines 1535–1589),
  and Appendix C (lines 1595–1603).

## Formalization Notes

See `README.md#formalization-notes` for source notes on `\label{eq:const-eta0-bound}`, and
`\label{lem:pp-descent}`.
-/

public section
noncomputable section
open Filter Finset MeasureTheory Metric Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2601_20738

/-! ### Section 1: Multi-Round PP Residual Sum, Absorption, and Convergence Rates -/

section PPRates

/-- Effective PP residual-absorption constant
$\Theta_{\mathrm{PP}} := \frac{16}{\eta}\frac{\widehat{\mathcal{E}}_{\max}}{1 -
\rho_{\max}^{\mathrm{PP}}}\,p_{\mathrm{eff}}\left(1 - \frac{1}{\delta}\right)\beta^2 d_{\max}$,
where $p_{\mathrm{eff}} = 1$ for normalized updates and $p_{\mathrm{eff}} = p$ for unnormalized
updates. -/
def ppEffectiveErrorTheta (η p_eff E_max ρ_max_pp δ β d_max : ℝ) : ℝ :=
  (16 / η) * (E_max / (1 - ρ_max_pp)) * p_eff * (1 - 1 / δ) * β ^ 2 * d_max

/-- Defining equation for `ppEffectiveErrorTheta`. -/
theorem ppEffectiveErrorTheta_def :
    ppEffectiveErrorTheta = fun (η p_eff E_max ρ_max_pp δ β d_max : ℝ) ↦
      (16 / η) * (E_max / (1 - ρ_max_pp)) * p_eff * (1 - 1 / δ) * β ^ 2 * d_max := by rfl

/-- Pointwise evaluation of `ppEffectiveErrorTheta`. -/
@[simp, grind =] theorem ppEffectiveErrorTheta_apply (η p_eff E_max ρ_max_pp δ β d_max : ℝ) :
    ppEffectiveErrorTheta η p_eff E_max ρ_max_pp δ β d_max =
      (16 / η) * (E_max / (1 - ρ_max_pp)) * p_eff * (1 - 1 / δ) * β ^ 2 * d_max := by rfl

/-- Constant-stepsize PP residual-absorption constant
$\Theta_{\mathrm{PP}} := \frac{16}{\eta}\frac{\widehat{\mathcal{E}}_{\max}}{1 -
\rho_{\max}^{\mathrm{PP}}}\,p_{\mathrm{eff}}\left(1 - \frac{1}{\delta}\right)\beta^2
\left(8\eta_0 T + 288 L^2 \eta_0^3 T^3\right)$. -/
def ppConstTheta (L β δ η η₀ p_eff E_max ρ_max_pp : ℝ) (T : ℕ) : ℝ :=
  ppEffectiveErrorTheta η p_eff E_max ρ_max_pp δ β
    (8 * η₀ * (T : ℝ) + 288 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 3)

/-- Defining equation for `ppConstTheta`. -/
theorem ppConstTheta_def :
    ppConstTheta = fun (L β δ η η₀ p_eff E_max ρ_max_pp : ℝ) (T : ℕ) ↦
      ppEffectiveErrorTheta η p_eff E_max ρ_max_pp δ β
        (8 * η₀ * (T : ℝ) + 288 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 3) := by rfl

/-- Pointwise evaluation of `ppConstTheta`. -/
@[simp, grind =] theorem ppConstTheta_apply (L β δ η η₀ p_eff E_max ρ_max_pp : ℝ) (T : ℕ) :
    ppConstTheta L β δ η η₀ p_eff E_max ρ_max_pp T =
      (16 / η) * (E_max / (1 - ρ_max_pp)) * p_eff * (1 - 1 / δ) * β ^ 2 *
        (8 * η₀ * (T : ℝ) + 288 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 3) := by rfl

private lemma avg_rate_of_weighted_sum_le {L σ ν η : ℝ} {T R : ℕ} {ηLoc : ℕ → ℝ}
    {ΔF q_min K_scale c_res : ℝ} {G_seq V_seq H_seq : ℕ → ℝ} (hR : 0 < R) (hη : 0 < η)
    (hp_out : 0 < K_scale) (hq_min : 0 < q_min)
    (hq_le : ∀ r ∈ Finset.range R, q_min ≤ ηLoc r * (T : ℝ)) (hG0 : ∀ r : ℕ, 0 ≤ G_seq r)
    (hw : ∑ r ∈ Finset.range R, ηLoc r * (T : ℝ) * G_seq r ≤
      (32 / (η * K_scale)) * (ΔF + K_scale * (c_res * (∑ r ∈ Finset.range R,
        residNoiseForcing L σ ν (ηLoc r) T) + (∑ r ∈ Finset.range R, V_seq r * σ ^ 2) +
          (∑ r ∈ Finset.range R, H_seq r * ν ^ 2)))) :
    (R : ℝ)⁻¹ * (∑ r ∈ Finset.range R, G_seq r) ≤
      stepWeightRatio ηLoc T R q_min * (32 / (η * K_scale * stepWeightSum ηLoc T R)) *
        (ΔF + K_scale * (∑ r ∈ Finset.range R, V_seq r * σ ^ 2) +
          K_scale * (∑ r ∈ Finset.range R, H_seq r * ν ^ 2) +
          K_scale * c_res * (∑ r ∈ Finset.range R,
            (4 * ηLoc r ^ 2 * (T : ℝ) + 96 * L ^ 2 * ηLoc r ^ 4 * (T : ℝ) ^ 3) * σ ^ 2) +
          K_scale * c_res * (∑ r ∈ Finset.range R,
            (8 * ηLoc r ^ 2 * (T : ℝ) ^ 2 + 1344 * L ^ 2 * ηLoc r ^ 4 * (T : ℝ) ^ 4) *
              ν ^ 2)) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  obtain ⟨hS_pos, _⟩ := one_le_stepWeightRatio hR hq_min hq_le
  have hcmp : q_min * (∑ r ∈ Finset.range R, G_seq r) ≤
      ∑ r ∈ Finset.range R, ηLoc r * (T : ℝ) * G_seq r := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right (hq_le r hr) (hG0 r)
  have hdiv := (mul_le_mul_of_nonneg_left (hcmp.trans hw)
    (inv_nonneg.mpr (mul_pos hRpos hq_min).le)).trans_eq' (by
      rw [← mul_assoc, show ((R : ℝ) * q_min)⁻¹ * q_min = (R : ℝ)⁻¹ by
        field_simp [hRpos.ne', hq_min.ne']])
  have hforc_eq : (∑ r ∈ Finset.range R, residNoiseForcing L σ ν (ηLoc r) T) =
      (∑ r ∈ Finset.range R,
        (4 * ηLoc r ^ 2 * (T : ℝ) + 96 * L ^ 2 * ηLoc r ^ 4 * (T : ℝ) ^ 3) * σ ^ 2) +
      (∑ r ∈ Finset.range R,
        (8 * ηLoc r ^ 2 * (T : ℝ) ^ 2 + 1344 * L ^ 2 * ηLoc r ^ 4 * (T : ℝ) ^ 4) * ν ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [residNoiseForcing_def]; ring
  refine hdiv.trans_eq ?_; rw [hforc_eq, stepWeightRatio_def]
  have hcoeff : ((R : ℝ) * q_min)⁻¹ * (32 / (η * K_scale)) =
      (stepWeightSum ηLoc T R / ((R : ℝ) * q_min)) *
        (32 / (η * K_scale * stepWeightSum ηLoc T R)) := by
    field_simp [hRpos.ne', hq_min.ne', hη.ne', hp_out.ne', hS_pos.ne']
  rw [← mul_assoc, hcoeff]; ring

private lemma const_stepsize_weight_eq {η₀ : ℝ} {T R : ℕ}
    (hT : 0 < (T : ℝ)) (hR : 0 < (R : ℝ)) (hη₀ : 0 < η₀) :
    stepWeightSum (fun _ ↦ η₀) T R = (R : ℝ) * (η₀ * (T : ℝ)) ∧
      stepWeightRatio (fun _ ↦ η₀) T R (η₀ * (T : ℝ)) = 1 := by
  have hS : stepWeightSum (fun _ ↦ η₀) T R = (R : ℝ) * (η₀ * (T : ℝ)) := by
    rw [stepWeightSum_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact ⟨hS, by rw [stepWeightRatio_def, hS, div_self (mul_pos hR (mul_pos hη₀ hT)).ne']⟩

section MultiRoundPPRates
variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℕ}
  {m_comp : ℕ → MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {ℱ : ℕ → Filtration ℕ mΩ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {L σ β ν δ ρ_max_pp : ℝ} {m T R : ℕ}
  {f : Fin K → E → ℝ} {g : Fin K → E → E} {M : ℕ → Ω → Finset (Fin K)}
  {ξ : ℕ → Fin K → ℕ → Ω → E} {C : ℕ → Fin K → Ω → E → E} {α ηLoc : ℕ → ℝ} {η : ℝ} {w₀ : E}

/-- **Multi-round unrolled residual-energy sum under partial participation**: unrolling
`pp_residual_energy_recursion_le` over $R$ rounds with $e_0^{(k)} = 0$ and
$\rho_r^{\mathrm{PP}} \le \rho_{\max}^{\mathrm{PP}} < 1$. -/
theorem sum_ppSapef_residual_energy_le
    (hT : 1 ≤ T) (hδ : 1 ≤ δ) (hρ_max : ρ_max_pp < 1)
    (hη0 : ∀ r ∈ Finset.range R, 0 ≤ ηLoc r)
    (hηLT : ∀ r ∈ Finset.range R, ηLoc r * L * (T : ℝ) ≤ 1 / 8)
    (hρ_le : ∀ r ∈ Finset.range R,
      ppRhoFactor (participationRate K m) δ (α r) (ηLoc r * L * (T : ℝ)) ≤ ρ_max_pp)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (g k))
    (hℱ_comp : ∀ r : ℕ, (ℱ r) T ≤ m_comp r) (hcomp_next : ∀ r : ℕ, m_comp r ≤ (ℱ (r + 1)) 0)
    (hξ : ∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r)) (hHet : IsGradientDissimilar g β ν)
    (hC : ∀ r : ℕ, ∀ k : Fin K,
      IsRandomContractiveCompressor δ ((ℱ r) T) (m_comp r) μ (C r k))
    (hM : ∀ r : ℕ, IsUniformClientSample m (m_comp r) ((ℱ (r + 1)) 0) μ (M r)) :
    ∑ r ∈ Finset.range R,
        (∫ ω, avgResidualEnergy (ppSapefResidual M g ξ C α ηLoc η T w₀ r) ω ∂μ) ≤
      (participationRate K m * (1 - 1 / δ) / (1 - ρ_max_pp)) * ∑ r ∈ Finset.range R,
        (residGradForcing L β (ηLoc r) T
            (∫ ω, ‖globalGrad g (ppSapefModel M g ξ C α ηLoc η T w₀ r ω)‖ ^ 2 ∂μ) +
          residNoiseForcing L σ ν (ηLoc r) T) := by
  cases R with
  | zero => simp
  | succ k =>
    have hp0 : 0 ≤ participationRate K m := participationRate_nonneg K m
    have hp1 := participationRate_le_one (hM 0).total_pos
      (isUniformClientSample_iff.mp (hM 0)).2.1
    have h1δ : 0 ≤ 1 - 1 / δ := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hδ)).mpr hδ)
    have hρ0 : 0 ≤ ρ_max_pp :=
      (ppRhoFactor_nonneg hp0 hp1 hδ _ _).trans (hρ_le 0 (Finset.mem_range.mpr k.zero_lt_succ))
    let Er : ℕ → ℝ := fun r ↦
      ∫ ω, avgResidualEnergy (ppSapefResidual M g ξ C α ηLoc η T w₀ r) ω ∂μ
    let Fr : ℕ → ℝ := fun r ↦ participationRate K m * (1 - 1 / δ) *
      (residGradForcing L β (ηLoc r) T
        (∫ ω, ‖globalGrad g (ppSapefModel M g ξ C α ηLoc η T w₀ r ω)‖ ^ 2 ∂μ) +
        residNoiseForcing L σ ν (ηLoc r) T)
    have hEr0 : ∀ r : ℕ, 0 ≤ Er r := fun _ ↦ integral_nonneg fun ω ↦ avgResidualEnergy_nonneg _ ω
    have hstep : ∀ r : ℕ, r + 1 < k + 1 → Er (r + 1) ≤ ρ_max_pp * Er r + Fr r := fun r hr ↦ by
      have hm : r ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_of_succ_lt hr)
      obtain ⟨hw_m, hw_L2, he_m, he_L2, _⟩ := stronglyMeasurable_and_memLp_ppSapefState
        hf (fun j _ ↦ hℱ_comp j) (fun j _ ↦ hcomp_next j) (fun j _ ↦ hξ j) (fun j _ ↦ hC j)
        (fun j _ ↦ hM j) (α := α) (ηL := ηLoc) (η := η) (w₀ := w₀) (r := r)
      have hrec := pp_residual_energy_recursion_le (hℱ_comp r) ((ℱ (r + 1)).le 0) hT hδ
        hf (hξ r) hHet (hC r) (hM r) hw_m hw_L2 he_m he_L2 (α r) (hη0 r hm) (hηLT r hm)
      dsimp only [Er, Fr]; rw [ppSapefResidual_succ]
      exact hrec.trans (add_le_add (mul_le_mul_of_nonneg_right (hρ_le r hm) (hEr0 r)) le_rfl)
    have hunroll := sum_linear_residual_recursion_le hEr0 hρ0 hρ_max hstep fun r _ ↦
      mul_nonneg (mul_nonneg hp0 h1δ) (add_nonneg
        (residGradForcing_nonneg (integral_nonneg fun _ ↦ sq_nonneg _))
        (residNoiseForcing_nonneg L σ ν (ηLoc r) T))
    rw [(by simp [Er] : Er 0 = 0), zero_div, zero_add] at hunroll
    exact hunroll.trans_eq (by dsimp only [Fr]; rw [← Finset.mul_sum]; ring)

private lemma pp_absorb_core_le {η_eff p_out p_eff E_max d_max η_step : ℝ}
    {xR_fn : Ω → E} {G_seq E_seq V_seq H_seq : ℕ → ℝ} (hK : 0 < K) (hT : 1 ≤ T) (hδ : 1 ≤ δ)
    (hL : 0 < L) (hη_eff : 0 < η_eff) (hp_out : 0 < p_out) (hE_max0 : 0 ≤ E_max)
    (hρ_max : ρ_max_pp < 1) (hη_pos : ∀ r ∈ Finset.range R, 0 < ηLoc r)
    (hηLT : ∀ r ∈ Finset.range R, ηLoc r * L * (T : ℝ) ≤ 1 / 8)
    (hcond1 : ∀ r ∈ Finset.range R, 18 * β ^ 2 * (ηLoc r * L * (T : ℝ)) ^ 2 ≤ 1 / 8)
    (hη_le : ∀ r ∈ Finset.range R, η_eff ≤ 1 / (256 * β ^ 2 * L * ηLoc r * (T : ℝ)))
    (hE_le : ∀ r ∈ Finset.range R, E_seq r ≤ E_max)
    (hρ_le : ∀ r ∈ Finset.range R,
      ppRhoFactor (participationRate K m) δ (α r) (ηLoc r * L * (T : ℝ)) ≤ ρ_max_pp)
    (hd_le : ∀ r ∈ Finset.range R,
      8 * ηLoc r * (T : ℝ) + 288 * L ^ 2 * ηLoc r ^ 3 * (T : ℝ) ^ 3 ≤ d_max)
    (hΘ : ppEffectiveErrorTheta η_eff p_eff E_max ρ_max_pp δ β d_max ≤ 1 / 2)
    (hbdd : BddBelow (Set.range (globalObj f)))
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (g k))
    (hℱ_comp : ∀ r : ℕ, (ℱ r) T ≤ m_comp r) (hcomp_next : ∀ r : ℕ, m_comp r ≤ (ℱ (r + 1)) 0)
    (hξ : ∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r)) (hHet : IsGradientDissimilar g β ν)
    (hC : ∀ r : ℕ, ∀ k : Fin K,
      IsRandomContractiveCompressor δ ((ℱ r) T) (m_comp r) μ (C r k))
    (hM : ∀ r : ℕ, IsUniformClientSample m (m_comp r) ((ℱ (r + 1)) 0) μ (M r))
    (hp_eff0 : 0 ≤ p_eff) (hxR_L2 : MemLp xR_fn 2 μ)
    (hmodel_eq : ∀ r : ℕ,
      G_seq r = ∫ ω, ‖globalGrad g (ppSapefModel M g ξ C α ηLoc η_step T w₀ r ω)‖ ^ 2 ∂μ)
    (htele : (∫ ω, globalObj f (xR_fn ω) ∂μ) - globalObj f w₀ ≤
      ∑ r ∈ Finset.range R, (p_out * ppDescentGradCoeff L β η_eff (ηLoc r) T * G_seq r +
        E_seq r * (∫ ω, avgResidualEnergy (ppSapefResidual M g ξ C α ηLoc η_step T w₀ r) ω ∂μ) +
        p_out * V_seq r * σ ^ 2 + p_out * H_seq r * ν ^ 2))
    (hp_rel : participationRate K m * E_max = p_out * (p_eff * E_max)) :
    ∑ r ∈ Finset.range R, ηLoc r * (T : ℝ) * G_seq r ≤
      (32 / (η_eff * p_out)) * ((globalObj f w₀ - globalObjInf f) +
        p_out * (p_eff * (E_max / (1 - ρ_max_pp)) * (1 - 1 / δ) *
          (∑ r ∈ Finset.range R, residNoiseForcing L σ ν (ηLoc r) T) +
          (∑ r ∈ Finset.range R, V_seq r * σ ^ 2) + (∑ r ∈ Finset.range R, H_seq r * ν ^ 2))) := by
  have h1δ : 0 ≤ 1 - 1 / δ := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hδ)).mpr hδ)
  have h1ρ : 0 < 1 - ρ_max_pp := sub_pos.mpr hρ_max
  have hinf : globalObjInf f ≤ ∫ ω, globalObj f (xR_fn ω) ∂μ :=
    (by simp [integral_const] : globalObjInf f = ∫ _ω, globalObjInf f ∂μ).trans_le
      (integral_mono (integrable_const _) (integrable_globalObj_comp hK hf hxR_L2)
        fun _ ↦ globalObjInf_le hbdd _)
  have hG0 : ∀ r : ℕ, 0 ≤ G_seq r :=
    fun r ↦ (hmodel_eq r).symm ▸ integral_nonneg fun _ ↦ sq_nonneg _
  let Sgrad : ℝ := ∑ r ∈ Finset.range R, ηLoc r * (T : ℝ) * G_seq r
  have hSgrad0 : 0 ≤ Sgrad := Finset.sum_nonneg fun r hr ↦
    mul_nonneg (mul_nonneg (hη_pos r hr).le (Nat.cast_nonneg T)) (hG0 r)
  have hsum_desc : ∑ r ∈ Finset.range R,
      (p_out * ppDescentGradCoeff L β η_eff (ηLoc r) T * G_seq r) ≤
      -(η_eff * p_out / 16) * Sgrad := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr ↦ ?_
    have hA := ppDescentGradCoeff_le hL hη_eff.le (hη_pos r hr) hT
      (isGradientDissimilar_iff.mp hHet).1 (hcond1 r hr) (hη_le r hr)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hp_out.le) (hG0 r)).trans_eq
      (by ring)
  have hres_sum := sum_ppSapef_residual_energy_le (m := m) (η := η_step) (w₀ := w₀)
    hT hδ hρ_max (fun r hr ↦ (hη_pos r hr).le) hηLT hρ_le hf hℱ_comp hcomp_next hξ hHet hC hM
  have hdecouple : ∑ r ∈ Finset.range R, E_seq r *
      (∫ ω, avgResidualEnergy (ppSapefResidual M g ξ C α ηLoc η_step T w₀ r) ω ∂μ) ≤
      E_max * ∑ r ∈ Finset.range R,
        ∫ ω, avgResidualEnergy (ppSapefResidual M g ξ C α ηLoc η_step T w₀ r) ω ∂μ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right
      (hE_le r hr) (integral_nonneg fun _ ↦ avgResidualEnergy_nonneg _ _)
  have hforc_grad : ∑ r ∈ Finset.range R, residGradForcing L β (ηLoc r) T
      (∫ ω, ‖globalGrad g (ppSapefModel M g ξ C α ηLoc η_step T w₀ r ω)‖ ^ 2 ∂μ) ≤
      β ^ 2 * d_max * Sgrad := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r hr ↦ ?_
    rw [residGradForcing_eq_mul, hmodel_eq r]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd_le r hr) (sq_nonneg β))
      (mul_nonneg (mul_nonneg (hη_pos r hr).le (Nat.cast_nonneg T))
        (integral_nonneg fun _ ↦ sq_nonneg _))
  have h1 := hdecouple.trans (mul_le_mul_of_nonneg_left hres_sum hE_max0)
  rw [Finset.sum_add_distrib] at h1
  let SG := ∑ r ∈ Finset.range R, residGradForcing L β (ηLoc r) T
    (∫ ω, ‖globalGrad g (ppSapefModel M g ξ C α ηLoc η_step T w₀ r ω)‖ ^ 2 ∂μ)
  let SN := ∑ r ∈ Finset.range R, residNoiseForcing L σ ν (ηLoc r) T
  have h2 := mul_le_mul_of_nonneg_left hforc_grad (by positivity :
    0 ≤ (16 / (η_eff * p_out)) * p_out * p_eff * (E_max / (1 - ρ_max_pp)) * (1 - 1 / δ))
  have hrew : (16 / (η_eff * p_out)) *
      (E_max * ((participationRate K m * (1 - 1 / δ) / (1 - ρ_max_pp)) * (SG + SN))) =
      (16 / (η_eff * p_out)) * p_out * p_eff * (E_max / (1 - ρ_max_pp)) * (1 - 1 / δ) * SG +
      (16 / (η_eff * p_out)) * (p_out * (p_eff * (E_max / (1 - ρ_max_pp)) *
        (1 - 1 / δ) * SN)) := by
    calc _ = (16 / (η_eff * p_out)) * (participationRate K m * E_max) *
          ((1 - 1 / δ) / (1 - ρ_max_pp)) * (SG + SN) := by ring
      _ = (16 / (η_eff * p_out)) * (p_out * (p_eff * E_max)) *
          ((1 - 1 / δ) / (1 - ρ_max_pp)) * (SG + SN) := by rw [hp_rel]
      _ = _ := by ring
  have htheta_eq : ppEffectiveErrorTheta η_eff p_eff E_max ρ_max_pp δ β d_max * Sgrad =
      (16 / (η_eff * p_out)) * p_out * p_eff * (E_max / (1 - ρ_max_pp)) * (1 - 1 / δ) *
        (β ^ 2 * d_max * Sgrad) := by
    rw [ppEffectiveErrorTheta_apply, show (16 / (η_eff * p_out)) * p_out = 16 / η_eff by
      field_simp [hp_out.ne', hη_eff.ne']]; ring
  simp only [Finset.sum_add_distrib] at htele
  have hm1 : ∑ r ∈ Finset.range R, p_out * V_seq r * σ ^ 2 =
      p_out * ∑ r ∈ Finset.range R, V_seq r * σ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hm2 : ∑ r ∈ Finset.range R, p_out * H_seq r * ν ^ 2 =
      p_out * ∑ r ∈ Finset.range R, H_seq r * ν ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmul := mul_le_mul_of_nonneg_left (by linarith : (η_eff * p_out / 16) * Sgrad ≤
      (globalObj f w₀ - globalObjInf f) + (∑ r ∈ Finset.range R, E_seq r *
        ∫ ω, avgResidualEnergy (ppSapefResidual M g ξ C α ηLoc η_step T w₀ r) ω ∂μ) +
      p_out * (∑ r ∈ Finset.range R, V_seq r * σ ^ 2) +
      p_out * (∑ r ∈ Finset.range R, H_seq r * ν ^ 2)) (by positivity : 0 ≤ 16 / (η_eff * p_out))
  rw [← mul_assoc, show (16 / (η_eff * p_out)) * (η_eff * p_out / 16) = 1 by
    field_simp [hη_eff.ne', hp_out.ne'], one_mul] at hmul
  have hE_mul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 16 / (η_eff * p_out))
  have hhalf := mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤
    1 - ppEffectiveErrorTheta η_eff p_eff E_max ρ_max_pp δ β d_max) hSgrad0
  have h2_le := mul_le_mul_of_nonneg_left (by linarith : (1 / 2) * Sgrad ≤
      (16 / (η_eff * p_out)) * ((globalObj f w₀ - globalObjInf f) +
        p_out * (p_eff * (E_max / (1 - ρ_max_pp)) * (1 - 1 / δ) * SN +
          (∑ r ∈ Finset.range R, V_seq r * σ ^ 2) + (∑ r ∈ Finset.range R, H_seq r * ν ^ 2))))
    (by norm_num : (0 : ℝ) ≤ 2)
  dsimp only [Sgrad, SN] at h2_le ⊢; exact h2_le.trans_eq' (by ring) |>.trans_eq (by ring)

/-- **General decaying-stepsize convergence rate under normalized partial participation**:
across $R > 0$ rounds with `ppNormSapefModel`, mini-batch variance reduces by $1/m$,
the optimization term slows by $1/p$, and $p$ cancels inside $\Theta_{\mathrm{PP}}$. -/
theorem avg_grad_norm_sq_ppNorm_decaying_stepsize_le {E_max d_max q_min : ℝ}
    (hT : 1 ≤ T) (hR : 0 < R) (hδ : 1 ≤ δ) (hL : 0 < L) (hη : 0 < η)
    (hq_min : 0 < q_min) (hq_le : ∀ r ∈ Finset.range R, q_min ≤ ηLoc r * (T : ℝ))
    (hη_pos : ∀ r ∈ Finset.range R, 0 < ηLoc r)
    (hηLT : ∀ r ∈ Finset.range R, ηLoc r * L * (T : ℝ) ≤ 1 / 8)
    (hcond1 : ∀ r ∈ Finset.range R, 18 * β ^ 2 * (ηLoc r * L * (T : ℝ)) ^ 2 ≤ 1 / 8)
    (hη_le : ∀ r ∈ Finset.range R, η ≤ 1 / (256 * β ^ 2 * L * ηLoc r * (T : ℝ)))
    (hE_max0 : 0 ≤ E_max) (hρ_max : ρ_max_pp < 1)
    (hE_le : ∀ r ∈ Finset.range R,
      participationRate K m * descentResidCoeff L η (α r) (ηLoc r) T ≤ E_max)
    (hρ_le : ∀ r ∈ Finset.range R,
      ppRhoFactor (participationRate K m) δ (α r) (ηLoc r * L * (T : ℝ)) ≤ ρ_max_pp)
    (hd_le : ∀ r ∈ Finset.range R,
      8 * ηLoc r * (T : ℝ) + 288 * L ^ 2 * ηLoc r ^ 3 * (T : ℝ) ^ 3 ≤ d_max)
    (hΘ : ppEffectiveErrorTheta η 1 E_max ρ_max_pp δ β d_max ≤ 1 / 2)
    (hbdd : BddBelow (Set.range (globalObj f)))
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (g k))
    (hℱ_comp : ∀ r : ℕ, (ℱ r) T ≤ m_comp r) (hcomp_next : ∀ r : ℕ, m_comp r ≤ (ℱ (r + 1)) 0)
    (hξ : ∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r)) (hHet : IsGradientDissimilar g β ν)
    (hC : ∀ r : ℕ, ∀ k : Fin K,
      IsRandomContractiveCompressor δ ((ℱ r) T) (m_comp r) μ (C r k))
    (hM : ∀ r : ℕ, IsUniformClientSample m (m_comp r) ((ℱ (r + 1)) 0) μ (M r)) :
    (R : ℝ)⁻¹ * (∑ r ∈ Finset.range R,
        ∫ ω, ‖globalGrad g (ppNormSapefModel M g ξ C α ηLoc η T m w₀ r ω)‖ ^ 2 ∂μ) ≤
      stepWeightRatio ηLoc T R q_min *
        (32 / (η * participationRate K m * stepWeightSum ηLoc T R)) *
        ((globalObj f w₀ - globalObjInf f) +
          participationRate K m *
            (∑ r ∈ Finset.range R, ppDescentVarCoeff m L η (ηLoc r) T * σ ^ 2) +
          participationRate K m *
            (∑ r ∈ Finset.range R, ppDescentHetCoeff L η (ηLoc r) T * ν ^ 2) +
          participationRate K m * ((E_max / (1 - ρ_max_pp)) * (1 - 1 / δ) *
            (∑ r ∈ Finset.range R,
              (4 * ηLoc r ^ 2 * (T : ℝ) + 96 * L ^ 2 * ηLoc r ^ 4 * (T : ℝ) ^ 3) * σ ^ 2)) +
          participationRate K m * ((E_max / (1 - ρ_max_pp)) * (1 - 1 / δ) *
            (∑ r ∈ Finset.range R,
              (8 * ηLoc r ^ 2 * (T : ℝ) ^ 2 + 1344 * L ^ 2 * ηLoc r ^ 4 * (T : ℝ) ^ 4) *
                ν ^ 2))) := by
  have hp_pos := participationRate_pos
    (isUniformClientSample_iff.mp (hM 0)).1 (isUniformClientSample_iff.mp (hM 0)).2.1
  let p := participationRate K m
  let F : ℕ → ℝ := fun r ↦
    ∫ ω, globalObj f (ppNormSapefVirtualIterate M g ξ C α ηLoc η T m w₀ r ω) ∂μ
  have htele : F R - globalObj f w₀ ≤ ∑ r ∈ Finset.range R,
      (p * ppDescentGradCoeff L β η (ηLoc r) T *
        (∫ ω, ‖globalGrad g (ppNormSapefModel M g ξ C α ηLoc η T m w₀ r ω)‖ ^ 2 ∂μ) +
        (p * descentResidCoeff L η (α r) (ηLoc r) T) *
          (∫ ω, avgResidualEnergy (ppSapefResidual M g ξ C α ηLoc (η * p) T w₀ r) ω ∂μ) +
        p * ppDescentVarCoeff m L η (ηLoc r) T * σ ^ 2 +
        p * ppDescentHetCoeff L η (ηLoc r) T * ν ^ 2) := by
    rw [show globalObj f w₀ = F 0 by
        dsimp only [F]; simp_rw [ppNormSapefVirtualIterate_zero]
        simp [integral_const, probReal_univ],
      ← Finset.sum_range_sub F R]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    obtain ⟨hw_m, hw_L2, he_m, he_L2, _⟩ := stronglyMeasurable_and_memLp_ppNormSapefState
      hf (fun j _ ↦ hℱ_comp j) (fun j _ ↦ hcomp_next j) (fun j _ ↦ hξ j) (fun j _ ↦ hC j)
      (fun j _ ↦ hM j) (α := α) (ηL := ηLoc) (η := η) (m := m) (w₀ := w₀) (r := r)
    have h1r := one_round_ppNorm_virtualIterate_descent_le (C r)
      ((hM r).mono (hℱ_comp r) le_rfl) ((ℱ (r + 1)).le 0) hT hη.le (hη_pos r hr) (hηLT r hr)
      hf (hξ r) hHet hw_m hw_L2 he_m he_L2 (α r)
    dsimp only [F, p] at h1r ⊢
    simp_rw [ppNormSapefVirtualIterate_apply, ppNormSapefModel_def, ppNormSapefResidual_def,
      ppSapefModel_succ, ppSapefResidual_succ, ← ppNormNextGlobalModel_eq_ppNextGlobalModel]
    simp_rw [ppNormSapefModel_def, ppNormSapefResidual_def] at h1r; exact h1r
  have hw := pp_absorb_core_le (m := m) (α := α) (ηLoc := ηLoc) (η_step := η * p)
    (G_seq := fun r ↦ ∫ ω, ‖globalGrad g (ppNormSapefModel M g ξ C α ηLoc η T m w₀ r ω)‖ ^ 2 ∂μ)
    (E_seq := fun r ↦ p * descentResidCoeff L η (α r) (ηLoc r) T)
    (V_seq := fun r ↦ ppDescentVarCoeff m L η (ηLoc r) T)
    (H_seq := fun r ↦ ppDescentHetCoeff L η (ηLoc r) T)
    (hM 0).total_pos hT hδ hL hη hp_pos hE_max0 hρ_max hη_pos hηLT hcond1 hη_le hE_le hρ_le hd_le
    hΘ hbdd hf hℱ_comp hcomp_next hξ hHet hC hM zero_le_one
    (stronglyMeasurable_and_memLp_ppNormSapefState hf (fun j _ ↦ hℱ_comp j)
      (fun j _ ↦ hcomp_next j) (fun j _ ↦ hξ j) (fun j _ ↦ hC j) (fun j _ ↦ hM j)
      (α := α) (ηL := ηLoc) (η := η) (m := m) (w₀ := w₀) (r := R)).2.2.2.2
    (fun _ ↦ by rw [ppNormSapefModel_def]) htele (by ring)
  exact (avg_rate_of_weighted_sum_le hR hη hp_pos hq_min hq_le
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hw).trans_eq (by ring)

/-- **General decaying-stepsize convergence rate under unmodified partial participation** (for
the rescaled virtual iterate $x_r^{\mathrm{PP}} = w_r - (\eta/p)\tilde{e}_r$ of `ppSapefModel`),
retaining the $p$-multiplier in `ppEffectiveErrorTheta` and $p^{-2}$ in `ppScaledResidCoeff`. -/
theorem avg_grad_norm_sq_ppSapef_decaying_stepsize_le {E_max d_max q_min : ℝ}
    (hT : 1 ≤ T) (hR : 0 < R) (hδ : 1 ≤ δ) (hL : 0 < L) (hη : 0 < η)
    (hq_min : 0 < q_min) (hq_le : ∀ r ∈ Finset.range R, q_min ≤ ηLoc r * (T : ℝ))
    (hη_pos : ∀ r ∈ Finset.range R, 0 < ηLoc r)
    (hηLT : ∀ r ∈ Finset.range R, ηLoc r * L * (T : ℝ) ≤ 1 / 8)
    (hcond1 : ∀ r ∈ Finset.range R, 18 * β ^ 2 * (ηLoc r * L * (T : ℝ)) ^ 2 ≤ 1 / 8)
    (hη_le : ∀ r ∈ Finset.range R, η ≤ 1 / (256 * β ^ 2 * L * ηLoc r * (T : ℝ)))
    (hE_max0 : 0 ≤ E_max) (hρ_max : ρ_max_pp < 1)
    (hE_le : ∀ r ∈ Finset.range R,
      ppScaledResidCoeff L η (participationRate K m) (α r) (ηLoc r) T ≤ E_max)
    (hρ_le : ∀ r ∈ Finset.range R,
      ppRhoFactor (participationRate K m) δ (α r) (ηLoc r * L * (T : ℝ)) ≤ ρ_max_pp)
    (hd_le : ∀ r ∈ Finset.range R,
      8 * ηLoc r * (T : ℝ) + 288 * L ^ 2 * ηLoc r ^ 3 * (T : ℝ) ^ 3 ≤ d_max)
    (hΘ : ppEffectiveErrorTheta η (participationRate K m) E_max ρ_max_pp δ β d_max ≤ 1 / 2)
    (hbdd : BddBelow (Set.range (globalObj f)))
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (g k))
    (hℱ_comp : ∀ r : ℕ, (ℱ r) T ≤ m_comp r) (hcomp_next : ∀ r : ℕ, m_comp r ≤ (ℱ (r + 1)) 0)
    (hξ : ∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r)) (hHet : IsGradientDissimilar g β ν)
    (hC : ∀ r : ℕ, ∀ k : Fin K,
      IsRandomContractiveCompressor δ ((ℱ r) T) (m_comp r) μ (C r k))
    (hM : ∀ r : ℕ, IsUniformClientSample m (m_comp r) ((ℱ (r + 1)) 0) μ (M r)) :
    (R : ℝ)⁻¹ * (∑ r ∈ Finset.range R,
        ∫ ω, ‖globalGrad g (ppSapefModel M g ξ C α ηLoc η T w₀ r ω)‖ ^ 2 ∂μ) ≤
      stepWeightRatio ηLoc T R q_min * (32 / (η * stepWeightSum ηLoc T R)) *
        ((globalObj f w₀ - globalObjInf f) +
          (∑ r ∈ Finset.range R, ppDescentVarCoeff m L η (ηLoc r) T * σ ^ 2) +
          (∑ r ∈ Finset.range R, ppDescentHetCoeff L η (ηLoc r) T * ν ^ 2) +
          participationRate K m * ((E_max / (1 - ρ_max_pp)) * (1 - 1 / δ) *
            (∑ r ∈ Finset.range R,
              (4 * ηLoc r ^ 2 * (T : ℝ) + 96 * L ^ 2 * ηLoc r ^ 4 * (T : ℝ) ^ 3) * σ ^ 2)) +
          participationRate K m * ((E_max / (1 - ρ_max_pp)) * (1 - 1 / δ) *
            (∑ r ∈ Finset.range R,
              (8 * ηLoc r ^ 2 * (T : ℝ) ^ 2 + 1344 * L ^ 2 * ηLoc r ^ 4 * (T : ℝ) ^ 4) *
                ν ^ 2))) := by
  let p := participationRate K m
  let F : ℕ → ℝ := fun r ↦
    ∫ ω, globalObj f (ppSapefScaledVirtualIterate M g ξ C α ηLoc η T m w₀ r ω) ∂μ
  have htele : F R - globalObj f w₀ ≤ ∑ r ∈ Finset.range R,
      (1 * ppDescentGradCoeff L β η (ηLoc r) T *
        (∫ ω, ‖globalGrad g (ppSapefModel M g ξ C α ηLoc η T w₀ r ω)‖ ^ 2 ∂μ) +
        ppScaledResidCoeff L η p (α r) (ηLoc r) T *
          (∫ ω, avgResidualEnergy (ppSapefResidual M g ξ C α ηLoc η T w₀ r) ω ∂μ) +
        1 * ppDescentVarCoeff m L η (ηLoc r) T * σ ^ 2 +
        1 * ppDescentHetCoeff L η (ηLoc r) T * ν ^ 2) := by
    rw [show globalObj f w₀ = F 0 by
      dsimp only [F]; simp_rw [ppSapefScaledVirtualIterate_zero]
      simp [integral_const, probReal_univ], ← Finset.sum_range_sub F R]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    obtain ⟨hw_m, hw_L2, he_m, he_L2, _⟩ := stronglyMeasurable_and_memLp_ppSapefState
      hf (fun j _ ↦ hℱ_comp j) (fun j _ ↦ hcomp_next j) (fun j _ ↦ hξ j) (fun j _ ↦ hC j)
      (fun j _ ↦ hM j) (α := α) (ηL := ηLoc) (η := η) (w₀ := w₀) (r := r)
    have h1r := one_round_ppScaledVirtualIterate_descent_le (C r)
      ((hM r).mono (hℱ_comp r) le_rfl) ((ℱ (r + 1)).le 0) hT hη.le (hη_pos r hr) (hηLT r hr)
      hf (hξ r) hHet hw_m hw_L2 he_m he_L2 (α r)
    dsimp only [F]
    simp_rw [ppSapefScaledVirtualIterate_apply, ppSapefModel_succ, ppSapefResidual_succ]
    exact h1r.trans_eq (by ring)
  have hw := pp_absorb_core_le (m := m) (α := α) (ηLoc := ηLoc) (η_step := η)
    (G_seq := fun r ↦ ∫ ω, ‖globalGrad g (ppSapefModel M g ξ C α ηLoc η T w₀ r ω)‖ ^ 2 ∂μ)
    (E_seq := fun r ↦ ppScaledResidCoeff L η p (α r) (ηLoc r) T)
    (V_seq := fun r ↦ ppDescentVarCoeff m L η (ηLoc r) T)
    (H_seq := fun r ↦ ppDescentHetCoeff L η (ηLoc r) T)
    (hM 0).total_pos hT hδ hL hη one_pos hE_max0 hρ_max hη_pos hηLT hcond1 hη_le hE_le hρ_le hd_le
    hΘ hbdd hf hℱ_comp hcomp_next hξ hHet hC hM (participationRate_nonneg K m)
    (stronglyMeasurable_and_memLp_ppSapefState hf (fun j _ ↦ hℱ_comp j)
      (fun j _ ↦ hcomp_next j) (fun j _ ↦ hξ j) (fun j _ ↦ hC j) (fun j _ ↦ hM j)
      (α := α) (ηL := ηLoc) (η := η) (w₀ := w₀) (r := R)).2.2.2.2
    (fun _ ↦ rfl) htele (by ring)
  exact (avg_rate_of_weighted_sum_le hR hη one_pos hq_min hq_le
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hw).trans_eq (by ring)

/-- **Constant-stepsize stationary-point bound under normalized partial participation**:
specializing `avg_grad_norm_sq_ppNorm_decaying_stepsize_le` to $\eta_r \equiv \eta_0$ recovers the
$O((f(w_0)-f^\star)/(\eta p \eta_0 T R))$ optimization rate, $O(L\eta\eta_0\sigma^2/m)$ mini-batch
variance reduction, and $(1 - 1/\delta)$ residual-driven floors. -/
theorem stationary_point_bound_ppNorm_const_stepsize_le {E_max η₀ : ℝ}
    (hT : 1 ≤ T) (hR : 1 ≤ R) (hδ : 1 ≤ δ) (hL : 0 < L) (hη : 0 < η) (hη₀ : 0 < η₀)
    (hs₀ : η₀ * L * (T : ℝ) ≤ 1 / 8) (hcond1 : 18 * β ^ 2 * (η₀ * L * (T : ℝ)) ^ 2 ≤ 1 / 8)
    (hη_le : η ≤ 1 / (256 * β ^ 2 * L * η₀ * (T : ℝ))) (hE_max0 : 0 ≤ E_max)
    (hE_le : ∀ r ∈ Finset.range R,
      participationRate K m * descentResidCoeff L η (α r) η₀ T ≤ E_max)
    (hρ_max : ρ_max_pp < 1)
    (hρ_le : ∀ r ∈ Finset.range R,
      ppRhoFactor (participationRate K m) δ (α r) (η₀ * L * (T : ℝ)) ≤ ρ_max_pp)
    (hΘ : ppConstTheta L β δ η η₀ 1 E_max ρ_max_pp T ≤ 1 / 2)
    (hbdd : BddBelow (Set.range (globalObj f)))
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (g k))
    (hℱ_comp : ∀ r : ℕ, (ℱ r) T ≤ m_comp r) (hcomp_next : ∀ r : ℕ, m_comp r ≤ (ℱ (r + 1)) 0)
    (hξ : ∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r)) (hHet : IsGradientDissimilar g β ν)
    (hC : ∀ r : ℕ, ∀ k : Fin K,
      IsRandomContractiveCompressor δ ((ℱ r) T) (m_comp r) μ (C r k))
    (hM : ∀ r : ℕ, IsUniformClientSample m (m_comp r) ((ℱ (r + 1)) 0) μ (M r)) :
    (R : ℝ)⁻¹ * (∑ r ∈ Finset.range R,
        ∫ ω, ‖globalGrad g (ppNormSapefModel M g ξ C α (fun _ ↦ η₀) η T m w₀ r ω)‖ ^ 2 ∂μ) ≤
      32 * (globalObj f w₀ - globalObjInf f) /
          (η * participationRate K m * η₀ * (T : ℝ) * (R : ℝ)) +
      128 * L * η * η₀ * σ ^ 2 / (m : ℝ) +
      32 * (6 + 96 * L * η * η₀ * (T : ℝ)) * η₀ ^ 2 * L ^ 2 * (T : ℝ) * σ ^ 2 +
      32 * (84 + 1344 * L * η * η₀ * (T : ℝ)) * η₀ ^ 2 * L ^ 2 * (T : ℝ) ^ 2 * ν ^ 2 +
      256 * L * η * η₀ * (T : ℝ) * ν ^ 2 +
      (1 - 1 / δ) * (32 / η) * (E_max / (1 - ρ_max_pp)) *
        ((4 * η₀ + 96 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 2) * σ ^ 2 +
          (8 * η₀ * (T : ℝ) + 1344 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 3) * ν ^ 2) := by
  have hm1 := (isUniformClientSample_iff.mp (hM 0)).1
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  rw [ppConstTheta_def] at hΘ
  obtain ⟨hS, hφ⟩ := const_stepsize_weight_eq hTpos hRpos hη₀
  refine (avg_grad_norm_sq_ppNorm_decaying_stepsize_le (ηLoc := fun _ ↦ η₀)
    (q_min := η₀ * (T : ℝ)) (d_max := 8 * η₀ * (T : ℝ) + 288 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 3)
    hT hR hδ hL hη (mul_pos hη₀ hTpos) (fun _ _ ↦ le_refl _) (fun _ _ ↦ hη₀) (fun _ _ ↦ hs₀)
    (fun _ _ ↦ hcond1) (fun _ _ ↦ hη_le) hE_max0 hρ_max hE_le hρ_le (fun _ _ ↦ le_refl _) hΘ hbdd
    hf hℱ_comp hcomp_next hξ hHet hC hM (w₀ := w₀)).trans_eq ?_
  rw [hφ, hS, one_mul]; simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ppDescentVarCoeff_apply, ppDescentHetCoeff_apply]
  have hp_pos := participationRate_pos hm1 (isUniformClientSample_iff.mp (hM 0)).2.1
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  field_simp [hη.ne', hη₀.ne', hTpos.ne', hRpos.ne', hmpos.ne', hp_pos.ne',
    (sub_pos.mpr hρ_max).ne', (zero_lt_one.trans_le hδ).ne']; ring

/-- Constant-stepsize stationary-point bound under `ppNormSapefModel` and outer-stepsize
normalization $\eta \le 1$, recovering the $O(L\eta_0\sigma^2/m)$ mini-batch variance term. -/
theorem stationary_point_bound_ppNorm_const_stepsize_eta_le_one {E_max η₀ : ℝ}
    (hT : 1 ≤ T) (hR : 1 ≤ R) (hδ : 1 ≤ δ) (hL : 0 < L) (hη : 0 < η) (hη1 : η ≤ 1) (hη₀ : 0 < η₀)
    (hs₀ : η₀ * L * (T : ℝ) ≤ 1 / 8) (hcond1 : 18 * β ^ 2 * (η₀ * L * (T : ℝ)) ^ 2 ≤ 1 / 8)
    (hη_le : η ≤ 1 / (256 * β ^ 2 * L * η₀ * (T : ℝ))) (hE_max0 : 0 ≤ E_max)
    (hE_le : ∀ r ∈ Finset.range R,
      participationRate K m * descentResidCoeff L η (α r) η₀ T ≤ E_max)
    (hρ_max : ρ_max_pp < 1)
    (hρ_le : ∀ r ∈ Finset.range R,
      ppRhoFactor (participationRate K m) δ (α r) (η₀ * L * (T : ℝ)) ≤ ρ_max_pp)
    (hΘ : ppConstTheta L β δ η η₀ 1 E_max ρ_max_pp T ≤ 1 / 2)
    (hbdd : BddBelow (Set.range (globalObj f)))
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (g k))
    (hℱ_comp : ∀ r : ℕ, (ℱ r) T ≤ m_comp r) (hcomp_next : ∀ r : ℕ, m_comp r ≤ (ℱ (r + 1)) 0)
    (hξ : ∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r)) (hHet : IsGradientDissimilar g β ν)
    (hC : ∀ r : ℕ, ∀ k : Fin K,
      IsRandomContractiveCompressor δ ((ℱ r) T) (m_comp r) μ (C r k))
    (hM : ∀ r : ℕ, IsUniformClientSample m (m_comp r) ((ℱ (r + 1)) 0) μ (M r)) :
    (R : ℝ)⁻¹ * (∑ r ∈ Finset.range R,
        ∫ ω, ‖globalGrad g (ppNormSapefModel M g ξ C α (fun _ ↦ η₀) η T m w₀ r ω)‖ ^ 2 ∂μ) ≤
      32 * (globalObj f w₀ - globalObjInf f) /
          (η * participationRate K m * η₀ * (T : ℝ) * (R : ℝ)) +
      128 * L * η₀ * σ ^ 2 / (m : ℝ) +
      32 * (6 + 96 * L * η₀ * (T : ℝ)) * η₀ ^ 2 * L ^ 2 * (T : ℝ) * σ ^ 2 +
      32 * (84 + 1344 * L * η₀ * (T : ℝ)) * η₀ ^ 2 * L ^ 2 * (T : ℝ) ^ 2 * ν ^ 2 +
      256 * L * η₀ * (T : ℝ) * ν ^ 2 +
      (1 - 1 / δ) * (32 / η) * (E_max / (1 - ρ_max_pp)) *
        ((4 * η₀ + 96 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 2) * σ ^ 2 +
          (8 * η₀ * (T : ℝ) + 1344 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 3) * ν ^ 2) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (isUniformClientSample_iff.mp (hM 0)).1
  refine (stationary_point_bound_ppNorm_const_stepsize_le hT hR hδ hL hη hη₀ hs₀ hcond1 hη_le
    hE_max0 hE_le hρ_max hρ_le hΘ hbdd hf hℱ_comp hcomp_next hξ hHet hC hM (w₀ := w₀)).trans ?_
  have h1 : 128 * L * η * η₀ * σ ^ 2 / (m : ℝ) ≤ 128 * L * η₀ * σ ^ 2 / (m : ℝ) :=
    div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (mul_nonneg hL.le hη₀.le) (sq_nonneg σ)])
      hmpos.le
  nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ L * η₀ * (T : ℝ))
    (by positivity : 0 ≤ η₀ ^ 2 * L ^ 2 * (T : ℝ))) (sq_nonneg σ),
    mul_nonneg (mul_nonneg (by positivity : 0 ≤ L * η₀ * (T : ℝ))
      (by positivity : 0 ≤ η₀ ^ 2 * L ^ 2 * (T : ℝ) ^ 2)) (sq_nonneg ν),
    mul_nonneg (by positivity : 0 ≤ L * η₀ * (T : ℝ)) (sq_nonneg ν)]

/-- **Constant-stepsize stationary-point bound under unmodified partial participation**:
specializing `avg_grad_norm_sq_ppSapef_decaying_stepsize_le` to $\eta_r \equiv \eta_0$ exhibits
the residual-induced floor scaled by `ppScaledResidCoeff` ($\propto p^{-2}$). -/
theorem stationary_point_bound_ppSapef_const_stepsize_le {E_max η₀ : ℝ}
    (hT : 1 ≤ T) (hR : 1 ≤ R) (hδ : 1 ≤ δ) (hL : 0 < L) (hη : 0 < η) (hη₀ : 0 < η₀)
    (hs₀ : η₀ * L * (T : ℝ) ≤ 1 / 8) (hcond1 : 18 * β ^ 2 * (η₀ * L * (T : ℝ)) ^ 2 ≤ 1 / 8)
    (hη_le : η ≤ 1 / (256 * β ^ 2 * L * η₀ * (T : ℝ))) (hE_max0 : 0 ≤ E_max)
    (hE_le : ∀ r ∈ Finset.range R,
      ppScaledResidCoeff L η (participationRate K m) (α r) η₀ T ≤ E_max)
    (hρ_max : ρ_max_pp < 1)
    (hρ_le : ∀ r ∈ Finset.range R,
      ppRhoFactor (participationRate K m) δ (α r) (η₀ * L * (T : ℝ)) ≤ ρ_max_pp)
    (hΘ : ppConstTheta L β δ η η₀ (participationRate K m) E_max ρ_max_pp T ≤ 1 / 2)
    (hbdd : BddBelow (Set.range (globalObj f)))
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (g k))
    (hℱ_comp : ∀ r : ℕ, (ℱ r) T ≤ m_comp r) (hcomp_next : ∀ r : ℕ, m_comp r ≤ (ℱ (r + 1)) 0)
    (hξ : ∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r)) (hHet : IsGradientDissimilar g β ν)
    (hC : ∀ r : ℕ, ∀ k : Fin K,
      IsRandomContractiveCompressor δ ((ℱ r) T) (m_comp r) μ (C r k))
    (hM : ∀ r : ℕ, IsUniformClientSample m (m_comp r) ((ℱ (r + 1)) 0) μ (M r)) :
    (R : ℝ)⁻¹ * (∑ r ∈ Finset.range R,
        ∫ ω, ‖globalGrad g (ppSapefModel M g ξ C α (fun _ ↦ η₀) η T w₀ r ω)‖ ^ 2 ∂μ) ≤
      32 * (globalObj f w₀ - globalObjInf f) / (η * η₀ * (T : ℝ) * (R : ℝ)) +
      128 * L * η * η₀ * σ ^ 2 / (m : ℝ) +
      32 * (6 + 96 * L * η * η₀ * (T : ℝ)) * η₀ ^ 2 * L ^ 2 * (T : ℝ) * σ ^ 2 +
      32 * (84 + 1344 * L * η * η₀ * (T : ℝ)) * η₀ ^ 2 * L ^ 2 * (T : ℝ) ^ 2 * ν ^ 2 +
      256 * L * η * η₀ * (T : ℝ) * ν ^ 2 +
      participationRate K m * (1 - 1 / δ) * (32 / η) * (E_max / (1 - ρ_max_pp)) *
        ((4 * η₀ + 96 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 2) * σ ^ 2 +
          (8 * η₀ * (T : ℝ) + 1344 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 3) * ν ^ 2) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (isUniformClientSample_iff.mp (hM 0)).1
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  rw [ppConstTheta_def] at hΘ
  obtain ⟨hS, hφ⟩ := const_stepsize_weight_eq hTpos hRpos hη₀
  refine (avg_grad_norm_sq_ppSapef_decaying_stepsize_le (ηLoc := fun _ ↦ η₀)
    (q_min := η₀ * (T : ℝ)) (d_max := 8 * η₀ * (T : ℝ) + 288 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 3)
    hT hR hδ hL hη (mul_pos hη₀ hTpos) (fun _ _ ↦ le_refl _) (fun _ _ ↦ hη₀) (fun _ _ ↦ hs₀)
    (fun _ _ ↦ hcond1) (fun _ _ ↦ hη_le) hE_max0 hρ_max hE_le hρ_le (fun _ _ ↦ le_refl _) hΘ hbdd
    hf hℱ_comp hcomp_next hξ hHet hC hM (w₀ := w₀)).trans_eq ?_
  rw [hφ, hS, one_mul]; simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ppDescentVarCoeff_apply, ppDescentHetCoeff_apply]
  field_simp [hη.ne', hη₀.ne', hTpos.ne', hRpos.ne', hmpos.ne', (sub_pos.mpr hρ_max).ne',
    (zero_lt_one.trans_le hδ).ne']; ring

end MultiRoundPPRates
end PPRates

/-! ### Section 2: PP Hyperparameter Monotonicity -/

section PPMonotonicity

/-- For $p \ge 0$ and $\delta \ge 1$, `ppRhoFactor` is monotone nondecreasing in $s \ge 0$. -/
theorem ppRhoFactor_mono_stepsize {p δ s₁ s₂ : ℝ} (α_r : ℝ)
    (hp : 0 ≤ p) (hδ : 1 ≤ δ) (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    ppRhoFactor p δ α_r s₁ ≤ ppRhoFactor p δ α_r s₂ := by
  have := rhoFactor_mono_stepsize α_r hδ hs₁ hs
  rw [ppRhoFactor_apply, ppRhoFactor_apply]; nlinarith

/-- For $p \ge 0$, `ppRhoFactor` is monotone nondecreasing in $\delta > 0$. -/
theorem ppRhoFactor_mono_delta {p δ₁ δ₂ : ℝ} (α_r s_r : ℝ)
    (hp : 0 ≤ p) (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) :
    ppRhoFactor p δ₁ α_r s_r ≤ ppRhoFactor p δ₂ α_r s_r := by
  have := rhoFactor_mono_delta α_r s_r hδ₁ hδ; rw [ppRhoFactor_apply, ppRhoFactor_apply]; nlinarith

/-- Whenever `rhoFactor δ α_r s_r ≤ 1`, `ppRhoFactor` is antitone in $p$. -/
theorem ppRhoFactor_antitone_participationRate {p₁ p₂ δ : ℝ} (α_r s_r : ℝ)
    (hp : p₁ ≤ p₂) (hρ : rhoFactor δ α_r s_r ≤ 1) :
    ppRhoFactor p₂ δ α_r s_r ≤ ppRhoFactor p₁ δ α_r s_r := by
  rw [ppRhoFactor_apply, ppRhoFactor_apply]; nlinarith

/-- For $\delta \ge 1$, $\eta > 0$, $p_{\mathrm{eff}} \ge 0$, $\mathcal{E}_{\max} \ge 0$,
$\rho_{\max}^{\mathrm{PP}} < 1$, `ppConstTheta` is monotone nondecreasing in $\eta_0 \ge 0$. -/
theorem ppConstTheta_mono_eta0 {L δ η p_eff E_max ρ_max_pp η₁ η₂ : ℝ} (β : ℝ) (T : ℕ)
    (hδ : 1 ≤ δ) (hη : 0 < η) (hp : 0 ≤ p_eff) (hE : 0 ≤ E_max) (hρ : ρ_max_pp < 1)
    (hη₁ : 0 ≤ η₁) (h12 : η₁ ≤ η₂) :
    ppConstTheta L β δ η η₁ p_eff E_max ρ_max_pp T ≤
      ppConstTheta L β δ η η₂ p_eff E_max ρ_max_pp T := by
  have : 0 ≤ 1 - 1 / δ := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hδ)).mpr hδ)
  have : 0 ≤ 1 - ρ_max_pp := (sub_pos.mpr hρ).le
  rw [ppConstTheta_apply, ppConstTheta_apply]; gcongr

/-- For $0 < p_1 \le p_2$, $\delta \ge 1$, and $\rho_0 < 1$, the unmodified-PP absorption
constant `ppConstTheta` increases as participation rate $p$ decreases. -/
theorem ppConstTheta_scaled_antitone_participationRate
    {L β δ η η₀ α_r p₁ p₂ : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hL : 0 ≤ L) (hη : 0 < η) (hη₀ : 0 < η₀) (hδ : 1 ≤ δ) (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂)
    (hρ : rhoFactor δ α_r (η₀ * L * (T : ℝ)) < 1) :
    ppConstTheta L β δ η η₀ p₂ (ppScaledResidCoeff L η p₂ α_r η₀ T)
        (ppRhoFactor p₂ δ α_r (η₀ * L * (T : ℝ))) T ≤
      ppConstTheta L β δ η η₀ p₁ (ppScaledResidCoeff L η p₁ α_r η₀ T)
        (ppRhoFactor p₁ δ α_r (η₀ * L * (T : ℝ))) T := by
  have h1ρ : 0 < 1 - rhoFactor δ α_r (η₀ * L * (T : ℝ)) := sub_pos.mpr hρ
  have h1δ : 0 ≤ 1 - 1 / δ := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hδ)).mpr hδ)
  have hp₂0 : 0 < p₂ := hp₁.trans_le hp₁₂
  have hE_le : ppScaledResidCoeff L η p₂ α_r η₀ T ≤ ppScaledResidCoeff L η p₁ α_r η₀ T := by
    rw [ppScaledResidCoeff_apply, ppScaledResidCoeff_apply]
    linarith [div_le_div_of_nonneg_left (show 0 ≤ L * η ^ 2 by positivity)
      (by positivity : 0 < 2 * p₁ ^ 2) (by nlinarith : 2 * p₁ ^ 2 ≤ 2 * p₂ ^ 2)]
  have hE₀ : 0 ≤ ppScaledResidCoeff L η p₂ α_r η₀ T :=
    ppScaledResidCoeff_nonneg α_r hL hη.le hp₂0.ne' hη₀ hT
  have hsimp : ∀ p : ℝ, p ≠ 0 → ppConstTheta L β δ η η₀ p (ppScaledResidCoeff L η p α_r η₀ T)
      (ppRhoFactor p δ α_r (η₀ * L * (T : ℝ))) T = (16 / η) *
      (ppScaledResidCoeff L η p α_r η₀ T / (1 - rhoFactor δ α_r (η₀ * L * (T : ℝ)))) *
      (1 - 1 / δ) * β ^ 2 * (8 * η₀ * (T : ℝ) + 288 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 3) :=
    fun p hp ↦ by
      rw [ppConstTheta_apply, ppRhoFactor_apply,
        show 1 - (1 - p + p * rhoFactor δ α_r (η₀ * L * (T : ℝ))) =
          p * (1 - rhoFactor δ α_r (η₀ * L * (T : ℝ))) by ring]
      field_simp [hp, h1ρ.ne']
  rw [hsimp p₂ hp₂0.ne', hsimp p₁ hp₁.ne']
  have hd0 : 0 ≤ 8 * η₀ * (T : ℝ) + 288 * L ^ 2 * η₀ ^ 3 * (T : ℝ) ^ 3 := by positivity
  gcongr

end PPMonotonicity

end Papers.arxiv_2601_20738
end
