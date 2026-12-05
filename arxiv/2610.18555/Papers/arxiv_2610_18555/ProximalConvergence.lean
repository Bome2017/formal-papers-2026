module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Haomin Bai, Zechao Li,
   "Last-Iterate Convergence of Clipped SGD with Linear Decay", arXiv:2610.18555 (v1),
   https://arxiv.org/abs/2610.18555v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Statistics.Estimation.FrechetMean.Basic
public import Papers.arxiv_2610_18555.ConcentrationLemmas
public import Papers.arxiv_2610_18555.OptimizationLemmas
public import TauCeti.Analysis.Convex.EffectiveDomain

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Proximal Clipped SGD Convergence Theorems (Section 3, Appendix B–C.1)

High-probability last-iterate convergence guarantees for proximal clipped SGD with linearly
decaying step sizes from Section 3, Appendix B,
and Appendix C.1 of Wei Jiang, Haomin Bai, and Zechao Li,
*Last-Iterate Convergence of Clipped SGD with Linear Decay* (`arXiv:2610.18555v1`):

* **Theorem 2**: `prox_clipped_sgd_nonsmooth_convergence`,
  last-iterate convergence of `proxClippedSgdIter` for convex `G`-Lipschitz `f` plus proper
  convex lsc regularizer `r` under heavy-tailed noise (`1 < p ≤ 2`).
* **Lemma 9**: `geometric_median_anchor_concentration`,
  high-probability `24 * σ` concentration of any measurable geometric median of
  `m = ⌈32 log(2 / δ)⌉` pilot stochastic gradients around `u0`.

## Main declarations

* `Papers.arxiv_2610_18555.prox_clipped_sgd_nonsmooth_convergence`
* `Papers.arxiv_2610_18555.geometric_median_anchor_concentration`

## Source correspondence

* Section 3.1, Appendix B: `prox_clipped_sgd_nonsmooth_convergence`.
* Section 3.2, Appendix C.1:
  `geometric_median_anchor_concentration`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Filter MeasureTheory PaperLib Set
open scoped BigOperators ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2610_18555

/-! ### 1. Shared Analytic, Measure-Theoretic, and Potential Helpers -/

section Helpers

private lemma integrable_of_integrable_norm_rpow
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Type*} [NormedAddCommGroup E] {ε : Ω → E} {p : ℝ}
    (hε_meas : StronglyMeasurable[m0] ε) (hp1 : 1 < p)
    (hεp_int : Integrable (fun ω ↦ ‖ε ω‖ ^ p) μ) : Integrable ε μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hmem_p : MemLp ε (ENNReal.ofReal p) μ := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top]
    · rw [ENNReal.toReal_ofReal hp0.le]
      have hlint : ∫⁻ ω, ‖ε ω‖ₑ ^ p ∂μ = ∫⁻ ω, ‖‖ε ω‖ ^ p‖ₑ ∂μ := lintegral_congr fun ω ↦ by
        rw [← ofReal_norm, ← ofReal_norm,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      exact hlint ▸ hεp_int.2
    · exact hε_meas.aestronglyMeasurable
  exact (hmem_p.mono_exponent (by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le)).integrable le_rfl

private lemma condExp_sub_zero_of_eq
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒢 : MeasurableSpace Ω} (hm𝒢 : 𝒢 ≤ m0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ} (hp1 : 1 < p) {g h : Ω → E}
    (hh_meas : StronglyMeasurable[𝒢] h) (hh_int : Integrable h μ)
    (hg_meas : StronglyMeasurable[m0] g)
    (hgp_int : Integrable (fun ω ↦ ‖g ω - h ω‖ ^ p) μ)
    (hg_mean : μ[g | 𝒢] =ᵐ[μ] h) :
    Integrable (fun ω ↦ g ω - h ω) μ ∧ μ[fun ω ↦ g ω - h ω | 𝒢] =ᵐ[μ] 0 := by
  have hsub_int := integrable_of_integrable_norm_rpow (hg_meas.sub (hh_meas.mono hm𝒢)) hp1 hgp_int
  have hg_int : Integrable g μ :=
    (show g = (fun ω ↦ g ω - h ω) + h by ext ω; simp) ▸ hsub_int.add hh_int
  refine ⟨hsub_int, ?_⟩
  have hce_h : μ[h | 𝒢] = h := condExp_of_stronglyMeasurable hm𝒢 hh_meas hh_int
  filter_upwards [condExp_sub hg_int hh_int 𝒢, hg_mean] with ω hs hm
  change μ[g - h | 𝒢] ω = 0; rw [hs, Pi.sub_apply, hce_h, hm, sub_self]

private lemma erealCompositeObj_min_props {E : Type*} {f : E → ℝ} {r : E → EReal} {xStar : E}
    (hr_prop : VariationalAnalysis.IsProperPotential r)
    (hmin : IsMinOn (TauCeti.erealCompositeObj f r) Set.univ xStar) :
    r xStar ≠ ⊤ ∧ ∀ u : E, r u ≠ ⊤ → f xStar + (r xStar).toReal ≤ f u + (r u).toReal := by
  obtain ⟨z₀, hz₀⟩ := hr_prop.exists_ne_top
  have hxStar_top : r xStar ≠ ⊤ := fun htop ↦ by
    have hle := hmin (mem_univ z₀)
    simp only [TauCeti.erealCompositeObj_def, htop, EReal.coe_add_top, top_le_iff] at hle
    exact EReal.add_ne_top (EReal.coe_ne_top (f z₀)) hz₀ hle
  refine ⟨hxStar_top, fun u hu ↦ ?_⟩
  have hle : TauCeti.erealCompositeObj f r xStar ≤ TauCeti.erealCompositeObj f r u :=
    hmin (mem_univ u)
  simp only [TauCeti.erealCompositeObj_def] at hle
  rwa [← EReal.coe_toReal hxStar_top (hr_prop.ne_bot xStar),
    ← EReal.coe_toReal hu (hr_prop.ne_bot u),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle

private lemma compositeObj_convexOn_dom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {r : E → EReal}
    (hf_conv : ConvexOn ℝ Set.univ f) (hr_prop : VariationalAnalysis.IsProperPotential r)
    (hr_conv : Convex ℝ {q : E × ℝ | r q.1 ≤ q.2}) :
    ConvexOn ℝ {u | r u ≠ ⊤} (fun u ↦ f u + (r u).toReal) :=
  (show (fun u ↦ f u + (r u).toReal) = TauCeti.compositeObj f r from
    funext fun u ↦ (TauCeti.compositeObj_def f r u).symm) ▸
    TauCeti.convexOn_compositeObj hf_conv hr_conv hr_prop.ne_bot

private lemma prox_continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {r : E → EReal}
    (hr_prop : VariationalAnalysis.IsProperPotential r)
    (hr_conv : Convex ℝ {q : E × ℝ | r q.1 ≤ q.2})
    (hr_lsc : LowerSemicontinuous r) {α : ℝ} (hα : 0 < α) : Continuous (prox r α) :=
  (show prox r α = VariationalAnalysis.proximalOp r (Real.toNNReal α) from
    funext fun y ↦ prox_def r α y) ▸
    (VariationalAnalysis.lipschitzWith_one_proximalOp hr_prop hr_conv hr_lsc
      (Real.toNNReal_pos.2 hα)).continuous

private lemma potentialSeq_measurable
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {step : ℕ → ℝ} {T : ℕ} {xStar : E} {x : ℕ → Ω → E}
    (hx_meas : ∀ k ≤ T, StronglyMeasurable[ℱ k] (x k)) :
    let v := weight step T
    let z := fun ω ↦ anchorSeq v (fun k ↦ x k ω) xStar
    let P := fun ω ↦ potential v (z ω) (fun k ↦ x k ω)
    let A := fun ω ↦ coeffVec step v (z ω) (fun k ↦ x k ω)
    (∀ k ≤ T, StronglyMeasurable[ℱ k] (fun ω ↦ P ω k)) ∧
    (∀ k ≤ T, StronglyMeasurable[ℱ k] (fun ω ↦ A ω k)) := by
  intro v z P A
  have hz : ∀ k ≤ T, StronglyMeasurable[ℱ k] (fun ω ↦ z ω k) := fun k hk ↦ by
    induction k with
    | zero => simpa only [z, anchorSeq_zero] using stronglyMeasurable_const
    | succ m ih =>
      simp only [z, anchorSeq_succ]
      have hm_le : m ≤ T := Nat.le_of_succ_le hk
      exact (((ih hm_le).mono (ℱ.mono (Nat.le_succ m))).const_smul _).add
        (((hx_meas m hm_le).mono (ℱ.mono (Nat.le_succ m))).const_smul _)
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simp only [P, potential_eq, bregmanHalfSq_def, div_eq_mul_inv]
    exact (((((hz k hk).sub (hx_meas k hk)).norm).pow 2).mul_const (2 : ℝ)⁻¹).const_mul (v k)
  · simp only [A, coeffVec_def]; exact ((hz k hk).sub (hx_meas k hk)).const_smul (step k * v k)

private lemma coeffVec_norm_le_of_potential_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {η R : ℝ} {T k : ℕ} {x : ℕ → E} {xStar : E}
    (hη : 0 < η) (hT : 1 ≤ T) (hx0 : ‖x 0 - xStar‖ ≤ R) (hR : 0 ≤ R) (hk : k < T)
    (hPk : potential (weight (linearDecayStepSize η T) T)
      (anchorSeq (weight (linearDecayStepSize η T) T) x xStar) x k ≤
        4 * R ^ 2 / (T : ℝ) ^ 2) :
    ‖coeffVec (linearDecayStepSize η T) (weight (linearDecayStepSize η T) T)
      (anchorSeq (weight (linearDecayStepSize η T) T) x xStar) x k‖ ≤
      4 * η * R / (T : ℝ) ^ 2 := by
  let step := linearDecayStepSize η T
  let v := weight step T
  let z := anchorSeq v x xStar
  let P := potential v z x
  have hstep_pos : ∀ j < T, 0 < step j := fun j hj ↦ linearDecayStepSize_pos hη hj
  have hwt := linear_decay_weights hη hT hx0
  have hv_k : 0 < v k := (weight_pos_and_mono hT hstep_pos).2.1 k hk.le
  have h2P_eq : 2 * P k = v k * ‖z k - x k‖ ^ 2 := by
    simp only [P, potential_eq, bregmanHalfSq_def]; ring
  have hsqrt_P : Real.sqrt (2 * P k) = Real.sqrt (v k) * ‖z k - x k‖ := by
    rw [h2P_eq, Real.sqrt_mul hv_k.le, Real.sqrt_sq (norm_nonneg _)]
  have hzx_eq : v k * ‖z k - x k‖ = Real.sqrt (v k) * Real.sqrt (2 * P k) := by
    rw [hsqrt_P, ← mul_assoc, Real.mul_self_sqrt hv_k.le]
  have hsqrt_P_le : Real.sqrt (2 * P k) ≤ 2 * Real.sqrt 2 * R / (T : ℝ) := by
    have h2P : 2 * P k ≤ 8 * R ^ 2 / (T : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_left hPk zero_le_two).trans_eq (by ring)
    have h2 : Real.sqrt (8 * R ^ 2 / (T : ℝ) ^ 2) = 2 * Real.sqrt 2 * R / (T : ℝ) := by
      rw [show 8 * R ^ 2 / (T : ℝ) ^ 2 = 2 * (2 * R / (T : ℝ)) ^ 2 by ring,
        Real.sqrt_mul zero_le_two, Real.sqrt_sq (by positivity)]; ring
    exact (Real.sqrt_le_sqrt h2P).trans_eq h2
  have hA_norm : ‖coeffVec step v z x k‖ = (step k * Real.sqrt (v k)) * Real.sqrt (2 * P k) := by
    simp only [coeffVec_def, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (hstep_pos k hk).le hv_k.le)]
    rw [mul_assoc, hzx_eq, mul_assoc]
  rw [hA_norm]
  calc (step k * Real.sqrt (v k)) * Real.sqrt (2 * P k)
      ≤ (Real.sqrt 2 * η / (T : ℝ)) * (2 * Real.sqrt 2 * R / (T : ℝ)) :=
        mul_le_mul (hwt.2.2.2.2.2 k hk) hsqrt_P_le (Real.sqrt_nonneg _) (by positivity)
    _ = 4 * η * R / (T : ℝ) ^ 2 := by
        rw [show (Real.sqrt 2 * η / (T : ℝ)) * (2 * Real.sqrt 2 * R / (T : ℝ)) =
          2 * (Real.sqrt 2 * Real.sqrt 2) * η * R / (T : ℝ) ^ 2 by ring,
          Real.mul_self_sqrt zero_le_two]; ring

private lemma budget_mul_T_le {σ p ℓ lam : ℝ} {T : ℕ}
    (hσ : 0 ≤ σ) (hp1 : 1 < p) (hℓ : 0 < ℓ) (hT : 1 ≤ T)
    (hlam_ge : σ * ((T : ℝ) / ℓ) ^ (1 / p) ≤ lam) (hlam : 0 < lam) :
    2 * σ ^ p * (T : ℝ) * lam ^ (1 - p) ≤ 2 * lam * ℓ ∧
      2 * σ ^ p * (T : ℝ) * lam ^ (2 - p) ≤ 2 * lam ^ 2 * ℓ := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hσp : σ ^ p * (T : ℝ) ≤ lam ^ p * ℓ := by
    rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · rw [Real.zero_rpow hp0.ne', zero_mul]
      exact mul_nonneg (Real.rpow_nonneg hlam.le p) hℓ.le
    · have hpow := Real.rpow_le_rpow (by positivity) hlam_ge hp0.le
      rw [Real.mul_rpow hσ_pos.le (Real.rpow_nonneg (div_pos hT_pos hℓ).le _),
        ← Real.rpow_mul (div_pos hT_pos hℓ).le, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
      have hmul := mul_le_mul_of_nonneg_right hpow hℓ.le
      rwa [mul_assoc, div_mul_cancel₀ _ hℓ.ne'] at hmul
  have h1 : lam ^ p * lam ^ (1 - p) = lam := by
    rw [← Real.rpow_add hlam, add_sub_cancel, Real.rpow_one]
  have h2 : lam ^ p * lam ^ (2 - p) = lam ^ 2 := by
    rw [← Real.rpow_add hlam, add_sub_cancel, Real.rpow_two]
  refine ⟨?_, ?_⟩
  · calc 2 * σ ^ p * (T : ℝ) * lam ^ (1 - p) = 2 * (σ ^ p * (T : ℝ)) * lam ^ (1 - p) := by ring
      _ ≤ 2 * (lam ^ p * ℓ) * lam ^ (1 - p) := by gcongr
      _ = 2 * (lam ^ p * lam ^ (1 - p)) * ℓ := by ring
      _ = 2 * lam * ℓ := by rw [h1]
  · calc 2 * σ ^ p * (T : ℝ) * lam ^ (2 - p) = 2 * (σ ^ p * (T : ℝ)) * lam ^ (2 - p) := by ring
      _ ≤ 2 * (lam ^ p * ℓ) * lam ^ (2 - p) := by gcongr
      _ = 2 * (lam ^ p * lam ^ (2 - p)) * ℓ := by ring
      _ = 2 * lam ^ 2 * ℓ := by rw [h2]

private lemma nonneg_clip_sq_tail_bound
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {E : Type*} [NormedAddCommGroup E]
    (T : ℕ) (ℓ : ℝ) {lam V : ℝ} (hlam : 0 < lam) (hV : 0 ≤ V) {e : ℕ → Ω → E}
    (he_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (e k))
    (he_bdd : ∀ k < T, ∀ᵐ ω ∂μ, ‖e k ω‖ ≤ (3 / 2) * lam)
    (he_var : ∀ k < T, μ[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ V) :
    μ.real {ω | 2 * (V * (T : ℝ)) + (3 * lam ^ 2) * ℓ <
      ∑ k ∈ Finset.range T, ‖e k ω‖ ^ 2} ≤ Real.exp (-ℓ) := by
  refine (nonneg_adapted_sum_tail_bound T (u := ℓ) (by positivity) (by positivity)
    (X := fun k ω ↦ ‖e k ω‖ ^ 2) (m := fun _ _ ↦ V)
    (fun k hk ↦ (he_meas k hk).norm.pow 2) (fun k hk ↦ ?_)
    (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ ae_of_all _ fun _ ↦ hV) he_var
    (ae_of_all _ fun _ ↦ by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm])).1
  filter_upwards [he_bdd k hk] with ω hω
  exact ⟨sq_nonneg _, (pow_le_pow_left₀ (norm_nonneg _) hω 2).trans (by nlinarith [sq_nonneg lam])⟩

private lemma freedman_inner_max_tail_bound
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : ℕ) (C_W C_ξ : ℝ) {V u : ℝ} (hCW : 0 ≤ C_W) (hCξ : 0 ≤ C_ξ) (hV : 0 ≤ V) (hu : 0 < u)
    {W ξ : ℕ → Ω → E}
    (hW_meas : ∀ k < T, StronglyMeasurable[ℱ k] (W k))
    (hW_bdd : ∀ k < T, ∀ ω, ‖W k ω‖ ≤ C_W)
    (hξ_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_bdd : ∀ k < T, ∀ᵐ ω ∂μ, ‖ξ k ω‖ ≤ C_ξ)
    (hξ_mean : ∀ k < T, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hξ_var : ∀ k < T, μ[fun ω ↦ ‖ξ k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ V) :
    μ.real {ω | ∃ s ≤ T, Real.sqrt (2 * ((T : ℝ) * C_W ^ 2 * V) * u) + 2 * (C_W * C_ξ) * u <
      ∑ k ∈ Finset.range s, ⟪W k ω, ξ k ω⟫_ℝ} ≤ Real.exp (-u) := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ ⟪W k ω, ξ k ω⟫_ℝ
  have hY_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (Y k) := fun k hk ↦
    Continuous.comp_stronglyMeasurable (g := fun q : E × E ↦ ⟪q.1, q.2⟫_ℝ) (by fun_prop)
      (((hW_meas k hk).mono (ℱ.mono (Nat.le_succ k))).prodMk (hξ_meas k hk))
  have hY_bdd : ∀ k < T, ∀ᵐ ω ∂μ, |Y k ω| ≤ C_W * C_ξ := fun k hk ↦ by
    filter_upwards [hξ_bdd k hk] with ω hξω
    exact (abs_real_inner_le_norm (W k ω) (ξ k ω)).trans
      (mul_le_mul (hW_bdd k hk ω) hξω (norm_nonneg _) hCW)
  have hY_mean : ∀ k < T, μ[Y k | ℱ k] =ᵐ[μ] 0 := fun k hk ↦ by
    have hξ_int : Integrable (ξ k) μ :=
      Integrable.of_bound ((hξ_meas k hk).mono (ℱ.le (k + 1))).aestronglyMeasurable C_ξ
        (hξ_bdd k hk)
    have hY_int : Integrable (Y k) μ :=
      Integrable.of_bound ((hY_meas k hk).mono (ℱ.le (k + 1))).aestronglyMeasurable (C_W * C_ξ)
        (by filter_upwards [hY_bdd k hk] with ω hω; simpa only [Real.norm_eq_abs] using hω)
    filter_upwards [condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) (hW_meas k hk) hY_int
      hξ_int, hξ_mean k hk] with ω hp hm
    simp only [Pi.zero_apply] at hm ⊢
    have hp' : μ[Y k | ℱ k] ω = ⟪W k ω, μ[ξ k | ℱ k] ω⟫_ℝ := hp
    rw [hp', hm, inner_zero_right]
  have hY_var : ∀ᵐ ω ∂μ,
      ∑ k ∈ Finset.range T, (μ[fun ω' ↦ (Y k ω') ^ 2 | ℱ k]) ω ≤ (T : ℝ) * C_W ^ 2 * V := by
    have hterm : ∀ k ∈ Finset.range T,
        ∀ᵐ ω ∂μ, (μ[fun ω' ↦ (Y k ω') ^ 2 | ℱ k]) ω ≤ C_W ^ 2 * V := fun k hk ↦ by
      have hkT : k < T := Finset.mem_range.1 hk
      have hY2_int : Integrable (fun ω ↦ (Y k ω) ^ 2) μ :=
        Integrable.of_bound (((hY_meas k hkT).mono (ℱ.le (k + 1))).pow 2).aestronglyMeasurable
          ((C_W * C_ξ) ^ 2) (by
            filter_upwards [hY_bdd k hkT] with ω hω
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
      have hξ2_int : Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2) μ :=
        Integrable.of_bound (((hξ_meas k hkT).mono (ℱ.le (k + 1))).norm.pow 2).aestronglyMeasurable
          (C_ξ ^ 2) (by
            filter_upwards [hξ_bdd k hkT] with ω hω
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2)
      have hpt : (fun ω ↦ (Y k ω) ^ 2) ≤ᵐ[μ] (C_W ^ 2) • fun ω ↦ ‖ξ k ω‖ ^ 2 :=
        ae_of_all _ fun ω ↦ by
          have h1 := (abs_real_inner_le_norm (W k ω) (ξ k ω)).trans
            (mul_le_mul_of_nonneg_right (hW_bdd k hkT ω) (norm_nonneg _))
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rwa [sq_abs, mul_pow] at h2
      have hmono := condExp_mono (m := ℱ k) hY2_int (hξ2_int.smul (C_W ^ 2)) hpt
      have hsm := condExp_smul (μ := μ) (C_W ^ 2) (fun ω ↦ ‖ξ k ω‖ ^ 2) (ℱ k)
      filter_upwards [hmono, hsm, hξ_var k hkT] with ω hm hs hv
      have hs' : μ[(C_W ^ 2) • fun ω' ↦ ‖ξ k ω'‖ ^ 2 | ℱ k] ω =
          C_W ^ 2 * μ[fun ω' ↦ ‖ξ k ω'‖ ^ 2 | ℱ k] ω := hs
      exact hm.trans (hs'.symm ▸ mul_le_mul_of_nonneg_left hv (sq_nonneg C_W))
    filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range T))).2 hterm] with ω hω
    calc ∑ k ∈ Finset.range T, (μ[fun ω' ↦ (Y k ω') ^ 2 | ℱ k]) ω
        ≤ ∑ _k ∈ Finset.range T, C_W ^ 2 * V := Finset.sum_le_sum hω
      _ = (T : ℝ) * C_W ^ 2 * V := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  exact (freedman_martingale_max_bound T (mul_nonneg hCW hCξ)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg T) (sq_nonneg C_W)) hV) hu
    hY_meas hY_mean hY_bdd hY_var).1

private lemma freedman_sqrt_tail_le {a lam ℓ V x : ℝ} {T : ℕ}
    (ha : 0 ≤ a) (hlam : 0 ≤ lam) (hℓ : 0 ≤ ℓ) (hVT : V * (T : ℝ) ≤ 2 * lam ^ 2 * ℓ)
    (hx : x ≤ Real.sqrt (2 * ((T : ℝ) * a ^ 2 * V) * ℓ) + 2 * (a * (3 * lam)) * ℓ) :
    x ≤ 8 * a * lam * ℓ := by
  have harg : 2 * ((T : ℝ) * a ^ 2 * V) * ℓ ≤ (2 * a * lam * ℓ) ^ 2 := by
    calc 2 * ((T : ℝ) * a ^ 2 * V) * ℓ = 2 * a ^ 2 * (V * (T : ℝ)) * ℓ := by ring
      _ ≤ 2 * a ^ 2 * (2 * lam ^ 2 * ℓ) * ℓ := by gcongr
      _ = (2 * a * lam * ℓ) ^ 2 := by ring
  linarith [(Real.sqrt_le_sqrt harg).trans_eq (Real.sqrt_sq (by positivity))]

private lemma potential_prefix_closed_step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T m : ℕ} (hs : m + 1 ≤ T)
    {R η lam ℓ B C P0 P_next Δ : ℝ}
    (hη : 0 ≤ η) (hlam : 0 ≤ lam) (hℓ : 1 < ℓ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hBT : B * (T : ℝ) ≤ 2 * lam * ℓ) (hηlam : η * lam * ℓ ≤ R / 128)
    (hηC : η ^ 2 * C * (T : ℝ) ≤ 4 * R ^ 2 / 128 ^ 2)
    {step v : ℕ → ℝ} {e b ξ A : ℕ → E}
    (hP0 : P0 ≤ R ^ 2 / (T : ℝ) ^ 2)
    (hstep_v : ∀ k < T, 2 * step k ^ 2 * v (k + 1) ≤ 4 * η ^ 2 / (T : ℝ) ^ 2)
    (hpre_nonneg : 0 ≤ step m * v (m + 1) * Δ)
    (hpre_le : P_next + step m * v (m + 1) * Δ ≤
      P0 + ∑ k ∈ Finset.range (m + 1), v (k + 1) * (step k ^ 2 * (‖e k‖ ^ 2 + C)) +
        ∑ k ∈ Finset.range (m + 1), ⟪e k, A k⟫_ℝ)
    (he_split : ∀ k ≤ m, e k = b k + ξ k)
    (hb_le : ∀ k < T, ‖b k‖ ≤ B)
    (hA_le : ∀ k ≤ m, ‖A k‖ ≤ 4 * η * R / (T : ℝ) ^ 2)
    (hM_le : ∑ k ∈ Finset.range (m + 1), ⟪A k, ξ k⟫_ℝ ≤ 32 * η * R * lam * ℓ / (T : ℝ) ^ 2)
    (hQ_le : ∑ k ∈ Finset.range (m + 1), ‖e k‖ ^ 2 ≤ 7 * lam ^ 2 * ℓ) :
    P_next + step m * v (m + 1) * Δ ≤ 2 * R ^ 2 / (T : ℝ) ^ 2 ∧
      P_next ≤ 4 * R ^ 2 / (T : ℝ) ^ 2 := by
  have hR_nn : 0 ≤ R := by linarith [mul_nonneg (mul_nonneg hη hlam) (zero_lt_one.trans hℓ).le]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le (Nat.succ_pos m) hs)
  have hsum_err :
      ∑ k ∈ Finset.range (m + 1), ⟪e k, A k⟫_ℝ ≤ (40 / 128 : ℝ) * (R ^ 2 / (T : ℝ) ^ 2) := by
    have hsplit : ∑ k ∈ Finset.range (m + 1), ⟪e k, A k⟫_ℝ =
        ∑ k ∈ Finset.range (m + 1), ⟪b k, A k⟫_ℝ + ∑ k ∈ Finset.range (m + 1), ⟪A k, ξ k⟫_ℝ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [he_split k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), inner_add_left,
        real_inner_comm (A k) (ξ k)]
    have hbias :
        ∑ k ∈ Finset.range (m + 1), ⟪b k, A k⟫_ℝ ≤ (8 / 128 : ℝ) * (R ^ 2 / (T : ℝ) ^ 2) := by
      have hterm : ∀ k ∈ Finset.range (m + 1), ⟪b k, A k⟫_ℝ ≤ B * (4 * η * R / (T : ℝ) ^ 2) :=
        fun k hk ↦ (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hb_le k ((Finset.mem_range.1 hk).trans_le hs))
            (hA_le k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) (norm_nonneg _) hB))
      calc ∑ k ∈ Finset.range (m + 1), ⟪b k, A k⟫_ℝ
          ≤ ((m + 1 : ℕ) : ℝ) * (B * (4 * η * R / (T : ℝ) ^ 2)) :=
            (Finset.sum_le_sum hterm).trans_eq (by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
        _ ≤ (T : ℝ) * (B * (4 * η * R / (T : ℝ) ^ 2)) := by gcongr
        _ = 4 * R * (η * (B * (T : ℝ))) / (T : ℝ) ^ 2 := by ring
        _ ≤ 4 * R * (η * (2 * lam * ℓ)) / (T : ℝ) ^ 2 := by gcongr
        _ = 8 * R * (η * lam * ℓ) / (T : ℝ) ^ 2 := by ring
        _ ≤ 8 * R * (R / 128) / (T : ℝ) ^ 2 := by gcongr
        _ = (8 / 128 : ℝ) * (R ^ 2 / (T : ℝ) ^ 2) := by ring
    have hmart :
        ∑ k ∈ Finset.range (m + 1), ⟪A k, ξ k⟫_ℝ ≤ (32 / 128 : ℝ) * (R ^ 2 / (T : ℝ) ^ 2) :=
      calc ∑ k ∈ Finset.range (m + 1), ⟪A k, ξ k⟫_ℝ ≤ 32 * R * (η * lam * ℓ) / (T : ℝ) ^ 2 := by
            simpa only [mul_assoc, mul_left_comm] using hM_le
        _ ≤ 32 * R * (R / 128) / (T : ℝ) ^ 2 := by gcongr
        _ = (32 / 128 : ℝ) * (R ^ 2 / (T : ℝ) ^ 2) := by ring
    linarith
  have hsum_quad :
      ∑ k ∈ Finset.range (m + 1), v (k + 1) * (step k ^ 2 * (‖e k‖ ^ 2 + C)) ≤
        (22 / 128 ^ 2 : ℝ) * (R ^ 2 / (T : ℝ) ^ 2) := by
    have hterm : ∀ k ∈ Finset.range (m + 1),
        v (k + 1) * (step k ^ 2 * (‖e k‖ ^ 2 + C)) ≤
          (2 * η ^ 2 / (T : ℝ) ^ 2) * (‖e k‖ ^ 2 + C) := fun k hk ↦ by
      have hq := hstep_v k ((Finset.mem_range.1 hk).trans_le hs)
      rw [show v (k + 1) * (step k ^ 2 * (‖e k‖ ^ 2 + C)) =
        (2 * step k ^ 2 * v (k + 1)) / 2 * (‖e k‖ ^ 2 + C) by ring]
      exact mul_le_mul_of_nonneg_right (by
        calc (2 * step k ^ 2 * v (k + 1)) / 2 ≤ (4 * η ^ 2 / (T : ℝ) ^ 2) / 2 := by gcongr
          _ = 2 * η ^ 2 / (T : ℝ) ^ 2 := by ring) (by positivity)
    have hηlam2 : η ^ 2 * lam ^ 2 * ℓ ≤ R ^ 2 / 128 ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hηlam 2
      calc η ^ 2 * lam ^ 2 * ℓ = (η * lam * ℓ) ^ 2 / ℓ := by field_simp [(zero_lt_one.trans hℓ).ne']
        _ ≤ (R / 128) ^ 2 / 1 := div_le_div₀ (by positivity) h1 zero_lt_one hℓ.le
        _ = R ^ 2 / 128 ^ 2 := by ring
    calc ∑ k ∈ Finset.range (m + 1), v (k + 1) * (step k ^ 2 * (‖e k‖ ^ 2 + C))
        ≤ (2 * η ^ 2 / (T : ℝ) ^ 2) *
            (∑ k ∈ Finset.range (m + 1), ‖e k‖ ^ 2 + ((m + 1 : ℕ) : ℝ) * C) :=
          (Finset.sum_le_sum hterm).trans_eq (by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul])
      _ ≤ (2 * η ^ 2 / (T : ℝ) ^ 2) * (7 * lam ^ 2 * ℓ + (T : ℝ) * C) := by gcongr
      _ = (14 * (η ^ 2 * lam ^ 2 * ℓ) + 2 * (η ^ 2 * C * (T : ℝ))) / (T : ℝ) ^ 2 := by ring
      _ ≤ (14 * (R ^ 2 / 128 ^ 2) + 2 * (4 * R ^ 2 / 128 ^ 2)) / (T : ℝ) ^ 2 := by gcongr
      _ = (22 / 128 ^ 2 : ℝ) * (R ^ 2 / (T : ℝ) ^ 2) := by ring
  have hmul : (1 + 40 / 128 + 22 / 128 ^ 2 : ℝ) * (R ^ 2 / (T : ℝ) ^ 2) ≤
      2 * (R ^ 2 / (T : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hmain : P_next + step m * v (m + 1) * Δ ≤ 2 * R ^ 2 / (T : ℝ) ^ 2 := by
    have hP0' : P0 ≤ 1 * (R ^ 2 / (T : ℝ) ^ 2) := by simpa only [one_mul] using hP0
    have h2 : 2 * (R ^ 2 / (T : ℝ) ^ 2) = 2 * R ^ 2 / (T : ℝ) ^ 2 := by ring
    linarith
  have h2le4 : 2 * R ^ 2 / (T : ℝ) ^ 2 ≤ 4 * R ^ 2 / (T : ℝ) ^ 2 := by gcongr; norm_num
  have h4 : P_next ≤ 4 * R ^ 2 / (T : ℝ) ^ 2 := by linarith
  exact ⟨hmain, h4⟩

private lemma div_mul_rpow_inv_eq {ℓ T p : ℝ} (hℓ : 0 < ℓ) (hT : 0 < T) (hp : 0 < p) :
    (ℓ / T) * (T / ℓ) ^ (1 / p) = (ℓ / T) ^ ((p - 1) / p) := by
  rw [show T / ℓ = (ℓ / T)⁻¹ from (inv_div ℓ T).symm,
    Real.inv_rpow (div_nonneg hℓ.le hT.le), ← Real.rpow_neg (div_nonneg hℓ.le hT.le)]
  conv_lhs => enter [1]; rw [← Real.rpow_one (ℓ / T)]
  rw [← Real.rpow_add (div_pos hℓ hT)]; congr 1; field_simp [hp.ne']; ring

private lemma log_div_gt_one {c δ : ℝ} (hc : 4 ≤ c) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 < Real.log (c / δ) := by
  have hc_lt : c < c / δ := (lt_div_iff₀ hδ0).2 (by nlinarith)
  have hexp_lt : Real.exp 1 < c := lt_of_lt_of_le (lt_trans Real.exp_one_lt_three (by norm_num)) hc
  have h1 : 1 < Real.log c := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp_lt
  exact h1.trans (Real.log_lt_log (by positivity) hc_lt)

private lemma exp_neg_log_div {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    Real.exp (-Real.log (c / δ)) = δ / c := by
  rw [Real.exp_neg, Real.exp_log (div_pos hc hδ), inv_div]

private lemma null_ball_real_zero {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {P : ℕ → Ω → Prop} (T : ℕ) (hP : ∀ k ∈ Finset.range T, ∀ᵐ ω ∂μ, P k ω) :
    μ.real {ω | ¬ ∀ k ∈ Finset.range T, P k ω} = 0 := by
  have hae : μ {ω | ¬ ∀ k ∈ Finset.range T, P k ω} = 0 :=
    (ae_ball_iff (Finset.countable_toSet (Finset.range T))).2 hP
  rw [measureReal_def, hae, ENNReal.toReal_zero]

private lemma measureReal_ge_one_sub_of_subset {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {G B : Set Ω} {b : ℝ} (hsub : Gᶜ ⊆ B)
    (hB : μ.real B ≤ b) : 1 - b ≤ μ.real G := by
  have huniv : μ.real Set.univ ≤ μ.real G + μ.real Gᶜ := by
    rw [← Set.union_compl_self G]; exact measureReal_union_le G Gᶜ
  rw [probReal_univ] at huniv
  linarith [(measureReal_mono hsub).trans hB]

private lemma last_iterate_subopt_of_potential_bound
    {E : Type*} [NormedAddCommGroup E]
    {step v : ℕ → ℝ} {z x : ℕ → E} {R η D Δ : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hR : 0 < R) (hη_pos : 0 < η) (hD_pos : 0 < D) (hη : η = R / (128 * D))
    (hstep_last : step (T - 1) = η / (T : ℝ)) (hv_last : v T = 1)
    (hP_bound : potential v z x T + step (T - 1) * v T * Δ ≤ 2 * R ^ 2 / (T : ℝ) ^ 2) :
    Δ ≤ 256 * R * D / (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hP_nonneg : 0 ≤ potential v z x T := by
    rw [potential_eq, hv_last, one_mul]
    exact bregmanHalfSq_nonneg _ _
  have hlast : Δ * (η / (T : ℝ)) ≤ 2 * R ^ 2 / (T : ℝ) ^ 2 := by
    calc Δ * (η / (T : ℝ)) = step (T - 1) * v T * Δ := by rw [hstep_last, hv_last]; ring
      _ ≤ 2 * R ^ 2 / (T : ℝ) ^ 2 := by linarith
  calc Δ ≤ (2 * R ^ 2 / (T : ℝ) ^ 2) / (η / (T : ℝ)) :=
        (le_div_iff₀ (div_pos hη_pos hT_pos)).2 hlast
    _ = 256 * R * D / (T : ℝ) := by
        rw [hη]; field_simp [hR.ne', hD_pos.ne', hT_pos.ne']; ring

end Helpers

/-! ### 2. Theorem 2: Nonsmooth Composite Proximal Clipped SGD -/

section NonsmoothTheorem

private lemma ns_rate_ineqs {G R σ p ℓ lam H : ℝ} {T : ℕ}
    (hG : 0 ≤ G) (hR : 0 ≤ R) (hσ : 0 ≤ σ) (hp1 : 1 < p) (hT : 1 ≤ T) (hℓ : 0 < ℓ)
    (hlam : lam = max (2 * G) (σ * ((T : ℝ) / ℓ) ^ (1 / p)))
    (hH : H = G * Real.sqrt (T : ℝ) + lam * ℓ) :
    256 * R * H / (T : ℝ) ≤
      256 * G * R / Real.sqrt (T : ℝ) + 512 * G * R * ℓ / (T : ℝ) +
        256 * σ * R * (ℓ / (T : ℝ)) ^ ((p - 1) / p) ∧
    (ℓ ^ 2 ≤ (T : ℝ) →
      256 * G * R / Real.sqrt (T : ℝ) + 512 * G * R * ℓ / (T : ℝ) +
        256 * σ * R * (ℓ / (T : ℝ)) ^ ((p - 1) / p) ≤
      768 * G * R / Real.sqrt (T : ℝ) + 256 * σ * R * (ℓ / (T : ℝ)) ^ ((p - 1) / p)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hT_pos
  have hsqrt_div : Real.sqrt (T : ℝ) / (T : ℝ) = 1 / Real.sqrt (T : ℝ) := by
    rw [div_eq_div_iff hT_pos.ne' hsqrt_pos.ne', one_mul, Real.mul_self_sqrt hT_pos.le]
  have hlam_le : lam ≤ 2 * G + σ * ((T : ℝ) / ℓ) ^ (1 / p) :=
    hlam ▸ max_le_add_of_nonneg (by positivity) (by positivity)
  refine ⟨?_, fun hℓ2 ↦ ?_⟩
  · calc 256 * R * H / (T : ℝ)
        = 256 * G * R * (Real.sqrt (T : ℝ) / (T : ℝ)) + 256 * R * lam * (ℓ / (T : ℝ)) := by
            rw [hH]; ring
      _ = 256 * G * R / Real.sqrt (T : ℝ) + 256 * R * lam * (ℓ / (T : ℝ)) := by
            rw [hsqrt_div]; ring
      _ ≤ 256 * G * R / Real.sqrt (T : ℝ) +
            256 * R * (2 * G + σ * ((T : ℝ) / ℓ) ^ (1 / p)) * (ℓ / (T : ℝ)) := by gcongr
      _ = 256 * G * R / Real.sqrt (T : ℝ) + 512 * G * R * ℓ / (T : ℝ) +
            256 * σ * R * ((ℓ / (T : ℝ)) * ((T : ℝ) / ℓ) ^ (1 / p)) := by ring
      _ = 256 * G * R / Real.sqrt (T : ℝ) + 512 * G * R * ℓ / (T : ℝ) +
            256 * σ * R * (ℓ / (T : ℝ)) ^ ((p - 1) / p) := by
          rw [div_mul_rpow_inv_eq hℓ hT_pos (zero_lt_one.trans hp1)]
  · have hdiv_le : ℓ / (T : ℝ) ≤ 1 / Real.sqrt (T : ℝ) :=
      (div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le hℓ2) hT_pos.le).trans_eq hsqrt_div
    have hterm : 512 * G * R * ℓ / (T : ℝ) ≤ 512 * G * R / Real.sqrt (T : ℝ) := by
      calc 512 * G * R * ℓ / (T : ℝ) = (512 * G * R) * (ℓ / (T : ℝ)) := by ring
        _ ≤ (512 * G * R) * (1 / Real.sqrt (T : ℝ)) := by gcongr
        _ = 512 * G * R / Real.sqrt (T : ℝ) := by ring
    linarith [show 256 * G * R / Real.sqrt (T : ℝ) + 512 * G * R / Real.sqrt (T : ℝ) =
      768 * G * R / Real.sqrt (T : ℝ) by ring]

/-- **Theorem 2**: High-probability last-iterate convergence of
proximal clipped SGD (`proxClippedSgdIter`) with linearly decaying learning rate for nonsmooth
convex `G`-Lipschitz `f` plus proper convex lower semicontinuous regularizer `r` under heavy-tailed
stochastic subgradients with central `p`-th moment bound `σ ^ p` (`1 < p ≤ 2`). -/
theorem prox_clipped_sgd_nonsmooth_convergence
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0}
    {f : E → ℝ} {r : E → EReal} {xStar x₁ : E} {R G p σ δ : ℝ} {T : ℕ}
    {ℓ lam H η : ℝ} {g h : ℕ → Ω → E}
    (hf_conv : ConvexOn ℝ Set.univ f)
    (hr_prop : VariationalAnalysis.IsProperPotential r)
    (hr_conv : Convex ℝ {q : E × ℝ | r q.1 ≤ q.2})
    (hr_lsc : LowerSemicontinuous r)
    (hmin : IsMinOn (TauCeti.erealCompositeObj f r) Set.univ xStar)
    (hr_x₁ : r x₁ ≠ ⊤)
    (hx₁ : ‖x₁ - xStar‖ ≤ R) (hR : 0 < R)
    (hf_lip : LipschitzWith (Real.toNNReal G) f) (hG : 0 ≤ G)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hσ : 0 ≤ σ) (hGσ : 0 < G + σ)
    (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hℓ : ℓ = Real.log (4 / δ))
    (hlam : lam = max (2 * G) (σ * ((T : ℝ) / ℓ) ^ (1 / p)))
    (hH : H = G * Real.sqrt (T : ℝ) + lam * ℓ)
    (hη : η = R / (128 * H))
    (hg_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (g k))
    (hh_meas : ∀ k < T, StronglyMeasurable[ℱ k] (h k))
    (hgp_int : ∀ k < T, Integrable (fun ω ↦ ‖g k ω - h k ω‖ ^ p) μ)
    (hg_mean : ∀ k < T, μ[g k | ℱ k] =ᵐ[μ] h k)
    (hh_sub : ∀ k < T, ∀ᵐ ω ∂μ,
      h k ω ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal))
        (proxClippedSgdIter r x₁ (fun j ↦ g j ω) η lam T k))
    (hgp_cond : ∀ k < T, μ[fun ω ↦ ‖g k ω - h k ω‖ ^ p | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ p) :
    let x : ℕ → Ω → E := fun k ω ↦ proxClippedSgdIter r x₁ (fun j ↦ g j ω) η lam T k
    (∀ ω, r (x T ω) ≠ ⊤) ∧
    1 - δ ≤ μ.real {ω |
      (f (x T ω) + (r (x T ω)).toReal) - (f xStar + (r xStar).toReal) ≤
        256 * R * H / (T : ℝ)} ∧
    256 * R * H / (T : ℝ) ≤
      256 * G * R / Real.sqrt (T : ℝ) + 512 * G * R * ℓ / (T : ℝ) +
        256 * σ * R * (ℓ / (T : ℝ)) ^ ((p - 1) / p) ∧
    (ℓ ^ 2 ≤ (T : ℝ) →
      256 * G * R / Real.sqrt (T : ℝ) + 512 * G * R * ℓ / (T : ℝ) +
        256 * σ * R * (ℓ / (T : ℝ)) ^ ((p - 1) / p) ≤
      768 * G * R / Real.sqrt (T : ℝ) + 256 * σ * R * (ℓ / (T : ℝ)) ^ ((p - 1) / p)) := by
  intro x
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hℓ_gt1 : 1 < ℓ := hℓ ▸ log_div_gt_one le_rfl hδ0 hδ1
  have hℓ_pos : 0 < ℓ := zero_lt_one.trans hℓ_gt1
  have hlam_pos : 0 < lam := by
    rw [hlam]
    rcases eq_or_lt_of_le hG with rfl | hG_pos
    · exact lt_max_of_lt_right (mul_pos (by linarith)
        (Real.rpow_pos_of_pos (div_pos hT_pos hℓ_pos) _))
    · exact lt_max_of_lt_left (by positivity)
  have hH_pos : 0 < H :=
    hH ▸ add_pos_of_nonneg_of_pos (mul_nonneg hG (Real.sqrt_nonneg _)) (mul_pos hlam_pos hℓ_pos)
  have hη_pos : 0 < η := hη ▸ div_pos hR (by positivity)
  let step : ℕ → ℝ := linearDecayStepSize η T
  have hstep_pos : ∀ k < T, 0 < step k := fun k hk ↦ linearDecayStepSize_pos hη_pos hk
  have hx_dom : ∀ k ≤ T, ∀ ω, r (x k ω) ≠ ⊤ := fun k hk ω ↦ by
    cases k with
    | zero => exact hr_x₁
    | succ m => exact prox_ne_top hr_prop hr_conv hr_lsc (hstep_pos m hk) _
  refine ⟨hx_dom T le_rfl, ?_, ns_rate_ineqs hG hR.le hσ hp1 hT hℓ_pos hlam hH⟩
  obtain ⟨hxStar_top, hmin_real⟩ := erealCompositeObj_min_props hr_prop hmin
  have hF_conv := compositeObj_convexOn_dom hf_conv hr_prop hr_conv
  have hx_meas : ∀ k ≤ T, StronglyMeasurable[ℱ k] (x k) := fun k hk ↦ by
    induction k with
    | zero => simpa only [x, proxClippedSgdIter_zero] using stronglyMeasurable_const
    | succ m ih =>
      simp only [x, proxClippedSgdIter_succ]
      have hmT : m < T := Nat.lt_of_succ_le hk
      exact (prox_continuous hr_prop hr_conv hr_lsc (hstep_pos m hmT)).comp_stronglyMeasurable
        (((ih hmT.le).mono (ℱ.mono (Nat.le_succ m))).sub
          (((continuous_clip hlam_pos.le).comp_stronglyMeasurable
            (hg_meas m hmT)).const_smul _))
  let v := weight step T
  let z := fun ω ↦ anchorSeq v (fun k ↦ x k ω) xStar
  let P := fun ω ↦ potential v (z ω) (fun k ↦ x k ω)
  let A := fun ω ↦ coeffVec step v (z ω) (fun k ↦ x k ω)
  obtain ⟨hP_meas, hA_meas⟩ := potentialSeq_measurable (step := step) (xStar := xStar) hx_meas
  let I : ℕ → Ω → ℝ := fun k ω ↦ if ∀ j ≤ k, P ω j ≤ 4 * R ^ 2 / (T : ℝ) ^ 2 then 1 else 0
  have hI_meas : ∀ k ≤ T, StronglyMeasurable[ℱ k] (I k) := fun k hk ↦ by
    classical
    let S : Set Ω := ⋂ j ∈ Finset.Iic k, {ω | P ω j ≤ 4 * R ^ 2 / (T : ℝ) ^ 2}
    have hS_meas : MeasurableSet[ℱ k] S := Finset.measurableSet_biInter (Finset.Iic k) fun j hj ↦
      measurableSet_le ((hP_meas j ((Finset.mem_Iic.1 hj).trans hk)).mono
        (ℱ.mono (Finset.mem_Iic.1 hj))).measurable measurable_const
    have hite : I k = S.indicator fun _ ↦ (1 : ℝ) := by ext ω; simp [I, S, Set.indicator_apply]
    exact hite ▸ stronglyMeasurable_const.indicator hS_meas
  let e : ℕ → Ω → E := fun k ω ↦ clip (g k ω) lam - h k ω
  let b : ℕ → Ω → E := fun k ↦ μ[e k | ℱ k]
  let ξ : ℕ → Ω → E := fun k ω ↦ e k ω - b k ω
  let B : ℝ := 2 * σ ^ p * lam ^ (1 - p)
  let V : ℝ := 2 * σ ^ p * lam ^ (2 - p)
  have hclip : ∀ k < T,
      (∀ᵐ ω ∂μ, ‖e k ω‖ ≤ (3 / 2) * lam) ∧
      (μ[fun ω ↦ ‖e k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ V) ∧
      (∀ᵐ ω ∂μ, ‖b k ω‖ ≤ B) ∧ (∀ᵐ ω ∂μ, ‖ξ k ω‖ ≤ 2 * lam) ∧
      (μ[fun ω ↦ ‖ξ k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ V) ∧ (μ[ξ k | ℱ k] =ᵐ[μ] 0) := fun k hk ↦ by
    have hh_norm : ∀ᵐ ω ∂μ, ‖h k ω‖ ≤ G := by
      filter_upwards [hh_sub k hk] with ω hω; exact norm_subgrad_le_of_lipschitz hG hf_lip hω
    have hh_bdd : ∀ᵐ ω ∂μ, ‖h k ω‖ ≤ lam / 2 := by
      have h2G : 2 * G ≤ lam := hlam ▸ le_max_left _ _
      filter_upwards [hh_norm] with ω hω; linarith
    have hh_int : Integrable (h k) μ :=
      Integrable.of_bound ((hh_meas k hk).mono (ℱ.le k)).aestronglyMeasurable G hh_norm
    obtain ⟨_, hε_mean⟩ := condExp_sub_zero_of_eq (ℱ.le k) hp1 (hh_meas k hk) hh_int
      ((hg_meas k hk).mono (ℱ.le (k + 1))) (hgp_int k hk) (hg_mean k hk)
    exact clipping_error_bounds (ℱ.le k) hlam_pos hp1 hp2 hσ (hh_meas k hk) hh_bdd
      ((hg_meas k hk).mono (ℱ.le (k + 1))) (fun _ ↦ by abel) (hgp_int k hk) hε_mean
      (hgp_cond k hk)
  obtain ⟨hBT, hVT⟩ := budget_mul_T_le hσ hp1 hℓ_pos hT (hlam ▸ le_max_right _ _) hlam_pos
  have hV_nonneg : 0 ≤ V := by positivity
  have he_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (e k) := fun k hk ↦
    ((continuous_clip hlam_pos.le).comp_stronglyMeasurable (hg_meas k hk)).sub
      ((hh_meas k hk).mono (ℱ.mono (Nat.le_succ k)))
  have hQ_tail := nonneg_clip_sq_tail_bound T ℓ hlam_pos hV_nonneg he_meas
    (fun k hk ↦ (hclip k hk).1) (fun k hk ↦ (hclip k hk).2.1)
  let W : ℕ → Ω → E := fun k ω ↦ I k ω • A ω k
  have hW_meas : ∀ k < T, StronglyMeasurable[ℱ k] (W k) := fun k hk ↦
    (hI_meas k hk.le).smul (hA_meas k hk.le)
  have hW_bdd : ∀ k < T, ∀ ω, ‖W k ω‖ ≤ 4 * η * R / (T : ℝ) ^ 2 := fun k hk ω ↦ by
    by_cases hIk : ∀ j ≤ k, P ω j ≤ 4 * R ^ 2 / (T : ℝ) ^ 2
    · have hI1 : I k ω = 1 := ite_eq_left_iff.2 fun h ↦ absurd hIk h
      simpa only [W, hI1, one_smul] using coeffVec_norm_le_of_potential_le hη_pos hT
        (by simpa [x] using hx₁ : ‖x 0 ω - xStar‖ ≤ R) hR.le hk (hIk k le_rfl)
    · have hI0 : I k ω = 0 := ite_eq_right_iff.2 fun h ↦ absurd h hIk
      simp only [W, hI0, zero_smul, norm_zero]; positivity
  have hξ_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (ξ k) := fun k hk ↦
    (he_meas k hk).sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k)))
  have hM_tail := freedman_inner_max_tail_bound T (4 * η * R / (T : ℝ) ^ 2) (3 * lam)
    (by positivity) (by positivity) hV_nonneg hℓ_pos hW_meas hW_bdd hξ_meas
    (fun k hk ↦ by filter_upwards [(hclip k hk).2.2.2.1] with ω hω; linarith)
    (fun k hk ↦ (hclip k hk).2.2.2.2.2) (fun k hk ↦ (hclip k hk).2.2.2.2.1)
  let B_sub : Set Ω := {ω | ¬ ∀ k ∈ Finset.range T,
    h k ω ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) (x k ω)}
  let B_b : Set Ω := {ω | ¬ ∀ k ∈ Finset.range T, ‖b k ω‖ ≤ B}
  have hB_sub_null : μ.real B_sub = 0 :=
    null_ball_real_zero T fun k hk ↦ hh_sub k (Finset.mem_range.1 hk)
  have hB_b_null : μ.real B_b = 0 :=
    null_ball_real_zero T fun k hk ↦ (hclip k (Finset.mem_range.1 hk)).2.2.1
  let B_Q : Set Ω :=
    {ω | 2 * (V * (T : ℝ)) + (3 * lam ^ 2) * ℓ < ∑ k ∈ Finset.range T, ‖e k ω‖ ^ 2}
  let B_M : Set Ω := {ω | ∃ s ≤ T,
    Real.sqrt (2 * ((T : ℝ) * (4 * η * R / (T : ℝ) ^ 2) ^ 2 * V) * ℓ) +
      2 * ((4 * η * R / (T : ℝ) ^ 2) * (3 * lam)) * ℓ < ∑ k ∈ Finset.range s, ⟪W k ω, ξ k ω⟫_ℝ}
  let G_set : Set Ω := {ω | (f (x T ω) + (r (x T ω)).toReal) - (f xStar + (r xStar).toReal) ≤
    256 * R * H / (T : ℝ)}
  have hfail_le : μ.real (B_Q ∪ B_M ∪ B_sub ∪ B_b) ≤ δ := by
    have h1 := measureReal_union_le (μ := μ) (B_Q ∪ B_M ∪ B_sub) B_b
    have h2 := measureReal_union_le (μ := μ) (B_Q ∪ B_M) B_sub
    have h3 := measureReal_union_le (μ := μ) B_Q B_M
    have hexp_δ : Real.exp (-ℓ) = δ / 4 := hℓ ▸ exp_neg_log_div (by norm_num) hδ0
    linarith [hQ_tail, hM_tail]
  refine measureReal_ge_one_sub_of_subset (G := G_set) (B := B_Q ∪ B_M ∪ B_sub ∪ B_b) ?_ hfail_le
  intro ω hωc
  by_contra hω_bad
  apply hωc
  simp only [Set.mem_union, not_or] at hω_bad
  rcases hω_bad with ⟨⟨⟨hQω, hMω⟩, hsub_ω⟩, hb_ω⟩
  have hQω' : ∑ k ∈ Finset.range T, ‖e k ω‖ ^ 2 ≤ 2 * (V * (T : ℝ)) + (3 * lam ^ 2) * ℓ :=
    not_lt.1 hQω
  have hMω' : ∀ s ≤ T, ∑ k ∈ Finset.range s, ⟪W k ω, ξ k ω⟫_ℝ ≤
      Real.sqrt (2 * ((T : ℝ) * (4 * η * R / (T : ℝ) ^ 2) ^ 2 * V) * ℓ) +
        2 * ((4 * η * R / (T : ℝ) ^ 2) * (3 * lam)) * ℓ := fun s hs ↦
    not_lt.1 fun hlt ↦ hMω ⟨s, hs, hlt⟩
  have hsub_ω' : ∀ k ∈ Finset.range T,
      h k ω ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) (x k ω) := by
    by_contra hnot; exact hsub_ω hnot
  have hb_ω' : ∀ k ∈ Finset.range T, ‖b k ω‖ ≤ B := by by_contra hnot; exact hb_ω hnot
  have hQ_le : ∑ k ∈ Finset.range T, ‖e k ω‖ ^ 2 ≤ 7 * lam ^ 2 * ℓ := by linarith
  have hVT' : V * (T : ℝ) ≤ 2 * lam ^ 2 * ℓ := by
    have hVeq : V * (T : ℝ) = 2 * σ ^ p * (T : ℝ) * lam ^ (2 - p) := by dsimp [V]; ring
    linarith
  have hBT' : B * (T : ℝ) ≤ 2 * lam * ℓ := by
    have hBeq : B * (T : ℝ) = 2 * σ ^ p * (T : ℝ) * lam ^ (1 - p) := by dsimp [B]; ring
    linarith
  have hM_le : ∀ s ≤ T,
      ∑ k ∈ Finset.range s, ⟪W k ω, ξ k ω⟫_ℝ ≤ 32 * η * R * lam * ℓ / (T : ℝ) ^ 2 := fun s hs ↦
    (freedman_sqrt_tail_le (by positivity) hlam_pos.le hℓ_pos.le hVT' (hMω' s hs)).trans_eq
      (by ring)
  have hwt := linear_decay_weights hη_pos hT (x := fun k ↦ x k ω)
    (by simpa [x] using hx₁ : ‖x 0 ω - xStar‖ ≤ R)
  have hpref := prefix_comparison (TauCeti.convex_setOf_ne_top hr_conv) hF_conv hT hstep_pos
    (hxStar := hxStar_top) (fun k hk ↦ hx_dom k hk ω)
    (fun k hk ↦ hmin_real (x k ω) (hx_dom k hk ω))
    (fun k hk u hu ↦ by
      have hx_eq : x (k + 1) ω = prox r (step k) (x k ω - step k • (h k ω + e k ω)) := by
        simp only [x, proxClippedSgdIter_succ, e, add_sub_cancel]; rfl
      rw [hx_eq]
      exact prox_step_nonsmooth hf_lip hr_prop hr_conv hr_lsc hG (hstep_pos k hk)
        (x k ω) (h k ω) (e k ω) u (hsub_ω' k (Finset.mem_range.2 hk)) hu)
    (ρ := fun k ↦ step k ^ 2 * (‖e k ω‖ ^ 2 + 4 * G ^ 2))
  have hηlam_le : η * lam * ℓ ≤ R / 128 := by
    have h1 : lam * ℓ ≤ H := by rw [hH]; linarith [mul_nonneg hG (Real.sqrt_nonneg (T : ℝ))]
    calc η * lam * ℓ = (R / (128 * H)) * (lam * ℓ) := by rw [hη, mul_assoc]
      _ ≤ (R / (128 * H)) * H := by gcongr
      _ = R / 128 := by field_simp [hH_pos.ne']
  have hηC_le : η ^ 2 * (4 * G ^ 2) * (T : ℝ) ≤ 4 * R ^ 2 / 128 ^ 2 := by
    have h1 : G * Real.sqrt (T : ℝ) ≤ H := by rw [hH]; linarith [mul_pos hlam_pos hℓ_pos]
    have h2 : (G * Real.sqrt (T : ℝ)) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, Real.sq_sqrt hT_pos.le] at h2
    calc η ^ 2 * (4 * G ^ 2) * (T : ℝ) = (R / (128 * H)) ^ 2 * (4 * (G ^ 2 * (T : ℝ))) := by
          rw [hη]; ring
      _ ≤ (R / (128 * H)) ^ 2 * (4 * H ^ 2) := by gcongr
      _ = 4 * R ^ 2 / 128 ^ 2 := by field_simp [hH_pos.ne']
  have hP_ind : ∀ s ≤ T,
      (∀ j ≤ s, P ω j ≤ 4 * R ^ 2 / (T : ℝ) ^ 2) ∧
      (1 ≤ s → P ω s + step (s - 1) * v s * ((f (x s ω) + (r (x s ω)).toReal) -
        (f xStar + (r xStar).toReal)) ≤ 2 * R ^ 2 / (T : ℝ) ^ 2) := fun s hs ↦ by
    induction s with
    | zero =>
      refine ⟨fun j hj ↦ ?_, fun h1 ↦ by omega⟩
      rcases Nat.le_zero.1 hj with rfl
      exact hwt.2.2.2.1.trans (by gcongr; nlinarith [sq_nonneg R])
    | succ m ih =>
      have hmT : m < T := Nat.lt_of_succ_le hs
      have hPm := (ih hmT.le).1
      have hpre := hpref (m + 1) (Nat.succ_pos m) hs
      have hI_one : ∀ k ≤ m, I k ω = 1 := fun k hk ↦
        ite_eq_left_iff.2 fun h ↦ absurd (fun j hj ↦ hPm j (hj.trans hk)) h
      have hstep := potential_prefix_closed_step hs hη_pos.le hlam_pos.le hℓ_gt1 (by positivity)
        (by positivity) hBT' hηlam_le hηC_le hwt.2.2.2.1 hwt.2.2.2.2.1
        (by simpa only [Nat.succ_sub_one] using hpre.2.1)
        ((le_add_of_nonneg_right hpre.2.2.1).trans hpre.2.2.2)
        (fun k _ ↦ (add_sub_cancel (b k ω) (e k ω)).symm)
        (fun k hk ↦ hb_ω' k (Finset.mem_range.2 hk))
        (fun k hk ↦ coeffVec_norm_le_of_potential_le hη_pos hT
          (by simpa [x] using hx₁ : ‖x 0 ω - xStar‖ ≤ R) hR.le (hk.trans_lt hmT) (hPm k hk))
        (by
          have heq : ∑ k ∈ Finset.range (m + 1), ⟪A ω k, ξ k ω⟫_ℝ =
              ∑ k ∈ Finset.range (m + 1), ⟪W k ω, ξ k ω⟫_ℝ :=
            Finset.sum_congr rfl fun k hk ↦ by
              simp [W, hI_one k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
          exact heq.trans_le (hM_le (m + 1) hs))
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs)
          fun _ _ _ ↦ sq_nonneg _).trans hQ_le)
      refine ⟨fun j hj ↦ ?_, fun _ ↦ by simpa only [Nat.succ_sub_one] using hstep.1⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (Nat.lt_succ_of_le hj)) with hjm | rfl
      · exact hPm j (Nat.le_of_lt_succ hjm)
      · exact hstep.2
  exact show ω ∈ G_set from last_iterate_subopt_of_potential_bound hT hR hη_pos hH_pos hη
    hwt.2.2.1 hwt.2.1 ((hP_ind T le_rfl).2 hT)

end NonsmoothTheorem

/-! ### 3. Lemma 9: Geometric Median Anchor Concentration -/

section GeometricMedianConcentration

private lemma log_two_div_four_sub_log_nine_eighths :
    1 / 32 < Real.log 2 / 4 - Real.log (9 / 8) := by
  linarith [Real.log_two_gt_d9, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]

private lemma geometric_median_good_set_bound {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 ≤ σ)
    {s : Fin m → E} {u0 c : E}
    (hc_med : c ∈ ProbabilityTheory.empiricalFrechetMedianSet s)
    (hbad : ∑ j : Fin m, (if 8 * σ < ‖s j - u0‖ then (1 : ℝ) else 0) ≤ (m : ℝ) / 4) :
    ‖c - u0‖ ≤ 24 * σ := by
  let 𝒢 : Finset (Fin m) := Finset.univ.filter fun j ↦ ‖s j - u0‖ ≤ 8 * σ
  have hbad_card : ((Finset.univ.filter fun j ↦ 8 * σ < ‖s j - u0‖).card : ℝ) ≤ (m : ℝ) / 4 := by
    simpa [Finset.sum_boole] using hbad
  have hcompl : (Finset.univ.filter fun j ↦ 8 * σ < ‖s j - u0‖).card + 𝒢.card = m := by
    simpa [𝒢, not_le] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (p := fun j ↦ 8 * σ < ‖s j - u0‖)
  have h𝒢_ge : (3 / 4 : ℝ) * (m : ℝ) ≤ (𝒢.card : ℝ) := by
    have hsum_nat : ((Finset.univ.filter fun j ↦ 8 * σ < ‖s j - u0‖).card : ℝ) +
        (𝒢.card : ℝ) = (m : ℝ) := by exact_mod_cast hcompl
    linarith
  have hden_pos : 0 < 2 * (𝒢.card : ℝ) - (m : ℝ) := by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm; linarith
  have hterm : ∀ j : Fin m,
      (if j ∈ 𝒢 then ‖c - u0‖ - 16 * σ else -‖c - u0‖) ≤ ‖s j - c‖ - ‖s j - u0‖ := fun j ↦ by
    by_cases hj : j ∈ 𝒢
    · simp only [hj, ↓reduceIte]
      have hju : ‖s j - u0‖ ≤ 8 * σ := (Finset.mem_filter.1 hj).2
      have htri : ‖c - u0‖ ≤ ‖s j - c‖ + ‖s j - u0‖ := by
        rw [norm_sub_rev (s j) c]
        simpa [sub_add_sub_cancel] using norm_sub_le_norm_sub_add_norm_sub c (s j) u0
      linarith
    · simp only [hj, ↓reduceIte]
      have htri : ‖s j - u0‖ ≤ ‖s j - c‖ + ‖c - u0‖ := by
        simpa [sub_add_sub_cancel] using norm_sub_le_norm_sub_add_norm_sub (s j) c u0
      linarith
  have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  have hsum_rhs : ∑ j : Fin m, (‖s j - c‖ - ‖s j - u0‖) ≤ 0 := by
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.1 hm
    have hmed := ProbabilityTheory.mem_empiricalFrechetMedianSet_iff_sum_le.1 hc_med u0
    simp_rw [dist_comm _ (s _), dist_eq_norm] at hmed
    rw [Finset.sum_sub_distrib, sub_nonpos]
    exact hmed
  have hsum_lhs : ∑ j : Fin m, (if j ∈ 𝒢 then ‖c - u0‖ - 16 * σ else -‖c - u0‖) =
      (2 * (𝒢.card : ℝ) - (m : ℝ)) * ‖c - u0‖ - 16 * σ * (𝒢.card : ℝ) := by
    have hsplit : (∑ j : Fin m, (if j ∈ 𝒢 then ‖c - u0‖ - 16 * σ else -‖c - u0‖)) =
        (∑ _j ∈ 𝒢, (‖c - u0‖ - 16 * σ)) + ∑ _j ∈ 𝒢ᶜ, (-‖c - u0‖) := by
      have hf1 : Finset.univ.filter (fun j ↦ j ∈ 𝒢) = 𝒢 := by ext; simp
      have hf2 : Finset.univ.filter (fun j ↦ ¬ j ∈ 𝒢) = 𝒢ᶜ := by ext; simp
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j ∈ 𝒢), hf1, hf2]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.2 fun h ↦ absurd hj h)
        (Finset.sum_congr rfl fun j hj ↦
          ite_eq_right_iff.2 fun h ↦ absurd h (Finset.mem_compl.1 hj))
    have hcard_compl : ((𝒢ᶜ : Finset (Fin m)).card : ℝ) = (m : ℝ) - (𝒢.card : ℝ) := by
      have h1 : (𝒢ᶜ : Finset (Fin m)).card + 𝒢.card = m := by
        rw [Finset.card_compl]; have := Finset.card_le_univ 𝒢
        simp only [Fintype.card_fin] at *; omega
      have h2 : ((𝒢ᶜ : Finset (Fin m)).card : ℝ) + (𝒢.card : ℝ) = (m : ℝ) := by exact_mod_cast h1
      linarith
    rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard_compl]
    ring
  have hbound : (2 * (𝒢.card : ℝ) - (m : ℝ)) * ‖c - u0‖ ≤ 16 * σ * (𝒢.card : ℝ) := by linarith
  have h24 : 16 * σ * (𝒢.card : ℝ) ≤ (2 * (𝒢.card : ℝ) - (m : ℝ)) * (24 * σ) := by
    nlinarith [hσ, h𝒢_ge]
  exact le_of_mul_le_mul_left (hbound.trans h24) hden_pos

/-- **Lemma 9**: High-probability concentration of any
`ℋ m`-measurable geometric median `c` of `m = ⌈32 log(2 / δ)⌉` pilot stochastic gradients
around `u0` under conditional `p`-th moment bound `σ ^ p` (`1 < p`, `0 ≤ σ`, `0 < δ < 1`):
`1 - δ / 2 ≤ μ.real {ω | ‖c ω - u0‖ ≤ 24 * σ}` and `μ.real {ω | 24 * σ < ‖c ω - u0‖} ≤ δ / 2`. -/
theorem geometric_median_anchor_concentration
    {E : Type*} [NormedAddCommGroup E]
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℋ : Filtration ℕ m0}
    {p σ δ : ℝ} {m : ℕ}
    {g0 : ℕ → Ω → E} {u0 : E} {c : Ω → E}
    (hp1 : 1 < p) (hσ : 0 ≤ σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : m = Nat.ceil (32 * Real.log (2 / δ)))
    (hg0_meas : ∀ j < m, StronglyMeasurable[ℋ (j + 1)] (g0 j))
    (hg0p_int : ∀ j < m, Integrable (fun ω ↦ ‖g0 j ω - u0‖ ^ p) μ)
    (hg0p_cond : ∀ j < m, μ[fun ω ↦ ‖g0 j ω - u0‖ ^ p | ℋ j] ≤ᵐ[μ] fun _ ↦ σ ^ p)
    (hc_meas : StronglyMeasurable[ℋ m] c)
    (hc_med : ∀ ω,
      c ω ∈ ProbabilityTheory.empiricalFrechetMedianSet (fun j : Fin m ↦ g0 j.1 ω)) :
    1 - δ / 2 ≤ μ.real {ω | ‖c ω - u0‖ ≤ 24 * σ} ∧
      μ.real {ω | 24 * σ < ‖c ω - u0‖} ≤ δ / 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hlog2δ : 0 < Real.log (2 / δ) :=
    (Real.log_pos one_lt_two).trans (Real.log_lt_log two_pos ((lt_div_iff₀ hδ0).2 (by linarith)))
  have hm_pos : 1 ≤ m := by rw [hm, Nat.one_le_ceil_iff]; positivity
  have hbad_meas : MeasurableSet {ω | 24 * σ < ‖c ω - u0‖} :=
    measurableSet_lt measurable_const
      ((hc_meas.mono (ℋ.le m)).sub stronglyMeasurable_const).norm.measurable
  suffices htail : μ.real {ω | 24 * σ < ‖c ω - u0‖} ≤ δ / 2 by
    refine ⟨?_, htail⟩
    have hcompl : {ω | 24 * σ < ‖c ω - u0‖}ᶜ = {ω | ‖c ω - u0‖ ≤ 24 * σ} := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    rw [← hcompl, probReal_compl_eq_one_sub hbad_meas]; linarith
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · have hzero : ∀ j < m, g0 j =ᵐ[μ] fun _ ↦ u0 := fun j hj ↦ by
      have hint_le : ∫ ω, ‖g0 j ω - u0‖ ^ p ∂μ ≤ 0 := by
        calc ∫ ω, ‖g0 j ω - u0‖ ^ p ∂μ
            = ∫ ω, μ[fun ω' ↦ ‖g0 j ω' - u0‖ ^ p | ℋ j] ω ∂μ := (integral_condExp (ℋ.le j)).symm
          _ ≤ ∫ _ω : Ω, (0 : ℝ) ∂μ := integral_mono_ae integrable_condExp (integrable_const 0)
              (by filter_upwards [hg0p_cond j hj] with ω hω
                  simpa [Real.zero_rpow hp0.ne'] using hω)
          _ = 0 := integral_zero Ω ℝ
      have hae_rpow := (integral_eq_zero_iff_of_nonneg (fun ω ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (hg0p_int j hj)).1 (le_antisymm hint_le (integral_nonneg fun _ ↦
          Real.rpow_nonneg (norm_nonneg _) p))
      filter_upwards [hae_rpow] with ω hω
      have hnorm0 : ‖g0 j ω - u0‖ = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) p).ne' hω
      exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
    have hall := (ae_ball_iff (Finset.countable_toSet (Finset.range m))).2 fun j hj ↦
      hzero j (Finset.mem_range.1 hj)
    have hnull : μ {ω | 24 * 0 < ‖c ω - u0‖} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hall] with ω hω hmem
      have : Nonempty (Fin m) := Fin.pos_iff_nonempty.1 hm_pos
      have hmed := ProbabilityTheory.mem_empiricalFrechetMedianSet_iff_sum_le.1 (hc_med ω) u0
      simp_rw [dist_comm _ (g0 _ ω), dist_eq_norm] at hmed
      have hrhs : ∑ j : Fin m, ‖g0 j.1 ω - u0‖ = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hω j.1 (Finset.mem_range.2 j.2), sub_self, norm_zero]
      have hlhs : ∑ j : Fin m, ‖g0 j.1 ω - c ω‖ = (m : ℝ) * ‖u0 - c ω‖ :=
        (Finset.sum_congr rfl fun j _ ↦ by rw [hω j.1 (Finset.mem_range.2 j.2)]).trans
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have h0 : ‖c ω - u0‖ = 0 := by
        rw [norm_sub_rev]
        exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith) (Nat.cast_pos.2 hm_pos))
          (norm_nonneg _)
      simp only [mul_zero, h0, lt_self_iff_false] at hmem
    simp only [measureReal_def, hnull, ENNReal.toReal_zero]; exact (half_pos hδ0).le
  · let J : ℕ → Ω → ℝ := fun j ω ↦ if 8 * σ < ‖g0 j ω - u0‖ then 1 else 0
    have hJ_meas : ∀ j < m, StronglyMeasurable[ℋ (j + 1)] (J j) := fun j hj ↦
      (Measurable.ite (measurableSet_lt measurable_const
        ((hg0_meas j hj).sub stronglyMeasurable_const).norm.measurable)
        measurable_const measurable_const).stronglyMeasurable
    have hJ_01 : ∀ j ω, J j ω = 0 ∨ J j ω = 1 := fun j ω ↦ by dsimp only [J]; split_ifs <;> simp
    have hJ_mem : ∀ j ω, 0 ≤ J j ω ∧ J j ω ≤ 1 := fun j ω ↦ by
      dsimp only [J]; split_ifs <;> norm_num
    have hJ_int : ∀ j < m, Integrable (J j) μ := fun j hj ↦
      Integrable.of_bound ((hJ_meas j hj).mono (ℋ.le (j + 1))).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hJ_mem j ω).1]; exact (hJ_mem j ω).2)
    have hJ_cond : ∀ j < m, μ[J j | ℋ j] ≤ᵐ[μ] fun _ ↦ (1 / 8 : ℝ) := fun j hj ↦ by
      have h8σ_pos : 0 < 8 * σ := by positivity
      have hpt : ((8 * σ) ^ p) • J j ≤ᵐ[μ] fun ω ↦ ‖g0 j ω - u0‖ ^ p := ae_of_all _ fun ω ↦ by
        dsimp only [J, Pi.smul_apply, smul_eq_mul]
        split_ifs with hlt
        · rw [mul_one]; exact Real.rpow_le_rpow h8σ_pos.le hlt.le hp0.le
        · rw [mul_zero]; exact Real.rpow_nonneg (norm_nonneg _) p
      have hmono := condExp_mono (m := ℋ j) ((hJ_int j hj).smul ((8 * σ) ^ p)) (hg0p_int j hj) hpt
      have hsm := condExp_smul (μ := μ) ((8 * σ) ^ p) (J j) (ℋ j)
      have h8p_pos : 0 < (8 * σ) ^ p := Real.rpow_pos_of_pos h8σ_pos p
      have h8_le : (8 : ℝ) ≤ (8 : ℝ) ^ p := by
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) hp1.le
      have hdiv_le : σ ^ p / (8 * σ) ^ p ≤ 1 / 8 := by
        have heq : σ ^ p / (8 * σ) ^ p = 1 / (8 : ℝ) ^ p := by
          rw [Real.mul_rpow (by norm_num) hσ_pos.le]
          field_simp [(Real.rpow_pos_of_pos hσ_pos p).ne']
        exact heq.trans_le (one_div_le_one_div_of_le (by norm_num) h8_le)
      filter_upwards [hmono, hsm, hg0p_cond j hj] with ω hm_ce hs hc
      have hs' : μ[((8 * σ) ^ p) • J j | ℋ j] ω = (8 * σ) ^ p * μ[J j | ℋ j] ω := hs
      exact ((le_div_iff₀' h8p_pos).2 (hm_ce.trans' (le_of_eq hs'.symm) |>.trans hc)).trans hdiv_le
    let Z : ℕ → Ω → ℝ := fun s ω ↦ (2 : ℝ) ^ (∑ j ∈ Finset.range s, J j ω)
    have hZ_meas : ∀ s ≤ m, StronglyMeasurable[ℋ s] (Z s) := fun s hs ↦ by
      have hsum : StronglyMeasurable[ℋ s] (fun ω ↦ ∑ j ∈ Finset.range s, J j ω) := by
        rw [show (fun ω ↦ ∑ j ∈ Finset.range s, J j ω) = ∑ j ∈ Finset.range s, J j by ext; simp]
        refine Finset.stronglyMeasurable_sum (Finset.range s) fun j hj ↦ ?_
        have hjs : j + 1 ≤ s := Nat.succ_le_of_lt (Finset.mem_range.1 hj)
        exact (hJ_meas j (le_trans hjs hs)).mono (ℋ.mono hjs)
      exact (continuous_const.rpow continuous_id fun _ ↦ Or.inl two_ne_zero).comp_stronglyMeasurable
        hsum
    have hZ_int : ∀ s ≤ m, Integrable (Z s) μ := fun s hs ↦
      Integrable.of_bound ((hZ_meas s hs).mono (ℋ.le s)).aestronglyMeasurable ((2 : ℝ) ^ s)
        (ae_of_all _ fun ω ↦ by
          have hsum_le : ∑ j ∈ Finset.range s, J j ω ≤ (s : ℝ) :=
            (Finset.sum_le_sum fun j _ ↦ (hJ_mem j ω).2).trans (by simp)
          rw [Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _), ← Real.rpow_natCast (2 : ℝ) s]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two hsum_le)
    have hZ_step : ∀ j < m, ∫ ω, Z (j + 1) ω ∂μ ≤ (9 / 8 : ℝ) * ∫ ω, Z j ω ∂μ := fun j hj ↦ by
      let G : Ω → ℝ := fun ω ↦ 1 + J j ω
      have hG_int : Integrable G μ := (integrable_const 1).add (hJ_int j hj)
      have hfact : Z (j + 1) = Z j * G := by
        ext ω; simp only [Z, G, Pi.mul_apply, Finset.sum_range_succ, Real.rpow_add two_pos]
        congr 1; rcases hJ_01 j ω with h0 | h1
        · rw [h0, Real.rpow_zero, add_zero]
        · rw [h1, Real.rpow_one]; norm_num
      have hpull := condExp_mul_of_stronglyMeasurable_left (hZ_meas j hj.le)
        (hfact ▸ hZ_int (j + 1) hj) hG_int
      have hadd := condExp_add (integrable_const (1 : ℝ)) (hJ_int j hj) (ℋ j)
      have hc1 : μ[(fun _ : Ω ↦ (1 : ℝ)) | ℋ j] = fun _ ↦ 1 := condExp_const (ℋ.le j) 1
      have hce_le : μ[Z (j + 1) | ℋ j] ≤ᵐ[μ] fun ω ↦ (9 / 8 : ℝ) * Z j ω := by
        filter_upwards [hpull, hadd, hJ_cond j hj] with ω hp ha hc
        have hp' : μ[Z (j + 1) | ℋ j] ω = Z j ω * μ[G | ℋ j] ω := hfact ▸ hp
        have ha' : μ[G | ℋ j] ω = 1 + μ[J j | ℋ j] ω := by
          change μ[(fun _ ↦ (1 : ℝ)) + J j | ℋ j] ω = _; rw [ha, Pi.add_apply, hc1]
        have hG_le : μ[G | ℋ j] ω ≤ 9 / 8 := by linarith
        calc μ[Z (j + 1) | ℋ j] ω = Z j ω * μ[G | ℋ j] ω := hp'
          _ ≤ Z j ω * (9 / 8 : ℝ) :=
              mul_le_mul_of_nonneg_left hG_le (Real.rpow_nonneg zero_le_two _)
          _ = (9 / 8 : ℝ) * Z j ω := by ring
      calc ∫ ω, Z (j + 1) ω ∂μ
          = ∫ ω, μ[Z (j + 1) | ℋ j] ω ∂μ := (integral_condExp (ℋ.le j)).symm
        _ ≤ ∫ ω, (9 / 8 : ℝ) * Z j ω ∂μ :=
            integral_mono_ae integrable_condExp ((hZ_int j hj.le).const_mul _) hce_le
        _ = (9 / 8 : ℝ) * ∫ ω, Z j ω ∂μ := integral_const_mul _ _
    have hZm_int : ∫ ω, Z m ω ∂μ ≤ (9 / 8 : ℝ) ^ m := by
      have hind : ∀ s ≤ m, ∫ ω, Z s ω ∂μ ≤ (9 / 8 : ℝ) ^ s := fun s hs ↦ by
        induction s with
        | zero =>
          rw [show Z 0 = fun _ ↦ (1 : ℝ) by ext; simp [Z],
            integral_const, probReal_univ, smul_eq_mul, mul_one, pow_zero]
        | succ k ih =>
          have hkm : k < m := Nat.lt_of_succ_le hs
          calc ∫ ω, Z (k + 1) ω ∂μ ≤ (9 / 8 : ℝ) * ∫ ω, Z k ω ∂μ := hZ_step k hkm
            _ ≤ (9 / 8 : ℝ) * (9 / 8 : ℝ) ^ k :=
                mul_le_mul_of_nonneg_left (ih hkm.le) (by norm_num)
            _ = (9 / 8 : ℝ) ^ (k + 1) := by rw [pow_succ']
      exact hind m le_rfl
    have hsub_Z : {ω | 24 * σ < ‖c ω - u0‖} ⊆ {ω | (2 : ℝ) ^ ((m : ℝ) / 4) ≤ Z m ω} := by
      intro ω hω; change 24 * σ < ‖c ω - u0‖ at hω
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      by_contra hnot; rw [not_le] at hnot
      have hsum_range : ∑ j ∈ Finset.range m, J j ω =
          ∑ j : Fin m, (if 8 * σ < ‖g0 j.1 ω - u0‖ then (1 : ℝ) else 0) := by
        simpa [J] using (Fin.sum_univ_eq_sum_range (fun j ↦ J j ω) m).symm
      have hbad_fin :
          ∑ j : Fin m, (if 8 * σ < ‖g0 j.1 ω - u0‖ then (1 : ℝ) else 0) ≤ (m : ℝ) / 4 :=
        hsum_range ▸ hnot.le
      linarith [geometric_median_good_set_bound hm_pos hσ (hc_med ω) hbad_fin]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω ↦ Real.rpow_nonneg zero_le_two _) (hZ_int m le_rfl)
      ((2 : ℝ) ^ ((m : ℝ) / 4))
    have h2m4_pos : 0 < (2 : ℝ) ^ ((m : ℝ) / 4) := Real.rpow_pos_of_pos two_pos _
    have hexp_bound : ((9 / 8 : ℝ) ^ m) / (2 : ℝ) ^ ((m : ℝ) / 4) ≤ δ / 2 := by
      have hpow_eq : ((9 / 8 : ℝ) ^ m) / (2 : ℝ) ^ ((m : ℝ) / 4) =
          Real.exp (-(m : ℝ) * (Real.log 2 / 4 - Real.log (9 / 8))) := by
        rw [← Real.rpow_natCast (9 / 8 : ℝ) m,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9 / 8),
          Real.rpow_def_of_pos two_pos, ← Real.exp_sub]
        congr 1; ring
      have hm_ge : 32 * Real.log (2 / δ) ≤ (m : ℝ) := hm ▸ Nat.le_ceil _
      have hexp_le : -(m : ℝ) * (Real.log 2 / 4 - Real.log (9 / 8)) ≤ -(m : ℝ) * (1 / 32) :=
        mul_le_mul_of_nonpos_left log_two_div_four_sub_log_nine_eighths.le
          (neg_nonpos.2 (Nat.cast_nonneg m))
      calc ((9 / 8 : ℝ) ^ m) / (2 : ℝ) ^ ((m : ℝ) / 4)
          = Real.exp (-(m : ℝ) * (Real.log 2 / 4 - Real.log (9 / 8))) := hpow_eq
        _ ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.2 (hexp_le.trans (by linarith))
        _ = δ / 2 := exp_neg_log_div two_pos hδ0
    calc μ.real {ω | 24 * σ < ‖c ω - u0‖}
        ≤ μ.real {ω | (2 : ℝ) ^ ((m : ℝ) / 4) ≤ Z m ω} :=
          measureReal_mono hsub_Z (measure_ne_top μ _)
      _ ≤ (∫ ω, Z m ω ∂μ) / (2 : ℝ) ^ ((m : ℝ) / 4) := (le_div_iff₀' h2m4_pos).2 hmarkov
      _ ≤ ((9 / 8 : ℝ) ^ m) / (2 : ℝ) ^ ((m : ℝ) / 4) :=
          div_le_div_of_nonneg_right hZm_int h2m4_pos.le
      _ ≤ δ / 2 := hexp_bound

end GeometricMedianConcentration

end Papers.arxiv_2610_18555

end
