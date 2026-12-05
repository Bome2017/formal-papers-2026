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

public import PaperLib.Statistics.Estimation.FrechetMean.Basic
public import Papers.arxiv_2610_18555.ProximalConvergence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Smooth Composite Anchor-Shifted Proximal Clipped SGD (Section 3.2, Appendix C)

High-probability last-iterate objective convergence and `2 * R` trajectory localization for
anchor-shifted proximal clipped SGD with linearly decaying step sizes from Section 3.2 and
Appendix C.2–C.3 of Wei Jiang, Haomin Bai, and Zechao Li,
*Last-Iterate Convergence of Clipped SGD with Linear Decay* (`arXiv:2610.18555v1`):

* **Theorem 3**: `shifted_prox_clipped_sgd_composite_convergence`,
  last-iterate convergence and `2 * R` trajectory localization of `shiftedProxClippedSgdIter`
  for convex `L`-smooth `f` plus proper convex lsc regularizer `r` under heavy-tailed noise
  (`1 < p ≤ 2`), using a geometric median of `m = ⌈32 log(2 / δ)⌉` pilot stochastic gradients.

## Main declarations

* `Papers.arxiv_2610_18555.shifted_prox_clipped_sgd_composite_convergence`

## Source correspondence

* Section 3.2, Appendix C.2–C.3:
  `shifted_prox_clipped_sgd_composite_convergence`.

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

/-! ### Theorem 3: Smooth Composite Shifted Proximal Clipped SGD -/

section CompositeTheorem

private lemma composite_rate_ineqs {L R σ p δ ℓ lam : ℝ} {T m : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hσ : 0 ≤ σ) (hp1 : 1 < p) (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : m = Nat.ceil (32 * Real.log (2 / δ))) (hℓ : ℓ = Real.log (16 / δ))
    (hlam : lam = max (6 * L * R + 48 * σ) (σ * ((T : ℝ) / ℓ) ^ (1 / p))) :
    (ℓ ≤ (T : ℝ) →
      256 * R * lam * ℓ / (T : ℝ) ≤
        1536 * L * R ^ 2 * ℓ / (T : ℝ) + 12544 * σ * R * (ℓ / (T : ℝ)) ^ ((p - 1) / p)) ∧
    (2 * m ≤ T + m →
      ℓ ≤ (T : ℝ) ∧
      1536 * L * R ^ 2 * ℓ / (T : ℝ) + 12544 * σ * R * (ℓ / (T : ℝ)) ^ ((p - 1) / p) ≤
        3072 * L * R ^ 2 * ℓ / ((T + m : ℕ) : ℝ) +
          12544 * (2 : ℝ) ^ ((p - 1) / p) * σ * R *
            (ℓ / ((T + m : ℕ) : ℝ)) ^ ((p - 1) / p)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hℓ_pos : 0 < ℓ := zero_lt_one.trans (hℓ ▸ log_div_gt_one (by norm_num) hδ0 hδ1)
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpow_nn : 0 ≤ (p - 1) / p := div_nonneg (sub_nonneg.2 hp1.le) hp0.le
  have hpow_le1 : (p - 1) / p ≤ 1 := (div_le_one hp0).2 (by linarith)
  refine ⟨fun hℓT ↦ ?_, fun hmN ↦ ?_⟩
  · have hlam_le : lam ≤ 6 * L * R + 48 * σ + σ * ((T : ℝ) / ℓ) ^ (1 / p) :=
      hlam ▸ max_le_add_of_nonneg (by positivity) (by positivity)
    have hrpow_mono : ℓ / (T : ℝ) ≤ (ℓ / (T : ℝ)) ^ ((p - 1) / p) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hℓ_pos hT_pos)
        ((div_le_one hT_pos).2 hℓT) hpow_le1
    calc 256 * R * lam * ℓ / (T : ℝ) = 256 * R * lam * (ℓ / (T : ℝ)) := by ring
      _ ≤ 256 * R * (6 * L * R + 48 * σ + σ * ((T : ℝ) / ℓ) ^ (1 / p)) * (ℓ / (T : ℝ)) := by
          gcongr
      _ = 1536 * L * R ^ 2 * ℓ / (T : ℝ) + 12288 * σ * R * (ℓ / (T : ℝ)) +
            256 * σ * R * ((ℓ / (T : ℝ)) * ((T : ℝ) / ℓ) ^ (1 / p)) := by ring
      _ = 1536 * L * R ^ 2 * ℓ / (T : ℝ) + 12288 * σ * R * (ℓ / (T : ℝ)) +
            256 * σ * R * (ℓ / (T : ℝ)) ^ ((p - 1) / p) := by
          rw [div_mul_rpow_inv_eq hℓ_pos hT_pos hp0]
      _ ≤ 1536 * L * R ^ 2 * ℓ / (T : ℝ) + 12288 * σ * R * (ℓ / (T : ℝ)) ^ ((p - 1) / p) +
            256 * σ * R * (ℓ / (T : ℝ)) ^ ((p - 1) / p) := by gcongr
      _ = 1536 * L * R ^ 2 * ℓ / (T : ℝ) + 12544 * σ * R * (ℓ / (T : ℝ)) ^ ((p - 1) / p) := by
          ring
  · have hmT : m ≤ T := by omega
    have hlog2_le : Real.log 2 ≤ Real.log (2 / δ) :=
      Real.log_le_log two_pos ((le_div_iff₀ hδ0).2 (by linarith))
    have hℓ_le_T : ℓ ≤ (T : ℝ) := by
      have hm_ge : 32 * Real.log (2 / δ) ≤ (m : ℝ) := hm ▸ Nat.le_ceil _
      have hℓ_le_m : ℓ ≤ (m : ℝ) := by
        calc ℓ = Real.log (2 ^ 3 * (2 / δ)) := by rw [hℓ]; congr 1; ring
          _ = 3 * Real.log 2 + Real.log (2 / δ) := by
              rw [Real.log_mul (by positivity) (div_pos two_pos hδ0).ne', Real.log_pow]; norm_num
          _ ≤ 3 * Real.log (2 / δ) + Real.log (2 / δ) := by linarith
          _ ≤ 32 * Real.log (2 / δ) := by
              linarith [(Real.log_nonneg one_le_two).trans hlog2_le]
          _ ≤ (m : ℝ) := hm_ge
      exact hℓ_le_m.trans (Nat.cast_le.2 hmT)
    refine ⟨hℓ_le_T, ?_⟩
    have hN_pos : (0 : ℝ) < ((T + m : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le hT (Nat.le_add_right T m)
    have hN_le_2T : ((T + m : ℕ) : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast (by omega : T + m ≤ 2 * T)
    have hinv_T : 1 / (T : ℝ) ≤ 2 / ((T + m : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hT_pos hN_pos]; linarith
    have hrpow_T : (ℓ / (T : ℝ)) ^ ((p - 1) / p) ≤
        (2 : ℝ) ^ ((p - 1) / p) * (ℓ / ((T + m : ℕ) : ℝ)) ^ ((p - 1) / p) := by
      rw [← Real.mul_rpow zero_le_two (div_nonneg hℓ_pos.le hN_pos.le)]
      refine Real.rpow_le_rpow (div_nonneg hℓ_pos.le hT_pos.le) ?_ hpow_nn
      calc ℓ / (T : ℝ) = ℓ * (1 / (T : ℝ)) := by ring
        _ ≤ ℓ * (2 / ((T + m : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hinv_T hℓ_pos.le
        _ = 2 * (ℓ / ((T + m : ℕ) : ℝ)) := by ring
    calc 1536 * L * R ^ 2 * ℓ / (T : ℝ) + 12544 * σ * R * (ℓ / (T : ℝ)) ^ ((p - 1) / p)
        = (1536 * L * R ^ 2 * ℓ) * (1 / (T : ℝ)) +
            12544 * σ * R * (ℓ / (T : ℝ)) ^ ((p - 1) / p) := by ring
      _ ≤ (1536 * L * R ^ 2 * ℓ) * (2 / ((T + m : ℕ) : ℝ)) +
            12544 * σ * R *
              ((2 : ℝ) ^ ((p - 1) / p) * (ℓ / ((T + m : ℕ) : ℝ)) ^ ((p - 1) / p)) := by gcongr
      _ = 3072 * L * R ^ 2 * ℓ / ((T + m : ℕ) : ℝ) +
            12544 * (2 : ℝ) ^ ((p - 1) / p) * σ * R *
              (ℓ / ((T + m : ℕ) : ℝ)) ^ ((p - 1) / p) := by ring

private lemma pilot_median_integrable
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℋ : Filtration ℕ m0} {E : Type*} [NormedAddCommGroup E]
    {p : ℝ} {m : ℕ} {g0 : ℕ → Ω → E} {u0 : E} {c : Ω → E}
    (hp1 : 1 < p) (hm : 1 ≤ m) (hg0_meas : ∀ j < m, StronglyMeasurable[ℋ (j + 1)] (g0 j))
    (hg0p_int : ∀ j < m, Integrable (fun ω ↦ ‖g0 j ω - u0‖ ^ p) μ)
    (hc_meas : StronglyMeasurable[ℋ m] c)
    (hc_med : ∀ ω,
      c ω ∈ ProbabilityTheory.empiricalFrechetMedianSet (fun j : Fin m ↦ g0 j.1 ω)) :
    Integrable c μ := by
  have hg0_sub : ∀ j : Fin m, Integrable (fun ω ↦ g0 j.1 ω - u0) μ := fun j ↦
    integrable_of_integrable_norm_rpow
      (((hg0_meas j.1 j.2).mono (ℋ.le (j.1 + 1))).sub stronglyMeasurable_const) hp1
      (hg0p_int j.1 j.2)
  have hbound : ∀ ω, ‖c ω - u0‖ ≤ (2 / (m : ℝ)) * ∑ j : Fin m, ‖g0 j.1 ω - u0‖ := fun ω ↦ by
    have h1 : ∑ j : Fin m, ‖c ω - u0‖ ≤ ∑ j : Fin m, (‖g0 j.1 ω - c ω‖ + ‖g0 j.1 ω - u0‖) :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [norm_sub_rev (g0 j.1 ω) (c ω)]
        simpa [sub_add_sub_cancel] using norm_sub_le_norm_sub_add_norm_sub (c ω) (g0 j.1 ω) u0
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.1 hm
    have hmed := ProbabilityTheory.mem_empiricalFrechetMedianSet_iff_sum_le.1 (hc_med ω) u0
    simp_rw [dist_comm _ (g0 _ ω), dist_eq_norm] at hmed
    rw [div_mul_eq_mul_div, le_div_iff₀' (Nat.cast_pos.2 hm)]; linarith
  have hdiff_int : Integrable (fun ω ↦ c ω - u0) μ :=
    ((integrable_finsetSum Finset.univ fun j _ ↦ (hg0_sub j).norm).const_mul _).mono'
      ((hc_meas.mono (ℋ.le m)).sub stronglyMeasurable_const).aestronglyMeasurable
      (ae_of_all _ hbound)
  exact (show c = (fun ω ↦ c ω - u0) + fun _ ↦ u0 by ext ω; simp) ▸
    hdiff_int.add (integrable_const _)

private lemma composite_radius_closed_step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T m : ℕ} (hs : m + 1 ≤ T) {R η lam ℓ B : ℝ}
    (hR : 0 < R) (hη : 0 < η) (hlam : 0 < lam) (hℓ1 : 1 < ℓ) (hB : 0 ≤ B)
    (hη_eq : η = R / (128 * lam * ℓ)) (hBT : B * (T : ℝ) ≤ 2 * lam * ℓ)
    {step : ℕ → ℝ} {x e b ξ W : ℕ → E} {xStar : E}
    (hx0 : ‖x 0 - xStar‖ ≤ R) (hx_prev : ∀ k ≤ m, ‖x k - xStar‖ ≤ 2 * R)
    (hstep_pos : ∀ k < T, 0 < step k) (hstep_le : ∀ k < T, step k ≤ η)
    (hrad : ∀ k < T, ‖x (k + 1) - xStar‖ ^ 2 ≤
      ‖x k - xStar‖ ^ 2 - 2 * step k * ⟪e k, x k - xStar⟫_ℝ + 2 * step k ^ 2 * ‖e k‖ ^ 2)
    (he_eq : ∀ k ≤ m, e k = b k + ξ k) (hW_eq : ∀ k ≤ m, W k = (-2 * step k) • (x k - xStar))
    (hb_le : ∀ k < T, ‖b k‖ ≤ B)
    (hM_le : ∑ k ∈ Finset.range (m + 1), ⟪W k, ξ k⟫_ℝ ≤ R ^ 2 / 4)
    (hQ_le : ∑ k ∈ Finset.range (m + 1), ‖e k‖ ^ 2 ≤ 7 * lam ^ 2 * ℓ) :
    ‖x (m + 1) - xStar‖ ≤ 2 * R := by
  have htel : ∑ k ∈ Finset.range (m + 1), ‖x (k + 1) - xStar‖ ^ 2 -
      ∑ k ∈ Finset.range (m + 1), ‖x k - xStar‖ ^ 2 =
      ‖x (m + 1) - xStar‖ ^ 2 - ‖x 0 - xStar‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun k ↦ ‖x k - xStar‖ ^ 2) (m + 1)]
  have hsum_rad : ∑ k ∈ Finset.range (m + 1), ‖x (k + 1) - xStar‖ ^ 2 ≤
      ∑ k ∈ Finset.range (m + 1), ‖x k - xStar‖ ^ 2 +
        ∑ k ∈ Finset.range (m + 1), (-2 * step k * ⟪e k, x k - xStar⟫_ℝ) +
        2 * ∑ k ∈ Finset.range (m + 1), step k ^ 2 * ‖e k‖ ^ 2 := by
    have h1 := Finset.sum_le_sum fun k (hk : k ∈ Finset.range (m + 1)) ↦
      hrad k ((Finset.mem_range.1 hk).trans_le hs)
    have hrhs : ∑ k ∈ Finset.range (m + 1),
        (‖x k - xStar‖ ^ 2 - 2 * step k * ⟪e k, x k - xStar⟫_ℝ + 2 * step k ^ 2 * ‖e k‖ ^ 2) =
        ∑ k ∈ Finset.range (m + 1), ‖x k - xStar‖ ^ 2 +
          ∑ k ∈ Finset.range (m + 1), (-2 * step k * ⟪e k, x k - xStar⟫_ℝ) +
          2 * ∑ k ∈ Finset.range (m + 1), step k ^ 2 * ‖e k‖ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    exact h1.trans_eq hrhs
  have hsum_split : ∑ k ∈ Finset.range (m + 1), (-2 * step k * ⟪e k, x k - xStar⟫_ℝ) =
      ∑ k ∈ Finset.range (m + 1), ⟪W k, ξ k⟫_ℝ +
        ∑ k ∈ Finset.range (m + 1), (-2 * step k * ⟪b k, x k - xStar⟫_ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [he_eq k hkm, inner_add_left, hW_eq k hkm, real_inner_smul_left,
      real_inner_comm (ξ k) (x k - xStar)]
    ring
  have hbias_rad :
      ∑ k ∈ Finset.range (m + 1), (-2 * step k * ⟪b k, x k - xStar⟫_ℝ) ≤ R ^ 2 / 16 := by
    have hterm : ∀ k ∈ Finset.range (m + 1), -2 * step k * ⟪b k, x k - xStar⟫_ℝ ≤ 4 * η * R * B :=
      fun k hk ↦ by
        have hkT : k < T := (Finset.mem_range.1 hk).trans_le hs
        have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos (hstep_pos k hkT)]
        calc 2 * step k * |⟪b k, x k - xStar⟫_ℝ|
            ≤ 2 * η * (‖b k‖ * ‖x k - xStar‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hstep_le k hkT) zero_le_two)
                (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
          _ ≤ 2 * η * (B * (2 * R)) := by
              gcongr
              · exact hb_le k hkT
              · exact hx_prev k hkm
          _ = 4 * η * R * B := by ring
    calc ∑ k ∈ Finset.range (m + 1), (-2 * step k * ⟪b k, x k - xStar⟫_ℝ)
        ≤ ((m + 1 : ℕ) : ℝ) * (4 * η * R * B) :=
          (Finset.sum_le_sum hterm).trans_eq (by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      _ ≤ (T : ℝ) * (4 * η * R * B) := by gcongr
      _ = 4 * η * R * (B * (T : ℝ)) := by ring
      _ ≤ 4 * η * R * (2 * lam * ℓ) := by gcongr
      _ = R ^ 2 / 16 := by
          rw [hη_eq]; field_simp [hlam.ne', (zero_lt_one.trans hℓ1).ne']; ring
  have hquad_rad :
      2 * ∑ k ∈ Finset.range (m + 1), step k ^ 2 * ‖e k‖ ^ 2 ≤ 14 * R ^ 2 / 128 ^ 2 := by
    have h1 : ∑ k ∈ Finset.range (m + 1), step k ^ 2 * ‖e k‖ ^ 2 ≤
        η ^ 2 * ∑ k ∈ Finset.range (m + 1), ‖e k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkT : k < T := (Finset.mem_range.1 hk).trans_le hs
      have hst : step k ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (hstep_pos k hkT).le (hstep_le k hkT) 2
      gcongr
    have hηlam2 : η ^ 2 * lam ^ 2 * ℓ = R ^ 2 / (128 ^ 2 * ℓ) := by
      rw [hη_eq]; field_simp [hlam.ne', (zero_lt_one.trans hℓ1).ne']
    calc 2 * ∑ k ∈ Finset.range (m + 1), step k ^ 2 * ‖e k‖ ^ 2
        ≤ 2 * (η ^ 2 * (7 * lam ^ 2 * ℓ)) := by
          gcongr; exact h1.trans (mul_le_mul_of_nonneg_left hQ_le (sq_nonneg η))
      _ = 14 * (R ^ 2 / (128 ^ 2 * ℓ)) := by rw [← hηlam2]; ring
      _ ≤ 14 * (R ^ 2 / (128 ^ 2 * 1)) := by gcongr
      _ = 14 * R ^ 2 / 128 ^ 2 := by ring
  have hx0_sq : ‖x 0 - xStar‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx0 2
  exact le_of_sq_le_sq (by linarith [sq_nonneg R] : ‖x (m + 1) - xStar‖ ^ 2 ≤ (2 * R) ^ 2)
    (by positivity)

/-- **Theorem 3**: High-probability last-iterate convergence and `2 * R`
trajectory localization of anchor-shifted proximal clipped SGD (`shiftedProxClippedSgdIter`) for
convex `L`-smooth `f` (`0 < L`) plus proper convex lsc regularizer `r` under heavy-tailed
gradients (`1 < p ≤ 2`), using an `ℋ m`-measurable geometric median `c` of `m = ⌈32 log(2 / δ)⌉`
pilot gradients at `x₁` (`ℋ m ≤ ℱ 0`). -/
theorem shifted_prox_clipped_sgd_composite_convergence
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℋ ℱ : Filtration ℕ m0}
    {f : E → ℝ} {gradF : E → E} {r : E → EReal} {xStar x₁ : E} {R L p σ δ : ℝ}
    {T m : ℕ} {ℓ lam η : ℝ} {g0 g : ℕ → Ω → E} {c : Ω → E}
    (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_smooth : TauCeti.HasLipschitzGrad L f gradF) (hL : 0 < L)
    (hr_prop : VariationalAnalysis.IsProperPotential r)
    (hr_conv : Convex ℝ {q : E × ℝ | r q.1 ≤ q.2})
    (hr_lsc : LowerSemicontinuous r)
    (hmin : IsMinOn (TauCeti.erealCompositeObj f r) Set.univ xStar)
    (hr_x₁ : r x₁ ≠ ⊤)
    (hx₁ : ‖x₁ - xStar‖ ≤ R) (hR : 0 < R)
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hσ : 0 ≤ σ)
    (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : m = Nat.ceil (32 * Real.log (2 / δ)))
    (hpilot : ℋ m ≤ ℱ 0)
    (hg0_meas : ∀ j < m, StronglyMeasurable[ℋ (j + 1)] (g0 j))
    (hg0p_int : ∀ j < m, Integrable (fun ω ↦ ‖g0 j ω - gradF x₁‖ ^ p) μ)
    (hg0p_cond : ∀ j < m,
      μ[fun ω ↦ ‖g0 j ω - gradF x₁‖ ^ p | ℋ j] ≤ᵐ[μ] fun _ ↦ σ ^ p)
    (hc_meas : StronglyMeasurable[ℋ m] c)
    (hc_med : ∀ ω,
      c ω ∈ ProbabilityTheory.empiricalFrechetMedianSet (fun j : Fin m ↦ g0 j.1 ω))
    (hℓ : ℓ = Real.log (16 / δ))
    (hlam : lam = max (6 * L * R + 48 * σ) (σ * ((T : ℝ) / ℓ) ^ (1 / p)))
    (hη : η = R / (128 * lam * ℓ))
    (hg_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (g k))
    (hgp_int : ∀ k < T,
      Integrable (fun ω ↦
        ‖g k ω - gradF (shiftedProxClippedSgdIter r x₁ (c ω) (fun j ↦ g j ω) η lam T k)‖ ^ p) μ)
    (hg_mean : ∀ k < T,
      μ[g k | ℱ k] =ᵐ[μ]
        fun ω ↦ gradF (shiftedProxClippedSgdIter r x₁ (c ω) (fun j ↦ g j ω) η lam T k))
    (hgp_cond : ∀ k < T,
      μ[fun ω ↦
        ‖g k ω - gradF (shiftedProxClippedSgdIter r x₁ (c ω) (fun j ↦ g j ω) η lam T k)‖ ^ p |
          ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ p) :
    let x : ℕ → Ω → E :=
      fun k ω ↦ shiftedProxClippedSgdIter r x₁ (c ω) (fun j ↦ g j ω) η lam T k
    (∀ ω, r (x T ω) ≠ ⊤) ∧
    1 - δ ≤ μ.real {ω |
      (f (x T ω) + (r (x T ω)).toReal) - (f xStar + (r xStar).toReal) ≤
        256 * R * lam * ℓ / (T : ℝ) ∧
      ∀ k ≤ T, ‖x k ω - xStar‖ ≤ 2 * R} ∧
    (ℓ ≤ (T : ℝ) →
      256 * R * lam * ℓ / (T : ℝ) ≤
        1536 * L * R ^ 2 * ℓ / (T : ℝ) + 12544 * σ * R * (ℓ / (T : ℝ)) ^ ((p - 1) / p)) ∧
    (2 * m ≤ T + m →
      ℓ ≤ (T : ℝ) ∧
      1536 * L * R ^ 2 * ℓ / (T : ℝ) + 12544 * σ * R * (ℓ / (T : ℝ)) ^ ((p - 1) / p) ≤
        3072 * L * R ^ 2 * ℓ / ((T + m : ℕ) : ℝ) +
          12544 * (2 : ℝ) ^ ((p - 1) / p) * σ * R *
            (ℓ / ((T + m : ℕ) : ℝ)) ^ ((p - 1) / p)) := by
  intro x
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hℓ_gt1 : 1 < ℓ := hℓ ▸ log_div_gt_one (by norm_num) hδ0 hδ1
  have hℓ_pos : 0 < ℓ := zero_lt_one.trans hℓ_gt1
  have hlam_ge0 : 6 * L * R + 48 * σ ≤ lam := hlam ▸ le_max_left _ _
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_ge0
  have hη_pos : 0 < η := hη ▸ div_pos hR (by positivity)
  have hη_le_2L : η ≤ 1 / (2 * L) := by
    have hden : 2 * L * R ≤ 128 * lam * ℓ := by nlinarith
    rw [hη, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  let step : ℕ → ℝ := linearDecayStepSize η T
  have hstep_pos : ∀ k < T, 0 < step k := fun k hk ↦ linearDecayStepSize_pos hη_pos hk
  have hstep_le : ∀ k < T, step k ≤ η := fun k _ ↦ linearDecayStepSize_le hη_pos.le T k
  have hx_dom : ∀ k ≤ T, ∀ ω, r (x k ω) ≠ ⊤ := fun k hk ω ↦ by
    cases k with
    | zero => exact hr_x₁
    | succ s => exact prox_ne_top hr_prop hr_conv hr_lsc (hstep_pos s hk) _
  refine ⟨hx_dom T le_rfl, ?_, composite_rate_ineqs hL hR hσ hp1 hT hδ0 hδ1 hm hℓ hlam⟩
  obtain ⟨hxStar_top, hmin_real⟩ := erealCompositeObj_min_props hr_prop hmin
  have hF_conv := compositeObj_convexOn_dom hf_conv hr_prop hr_conv
  have hc_ℱ0 : StronglyMeasurable[ℱ 0] c := hc_meas.mono hpilot
  have hc_ℱ : ∀ k, StronglyMeasurable[ℱ k] c := fun k ↦ hc_ℱ0.mono (ℱ.mono (Nat.zero_le k))
  have hx_meas : ∀ k ≤ T, StronglyMeasurable[ℱ k] (x k) := fun k hk ↦ by
    induction k with
    | zero => simpa only [x, shiftedProxClippedSgdIter_zero] using stronglyMeasurable_const
    | succ s ih =>
      simp only [x, shiftedProxClippedSgdIter_succ]
      have hsT : s < T := Nat.lt_of_succ_le hk
      have hc_s1 := hc_ℱ (s + 1)
      exact (prox_continuous hr_prop hr_conv hr_lsc (hstep_pos s hsT)).comp_stronglyMeasurable
        (((ih hsT.le).mono (ℱ.mono (Nat.le_succ s))).sub
          ((hc_s1.add ((continuous_clip hlam_pos.le).comp_stronglyMeasurable
            ((hg_meas s hsT).sub hc_s1))).const_smul _))
  have hm_pos : 1 ≤ m := by
    have hlog2δ : 0 < Real.log (2 / δ) :=
      (Real.log_pos one_lt_two).trans (Real.log_lt_log two_pos ((lt_div_iff₀ hδ0).2 (by linarith)))
    rw [hm, Nat.one_le_ceil_iff]; positivity
  have hc_int : Integrable c μ :=
    pilot_median_integrable hp1 hm_pos hg0_meas hg0p_int hc_meas hc_med
  have hx_int : ∀ k ≤ T, Integrable (x k) μ := fun k hk ↦ by
    induction k with
    | zero => simpa only [x, shiftedProxClippedSgdIter_zero] using integrable_const x₁
    | succ s ih =>
      have hsT : s < T := Nat.lt_of_succ_le hk
      let y₀ : E := prox r (step s) x₁
      have hbound : ∀ ω, ‖x (s + 1) ω - y₀‖ ≤ ‖x s ω - x₁‖ + step s * (‖c ω‖ + lam) := fun ω ↦ by
        have hne := norm_prox_sub_prox_le hr_prop hr_conv hr_lsc (hstep_pos s hsT)
          (x s ω - step s • (c ω + clip (g s ω - c ω) lam)) x₁
        have hclip_le : ‖c ω + clip (g s ω - c ω) lam‖ ≤ ‖c ω‖ + lam :=
          (norm_add_le _ _).trans (add_le_add_right (norm_clip_le hlam_pos.le) _)
        calc ‖x (s + 1) ω - y₀‖
            ≤ ‖(x s ω - x₁) - step s • (c ω + clip (g s ω - c ω) lam)‖ := by
                simpa [x, shiftedProxClippedSgdIter_succ, y₀, sub_right_comm] using hne
          _ ≤ ‖x s ω - x₁‖ + step s * ‖c ω + clip (g s ω - c ω) lam‖ :=
              (norm_sub_le _ _).trans_eq (by
                rw [norm_smul, Real.norm_of_nonneg (hstep_pos s hsT).le])
          _ ≤ ‖x s ω - x₁‖ + step s * (‖c ω‖ + lam) := by
              have hst := (hstep_pos s hsT).le; gcongr
      have hdiff_int : Integrable (fun ω ↦ x (s + 1) ω - y₀) μ :=
        (((ih hsT.le).sub (integrable_const x₁)).norm.add
          ((hc_int.norm.add (integrable_const lam)).const_mul (step s))).mono'
          (((hx_meas (s + 1) hk).mono (ℱ.le (s + 1))).sub
            stronglyMeasurable_const).aestronglyMeasurable (ae_of_all _ hbound)
      exact (show x (s + 1) = (fun ω ↦ x (s + 1) ω - y₀) + fun _ ↦ y₀ by ext ω; simp) ▸
        hdiff_int.add (integrable_const _)
  have hgrad_meas : ∀ k ≤ T, StronglyMeasurable[ℱ k] (fun ω ↦ gradF (x k ω)) := fun k hk ↦
    hf_smooth.continuous_grad.comp_stronglyMeasurable (hx_meas k hk)
  have hgrad_int : ∀ k ≤ T, Integrable (fun ω ↦ gradF (x k ω)) μ := fun k hk ↦
    ((integrable_const ‖gradF x₁‖).add
      (((hx_int k hk).sub (integrable_const x₁)).norm.const_mul L)).mono'
      ((hgrad_meas k hk).mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        calc ‖gradF (x k ω)‖ ≤ ‖gradF (x k ω) - gradF x₁‖ + ‖gradF x₁‖ := by
              simpa [sub_add_cancel] using norm_add_le (gradF (x k ω) - gradF x₁) (gradF x₁)
          _ ≤ L * ‖x k ω - x₁‖ + ‖gradF x₁‖ := by gcongr; exact hf_smooth.lipschitz _ _
          _ = ‖gradF x₁‖ + L * ‖x k ω - x₁‖ := by ring)
  let v := weight step T
  let z := fun ω ↦ anchorSeq v (fun k ↦ x k ω) xStar
  let P := fun ω ↦ potential v (z ω) (fun k ↦ x k ω)
  let A := fun ω ↦ coeffVec step v (z ω) (fun k ↦ x k ω)
  obtain ⟨hP_meas, hA_meas⟩ := potentialSeq_measurable (step := step) (xStar := xStar) hx_meas
  let I : ℕ → Ω → ℝ := fun k ω ↦
    if ‖c ω - gradF x₁‖ ≤ 24 * σ ∧
        ∀ j ≤ k, ‖x j ω - xStar‖ ≤ 2 * R ∧ P ω j ≤ 4 * R ^ 2 / (T : ℝ) ^ 2 then 1 else 0
  have hI_meas : ∀ k ≤ T, StronglyMeasurable[ℱ k] (I k) := fun k hk ↦ by
    classical
    let S : Set Ω := {ω | ‖c ω - gradF x₁‖ ≤ 24 * σ} ∩
      ⋂ j ∈ Finset.Iic k, ({ω | ‖x j ω - xStar‖ ≤ 2 * R} ∩
        {ω | P ω j ≤ 4 * R ^ 2 / (T : ℝ) ^ 2})
    have hS_meas : MeasurableSet[ℱ k] S :=
      (measurableSet_le ((hc_ℱ k).sub stronglyMeasurable_const).norm.measurable
        measurable_const).inter (Finset.measurableSet_biInter (Finset.Iic k) fun j hj ↦
          have hjk : j ≤ k := Finset.mem_Iic.1 hj
          (measurableSet_le (((hx_meas j (hjk.trans hk)).mono (ℱ.mono hjk)).sub
              stronglyMeasurable_const).norm.measurable measurable_const).inter
            (measurableSet_le ((hP_meas j (hjk.trans hk)).mono (ℱ.mono hjk)).measurable
              measurable_const))
    have hite : I k = S.indicator fun _ ↦ (1 : ℝ) := by ext ω; simp [I, S, Set.indicator_apply]
    exact hite ▸ stronglyMeasurable_const.indicator hS_meas
  have hI_01 : ∀ k ω, I k ω = 0 ∨ I k ω = 1 := fun k ω ↦ by dsimp only [I]; split_ifs <;> simp
  let h_shift : ℕ → Ω → E := fun k ω ↦ I k ω • (gradF (x k ω) - c ω)
  let g_shift : ℕ → Ω → E := fun k ω ↦ I k ω • (g k ω - c ω)
  let ε_shift : ℕ → Ω → E := fun k ω ↦ I k ω • (g k ω - gradF (x k ω))
  let e_raw : ℕ → Ω → E := fun k ω ↦ c ω + clip (g k ω - c ω) lam - gradF (x k ω)
  let e_stop : ℕ → Ω → E := fun k ω ↦ clip (g_shift k ω) lam - h_shift k ω
  let b_stop : ℕ → Ω → E := fun k ↦ μ[e_stop k | ℱ k]
  let ξ_stop : ℕ → Ω → E := fun k ω ↦ e_stop k ω - b_stop k ω
  let B : ℝ := 2 * σ ^ p * lam ^ (1 - p)
  let V : ℝ := 2 * σ ^ p * lam ^ (2 - p)
  have he_stop_eq : ∀ k ω, e_stop k ω = if I k ω = 1 then e_raw k ω else 0 := fun k ω ↦ by
    rcases hI_01 k ω with h0 | h1
    · simp [e_stop, g_shift, h_shift, h0]
    · simp only [e_stop, g_shift, h_shift, h1, one_smul, ite_true, e_raw]; abel
  have hclip : ∀ k < T,
      (∀ᵐ ω ∂μ, ‖e_stop k ω‖ ≤ (3 / 2) * lam) ∧
      (μ[fun ω ↦ ‖e_stop k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ V) ∧
      (∀ᵐ ω ∂μ, ‖b_stop k ω‖ ≤ B) ∧ (∀ᵐ ω ∂μ, ‖ξ_stop k ω‖ ≤ 2 * lam) ∧
      (μ[fun ω ↦ ‖ξ_stop k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ V) ∧
      (μ[ξ_stop k | ℱ k] =ᵐ[μ] 0) := fun k hk ↦ by
    have hh_meas : StronglyMeasurable[ℱ k] (h_shift k) :=
      (hI_meas k hk.le).smul ((hgrad_meas k hk.le).sub (hc_ℱ k))
    have hh_bdd : ∀ᵐ ω ∂μ, ‖h_shift k ω‖ ≤ lam / 2 := ae_of_all _ fun ω ↦ by
      dsimp only [h_shift, I]
      split_ifs with hgood
      · rw [one_smul]
        have hxk := (hgood.2 k le_rfl).1
        have hgrad_diff : ‖gradF (x k ω) - gradF x₁‖ ≤ 3 * L * R :=
          calc ‖gradF (x k ω) - gradF x₁‖ ≤ L * ‖x k ω - x₁‖ := hf_smooth.lipschitz _ _
            _ ≤ L * (‖x k ω - xStar‖ + ‖xStar - x₁‖) := by
                gcongr; simpa [sub_add_sub_cancel] using
                  norm_sub_le_norm_sub_add_norm_sub (x k ω) xStar x₁
            _ ≤ L * (2 * R + R) := by rw [norm_sub_rev xStar x₁]; gcongr
            _ = 3 * L * R := by ring
        have htri : ‖gradF (x k ω) - c ω‖ ≤ ‖gradF (x k ω) - gradF x₁‖ + ‖gradF x₁ - c ω‖ := by
          simpa [sub_add_sub_cancel] using
            norm_sub_le_norm_sub_add_norm_sub (gradF (x k ω)) (gradF x₁) (c ω)
        rw [norm_sub_rev (gradF x₁) (c ω)] at htri
        linarith [hgood.1]
      · simp only [zero_smul, norm_zero]; positivity
    have hg_sh_meas : StronglyMeasurable[m0] (g_shift k) :=
      ((hI_meas k hk.le).mono (ℱ.le k)).smul
        (((hg_meas k hk).mono (ℱ.le (k + 1))).sub ((hc_ℱ k).mono (ℱ.le k)))
    have hε_meas : StronglyMeasurable[m0] (ε_shift k) :=
      ((hI_meas k hk.le).mono (ℱ.le k)).smul
        (((hg_meas k hk).mono (ℱ.le (k + 1))).sub ((hgrad_meas k hk.le).mono (ℱ.le k)))
    have hε_le_raw : ∀ ω, ‖ε_shift k ω‖ ^ p ≤ ‖g k ω - gradF (x k ω)‖ ^ p := fun ω ↦ by
      have hp0 : 0 < p := zero_lt_one.trans hp1
      rcases hI_01 k ω with h0 | h1
      · simp only [ε_shift, h0, zero_smul, norm_zero, Real.zero_rpow hp0.ne']
        exact Real.rpow_nonneg (norm_nonneg _) p
      · simp only [ε_shift, h1, one_smul, le_rfl]
    have hεp_int : Integrable (fun ω ↦ ‖ε_shift k ω‖ ^ p) μ :=
      (hgp_int k hk).mono'
        (hε_meas.norm.measurable.pow_const p).stronglyMeasurable.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]; exact hε_le_raw ω)
    obtain ⟨hraw_int, hraw_mean⟩ := condExp_sub_zero_of_eq (ℱ.le k) hp1 (hgrad_meas k hk.le)
      (hgrad_int k hk.le) ((hg_meas k hk).mono (ℱ.le (k + 1))) (hgp_int k hk) (hg_mean k hk)
    have hpull := condExp_smul_of_aestronglyMeasurable_left (hI_meas k hk.le).aestronglyMeasurable
      (integrable_of_integrable_norm_rpow hε_meas hp1 hεp_int) hraw_int
    have hε_mean : μ[ε_shift k | ℱ k] =ᵐ[μ] 0 := by
      filter_upwards [hpull, hraw_mean] with ω hp hm
      change μ[I k • (fun ω' ↦ g k ω' - gradF (x k ω')) | ℱ k] ω = 0
      rw [hp]; change I k ω • μ[fun ω' ↦ g k ω' - gradF (x k ω') | ℱ k] ω = 0
      rw [hm, Pi.zero_apply, smul_zero]
    have hεp_cond : μ[fun ω ↦ ‖ε_shift k ω‖ ^ p | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ p :=
      (condExp_mono (m := ℱ k) hεp_int (hgp_int k hk) (ae_of_all _ hε_le_raw)).trans
        (hgp_cond k hk)
    exact clipping_error_bounds (ℱ.le k) hlam_pos hp1 hp2 hσ hh_meas hh_bdd hg_sh_meas
      (fun ω ↦ by simp only [g_shift, h_shift, ε_shift, ← smul_add]; congr 1; abel)
      hεp_int hε_mean hεp_cond
  obtain ⟨hBT, hVT⟩ := budget_mul_T_le hσ hp1 hℓ_pos hT (hlam ▸ le_max_right _ _) hlam_pos
  have hV_nonneg : 0 ≤ V := by positivity
  have he_stop_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (e_stop k) := fun k hk ↦
    ((continuous_clip hlam_pos.le).comp_stronglyMeasurable
      (((hI_meas k hk.le).mono (ℱ.mono (Nat.le_succ k))).smul
        ((hg_meas k hk).sub (hc_ℱ (k + 1))))).sub
      (((hI_meas k hk.le).mono (ℱ.mono (Nat.le_succ k))).smul
        (((hgrad_meas k hk.le).mono (ℱ.mono (Nat.le_succ k))).sub (hc_ℱ (k + 1))))
  have hξ_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (ξ_stop k) := fun k hk ↦
    (he_stop_meas k hk).sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k)))
  have hξ_bdd : ∀ k < T, ∀ᵐ ω ∂μ, ‖ξ_stop k ω‖ ≤ 3 * lam := fun k hk ↦ by
    filter_upwards [(hclip k hk).2.2.2.1] with ω hω; linarith
  have hpilot_tail := (geometric_median_anchor_concentration hp1 hσ hδ0 hδ1 hm
    hg0_meas hg0p_int hg0p_cond hc_meas hc_med).2
  have hQ_tail := nonneg_clip_sq_tail_bound T ℓ hlam_pos hV_nonneg he_stop_meas
    (fun k hk ↦ (hclip k hk).1) (fun k hk ↦ (hclip k hk).2.1)
  let W_r : ℕ → Ω → E := fun k ω ↦ (-2 * step k * I k ω) • (x k ω - xStar)
  have hWr_meas : ∀ k < T, StronglyMeasurable[ℱ k] (W_r k) := fun k hk ↦
    ((hI_meas k hk.le).const_mul (-2 * step k)).smul
      ((hx_meas k hk.le).sub stronglyMeasurable_const)
  have hWr_bdd : ∀ k < T, ∀ ω, ‖W_r k ω‖ ≤ 4 * η * R := fun k hk ω ↦ by
    dsimp only [W_r]
    rcases hI_01 k ω with h0 | h1
    · rw [h0, mul_zero, zero_smul, norm_zero]; positivity
    · have hgood : ‖x k ω - xStar‖ ≤ 2 * R := by
        by_contra hnot
        have hI0 : I k ω = 0 := ite_eq_right_iff.2 fun ⟨_, h⟩ ↦ absurd (h k le_rfl).1 hnot
        linarith
      rw [h1, mul_one, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_two,
        abs_of_pos (hstep_pos k hk)]
      calc 2 * step k * ‖x k ω - xStar‖ ≤ 2 * η * (2 * R) := by gcongr; exact hstep_le k hk
        _ = 4 * η * R := by ring
  have hMr_tail := freedman_inner_max_tail_bound T (4 * η * R) (3 * lam) (by positivity)
    (by positivity) hV_nonneg hℓ_pos hWr_meas hWr_bdd hξ_meas hξ_bdd
    (fun k hk ↦ (hclip k hk).2.2.2.2.2) (fun k hk ↦ (hclip k hk).2.2.2.2.1)
  let W_P : ℕ → Ω → E := fun k ω ↦ I k ω • A ω k
  have hWP_meas : ∀ k < T, StronglyMeasurable[ℱ k] (W_P k) := fun k hk ↦
    (hI_meas k hk.le).smul (hA_meas k hk.le)
  have hWP_bdd : ∀ k < T, ∀ ω, ‖W_P k ω‖ ≤ 4 * η * R / (T : ℝ) ^ 2 := fun k hk ω ↦ by
    dsimp only [W_P]
    rcases hI_01 k ω with h0 | h1
    · rw [h0, zero_smul, norm_zero]; positivity
    · have hgood : P ω k ≤ 4 * R ^ 2 / (T : ℝ) ^ 2 := by
        by_contra hnot
        have hI0 : I k ω = 0 := ite_eq_right_iff.2 fun ⟨_, h⟩ ↦ absurd (h k le_rfl).2 hnot
        linarith
      simpa only [h1, one_smul] using coeffVec_norm_le_of_potential_le hη_pos hT
        (by simpa [x] using hx₁ : ‖x 0 ω - xStar‖ ≤ R) hR.le hk hgood
  have hMP_tail := freedman_inner_max_tail_bound T (4 * η * R / (T : ℝ) ^ 2) (3 * lam)
    (by positivity) (by positivity) hV_nonneg hℓ_pos hWP_meas hWP_bdd hξ_meas hξ_bdd
    (fun k hk ↦ (hclip k hk).2.2.2.2.2) (fun k hk ↦ (hclip k hk).2.2.2.2.1)
  let B_b : Set Ω := {ω | ¬ ∀ k ∈ Finset.range T, ‖b_stop k ω‖ ≤ B}
  have hB_b_null : μ.real B_b = 0 :=
    null_ball_real_zero T fun k hk ↦ (hclip k (Finset.mem_range.1 hk)).2.2.1
  let B_pilot : Set Ω := {ω | 24 * σ < ‖c ω - gradF x₁‖}
  let B_Q : Set Ω :=
    {ω | 2 * (V * (T : ℝ)) + (3 * lam ^ 2) * ℓ < ∑ k ∈ Finset.range T, ‖e_stop k ω‖ ^ 2}
  let B_Mr : Set Ω := {ω | ∃ s ≤ T,
    Real.sqrt (2 * ((T : ℝ) * (4 * η * R) ^ 2 * V) * ℓ) + 2 * ((4 * η * R) * (3 * lam)) * ℓ <
      ∑ k ∈ Finset.range s, ⟪W_r k ω, ξ_stop k ω⟫_ℝ}
  let B_MP : Set Ω := {ω | ∃ s ≤ T,
    Real.sqrt (2 * ((T : ℝ) * (4 * η * R / (T : ℝ) ^ 2) ^ 2 * V) * ℓ) +
      2 * ((4 * η * R / (T : ℝ) ^ 2) * (3 * lam)) * ℓ <
      ∑ k ∈ Finset.range s, ⟪W_P k ω, ξ_stop k ω⟫_ℝ}
  let G_set : Set Ω := {ω |
    (f (x T ω) + (r (x T ω)).toReal) - (f xStar + (r xStar).toReal) ≤ 256 * R * lam * ℓ / (T : ℝ) ∧
    ∀ k ≤ T, ‖x k ω - xStar‖ ≤ 2 * R}
  have hfail_le : μ.real (B_pilot ∪ B_Q ∪ B_Mr ∪ B_MP ∪ B_b) ≤ δ := by
    have h1 := measureReal_union_le (μ := μ) (B_pilot ∪ B_Q ∪ B_Mr ∪ B_MP) B_b
    have h2 := measureReal_union_le (μ := μ) (B_pilot ∪ B_Q ∪ B_Mr) B_MP
    have h3 := measureReal_union_le (μ := μ) (B_pilot ∪ B_Q) B_Mr
    have h4 := measureReal_union_le (μ := μ) B_pilot B_Q
    have hexp_δ : Real.exp (-ℓ) = δ / 16 := hℓ ▸ exp_neg_log_div (by norm_num) hδ0
    linarith [hpilot_tail, hQ_tail, hMr_tail, hMP_tail]
  refine measureReal_ge_one_sub_of_subset (G := G_set)
    (B := B_pilot ∪ B_Q ∪ B_Mr ∪ B_MP ∪ B_b) ?_ hfail_le
  intro ω hωc
  by_contra hω_bad
  apply hωc
  simp only [Set.mem_union, not_or] at hω_bad
  rcases hω_bad with ⟨⟨⟨⟨hc_good, hQω⟩, hMrω⟩, hMPω⟩, hb_ω⟩
  have hc_good' : ‖c ω - gradF x₁‖ ≤ 24 * σ := not_lt.1 hc_good
  have hQω' : ∑ k ∈ Finset.range T, ‖e_stop k ω‖ ^ 2 ≤ 2 * (V * (T : ℝ)) + (3 * lam ^ 2) * ℓ :=
    not_lt.1 hQω
  have hMrω' : ∀ s ≤ T, ∑ k ∈ Finset.range s, ⟪W_r k ω, ξ_stop k ω⟫_ℝ ≤
      Real.sqrt (2 * ((T : ℝ) * (4 * η * R) ^ 2 * V) * ℓ) + 2 * ((4 * η * R) * (3 * lam)) * ℓ :=
    fun s hs ↦ not_lt.1 fun hlt ↦ hMrω ⟨s, hs, hlt⟩
  have hMPω' : ∀ s ≤ T, ∑ k ∈ Finset.range s, ⟪W_P k ω, ξ_stop k ω⟫_ℝ ≤
      Real.sqrt (2 * ((T : ℝ) * (4 * η * R / (T : ℝ) ^ 2) ^ 2 * V) * ℓ) +
        2 * ((4 * η * R / (T : ℝ) ^ 2) * (3 * lam)) * ℓ :=
    fun s hs ↦ not_lt.1 fun hlt ↦ hMPω ⟨s, hs, hlt⟩
  have hb_ω' : ∀ k ∈ Finset.range T, ‖b_stop k ω‖ ≤ B := by by_contra hnot; exact hb_ω hnot
  have hQ_le : ∑ k ∈ Finset.range T, ‖e_stop k ω‖ ^ 2 ≤ 7 * lam ^ 2 * ℓ := by linarith
  have hVT' : V * (T : ℝ) ≤ 2 * lam ^ 2 * ℓ := by
    have hVeq : V * (T : ℝ) = 2 * σ ^ p * (T : ℝ) * lam ^ (2 - p) := by dsimp [V]; ring
    linarith
  have hBT' : B * (T : ℝ) ≤ 2 * lam * ℓ := by
    have hBeq : B * (T : ℝ) = 2 * σ ^ p * (T : ℝ) * lam ^ (1 - p) := by dsimp [B]; ring
    linarith
  have hMr_le : ∀ s ≤ T, ∑ k ∈ Finset.range s, ⟪W_r k ω, ξ_stop k ω⟫_ℝ ≤ R ^ 2 / 4 := fun s hs ↦ by
    have h32 := freedman_sqrt_tail_le (by positivity) hlam_pos.le hℓ_pos.le hVT' (hMrω' s hs)
    calc ∑ k ∈ Finset.range s, ⟪W_r k ω, ξ_stop k ω⟫_ℝ ≤ 8 * (4 * η * R) * lam * ℓ := h32
      _ = R ^ 2 / 4 := by rw [hη]; field_simp [hlam_pos.ne', hℓ_pos.ne']; ring
  have hMP_le : ∀ s ≤ T,
      ∑ k ∈ Finset.range s, ⟪W_P k ω, ξ_stop k ω⟫_ℝ ≤ 32 * η * R * lam * ℓ / (T : ℝ) ^ 2 :=
    fun s hs ↦
      (freedman_sqrt_tail_le (by positivity) hlam_pos.le hℓ_pos.le hVT' (hMPω' s hs)).trans_eq
        (by ring)
  have hwt := linear_decay_weights hη_pos hT (x := fun k ↦ x k ω)
    (by simpa [x] using hx₁ : ‖x 0 ω - xStar‖ ≤ R)
  have hpref := prefix_comparison (TauCeti.convex_setOf_ne_top hr_conv) hF_conv hT hstep_pos
    (hxStar := hxStar_top) (fun k hk ↦ hx_dom k hk ω)
    (fun k hk ↦ hmin_real (x k ω) (hx_dom k hk ω))
    (fun k hk u hu ↦ by
      have hx_eq : x (k + 1) ω =
          prox r (step k) (x k ω - step k • (gradF (x k ω) + e_raw k ω)) := by
        simp only [x, shiftedProxClippedSgdIter_succ, e_raw, add_sub_cancel]; rfl
      rw [hx_eq]
      have hsm := prox_step_smooth hf_conv hf_smooth hr_prop hr_conv hr_lsc hL (hstep_pos k hk)
        ((hstep_le k hk).trans hη_le_2L) (x k ω) (e_raw k ω) u hu
      dsimp only at hsm
      linarith)
    (ρ := fun k ↦ step k ^ 2 * (‖e_raw k ω‖ ^ 2 + 0))
  have hrad : ∀ k < T,
      ‖x (k + 1) ω - xStar‖ ^ 2 ≤
        ‖x k ω - xStar‖ ^ 2 - 2 * step k * ⟪e_raw k ω, x k ω - xStar⟫_ℝ +
          2 * step k ^ 2 * ‖e_raw k ω‖ ^ 2 := fun k hk ↦ by
    have hx_eq : x (k + 1) ω =
        prox r (step k) (x k ω - step k • (gradF (x k ω) + e_raw k ω)) := by
      simp only [x, shiftedProxClippedSgdIter_succ, e_raw, add_sub_cancel]; rfl
    rw [hx_eq]
    exact prox_radius_recursion hf_conv hf_smooth hr_prop hr_conv hr_lsc hmin hL (hstep_pos k hk)
      ((hstep_le k hk).trans (hη_le_2L.trans (by
        rw [div_le_div_iff₀ (by positivity) hL]; linarith))) (x k ω) (e_raw k ω)
  have hηlam_eq : η * lam * ℓ = R / 128 := by rw [hη]; field_simp [hlam_pos.ne', hℓ_pos.ne']
  have hind : ∀ s ≤ T,
      (∀ j ≤ s, ‖x j ω - xStar‖ ≤ 2 * R ∧ P ω j ≤ 4 * R ^ 2 / (T : ℝ) ^ 2) ∧
      (1 ≤ s → P ω s + step (s - 1) * v s * ((f (x s ω) + (r (x s ω)).toReal) -
        (f xStar + (r xStar).toReal)) ≤ 2 * R ^ 2 / (T : ℝ) ^ 2) := fun s hs ↦ by
    induction s with
    | zero =>
      refine ⟨fun j hj ↦ ?_, fun h1 ↦ by omega⟩
      rcases Nat.le_zero.1 hj with rfl
      exact ⟨hx₁.trans (by linarith), hwt.2.2.2.1.trans (by gcongr; nlinarith [sq_nonneg R])⟩
    | succ m ih =>
      have hmT : m < T := Nat.lt_of_succ_le hs
      have hPm := (ih hmT.le).1
      have hI_one : ∀ k ≤ m, I k ω = 1 := fun k hk ↦
        ite_eq_left_iff.2 fun h ↦ absurd ⟨hc_good', fun j hj ↦ hPm j (hj.trans hk)⟩ h
      have he_eq : ∀ k ≤ m, e_raw k ω = b_stop k ω + ξ_stop k ω := fun k hk ↦ by
        have h1 : e_stop k ω = e_raw k ω := by simp [he_stop_eq, hI_one k hk]
        rw [← h1]; simp [ξ_stop]
      have hQ_sub : ∑ k ∈ Finset.range (m + 1), ‖e_raw k ω‖ ^ 2 ≤ 7 * lam ^ 2 * ℓ := by
        calc ∑ k ∈ Finset.range (m + 1), ‖e_raw k ω‖ ^ 2
            = ∑ k ∈ Finset.range (m + 1), ‖e_stop k ω‖ ^ 2 :=
              Finset.sum_congr rfl fun k hk ↦ by
                rw [he_stop_eq, ite_eq_left_iff.2 fun h ↦ absurd (hI_one k (Nat.lt_succ_iff.1
                  (Finset.mem_range.1 hk))) h]
          _ ≤ ∑ k ∈ Finset.range T, ‖e_stop k ω‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs) fun _ _ _ ↦ sq_nonneg _
          _ ≤ 7 * lam ^ 2 * ℓ := hQ_le
      have hrad_m1 := composite_radius_closed_step hs hR hη_pos hlam_pos hℓ_gt1 (by positivity)
        hη hBT' (by simpa [x] using hx₁) (fun k hk ↦ (hPm k hk).1) hstep_pos hstep_le hrad he_eq
        (fun k hk ↦ by simp [W_r, hI_one k hk]) (fun k hk ↦ hb_ω' k (Finset.mem_range.2 hk))
        (hMr_le (m + 1) hs) hQ_sub
      have hpre := hpref (m + 1) (Nat.succ_pos m) hs
      have hstep := potential_prefix_closed_step hs hη_pos.le hlam_pos.le hℓ_gt1 (by positivity)
        le_rfl hBT' hηlam_eq.le (by rw [mul_zero, zero_mul]; positivity) hwt.2.2.2.1 hwt.2.2.2.2.1
        (by simpa only [Nat.succ_sub_one] using hpre.2.1)
        ((le_add_of_nonneg_right hpre.2.2.1).trans hpre.2.2.2) he_eq
        (fun k hk ↦ hb_ω' k (Finset.mem_range.2 hk))
        (fun k hk ↦ coeffVec_norm_le_of_potential_le hη_pos hT
          (by simpa [x] using hx₁ : ‖x 0 ω - xStar‖ ≤ R) hR.le (hk.trans_lt hmT) (hPm k hk).2)
        (by
          have heq : ∑ k ∈ Finset.range (m + 1), ⟪A ω k, ξ_stop k ω⟫_ℝ =
              ∑ k ∈ Finset.range (m + 1), ⟪W_P k ω, ξ_stop k ω⟫_ℝ :=
            Finset.sum_congr rfl fun k hk ↦ by
              simp [W_P, hI_one k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
          exact heq.trans_le (hMP_le (m + 1) hs))
        hQ_sub
      refine ⟨fun j hj ↦ ?_, fun _ ↦ by simpa only [Nat.succ_sub_one] using hstep.1⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (Nat.lt_succ_of_le hj)) with hjm | rfl
      · exact hPm j (Nat.le_of_lt_succ hjm)
      · exact ⟨hrad_m1, hstep.2⟩
  have hfinal := last_iterate_subopt_of_potential_bound hT hR hη_pos (by positivity : 0 < lam * ℓ)
    (by rw [hη]; ring) hwt.2.2.1 hwt.2.1 (((hind T le_rfl).2 hT))
  have hfinal' : (f (x T ω) + (r (x T ω)).toReal) - (f xStar + (r xStar).toReal) ≤
      256 * R * lam * ℓ / (T : ℝ) := by
    have heq : 256 * R * (lam * ℓ) / (T : ℝ) = 256 * R * lam * ℓ / (T : ℝ) := by ring
    linarith
  exact show ω ∈ G_set from ⟨hfinal', fun k hk ↦ ((hind T le_rfl).1 k hk).1⟩

end CompositeTheorem

end Papers.arxiv_2610_18555

end
