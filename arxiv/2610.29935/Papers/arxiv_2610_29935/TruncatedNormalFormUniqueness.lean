module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damiano Greco, Tadahiro Oh, Philippe Sosoe,
   Yuzhao Wang, "Normal form approach to unconditional well-posedness of the periodic stochastic
   Korteweg-de Vries equation with an additive noise", arXiv:2610.29935,
   https://arxiv.org/abs/2610.29935. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29935.TruncatedNormalForm

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 5.2 Truncated Stochastic Normal-Form Pathwise Uniqueness (Remark 5.5)

This module proves pathwise uniqueness up to any bounded stopping time $\tau \le T$
(**Remark 5.5**, `truncNF_unique_stopped`) and on $[0, T]$
(`truncNF_unique_on_interval`) for the truncated second-order stochastic normal-form equation
eq. (5.17), without requiring any a priori moment bound on the solutions.

## Main declarations

* `Papers.arxiv_2610_29935.truncNF_unique_stopped`: pathwise uniqueness up to $\tau \le T$
  (**Remark 5.5**).
* `Papers.arxiv_2610_29935.truncNF_unique_on_interval`: pathwise uniqueness on $[0, T]$.

## Source correspondence

* Section 5.2, Lemma 5.4 and Remark 5.5 of
  `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace Interval

namespace Papers.arxiv_2610_29935

/-! ### Section 1: Elementary Convexity and Increment Helpers -/

section Helpers

theorem sq_sum5_le_c (a₁ a₂ a₃ a₄ a₅ : ℝ) :
    (a₁ + a₂ + a₃ + a₄ + a₅) ^ 2 ≤
      5 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 + a₅ ^ 2) := by
  nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₁ - a₃), sq_nonneg (a₁ - a₄),
    sq_nonneg (a₁ - a₅), sq_nonneg (a₂ - a₃), sq_nonneg (a₂ - a₄),
    sq_nonneg (a₂ - a₅), sq_nonneg (a₃ - a₄), sq_nonneg (a₃ - a₅),
    sq_nonneg (a₄ - a₅)]

theorem sq_sum6_le_c (a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) :
    (a₁ + a₂ + a₃ + a₄ + a₅ + a₆) ^ 2 ≤
      6 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 + a₅ ^ 2 + a₆ ^ 2) := by
  nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₁ - a₃), sq_nonneg (a₁ - a₄),
    sq_nonneg (a₁ - a₅), sq_nonneg (a₁ - a₆), sq_nonneg (a₂ - a₃),
    sq_nonneg (a₂ - a₄), sq_nonneg (a₂ - a₅), sq_nonneg (a₂ - a₆),
    sq_nonneg (a₃ - a₄), sq_nonneg (a₃ - a₅), sq_nonneg (a₃ - a₆),
    sq_nonneg (a₄ - a₅), sq_nonneg (a₄ - a₆), sq_nonneg (a₅ - a₆)]

theorem measurableSet_det_stop_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (t₀ : ℝ≥0) {T r : ℝ≥0} (_hr : r ≤ T) :
    MeasurableSet[ℱ r] {_ω : Ω | t₀ ≤ r} := by
  by_cases h : t₀ ≤ r
  · rw [show {_ω : Ω | t₀ ≤ r} = univ from eq_univ_of_forall fun _ ↦ h]
    exact @MeasurableSet.univ Ω (ℱ r)
  · rw [show {_ω : Ω | t₀ ≤ r} = ∅ from eq_empty_of_forall_notMem fun _ hr' ↦ h hr']
    exact @MeasurableSet.empty Ω (ℱ r)

theorem integrable_sq_sSup_Icc_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T t₁ t₂ : ℝ≥0} (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T)
    {I : ℝ≥0 → Ω → RealHSpaceZero 0} (hI : HasContinuousSupMoment ℱ P T 2 I) :
    Integrable (fun ω ↦ sSup ((fun q : ℝ≥0 ↦ ‖I q ω - I t₁ ω‖) '' Icc t₁ t₂) ^ 2) P := by
  let Δ := fun r ω ↦ I (min (max r t₁) t₂) ω - I t₁ ω
  have hΔ_a : ∀ r ≤ T, StronglyMeasurable[ℱ r] (Δ r) := fun r _ ↦ by
    by_cases hr1 : r ≤ t₁
    · have hz : Δ r = fun _ ↦ 0 := funext fun ω ↦ by
        dsimp only [Δ]; rw [max_eq_right hr1, min_eq_left ht₁₂, sub_self]
      rw [hz]; exact stronglyMeasurable_const
    · have hgt : t₁ < r := lt_of_not_ge hr1
      have hm1 : min (max r t₁) t₂ ≤ r := (min_le_left _ _).trans (max_le le_rfl hgt.le)
      have hmT : min (max r t₁) t₂ ≤ T := (min_le_right _ _).trans ht₂T
      exact ((hI.stronglyAdapted hmT).mono (ℱ.mono hm1)).sub
        ((hI.stronglyAdapted (ht₁₂.trans ht₂T)).mono (ℱ.mono hgt.le))
  have hΔ_c : ∀ ω, ContinuousOn (fun r ↦ Δ r ω) (Iic T) := fun ω ↦
    ((hI.continuousOn_path ω).comp
      ((continuous_id.max continuous_const).min continuous_const).continuousOn
      fun _ _ ↦ (min_le_right _ _).trans ht₂T).sub continuousOn_const
  have hm := (measurable_sSup_norm_image_Iic
    (fun r hr ↦ (hΔ_a r hr).mono (ℱ.le r)) hΔ_c).pow_const 2
  have hheq : (fun ω ↦ sSup ((fun q : ℝ≥0 ↦ ‖I q ω - I t₁ ω‖) '' Icc t₁ t₂) ^ 2) =
      fun ω ↦ sSup ((fun r : ℝ≥0 ↦ ‖Δ r ω‖) '' Iic T) ^ 2 := by
    funext ω; congr 2; ext x; simp only [mem_image, mem_Icc, mem_Iic]
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      exact ⟨q, hq2.trans ht₂T, by simp [Δ, max_eq_left hq1, min_eq_left hq2]⟩
    · rintro ⟨r, _, rfl⟩
      exact ⟨min (max r t₁) t₂, ⟨le_min (le_max_right r t₁) ht₁₂, min_le_right _ _⟩, rfl⟩
  rw [hheq]
  refine (hI.memLp_sSup_norm.integrable_sq.const_mul 4).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hsup_le : sSup ((fun r : ℝ≥0 ↦ ‖Δ r ω‖) '' Iic T) ≤
      2 * sSup ((fun r : ℝ≥0 ↦ ‖I r ω‖) '' Iic T) := by
    refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
    rintro _ ⟨r, _, rfl⟩
    have h1 := norm_le_sSup_image_Iic ((min_le_right (max r t₁) t₂).trans ht₂T)
      (hI.continuousOn_path ω)
    have h2 := norm_le_sSup_image_Iic (ht₁₂.trans ht₂T) (hI.continuousOn_path ω)
    exact (norm_sub_le _ _).trans (by linarith)
  have hnn : 0 ≤ sSup ((fun r : ℝ≥0 ↦ ‖Δ r ω‖) '' Iic T) :=
    Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
  exact (pow_le_pow_left₀ hnn hsup_le 2).trans_eq (by ring)

end Helpers

/-! ### Section 2: Pathwise Uniqueness on `[0, τ]` (Remark 5.5 `\label{REM:uniq2}`) -/

section StoppedUniqueness

/-- **Remark 5.5 (`REM:uniq2`, `truncNF_unique_stopped`)**:
For any $R > 0$, $K \ge K_*(R)$, `M : Option ℕ`, $T \ge 0$, bounded `ℱ`-stopping time $\tau \le T$,
and any two adapted continuous processes $u_1, u_2$ on $[0, T]$ solving the stopped truncated
stochastic normal-form equation (`IsTruncStochNFSolStopped`) on $[0, \tau]$, we have
$u_1(t) = u_2(t)$ for all $t \in [0, \tau(\omega)]$ almost surely (without requiring any a priori
moment hypothesis on $u_1$ or $u_2$). -/
theorem truncNF_unique_stopped {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {K : ℝ} {R : ℝ} (hR : 0 < R) (hK : truncNFModThreshold R ≤ K) (M : Option ℕ)
    {T : ℝ≥0} {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T)
    (hτ_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t})
    (u₀ : RealHSpaceZero 0) {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    (Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0)
    {u₁ u₂ : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hu₁_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u₁ t))
    (hu₁_c : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u₁ t ω) (Iic T))
    (hu₂_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u₂ t))
    (hu₂_c : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u₂ t ω) (Iic T))
    (hsol₁ : IsTruncStochNFSolStopped ℱ P β K M R T τ u₀ Φ Ψinter u₁)
    (hsol₂ : IsTruncStochNFSolStopped ℱ P β K M R T τ u₀ Φ Ψinter u₂) :
    ∀ᵐ ω ∂P, ∀ t ≤ τ ω, u₁ t ω = u₂ t ω := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Φ0 := (zeroMeanInclusion 0).comp Φ
  have hΦ0 : Φ0.IsHilbertSchmidt := (isHilbertSchmidt_zeroMeanInclusion_comp_iff Φ).2 hΦ
  have hK1 : 1 ≤ K := (one_le_truncNFModThreshold R).trans hK
  obtain ⟨I2_1, I31_1, I32_1, hI2_1, hI31_1, hI32_1, heq₁⟩ := hsol₁
  obtain ⟨I2_2, I31_2, I32_2, hI2_2, hI31_2, hI32_2, heq₂⟩ := hsol₂
  let LD := truncNFDriftLip R K Φ
  let LΓ2 := truncNFNoiseLipSq R Φ
  have hLD_nn : 0 ≤ LD := truncNFDriftLip_nonneg R K Φ
  have hLΓ_nn : 0 ≤ LΓ2 := truncNFNoiseLipSq_nonneg R Φ
  let denom : ℝ := 80 * LD + 320 * LΓ2 + 1
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  let δ_star : ℝ := 1 / denom
  have hδ_pos : 0 < δ_star := div_pos one_pos hdenom_pos
  let N_steps : ℕ := Nat.ceil ((T : ℝ) / δ_star) + 1
  have hN_pos_nat : 0 < N_steps := by dsimp [N_steps]; omega
  have hN_pos : 0 < (N_steps : ℝ) := Nat.cast_pos.2 hN_pos_nat
  have hN_ne_nn : (N_steps : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hN_pos_nat.ne'
  let grid : ℕ → ℝ≥0 := fun m ↦ ((m : ℝ≥0) / (N_steps : ℝ≥0)) * T
  have hgrid_0 : grid 0 = 0 := by simp [grid]
  have hgrid_N : grid N_steps = T := by
    dsimp only [grid]; rw [div_self hN_ne_nn, one_mul]
  have hgrid_le {m : ℕ} (hm : m ≤ N_steps) : grid m ≤ T := by
    dsimp only [grid]
    exact mul_le_of_le_one_left (zero_le : (0 : ℝ≥0) ≤ T)
      ((div_le_one (Nat.cast_pos.2 hN_pos_nat)).2 (Nat.cast_le.2 hm))
  have hgrid_mono {m : ℕ} : grid m ≤ grid (m + 1) := by
    dsimp only [grid]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.le_succ m))
        (zero_le : (0 : ℝ≥0) ≤ (N_steps : ℝ≥0))) (zero_le : (0 : ℝ≥0) ≤ T)
  have hstep_small (m : ℕ) :
      5 * ((grid (m + 1) : ℝ) - (grid m : ℝ)) ^ 2 * LD ^ 2 +
        20 * ((grid (m + 1) : ℝ) - (grid m : ℝ)) * LΓ2 ≤ 1 / 8 := by
    have hdiff_eq : (grid (m + 1) : ℝ) - (grid m : ℝ) = (T : ℝ) / (N_steps : ℝ) := by
      dsimp only [grid]; push_cast; field_simp [hN_pos.ne']; ring
    rw [hdiff_eq]
    set δ : ℝ := (T : ℝ) / (N_steps : ℝ)
    have hδ_nn : 0 ≤ δ := div_nonneg (NNReal.coe_nonneg T) hN_pos.le
    have hδ_le : δ ≤ δ_star := by
      have hceil : (T : ℝ) / δ_star ≤ (N_steps : ℝ) := by
        dsimp only [N_steps]; push_cast; linarith [Nat.le_ceil ((T : ℝ) / δ_star)]
      exact (div_le_iff₀ hN_pos).2 (((div_le_iff₀ hδ_pos).1 hceil).trans_eq (mul_comm _ _))
    have hδ_LD : δ * LD ≤ 1 / 80 := by
      calc δ * LD ≤ δ_star * LD := mul_le_mul_of_nonneg_right hδ_le hLD_nn
        _ = LD / denom := by dsimp [δ_star]; ring
        _ ≤ 1 / 80 := (div_le_iff₀ hdenom_pos).2 (by dsimp [denom]; linarith)
    have hδ_LΓ : δ * LΓ2 ≤ 1 / 320 := by
      calc δ * LΓ2 ≤ δ_star * LΓ2 := mul_le_mul_of_nonneg_right hδ_le hLΓ_nn
        _ = LΓ2 / denom := by dsimp [δ_star]; ring
        _ ≤ 1 / 320 := (div_le_iff₀ hdenom_pos).2 (by dsimp [denom]; linarith)
    have h1 : 5 * δ ^ 2 * LD ^ 2 ≤ 5 * (1 / 80 : ℝ) ^ 2 := by
      have hsq : (δ * LD) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hδ_nn hLD_nn) hδ_LD 2
      calc 5 * δ ^ 2 * LD ^ 2 = 5 * (δ * LD) ^ 2 := by ring
        _ ≤ 5 * (1 / 80 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
    have h2 : 20 * δ * LΓ2 ≤ 20 * (1 / 320 : ℝ) := by
      calc 20 * δ * LΓ2 = 20 * (δ * LΓ2) := by ring
        _ ≤ 20 * (1 / 320 : ℝ) := mul_le_mul_of_nonneg_left hδ_LΓ (by norm_num)
    linarith [h1, h2, (by norm_num : 5 * (1 / 80 : ℝ) ^ 2 + 20 * (1 / 320 : ℝ) ≤ 1 / 8)]
  -- A priori square-integrability of `stoppedSupNorm (u₁ - u₂) σ` for any stopping time `σ ≤ τ`
  have hstop_diff_int {σ : Ω → ℝ≥0} (hσ_le : ∀ ω, σ ω ≤ τ ω)
      (hσ_stop : ∀ r ≤ T, MeasurableSet[ℱ r] {ω | σ ω ≤ r}) :
      Integrable (fun ω ↦ stoppedSupNorm (fun t ω' ↦ u₁ t ω' - u₂ t ω') σ ω ^ 2) P := by
    have hσT : ∀ ω, σ ω ≤ T := fun ω ↦ (hσ_le ω).trans (hτ_le ω)
    have hm := (measurable_stoppedSupNorm P (fun t ht ↦ (hu₁_a t ht).sub (hu₂_a t ht))
      (fun ω ↦ (hu₁_c ω).sub (hu₂_c ω)) hσT hσ_stop)
    let CB : ℝ := (constB2 * (2 * R) ^ 2 + constB3 * (2 * R) ^ 3) * K ^ (-(1 / 8 : ℝ))
    let CD : ℝ := K * (constN11 * (2 * R) ^ 2 + constN21 * (2 * R) ^ 3) +
      (constN31 + constN32) * (2 * R) ^ 4 +
      (constQ2 + (constQ31 + constQ32) * (2 * R)) * Φ0.hilbertSchmidtNorm ^ 2
    have hCD_nn : 0 ≤ CD := by
      dsimp only [CD]
      have hK0 : 0 ≤ K := by linarith
      positivity [constN11_pos, constN21_pos, constN31_pos, constN32_pos,
        constQ2_pos, constQ31_pos, constQ32_pos]
    have hdom_lp := (((memLp_const (4 * CB + 2 * (T : ℝ) * CD)).add
      (hI2_1.wSub hβ hI2_2).hasContinuousSupMoment.memLp_sSup_norm).add
      (hI31_1.wSub hβ hI31_2).hasContinuousSupMoment.memLp_sSup_norm).add
      (hI32_1.wSub hβ hI32_2).hasContinuousSupMoment.memLp_sSup_norm
    have hmem : MemLp (stoppedSupNorm (fun t ω' ↦ u₁ t ω' - u₂ t ω') σ) 2 P := by
      refine hdom_lp.mono' hm.aestronglyMeasurable ?_
      filter_upwards [heq₁, heq₂] with ω h1ω h2ω
      rw [Real.norm_of_nonneg (stoppedSupNorm_nonneg _ σ ω)]
      unfold stoppedSupNorm
      refine csSup_le ⟨‖u₁ 0 ω - u₂ 0 ω‖, 0, (zero_le : (0 : ℝ≥0) ≤ σ ω), rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      dsimp only
      have hsτ : s ≤ τ ω := hs.trans (hσ_le ω)
      have hsT : s ≤ T := hsτ.trans (hτ_le ω)
      have eq1 := h1ω s hsT
      have eq2 := h2ω s hsT
      rw [min_eq_left hsτ] at eq1 eq2
      have hsub : u₁ s ω - u₂ s ω =
          ((nfBoundary K M (s : ℝ) (truncProc R u₁ s ω) - nfBoundary K M 0 (truncProc R u₁ 0 ω)) -
            (nfBoundary K M (s : ℝ) (truncProc R u₂ s ω) -
              nfBoundary K M 0 (truncProc R u₂ 0 ω))) +
          ((∫ r in Icc (0 : ℝ) (s : ℝ), nfDrift K M r Φ0 (truncProc R u₁ r.toNNReal ω)) -
            ∫ r in Icc (0 : ℝ) (s : ℝ), nfDrift K M r Φ0 (truncProc R u₂ r.toNNReal ω)) +
          (I2_1 s ω - I2_2 s ω) + (I31_1 s ω - I31_2 s ω) + (I32_1 s ω - I32_2 s ω) := by
        rw [eq1, eq2]; abel
      rw [hsub]
      have hb1 := norm_nfBoundary_le_of_ball le_rfl hK1 (by positivity : 0 ≤ 2 * R) M (s : ℝ)
        (norm_truncProc_le hR hu₁_c hsT ω)
      have hb2 := norm_nfBoundary_le_of_ball le_rfl hK1 (by positivity : 0 ≤ 2 * R) M 0
        (norm_truncProc_le hR hu₁_c (zero_le : (0 : ℝ≥0) ≤ T) ω)
      have hb3 := norm_nfBoundary_le_of_ball le_rfl hK1 (by positivity : 0 ≤ 2 * R) M (s : ℝ)
        (norm_truncProc_le hR hu₂_c hsT ω)
      have hb4 := norm_nfBoundary_le_of_ball le_rfl hK1 (by positivity : 0 ≤ 2 * R) M 0
        (norm_truncProc_le hR hu₂_c (zero_le : (0 : ℝ≥0) ≤ T) ω)
      have hbd_all : ‖(nfBoundary K M (s : ℝ) (truncProc R u₁ s ω) -
            nfBoundary K M 0 (truncProc R u₁ 0 ω)) -
          (nfBoundary K M (s : ℝ) (truncProc R u₂ s ω) -
            nfBoundary K M 0 (truncProc R u₂ 0 ω))‖ ≤ 4 * CB := by
        have ht1 := norm_sub_le (nfBoundary K M (s : ℝ) (truncProc R u₁ s ω) -
          nfBoundary K M 0 (truncProc R u₁ 0 ω))
          (nfBoundary K M (s : ℝ) (truncProc R u₂ s ω) -
            nfBoundary K M 0 (truncProc R u₂ 0 ω))
        have ht2 := norm_sub_le (nfBoundary K M (s : ℝ) (truncProc R u₁ s ω))
          (nfBoundary K M 0 (truncProc R u₁ 0 ω))
        have ht3 := norm_sub_le (nfBoundary K M (s : ℝ) (truncProc R u₂ s ω))
          (nfBoundary K M 0 (truncProc R u₂ 0 ω))
        dsimp only [CB] at *; linarith
      have hdr_single (u : ℝ≥0 → Ω → RealHSpaceZero 0)
          (hu_c : ∀ ω', ContinuousOn (fun t ↦ u t ω') (Iic T)) :
          ‖∫ r in Icc (0 : ℝ) (s : ℝ), nfDrift K M r Φ0 (truncProc R u r.toNNReal ω)‖ ≤
            (T : ℝ) * CD := by
        have hc := (continuousOn_nfDrift_curve_Icc le_rfl hK1 M hΦ0
          (truncProc_continuousOn (R := R) hu_c ω)).mono
          (Icc_subset_Icc_right (NNReal.coe_le_coe.2 hsT))
        calc ‖∫ r in Icc (0 : ℝ) (s : ℝ), nfDrift K M r Φ0 (truncProc R u r.toNNReal ω)‖
            ≤ ∫ r in Icc (0 : ℝ) (s : ℝ), ‖nfDrift K M r Φ0 (truncProc R u r.toNNReal ω)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ in Icc (0 : ℝ) (s : ℝ), CD :=
              setIntegral_mono_on hc.integrableOn_Icc.norm
                (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc fun r hr ↦
                norm_nfDrift_le_of_ball le_rfl hK1 (by positivity : 0 ≤ 2 * R) M r hΦ0
                  (norm_truncProc_le hR hu_c ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans hsT) ω)
          _ = (s : ℝ) * CD := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (NNReal.coe_nonneg s),
                sub_zero]
          _ ≤ (T : ℝ) * CD := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hsT) hCD_nn
      have hdr_all : ‖(∫ r in Icc (0 : ℝ) (s : ℝ), nfDrift K M r Φ0 (truncProc R u₁ r.toNNReal ω)) -
          ∫ r in Icc (0 : ℝ) (s : ℝ), nfDrift K M r Φ0 (truncProc R u₂ r.toNNReal ω)‖ ≤
          2 * (T : ℝ) * CD :=
        (norm_sub_le _ _).trans
          (by linarith [hdr_single u₁ hu₁_c, hdr_single u₂ hu₂_c])
      have hi2 := norm_le_sSup_image_Iic hsT
        ((hI2_1.wSub hβ hI2_2).hasContinuousSupMoment.continuousOn_path ω)
      have hi31 := norm_le_sSup_image_Iic hsT
        ((hI31_1.wSub hβ hI31_2).hasContinuousSupMoment.continuousOn_path ω)
      have hi32 := norm_le_sSup_image_Iic hsT
        ((hI32_1.wSub hβ hI32_2).hasContinuousSupMoment.continuousOn_path ω)
      dsimp only [Pi.add_apply] at *
      have htri1 := norm_add_le
        (((nfBoundary K M (s : ℝ) (truncProc R u₁ s ω) - nfBoundary K M 0 (truncProc R u₁ 0 ω)) -
            (nfBoundary K M (s : ℝ) (truncProc R u₂ s ω) -
              nfBoundary K M 0 (truncProc R u₂ 0 ω))) +
          ((∫ r in Icc (0 : ℝ) (s : ℝ), nfDrift K M r Φ0 (truncProc R u₁ r.toNNReal ω)) -
            ∫ r in Icc (0 : ℝ) (s : ℝ), nfDrift K M r Φ0 (truncProc R u₂ r.toNNReal ω)) +
          (I2_1 s ω - I2_2 s ω) + (I31_1 s ω - I31_2 s ω))
        (I32_1 s ω - I32_2 s ω)
      have htri2 := norm_add_le
        (((nfBoundary K M (s : ℝ) (truncProc R u₁ s ω) - nfBoundary K M 0 (truncProc R u₁ 0 ω)) -
            (nfBoundary K M (s : ℝ) (truncProc R u₂ s ω) -
              nfBoundary K M 0 (truncProc R u₂ 0 ω))) +
          ((∫ r in Icc (0 : ℝ) (s : ℝ), nfDrift K M r Φ0 (truncProc R u₁ r.toNNReal ω)) -
            ∫ r in Icc (0 : ℝ) (s : ℝ), nfDrift K M r Φ0 (truncProc R u₂ r.toNNReal ω)) +
          (I2_1 s ω - I2_2 s ω))
        (I31_1 s ω - I31_2 s ω)
      have htri3 := norm_add_le
        (((nfBoundary K M (s : ℝ) (truncProc R u₁ s ω) - nfBoundary K M 0 (truncProc R u₁ 0 ω)) -
            (nfBoundary K M (s : ℝ) (truncProc R u₂ s ω) -
              nfBoundary K M 0 (truncProc R u₂ 0 ω))) +
          ((∫ r in Icc (0 : ℝ) (s : ℝ), nfDrift K M r Φ0 (truncProc R u₁ r.toNNReal ω)) -
            ∫ r in Icc (0 : ℝ) (s : ℝ), nfDrift K M r Φ0 (truncProc R u₂ r.toNNReal ω)))
        (I2_1 s ω - I2_2 s ω)
      have htri4 := norm_add_le
        ((nfBoundary K M (s : ℝ) (truncProc R u₁ s ω) - nfBoundary K M 0 (truncProc R u₁ 0 ω)) -
          (nfBoundary K M (s : ℝ) (truncProc R u₂ s ω) -
            nfBoundary K M 0 (truncProc R u₂ 0 ω)))
        ((∫ r in Icc (0 : ℝ) (s : ℝ), nfDrift K M r Φ0 (truncProc R u₁ r.toNNReal ω)) -
          ∫ r in Icc (0 : ℝ) (s : ℝ), nfDrift K M r Φ0 (truncProc R u₂ r.toNNReal ω))
      linarith
    exact hmem.integrable_sq
  -- Inductive step across the uniform grid `0, grid 1, ..., grid N_steps = T`
  have hind : ∀ m ≤ N_steps, ∀ᵐ ω ∂P, ∀ s ≤ min (grid m) (τ ω), u₁ s ω = u₂ s ω := by
    intro m hm
    induction m with
    | zero =>
      filter_upwards [heq₁, heq₂] with ω h1ω h2ω s hs
      rw [hgrid_0, zero_min] at hs
      have hs0 : s = 0 := le_zero_iff.1 hs
      subst hs0
      have eq1 := h1ω 0 (zero_le : (0 : ℝ≥0) ≤ T)
      have eq2 := h2ω 0 (zero_le : (0 : ℝ≥0) ≤ T)
      rw [zero_min] at eq1 eq2
      have hi0 (u : ℝ≥0 → Ω → RealHSpaceZero 0) :
          (∫ r in Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ),
            nfDrift K M r Φ0 (truncProc R u r.toNNReal ω)) = 0 :=
        MeasureTheory.setIntegral_measure_zero _
          (by rw [NNReal.coe_zero, Real.volume_Icc, sub_self, ENNReal.ofReal_zero])
      rw [hi0 u₁, NNReal.coe_zero, sub_self, hI2_1.eval_zero ω, hI31_1.eval_zero ω,
        hI32_1.eval_zero ω] at eq1
      rw [hi0 u₂, NNReal.coe_zero, sub_self, hI2_2.eval_zero ω, hI31_2.eval_zero ω,
        hI32_2.eval_zero ω] at eq2
      rw [eq1, eq2]
    | succ m ihm =>
      have hae_past := ihm (Nat.le_of_succ_le hm)
      set t₁ := grid m
      set t₂ := grid (m + 1)
      have ht₁₂ : t₁ ≤ t₂ := hgrid_mono
      have ht₂T : t₂ ≤ T := hgrid_le hm
      have ht₁T : t₁ ≤ T := ht₁₂.trans ht₂T
      have hτ1_le : ∀ _ : Ω, t₁ ≤ T := fun _ ↦ ht₁T
      have hτ1_stop : ∀ r ≤ T, MeasurableSet[ℱ r] {_ω : Ω | t₁ ≤ r} :=
        fun r hr ↦ measurableSet_det_stop_le t₁ hr
      have hI2_t1 : ∀ᵐ ω ∂P, ∀ s ≤ t₁, I2_1 s ω = I2_2 s ω := by
        have hae := (hI2_1.stopped hβ hτ1_le hτ1_stop).ae_forall_eq_of_ae_eq hβ
          (hI2_2.stopped hβ hτ1_le hτ1_stop) (hae_past.mono fun ω hpω ↦
            Eventually.of_forall fun s ↦ by
              by_cases h1 : s.toNNReal ≤ t₁
              · by_cases h2 : s.toNNReal ≤ τ ω
                · have htr := truncProc_eq_of_eq_on_Iic R fun q hq ↦
                    hpω q (hq.trans (le_min h1 h2))
                  simp [h1, h2, htr]
                · simp [h1, h2]
              · simp [h1])
        filter_upwards [hae] with ω hω s hs
        simpa only [min_eq_left hs] using hω s (hs.trans ht₁T)
      have hI31_t1 : ∀ᵐ ω ∂P, ∀ s ≤ t₁, I31_1 s ω = I31_2 s ω := by
        have hae := (hI31_1.stopped hβ hτ1_le hτ1_stop).ae_forall_eq_of_ae_eq hβ
          (hI31_2.stopped hβ hτ1_le hτ1_stop) (hae_past.mono fun ω hpω ↦
            Eventually.of_forall fun s ↦ by
              by_cases h1 : s.toNNReal ≤ t₁
              · by_cases h2 : s.toNNReal ≤ τ ω
                · have htr := truncProc_eq_of_eq_on_Iic R fun q hq ↦
                    hpω q (hq.trans (le_min h1 h2))
                  simp [h1, h2, htr]
                · simp [h1, h2]
              · simp [h1])
        filter_upwards [hae] with ω hω s hs
        simpa only [min_eq_left hs] using hω s (hs.trans ht₁T)
      have hI32_t1 : ∀ᵐ ω ∂P, ∀ s ≤ t₁, I32_1 s ω = I32_2 s ω := by
        have hae := (hI32_1.stopped hβ hτ1_le hτ1_stop).ae_forall_eq_of_ae_eq hβ
          (hI32_2.stopped hβ hτ1_le hτ1_stop) (hae_past.mono fun ω hpω ↦
            Eventually.of_forall fun s ↦ by
              by_cases h1 : s.toNNReal ≤ t₁
              · by_cases h2 : s.toNNReal ≤ τ ω
                · have htr := truncProc_eq_of_eq_on_Iic R fun q hq ↦
                    hpω q (hq.trans (le_min h1 h2))
                  simp [h1, h2, htr]
                · simp [h1, h2]
              · simp [h1])
        filter_upwards [hae] with ω hω s hs
        simpa only [min_eq_left hs] using hω s (hs.trans ht₁T)
      let σ₂ : Ω → ℝ≥0 := fun ω ↦ min t₂ (τ ω)
      have hσ₂_le : ∀ ω, σ₂ ω ≤ τ ω := fun ω ↦ min_le_right t₂ (τ ω)
      have hσ₂_T : ∀ ω, σ₂ ω ≤ T := fun ω ↦ (min_le_left t₂ (τ ω)).trans ht₂T
      have hσ₂_stop : ∀ r ≤ T, MeasurableSet[ℱ r] {ω | σ₂ ω ≤ r} :=
        fun r hr ↦ measurableSet_min_stop_le hr (fun s hs ↦ measurableSet_det_stop_le t₂ hs) hτ_stop
      let Δ2 : Ω → ℝ := stoppedSupNorm (fun t ω' ↦ u₁ t ω' - u₂ t ω') σ₂
      have hΔ2_int : Integrable (fun ω ↦ Δ2 ω ^ 2) P := hstop_diff_int hσ₂_le hσ₂_stop
      have hΔ2_nn : ∀ ω, 0 ≤ Δ2 ω := fun ω ↦ stoppedSupNorm_nonneg _ σ₂ ω
      have hrun_le : ∀ ω, ∀ r ≤ σ₂ ω,
          runningSupNorm (fun s ↦ u₁ s ω - u₂ s ω) r ≤ Δ2 ω := fun ω r hr ↦
        runningSupNorm_le_of_le (hΔ2_nn ω) fun s hs ↦
          norm_le_stoppedSupNorm (fun ω' ↦ (hu₁_c ω').sub (hu₂_c ω')) hσ₂_T (hs.trans hr)
      let S2 : Ω → ℝ := fun ω ↦
        sSup ((fun q : ℝ≥0 ↦ ‖(I2_1 q ω - I2_2 q ω) - (I2_1 t₁ ω - I2_2 t₁ ω)‖) '' Icc t₁ t₂)
      let S31 : Ω → ℝ := fun ω ↦
        sSup ((fun q : ℝ≥0 ↦ ‖(I31_1 q ω - I31_2 q ω) - (I31_1 t₁ ω - I31_2 t₁ ω)‖) '' Icc t₁ t₂)
      let S32 : Ω → ℝ := fun ω ↦
        sSup ((fun q : ℝ≥0 ↦ ‖(I32_1 q ω - I32_2 q ω) - (I32_1 t₁ ω - I32_2 t₁ ω)‖) '' Icc t₁ t₂)
      have hS2_int := integrable_sq_sSup_Icc_sub ht₁₂ ht₂T
        (hI2_1.wSub hβ hI2_2).hasContinuousSupMoment
      have hS31_int := integrable_sq_sSup_Icc_sub ht₁₂ ht₂T
        (hI31_1.wSub hβ hI31_2).hasContinuousSupMoment
      have hS32_int := integrable_sq_sSup_Icc_sub ht₁₂ ht₂T
        (hI32_1.wSub hβ hI32_2).hasContinuousSupMoment
      have hpt_ae : ∀ᵐ ω ∂P, Δ2 ω ^ 2 ≤
          5 * (((1 / 10 : ℝ) * Δ2 ω) ^ 2 + (((t₂ : ℝ) - (t₁ : ℝ)) * LD * Δ2 ω) ^ 2 +
            S2 ω ^ 2 + S31 ω ^ 2 + S32 ω ^ 2) := by
        filter_upwards [heq₁, heq₂, hae_past, hI2_t1, hI31_t1, hI32_t1] with
          ω h1ω h2ω hpω h2t1 h31t1 h32t1
        have hS2_nn : 0 ≤ S2 ω := Real.sSup_nonneg fun _ hy ↦ by
          rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
        have hS31_nn : 0 ≤ S31 ω := Real.sSup_nonneg fun _ hy ↦ by
          rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
        have hS32_nn : 0 ≤ S32 ω := Real.sSup_nonneg fun _ hy ↦ by
          rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
        have hdt_nn : 0 ≤ (t₂ : ℝ) - (t₁ : ℝ) := sub_nonneg.2 (NNReal.coe_le_coe.2 ht₁₂)
        have hsup_le : Δ2 ω ≤
            (1 / 10 : ℝ) * Δ2 ω + ((t₂ : ℝ) - (t₁ : ℝ)) * LD * Δ2 ω +
              S2 ω + S31 ω + S32 ω := by
          let R_rhs : ℝ := (1 / 10 : ℝ) * Δ2 ω + ((t₂ : ℝ) - (t₁ : ℝ)) * LD * Δ2 ω +
            S2 ω + S31 ω + S32 ω
          change sSup ((fun t : ℝ≥0 ↦ ‖u₁ t ω - u₂ t ω‖) '' Iic (σ₂ ω)) ≤ R_rhs
          refine csSup_le ⟨‖u₁ 0 ω - u₂ 0 ω‖, 0, (zero_le : (0 : ℝ≥0) ≤ σ₂ ω), rfl⟩ ?_
          rintro _ ⟨s, hs, rfl⟩
          dsimp only [R_rhs]
          by_cases hs1 : s ≤ min t₁ (τ ω)
          · rw [hpω s hs1, sub_self, norm_zero]
            have h1 : 0 ≤ (1 / 10 : ℝ) * Δ2 ω := mul_nonneg (by norm_num) (hΔ2_nn ω)
            have h2 : 0 ≤ ((t₂ : ℝ) - (t₁ : ℝ)) * LD * Δ2 ω :=
              mul_nonneg (mul_nonneg hdt_nn hLD_nn) (hΔ2_nn ω)
            linarith
          · have hs_t2 : s ≤ t₂ := hs.trans (min_le_left t₂ (τ ω))
            have hs_τ : s ≤ τ ω := hs.trans (min_le_right t₂ (τ ω))
            have hs_T : s ≤ T := hs_t2.trans ht₂T
            have hgt_t1 : t₁ < s := by
              by_contra hle; exact hs1 (le_min (not_lt.1 hle) hs_τ)
            have ht1_τ : t₁ ≤ τ ω := hgt_t1.le.trans hs_τ
            have eq1 := h1ω s hs_T
            have eq2 := h2ω s hs_T
            rw [min_eq_left hs_τ] at eq1 eq2
            have htr0 : truncProc R u₁ 0 ω = truncProc R u₂ 0 ω :=
              truncProc_eq_of_eq_on_Iic R fun q hq ↦
                hpω q (hq.trans (zero_le : (0 : ℝ≥0) ≤ min t₁ (τ ω)))
            have hc_d1 := continuousOn_nfDrift_curve_Icc le_rfl hK1 M hΦ0
              (truncProc_continuousOn (R := R) hu₁_c ω)
            have hc_d2 := continuousOn_nfDrift_curve_Icc le_rfl hK1 M hΦ0
              (truncProc_continuousOn (R := R) hu₂_c ω)
            have hdr_t1_zero : (∫ r in Icc (0 : ℝ) (t₁ : ℝ),
                (nfDrift K M r Φ0 (truncProc R u₁ r.toNNReal ω) -
                  nfDrift K M r Φ0 (truncProc R u₂ r.toNNReal ω))) = 0 := by
              refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
              have hr_min : r.toNNReal ≤ min t₁ (τ ω) :=
                le_min (Real.toNNReal_le_iff_le_coe.2 hr.2)
                  ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans ht1_τ)
              have htr_r := truncProc_eq_of_eq_on_Iic R fun q hq ↦ hpω q (hq.trans hr_min)
              rw [htr_r, sub_self]
            have hdr_sub : (∫ r in Icc (0 : ℝ) (s : ℝ),
                  nfDrift K M r Φ0 (truncProc R u₁ r.toNNReal ω)) -
                (∫ r in Icc (0 : ℝ) (s : ℝ),
                  nfDrift K M r Φ0 (truncProc R u₂ r.toNNReal ω)) =
                (∫ r in Icc (0 : ℝ) (s : ℝ),
                  (nfDrift K M r Φ0 (truncProc R u₁ r.toNNReal ω) -
                    nfDrift K M r Φ0 (truncProc R u₂ r.toNNReal ω))) -
                ∫ r in Icc (0 : ℝ) (t₁ : ℝ),
                  (nfDrift K M r Φ0 (truncProc R u₁ r.toNNReal ω) -
                    nfDrift K M r Φ0 (truncProc R u₂ r.toNNReal ω)) := by
              rw [hdr_t1_zero, sub_zero, ← integral_sub
                (hc_d1.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 hs_T))).integrableOn_Icc
                (hc_d2.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 hs_T))).integrableOn_Icc]
            have halg : u₁ s ω - u₂ s ω =
                (nfBoundary K M (s : ℝ) (truncProc R u₁ s ω) -
                  nfBoundary K M (s : ℝ) (truncProc R u₂ s ω)) +
                ((∫ r in Icc (0 : ℝ) (s : ℝ),
                    (nfDrift K M r Φ0 (truncProc R u₁ r.toNNReal ω) -
                      nfDrift K M r Φ0 (truncProc R u₂ r.toNNReal ω))) -
                  ∫ r in Icc (0 : ℝ) (t₁ : ℝ),
                    (nfDrift K M r Φ0 (truncProc R u₁ r.toNNReal ω) -
                      nfDrift K M r Φ0 (truncProc R u₂ r.toNNReal ω))) +
                ((I2_1 s ω - I2_2 s ω) - (I2_1 t₁ ω - I2_2 t₁ ω)) +
                ((I31_1 s ω - I31_2 s ω) - (I31_1 t₁ ω - I31_2 t₁ ω)) +
                ((I32_1 s ω - I32_2 s ω) - (I32_1 t₁ ω - I32_2 t₁ ω)) := by
              rw [eq1, eq2, htr0, h2t1 t₁ le_rfl, h31t1 t₁ le_rfl, h32t1 t₁ le_rfl, ← hdr_sub]
              abel
            rw [halg]
            have hb_le : ‖nfBoundary K M (s : ℝ) (truncProc R u₁ s ω) -
                nfBoundary K M (s : ℝ) (truncProc R u₂ s ω)‖ ≤ (1 / 10 : ℝ) * Δ2 ω :=
              (norm_nfBoundary_truncProc_sub_le hR hK M hs_T hu₁_c hu₂_c ω).trans
                (mul_le_mul_of_nonneg_left (hrun_le ω s hs) (by norm_num))
            have hd_le : ‖(∫ r in Icc (0 : ℝ) (s : ℝ),
                  (nfDrift K M r Φ0 (truncProc R u₁ r.toNNReal ω) -
                    nfDrift K M r Φ0 (truncProc R u₂ r.toNNReal ω))) -
                ∫ r in Icc (0 : ℝ) (t₁ : ℝ),
                  (nfDrift K M r Φ0 (truncProc R u₁ r.toNNReal ω) -
                    nfDrift K M r Φ0 (truncProc R u₂ r.toNNReal ω))‖ ≤
                ((t₂ : ℝ) - (t₁ : ℝ)) * LD * Δ2 ω := by
              refine (norm_setIntegral_Icc_sub_Icc_le hgt_t1.le hs_t2 ht₂T
                (hc_d1.sub hc_d2) (mul_nonneg hLD_nn (hΔ2_nn ω)) fun r hr ↦ ?_).trans_eq (by ring)
              have hr0 : 0 ≤ r := (NNReal.coe_nonneg t₁).trans hr.1
              have hr_s : r.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hr.2
              have h1 := norm_nfDrift_truncProc_sub_le hR hK1 M (hr_s.trans hs_T) hΦ hu₁_c hu₂_c ω
              rw [Real.coe_toNNReal r hr0] at h1
              exact h1.trans (mul_le_mul_of_nonneg_left (hrun_le ω r.toNNReal (hr_s.trans hs))
                hLD_nn)
            have hs_Icc : s ∈ Icc t₁ t₂ := ⟨hgt_t1.le, hs_t2⟩
            have hcomp_Icc : IsCompact (Icc t₁ t₂) := isCompact_Icc
            have hsub_Icc : Icc t₁ t₂ ⊆ Iic T := fun _ hq ↦ hq.2.trans ht₂T
            have hi2_le : ‖(I2_1 s ω - I2_2 s ω) - (I2_1 t₁ ω - I2_2 t₁ ω)‖ ≤ S2 ω :=
              le_csSup (hcomp_Icc.image_of_continuousOn
                ((((hI2_1.wSub hβ hI2_2).hasContinuousSupMoment.continuousOn_path ω
                  ).sub continuousOn_const).mono hsub_Icc).norm).bddAbove
                ⟨s, hs_Icc, rfl⟩
            have hi31_le : ‖(I31_1 s ω - I31_2 s ω) - (I31_1 t₁ ω - I31_2 t₁ ω)‖ ≤ S31 ω :=
              le_csSup (hcomp_Icc.image_of_continuousOn
                ((((hI31_1.wSub hβ hI31_2).hasContinuousSupMoment.continuousOn_path ω
                  ).sub continuousOn_const).mono hsub_Icc).norm).bddAbove
                ⟨s, hs_Icc, rfl⟩
            have hi32_le : ‖(I32_1 s ω - I32_2 s ω) - (I32_1 t₁ ω - I32_2 t₁ ω)‖ ≤ S32 ω :=
              le_csSup (hcomp_Icc.image_of_continuousOn
                ((((hI32_1.wSub hβ hI32_2).hasContinuousSupMoment.continuousOn_path ω
                  ).sub continuousOn_const).mono hsub_Icc).norm).bddAbove
                ⟨s, hs_Icc, rfl⟩
            have ht1 := norm_add_le
              ((nfBoundary K M (s : ℝ) (truncProc R u₁ s ω) -
                  nfBoundary K M (s : ℝ) (truncProc R u₂ s ω)) +
                ((∫ r in Icc (0 : ℝ) (s : ℝ),
                    (nfDrift K M r Φ0 (truncProc R u₁ r.toNNReal ω) -
                      nfDrift K M r Φ0 (truncProc R u₂ r.toNNReal ω))) -
                  ∫ r in Icc (0 : ℝ) (t₁ : ℝ),
                    (nfDrift K M r Φ0 (truncProc R u₁ r.toNNReal ω) -
                      nfDrift K M r Φ0 (truncProc R u₂ r.toNNReal ω))) +
                ((I2_1 s ω - I2_2 s ω) - (I2_1 t₁ ω - I2_2 t₁ ω)) +
                ((I31_1 s ω - I31_2 s ω) - (I31_1 t₁ ω - I31_2 t₁ ω)))
              ((I32_1 s ω - I32_2 s ω) - (I32_1 t₁ ω - I32_2 t₁ ω))
            have ht2 := norm_add_le
              ((nfBoundary K M (s : ℝ) (truncProc R u₁ s ω) -
                  nfBoundary K M (s : ℝ) (truncProc R u₂ s ω)) +
                ((∫ r in Icc (0 : ℝ) (s : ℝ),
                    (nfDrift K M r Φ0 (truncProc R u₁ r.toNNReal ω) -
                      nfDrift K M r Φ0 (truncProc R u₂ r.toNNReal ω))) -
                  ∫ r in Icc (0 : ℝ) (t₁ : ℝ),
                    (nfDrift K M r Φ0 (truncProc R u₁ r.toNNReal ω) -
                      nfDrift K M r Φ0 (truncProc R u₂ r.toNNReal ω))) +
                ((I2_1 s ω - I2_2 s ω) - (I2_1 t₁ ω - I2_2 t₁ ω)))
              ((I31_1 s ω - I31_2 s ω) - (I31_1 t₁ ω - I31_2 t₁ ω))
            have ht3 := norm_add_le
              ((nfBoundary K M (s : ℝ) (truncProc R u₁ s ω) -
                  nfBoundary K M (s : ℝ) (truncProc R u₂ s ω)) +
                ((∫ r in Icc (0 : ℝ) (s : ℝ),
                    (nfDrift K M r Φ0 (truncProc R u₁ r.toNNReal ω) -
                      nfDrift K M r Φ0 (truncProc R u₂ r.toNNReal ω))) -
                  ∫ r in Icc (0 : ℝ) (t₁ : ℝ),
                    (nfDrift K M r Φ0 (truncProc R u₁ r.toNNReal ω) -
                      nfDrift K M r Φ0 (truncProc R u₂ r.toNNReal ω))))
              ((I2_1 s ω - I2_2 s ω) - (I2_1 t₁ ω - I2_2 t₁ ω))
            have ht4 := norm_add_le
              (nfBoundary K M (s : ℝ) (truncProc R u₁ s ω) -
                nfBoundary K M (s : ℝ) (truncProc R u₂ s ω))
              ((∫ r in Icc (0 : ℝ) (s : ℝ),
                  (nfDrift K M r Φ0 (truncProc R u₁ r.toNNReal ω) -
                    nfDrift K M r Φ0 (truncProc R u₂ r.toNNReal ω))) -
                ∫ r in Icc (0 : ℝ) (t₁ : ℝ),
                  (nfDrift K M r Φ0 (truncProc R u₁ r.toNNReal ω) -
                    nfDrift K M r Φ0 (truncProc R u₂ r.toNNReal ω)))
            linarith
        exact (pow_le_pow_left₀ (hΔ2_nn ω) hsup_le 2).trans (sq_sum5_le_c _ _ _ _ _)
      let C2 : ℝ := constGamma2 * truncOpLipConst * Φ.hilbertSchmidtNorm
      let C31 : ℝ := 4 * constGamma31 * max R 0 * truncOpLipConst * Φ.hilbertSchmidtNorm
      let C32 : ℝ := 4 * constGamma32 * max R 0 * truncOpLipConst * Φ.hilbertSchmidtNorm
      have hB_int (c : ℝ) : Integrable (fun ω ↦ (c * Δ2 ω) ^ 2) P := by
        have heq : (fun ω ↦ (c * Δ2 ω) ^ 2) = fun ω ↦ c ^ 2 * Δ2 ω ^ 2 := funext fun _ ↦ by ring
        rw [heq]; exact hΔ2_int.const_mul (c ^ 2)
      have hB_eq (c : ℝ) : (∫ ω, (c * Δ2 ω) ^ 2 ∂P) = c ^ 2 * ∫ ω, Δ2 ω ^ 2 ∂P := by
        have heq : (fun ω ↦ (c * Δ2 ω) ^ 2) = fun ω ↦ c ^ 2 * Δ2 ω ^ 2 := funext fun _ ↦ by ring
        rw [heq, integral_const_mul]
      have hC2_nn : 0 ≤ C2 := mul_nonneg (mul_nonneg constGamma2_pos.le truncOpLipConst_pos.le)
        (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
      have hC31_nn : 0 ≤ C31 := mul_nonneg (mul_nonneg (mul_nonneg
        (by positivity [constGamma31_pos]) (le_max_right R 0)) truncOpLipConst_pos.le)
        (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
      have hC32_nn : 0 ≤ C32 := mul_nonneg (mul_nonneg (mul_nonneg
        (by positivity [constGamma32_pos]) (le_max_right R 0)) truncOpLipConst_pos.le)
        (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
      have hdoob2 := integral_sq_sSup_Icc_sub_le hβ ht₁₂ ht₂T (hI2_1.wSub hβ hI2_2) (hB_int C2)
        fun ω r hr ↦ by
          by_cases hrτ : r ≤ τ ω
          · simp only [hrτ, ↓reduceIte]
            exact ((hilbertSchmidtNorm_opGamma_truncProc_sub_le hR K M (hr.2.trans ht₂T) hΦ
              hu₁_c hu₂_c ω).1).trans
              (mul_le_mul_of_nonneg_left (hrun_le ω r (le_min hr.2 hrτ)) hC2_nn)
          · simp only [hrτ, ↓reduceIte, sub_zero, ContinuousLinearMap.hilbertSchmidtNorm_zero]
            exact mul_nonneg hC2_nn (hΔ2_nn ω)
      have hdoob31 := integral_sq_sSup_Icc_sub_le hβ ht₁₂ ht₂T (hI31_1.wSub hβ hI31_2) (hB_int C31)
        fun ω r hr ↦ by
          by_cases hrτ : r ≤ τ ω
          · simp only [hrτ, ↓reduceIte]
            exact ((hilbertSchmidtNorm_opGamma_truncProc_sub_le hR K M (hr.2.trans ht₂T) hΦ
              hu₁_c hu₂_c ω).2.1).trans
              (mul_le_mul_of_nonneg_left (hrun_le ω r (le_min hr.2 hrτ)) hC31_nn)
          · simp only [hrτ, ↓reduceIte, sub_zero, ContinuousLinearMap.hilbertSchmidtNorm_zero]
            exact mul_nonneg hC31_nn (hΔ2_nn ω)
      have hdoob32 := integral_sq_sSup_Icc_sub_le hβ ht₁₂ ht₂T (hI32_1.wSub hβ hI32_2) (hB_int C32)
        fun ω r hr ↦ by
          by_cases hrτ : r ≤ τ ω
          · simp only [hrτ, ↓reduceIte]
            exact ((hilbertSchmidtNorm_opGamma_truncProc_sub_le hR K M (hr.2.trans ht₂T) hΦ
              hu₁_c hu₂_c ω).2.2).trans
              (mul_le_mul_of_nonneg_left (hrun_le ω r (le_min hr.2 hrτ)) hC32_nn)
          · simp only [hrτ, ↓reduceIte, sub_zero, ContinuousLinearMap.hilbertSchmidtNorm_zero]
            exact mul_nonneg hC32_nn (hΔ2_nn ω)
      rw [hB_eq C2] at hdoob2; rw [hB_eq C31] at hdoob31; rw [hB_eq C32] at hdoob32
      have hrhs_int := (((((hB_int (1 / 10)).fun_add
        (hB_int (((t₂ : ℝ) - (t₁ : ℝ)) * LD))).fun_add hS2_int).fun_add hS31_int).fun_add
        hS32_int).const_mul 5
      have hm_int := integral_mono_ae hΔ2_int hrhs_int hpt_ae
      rw [integral_const_mul,
        integral_add ((((hB_int _).fun_add (hB_int _)).fun_add hS2_int).fun_add hS31_int) hS32_int,
        integral_add (((hB_int _).fun_add (hB_int _)).fun_add hS2_int) hS31_int,
        integral_add ((hB_int _).fun_add (hB_int _)) hS2_int,
        integral_add (hB_int _) (hB_int _),
        hB_eq (1 / 10), hB_eq (((t₂ : ℝ) - (t₁ : ℝ)) * LD)] at hm_int
      change ∫ ω, S2 ω ^ 2 ∂P ≤ _ at hdoob2
      change ∫ ω, S31 ω ^ 2 ∂P ≤ _ at hdoob31
      change ∫ ω, S32 ω ^ 2 ∂P ≤ _ at hdoob32
      have hnoise_eq : C2 ^ 2 + C31 ^ 2 + C32 ^ 2 = LΓ2 := by
        dsimp only [C2, C31, C32, LΓ2, truncNFNoiseLipSq]; ring
      have hquarter : ∫ ω, Δ2 ω ^ 2 ∂P ≤ (1 / 4 : ℝ) * ∫ ω, Δ2 ω ^ 2 ∂P := by
        have hfac : 1 / 20 + 5 * ((t₂ : ℝ) - (t₁ : ℝ)) ^ 2 * LD ^ 2 +
            20 * ((t₂ : ℝ) - (t₁ : ℝ)) * LΓ2 ≤ 1 / 4 := by linarith [hstep_small m]
        have h1 : ∫ ω, Δ2 ω ^ 2 ∂P ≤
            (1 / 20 + 5 * ((t₂ : ℝ) - (t₁ : ℝ)) ^ 2 * LD ^ 2 +
              20 * ((t₂ : ℝ) - (t₁ : ℝ)) * LΓ2) * ∫ ω, Δ2 ω ^ 2 ∂P := by
          linarith [hm_int, hdoob2, hdoob31, hdoob32,
            show 4 * ((t₂ : ℝ) - (t₁ : ℝ)) * (C2 ^ 2 * ∫ ω, Δ2 ω ^ 2 ∂P) +
                4 * ((t₂ : ℝ) - (t₁ : ℝ)) * (C31 ^ 2 * ∫ ω, Δ2 ω ^ 2 ∂P) +
                4 * ((t₂ : ℝ) - (t₁ : ℝ)) * (C32 ^ 2 * ∫ ω, Δ2 ω ^ 2 ∂P) =
              4 * ((t₂ : ℝ) - (t₁ : ℝ)) * LΓ2 * ∫ ω, Δ2 ω ^ 2 ∂P by rw [← hnoise_eq]; ring,
            show 5 * ((1 / 10 : ℝ) ^ 2 * ∫ ω, Δ2 ω ^ 2 ∂P +
                  (((t₂ : ℝ) - (t₁ : ℝ)) * LD) ^ 2 * ∫ ω, Δ2 ω ^ 2 ∂P +
                  4 * ((t₂ : ℝ) - (t₁ : ℝ)) * LΓ2 * ∫ ω, Δ2 ω ^ 2 ∂P) =
              (1 / 20 + 5 * ((t₂ : ℝ) - (t₁ : ℝ)) ^ 2 * LD ^ 2 +
                20 * ((t₂ : ℝ) - (t₁ : ℝ)) * LΓ2) * ∫ ω, Δ2 ω ^ 2 ∂P by ring]
        exact h1.trans (mul_le_mul_of_nonneg_right hfac (integral_nonneg fun _ ↦ sq_nonneg _))
      have hnn_int : 0 ≤ ∫ ω, Δ2 ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have hzero : ∫ ω, Δ2 ω ^ 2 ∂P = 0 :=
        le_antisymm (by linarith [hquarter, hnn_int]) hnn_int
      have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hΔ2_int).1 hzero
      filter_upwards [hae0] with ω hω s hs
      have hle := norm_le_stoppedSupNorm (u := fun t ω' ↦ u₁ t ω' - u₂ t ω')
        (fun ω' ↦ (hu₁_c ω').sub (hu₂_c ω')) hσ₂_T hs
      have hs0 : stoppedSupNorm (fun t ω' ↦ u₁ t ω' - u₂ t ω') σ₂ ω = 0 := sq_eq_zero_iff.1 hω
      rw [hs0] at hle
      exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)
  filter_upwards [hind N_steps le_rfl] with ω hω t ht
  rw [hgrid_N, min_eq_right (hτ_le ω)] at hω
  exact hω t ht

/-- **Global-on-$[0, T]$ pathwise uniqueness (`truncNF_unique_on_interval`)** for
`IsTruncStochNFSolOn`. -/
theorem truncNF_unique_on_interval {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {K : ℝ} {R : ℝ} (hR : 0 < R) (hK : truncNFModThreshold R ≤ K) (M : Option ℕ)
    {T : ℝ≥0} (u₀ : RealHSpaceZero 0)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    (Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0)
    {u₁ u₂ : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hu₁_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u₁ t))
    (hu₁_c : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u₁ t ω) (Iic T))
    (hu₂_a : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u₂ t))
    (hu₂_c : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u₂ t ω) (Iic T))
    (hsol₁ : IsTruncStochNFSolOn ℱ P β K M R T u₀ Φ Ψinter u₁)
    (hsol₂ : IsTruncStochNFSolOn ℱ P β K M R T u₀ Φ Ψinter u₂) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, u₁ t ω = u₂ t ω := by
  have hτ_le : ∀ _ : Ω, T ≤ T := fun _ ↦ le_rfl
  have hτ_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {_ω : Ω | T ≤ t} :=
    fun t ht ↦ measurableSet_det_stop_le T ht
  exact truncNF_unique_stopped hβ hR hK M hτ_le hτ_stop u₀ hΦ Ψinter
    hu₁_a hu₁_c hu₂_a hu₂_c (hsol₁.toStopped hβ hτ_le hτ_stop) (hsol₂.toStopped hβ hτ_le hτ_stop)

end StoppedUniqueness

end Papers.arxiv_2610_29935
