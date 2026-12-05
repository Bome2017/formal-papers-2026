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

public import Papers.arxiv_2610_29935.TruncatedNormalFormUniqueness

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 5.2 Quantitative $M$-Uniform Stability of the Truncated Normal-Form Equation

This module proves the $M$-uniform quantitative $L^2(\Omega; C([0, T]; L^2_0(\mathbb{T})))$
perturbation bound (`truncNF_stability_bound`) across uniform subintervals, bounding the mean-square
supremum difference between two solutions of eq. (5.17) in terms of the initial-data
difference, stochastic-convolution difference, and pointwise operator defects evaluated on the fixed
reference trajectory `truncProc R u`.

## Main declarations

* `Papers.arxiv_2610_29935.truncNF_stability_bound`: $M$-uniform $L^2$-sup stability estimate.

## Source correspondence

* Section 5.2, Lemma 5.4 and eq. (5.19) of
  `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace Interval

namespace Papers.arxiv_2610_29935

/-! ### Section 3: Quantitative $M$-Uniform Multi-Step Stability Bound -/

section Stability

private theorem iic_zero_nnreal : Iic (0 : ℝ≥0) = {0} := by
  ext x; simp

private theorem step_gronwall_combine {E1 P_rv S2 S31 S32 dt LD LΓ2 : ℝ}
    (hLΓ_sum : S2 + S31 + S32 ≤ 4 * dt * LΓ2 * E1)
    (hE1_nn : 0 ≤ E1)
    (hsmall : 6 * dt ^ 2 * LD ^ 2 + 24 * dt * LΓ2 ≤ 1 / 4)
    (hm_int : E1 ≤ 6 * ((1 / 10 : ℝ) ^ 2 * E1 + (dt * LD) ^ 2 * E1 + S2 + S31 + S32 + P_rv)) :
    E1 ≤ 12 * P_rv := by
  have h6s : 6 * (S2 + S31 + S32) ≤ 24 * dt * LΓ2 * E1 := by linarith
  have hfac : 6 * (1 / 10 : ℝ) ^ 2 + 6 * (dt * LD) ^ 2 + 24 * dt * LΓ2 ≤ 1 / 2 := by
    have hr : 6 * (dt * LD) ^ 2 = 6 * dt ^ 2 * LD ^ 2 := by ring
    linarith [hsmall, hr, (by norm_num : 6 * (1 / 10 : ℝ) ^ 2 + 1 / 4 ≤ 1 / 2)]
  have habs : (6 * (1 / 10 : ℝ) ^ 2 + 6 * (dt * LD) ^ 2 + 24 * dt * LΓ2) * E1 ≤
      (1 / 2 : ℝ) * E1 := mul_le_mul_of_nonneg_right hfac hE1_nn
  linarith

private theorem unroll_step_recurrence {N : ℕ} {ΔE : ℕ → ℝ} {A C_err ErrTot : ℝ}
    (hA : 1 ≤ A) (hC : 0 ≤ C_err) (hE : 0 ≤ ErrTot)
    (h0 : ΔE 0 ≤ ErrTot)
    (hstep : ∀ m, m + 1 ≤ N → ΔE (m + 1) ≤ A * ΔE m + C_err * ErrTot) :
    ∀ m ≤ N, ΔE m ≤ A ^ m * (1 + (m : ℝ) * C_err) * ErrTot := by
  intro m hm
  induction m with
  | zero => simpa using h0
  | succ m ihm =>
    have h1 := hstep m hm
    have h2 := ihm (Nat.le_of_succ_le hm)
    have hAm1 : 1 ≤ A ^ (m + 1) := one_le_pow₀ hA
    calc ΔE (m + 1)
        ≤ A * (A ^ m * (1 + (m : ℝ) * C_err) * ErrTot) + C_err * ErrTot := by
          have hm0 := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hA)
          linarith
      _ = A ^ (m + 1) * (1 + (m : ℝ) * C_err) * ErrTot + 1 * (C_err * ErrTot) := by
          rw [pow_succ]; ring
      _ ≤ A ^ (m + 1) * (1 + (m : ℝ) * C_err) * ErrTot + A ^ (m + 1) * (C_err * ErrTot) := by
          have hm1 := mul_le_mul_of_nonneg_right hAm1 (mul_nonneg hC hE)
          linarith
      _ = A ^ (m + 1) * (1 + ((m + 1 : ℕ) : ℝ) * C_err) * ErrTot := by push_cast; ring

private theorem truncNF_diff_decomp {E : Type*} [AddCommGroup E]
    (u0k btk b0k drk ψk i2k i31k i32k u0 bt b0 dr ψ i2 i31 i32
      bt_u b0_u dr_inc dr_p dr_d
      ju2t ju2m jd2t ju31t ju31m jd31t ju32t ju32m jd32t : E)
    (hdr : drk - dr = dr_inc + dr_p + dr_d)
    (hi2 : i2k - i2 = ju2t + jd2t)
    (hi31 : i31k - i31 = ju31t + jd31t)
    (hi32 : i32k - i32 = ju32t + jd32t) :
    (u0k + (btk - b0k) + drk + ψk + i2k + i31k + i32k) -
        (u0 + (bt - b0) + dr + ψ + i2 + i31 + i32) =
      (btk - bt_u) + dr_inc + (ju2t - ju2m) + (ju31t - ju31m) + (ju32t - ju32m) +
        ((u0k - u0) - (b0k - b0_u) + (bt_u - bt) - (b0_u - b0) +
          dr_p + dr_d + (ψk - ψ) + ju2m + ju31m + ju32m + jd2t + jd31t + jd32t) := by
  have hd : drk = dr + dr_inc + dr_p + dr_d := by
    calc drk = dr + (drk - dr) := (add_sub_cancel _ _).symm
      _ = dr + dr_inc + dr_p + dr_d := by rw [hdr]; abel
  have h2 : i2k = i2 + ju2t + jd2t := by
    calc i2k = i2 + (i2k - i2) := (add_sub_cancel _ _).symm
      _ = i2 + ju2t + jd2t := by rw [hi2]; abel
  have h31 : i31k = i31 + ju31t + jd31t := by
    calc i31k = i31 + (i31k - i31) := (add_sub_cancel _ _).symm
      _ = i31 + ju31t + jd31t := by rw [hi31]; abel
  have h32 : i32k = i32 + ju32t + jd32t := by
    calc i32k = i32 + (i32k - i32) := (add_sub_cancel _ _).symm
      _ = i32 + ju32t + jd32t := by rw [hi32]; abel
  rw [hd, h2, h31, h32]
  abel

private theorem norm_past_sum13_le {E : Type*} [SeminormedAddCommGroup E]
    (a₀ b₀ d_t d_0 i_p i_d ψ j2p j31p j32p jd2 jd31 jd32 : E)
    {u0n sψ bdef ldp s2p s31p s32p sd2 sd31 sd32 T_r : ℝ}
    (ha0 : ‖a₀‖ ≤ u0n) (hb0 : ‖b₀‖ ≤ (1 / 10 : ℝ) * u0n)
    (hdt : ‖d_t‖ ≤ bdef) (hd0 : ‖d_0‖ ≤ bdef)
    (hip : ‖i_p‖ ≤ ldp) (hid : ‖i_d‖ ≤ T_r * bdef) (hψ : ‖ψ‖ ≤ sψ)
    (hj2 : ‖j2p‖ ≤ s2p) (hj31 : ‖j31p‖ ≤ s31p) (hj32 : ‖j32p‖ ≤ s32p)
    (hjd2 : ‖jd2‖ ≤ sd2) (hjd31 : ‖jd31‖ ≤ sd31) (hjd32 : ‖jd32‖ ≤ sd32) :
    ‖a₀ - b₀ + d_t - d_0 + i_p + i_d + ψ + j2p + j31p + j32p + jd2 + jd31 + jd32‖ ≤
      ldp + s2p + s31p + s32p +
        ((11 / 10 : ℝ) * u0n + sψ + (2 + T_r) * bdef + sd2 + sd31 + sd32) := by
  have h1 := norm_add_le
    (a₀ - b₀ + d_t - d_0 + i_p + i_d + ψ + j2p + j31p + j32p + jd2 + jd31) jd32
  have h2 := norm_add_le
    (a₀ - b₀ + d_t - d_0 + i_p + i_d + ψ + j2p + j31p + j32p + jd2) jd31
  have h3 := norm_add_le (a₀ - b₀ + d_t - d_0 + i_p + i_d + ψ + j2p + j31p + j32p) jd2
  have h4 := norm_add_le (a₀ - b₀ + d_t - d_0 + i_p + i_d + ψ + j2p + j31p) j32p
  have h5 := norm_add_le (a₀ - b₀ + d_t - d_0 + i_p + i_d + ψ + j2p) j31p
  have h6 := norm_add_le (a₀ - b₀ + d_t - d_0 + i_p + i_d + ψ) j2p
  have h7 := norm_add_le (a₀ - b₀ + d_t - d_0 + i_p + i_d) ψ
  have h8 := norm_add_le (a₀ - b₀ + d_t - d_0 + i_p) i_d
  have h9 := norm_add_le (a₀ - b₀ + d_t - d_0) i_p
  have h10 := norm_sub_le (a₀ - b₀ + d_t) d_0
  have h11 := norm_add_le (a₀ - b₀) d_t
  have h12 := norm_sub_le a₀ b₀
  linarith

private theorem norm_sum6_le {E : Type*} [SeminormedAddCommGroup E]
    (p1 p2 p3 p4 p5 p6 : E) {r1 r2 r3 r4 r5 r6 : ℝ}
    (h1 : ‖p1‖ ≤ r1) (h2 : ‖p2‖ ≤ r2) (h3 : ‖p3‖ ≤ r3)
    (h4 : ‖p4‖ ≤ r4) (h5 : ‖p5‖ ≤ r5) (h6 : ‖p6‖ ≤ r6) :
    ‖p1 + p2 + p3 + p4 + p5 + p6‖ ≤ r1 + r2 + r3 + r4 + r5 + r6 := by
  have t1 := norm_add_le (p1 + p2 + p3 + p4 + p5) p6
  have t2 := norm_add_le (p1 + p2 + p3 + p4) p5
  have t3 := norm_add_le (p1 + p2 + p3) p4
  have t4 := norm_add_le (p1 + p2) p3
  have t5 := norm_add_le p1 p2
  linarith

private theorem integral_le_five_mul_sum5 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f g1 g2 g3 g4 g5 : Ω → ℝ}
    (hf : Integrable f P) (h1 : Integrable g1 P) (h2 : Integrable g2 P)
    (h3 : Integrable g3 P) (h4 : Integrable g4 P) (h5 : Integrable g5 P)
    (hpt : ∀ ω, f ω ≤ 5 * (g1 ω + g2 ω + g3 ω + g4 ω + g5 ω)) :
    ∫ ω, f ω ∂P ≤
      5 * ((∫ ω, g1 ω ∂P) + (∫ ω, g2 ω ∂P) + (∫ ω, g3 ω ∂P) + (∫ ω, g4 ω ∂P) + ∫ ω, g5 ω ∂P) := by
  have h12 := h1.fun_add h2
  have h123 := h12.fun_add h3
  have h1234 := h123.fun_add h4
  have h12345 := h1234.fun_add h5
  have hm := integral_mono hf (h12345.const_mul 5) hpt
  rwa [integral_const_mul, integral_add h1234 h5, integral_add h123 h4,
    integral_add h12 h3, integral_add h1 h2] at hm

private theorem integral_le_six_mul_sum6_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f g1 g2 g3 g4 g5 g6 : Ω → ℝ}
    (hf : Integrable f P) (h1 : Integrable g1 P) (h2 : Integrable g2 P)
    (h3 : Integrable g3 P) (h4 : Integrable g4 P) (h5 : Integrable g5 P) (h6 : Integrable g6 P)
    (hpt : ∀ᵐ ω ∂P, f ω ≤ 6 * (g1 ω + g2 ω + g3 ω + g4 ω + g5 ω + g6 ω)) :
    ∫ ω, f ω ∂P ≤ 6 * ((∫ ω, g1 ω ∂P) + (∫ ω, g2 ω ∂P) + (∫ ω, g3 ω ∂P) +
      (∫ ω, g4 ω ∂P) + (∫ ω, g5 ω ∂P) + ∫ ω, g6 ω ∂P) := by
  have h12 := h1.fun_add h2
  have h123 := h12.fun_add h3
  have h1234 := h123.fun_add h4
  have h12345 := h1234.fun_add h5
  have h123456 := h12345.fun_add h6
  have hm := integral_mono_ae hf (h123456.const_mul 6) hpt
  rwa [integral_const_mul, integral_add h12345 h6, integral_add h1234 h5,
    integral_add h123 h4, integral_add h12 h3, integral_add h1 h2] at hm

private theorem truncNF_pathwise_step_bound {Ω : Type*}
    {K R LD_B : ℝ} (hR : 0 < R) (hK : truncNFModThreshold R ≤ K) (hLD_B_nn : 0 ≤ LD_B)
    {M_k M : Option ℕ} {u₀_k u₀ : RealHSpaceZero 0}
    {Φ_k Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0}
    (hΦ_k : Φ_k.IsHilbertSchmidt) (hΦ : Φ.IsHilbertSchmidt)
    (hLD_le : truncNFDriftLip R K Φ_k ≤ LD_B)
    {T t₁ t₂ : ℝ≥0} (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T)
    {Ψ_k Ψ I2_k I31_k I32_k I2 I31 I32 I2' I31' I32' u_k u : ℝ≥0 → Ω → RealHSpaceZero 0}
    {Δ1 Δ0 bdef : ℝ} {ω : Ω}
    (hu_k_c : ∀ ω', ContinuousOn (fun t ↦ u_k t ω') (Iic T))
    (hu_c : ∀ ω', ContinuousOn (fun t ↦ u t ω') (Iic T))
    (hΨ_sub_c : ContinuousOn (fun t ↦ Ψ_k t ω - Ψ t ω) (Iic T))
    (hJu2_c : ContinuousOn (fun q ↦ I2_k q ω - I2' q ω) (Iic T))
    (hJu31_c : ContinuousOn (fun q ↦ I31_k q ω - I31' q ω) (Iic T))
    (hJu32_c : ContinuousOn (fun q ↦ I32_k q ω - I32' q ω) (Iic T))
    (hJd2_c : ContinuousOn (fun q ↦ I2' q ω - I2 q ω) (Iic T))
    (hJd31_c : ContinuousOn (fun q ↦ I31' q ω - I31 q ω) (Iic T))
    (hJd32_c : ContinuousOn (fun q ↦ I32' q ω - I32 q ω) (Iic T))
    (hkω : ∀ t ≤ T, u_k t ω = truncNFRhs K M_k R u₀_k ((zeroMeanInclusion 0).comp Φ_k)
      Ψ_k I2_k I31_k I32_k u_k t ω)
    (hω : ∀ t ≤ T, u t ω = truncNFRhs K M R u₀ ((zeroMeanInclusion 0).comp Φ)
      Ψ I2 I31 I32 u t ω)
    (h0ω : u_k 0 ω - u 0 ω = u₀_k - u₀)
    (hB_nn : 0 ≤ bdef)
    (hbd_def : ∀ r ≤ T, ‖nfBoundary K M_k (r : ℝ) (truncProc R u r ω) -
      nfBoundary K M (r : ℝ) (truncProc R u r ω)‖ ≤ bdef)
    (hdr_def : ∀ r ≤ T,
      ‖nfDrift K M_k (r : ℝ) ((zeroMeanInclusion 0).comp Φ_k) (truncProc R u r ω) -
        nfDrift K M (r : ℝ) ((zeroMeanInclusion 0).comp Φ) (truncProc R u r ω)‖ ≤ bdef)
    (hΔ1_nn : 0 ≤ Δ1) (hΔ0_nn : 0 ≤ Δ0)
    (hrun1 : ∀ {r : ℝ≥0}, r ≤ t₂ → runningSupNorm (fun s ↦ u_k s ω - u s ω) r ≤ Δ1)
    (hrun0 : ∀ {r : ℝ≥0}, r ≤ t₁ → runningSupNorm (fun s ↦ u_k s ω - u s ω) r ≤ Δ0) :
    sSup ((fun t : ℝ≥0 ↦ ‖u_k t ω - u t ω‖) '' Iic t₂) ≤
      (1 / 10 : ℝ) * Δ1 + ((t₂ : ℝ) - (t₁ : ℝ)) * LD_B * Δ1 +
        sSup ((fun q : ℝ≥0 ↦ ‖(I2_k q ω - I2' q ω) - (I2_k t₁ ω - I2' t₁ ω)‖) '' Icc t₁ t₂) +
        sSup ((fun q : ℝ≥0 ↦ ‖(I31_k q ω - I31' q ω) - (I31_k t₁ ω - I31' t₁ ω)‖) '' Icc t₁ t₂) +
        sSup ((fun q : ℝ≥0 ↦ ‖(I32_k q ω - I32' q ω) - (I32_k t₁ ω - I32' t₁ ω)‖) '' Icc t₁ t₂) +
        ((T : ℝ) * LD_B * Δ0 +
          sSup ((fun q : ℝ≥0 ↦ ‖I2_k (min q t₁) ω - I2' (min q t₁) ω‖) '' Iic T) +
          sSup ((fun q : ℝ≥0 ↦ ‖I31_k (min q t₁) ω - I31' (min q t₁) ω‖) '' Iic T) +
          sSup ((fun q : ℝ≥0 ↦ ‖I32_k (min q t₁) ω - I32' (min q t₁) ω‖) '' Iic T) +
          ((11 / 10 : ℝ) * ‖u₀_k - u₀‖ +
            sSup ((fun t : ℝ≥0 ↦ ‖Ψ_k t ω - Ψ t ω‖) '' Iic T) +
            (2 + (T : ℝ)) * bdef +
            sSup ((fun t : ℝ≥0 ↦ ‖I2' t ω - I2 t ω‖) '' Iic T) +
            sSup ((fun t : ℝ≥0 ↦ ‖I31' t ω - I31 t ω‖) '' Iic T) +
            sSup ((fun t : ℝ≥0 ↦ ‖I32' t ω - I32 t ω‖) '' Iic T))) := by
  have hK1 : 1 ≤ K := (one_le_truncNFModThreshold R).trans hK
  have ht₁T : t₁ ≤ T := ht₁₂.trans ht₂T
  let Φ0_k := (zeroMeanInclusion 0).comp Φ_k
  let Φ0 := (zeroMeanInclusion 0).comp Φ
  have hΦ0_k : Φ0_k.IsHilbertSchmidt := (isHilbertSchmidt_zeroMeanInclusion_comp_iff Φ_k).2 hΦ_k
  have hΦ0 : Φ0.IsHilbertSchmidt := (isHilbertSchmidt_zeroMeanInclusion_comp_iff Φ).2 hΦ
  let Ju2 := fun t ω' ↦ I2_k t ω' - I2' t ω'
  let Ju31 := fun t ω' ↦ I31_k t ω' - I31' t ω'
  let Ju32 := fun t ω' ↦ I32_k t ω' - I32' t ω'
  let Jd2 := fun t ω' ↦ I2' t ω' - I2 t ω'
  let Jd31 := fun t ω' ↦ I31' t ω' - I31 t ω'
  let Jd32 := fun t ω' ↦ I32' t ω' - I32 t ω'
  refine csSup_le ⟨‖u_k 0 ω - u 0 ω‖, 0, (zero_le : (0 : ℝ≥0) ≤ t₂), rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  have htT : t ≤ T := ht.trans ht₂T
  have eq1 := hkω t htT
  have eq2 := hω t htT
  set tm' : ℝ≥0 := min t t₁
  have htm'_le_t : tm' ≤ t := min_le_left t t₁
  have htm'_le_t1 : tm' ≤ t₁ := min_le_right t t₁
  have htm'_le_T : tm' ≤ T := htm'_le_t1.trans ht₁T
  have hc_dk := continuousOn_nfDrift_curve_Icc le_rfl hK1 M_k hΦ0_k
    (truncProc_continuousOn (R := R) hu_k_c ω)
  have hc_du_k := continuousOn_nfDrift_curve_Icc le_rfl hK1 M_k hΦ0_k
    (truncProc_continuousOn (R := R) hu_c ω)
  have hc_du := continuousOn_nfDrift_curve_Icc le_rfl hK1 M hΦ0
    (truncProc_continuousOn (R := R) hu_c ω)
  have hdr_split : (∫ r in Icc (0 : ℝ) (t : ℝ),
        nfDrift K M_k r Φ0_k (truncProc R u_k r.toNNReal ω)) -
      (∫ r in Icc (0 : ℝ) (t : ℝ),
        nfDrift K M r Φ0 (truncProc R u r.toNNReal ω)) =
      ((∫ r in Icc (0 : ℝ) (t : ℝ),
          (nfDrift K M_k r Φ0_k (truncProc R u_k r.toNNReal ω) -
            nfDrift K M_k r Φ0_k (truncProc R u r.toNNReal ω))) -
        ∫ r in Icc (0 : ℝ) (tm' : ℝ),
          (nfDrift K M_k r Φ0_k (truncProc R u_k r.toNNReal ω) -
            nfDrift K M_k r Φ0_k (truncProc R u r.toNNReal ω))) +
      (∫ r in Icc (0 : ℝ) (tm' : ℝ),
        (nfDrift K M_k r Φ0_k (truncProc R u_k r.toNNReal ω) -
          nfDrift K M_k r Φ0_k (truncProc R u r.toNNReal ω))) +
      (∫ r in Icc (0 : ℝ) (t : ℝ),
        (nfDrift K M_k r Φ0_k (truncProc R u r.toNNReal ω) -
          nfDrift K M r Φ0 (truncProc R u r.toNNReal ω))) := by
    have hi1 : IntegrableOn
        (fun r : ℝ ↦ nfDrift K M_k r Φ0_k (truncProc R u_k r.toNNReal ω))
        (Icc (0 : ℝ) (t : ℝ)) volume :=
      (hc_dk.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 htT))).integrableOn_Icc
    have hi2 : IntegrableOn
        (fun r : ℝ ↦ nfDrift K M_k r Φ0_k (truncProc R u r.toNNReal ω))
        (Icc (0 : ℝ) (t : ℝ)) volume :=
      (hc_du_k.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 htT))).integrableOn_Icc
    have hi3 : IntegrableOn
        (fun r : ℝ ↦ nfDrift K M r Φ0 (truncProc R u r.toNNReal ω))
        (Icc (0 : ℝ) (t : ℝ)) volume :=
      (hc_du.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 htT))).integrableOn_Icc
    rw [integral_sub hi1 hi2, integral_sub hi2 hi3]
    abel
  have halg : u_k t ω - u t ω =
      (nfBoundary K M_k (t : ℝ) (truncProc R u_k t ω) -
        nfBoundary K M_k (t : ℝ) (truncProc R u t ω)) +
      (((∫ r in Icc (0 : ℝ) (t : ℝ),
            (nfDrift K M_k r Φ0_k (truncProc R u_k r.toNNReal ω) -
              nfDrift K M_k r Φ0_k (truncProc R u r.toNNReal ω))) -
          ∫ r in Icc (0 : ℝ) (tm' : ℝ),
            (nfDrift K M_k r Φ0_k (truncProc R u_k r.toNNReal ω) -
              nfDrift K M_k r Φ0_k (truncProc R u r.toNNReal ω)))) +
      (Ju2 t ω - Ju2 tm' ω) +
      (Ju31 t ω - Ju31 tm' ω) +
      (Ju32 t ω - Ju32 tm' ω) +
      ((u₀_k - u₀) -
        (nfBoundary K M_k 0 (truncProc R u_k 0 ω) -
          nfBoundary K M_k 0 (truncProc R u 0 ω)) +
        (nfBoundary K M_k (t : ℝ) (truncProc R u t ω) -
          nfBoundary K M (t : ℝ) (truncProc R u t ω)) -
        (nfBoundary K M_k 0 (truncProc R u 0 ω) -
          nfBoundary K M 0 (truncProc R u 0 ω)) +
        (∫ r in Icc (0 : ℝ) (tm' : ℝ),
          (nfDrift K M_k r Φ0_k (truncProc R u_k r.toNNReal ω) -
            nfDrift K M_k r Φ0_k (truncProc R u r.toNNReal ω))) +
        (∫ r in Icc (0 : ℝ) (t : ℝ),
          (nfDrift K M_k r Φ0_k (truncProc R u r.toNNReal ω) -
            nfDrift K M r Φ0 (truncProc R u r.toNNReal ω))) +
        (Ψ_k t ω - Ψ t ω) +
        Ju2 tm' ω + Ju31 tm' ω + Ju32 tm' ω +
        Jd2 t ω + Jd31 t ω + Jd32 t ω) := by
    rw [eq1, eq2]; unfold truncNFRhs
    exact truncNF_diff_decomp u₀_k
      (nfBoundary K M_k (t : ℝ) (truncProc R u_k t ω))
      (nfBoundary K M_k 0 (truncProc R u_k 0 ω))
      (∫ r in Icc (0 : ℝ) (t : ℝ), nfDrift K M_k r Φ0_k (truncProc R u_k r.toNNReal ω))
      (Ψ_k t ω) (I2_k t ω) (I31_k t ω) (I32_k t ω)
      u₀
      (nfBoundary K M (t : ℝ) (truncProc R u t ω))
      (nfBoundary K M 0 (truncProc R u 0 ω))
      (∫ r in Icc (0 : ℝ) (t : ℝ), nfDrift K M r Φ0 (truncProc R u r.toNNReal ω))
      (Ψ t ω) (I2 t ω) (I31 t ω) (I32 t ω)
      (nfBoundary K M_k (t : ℝ) (truncProc R u t ω))
      (nfBoundary K M_k 0 (truncProc R u 0 ω))
      ((∫ r in Icc (0 : ℝ) (t : ℝ),
          (nfDrift K M_k r Φ0_k (truncProc R u_k r.toNNReal ω) -
            nfDrift K M_k r Φ0_k (truncProc R u r.toNNReal ω))) -
        ∫ r in Icc (0 : ℝ) (tm' : ℝ),
          (nfDrift K M_k r Φ0_k (truncProc R u_k r.toNNReal ω) -
            nfDrift K M_k r Φ0_k (truncProc R u r.toNNReal ω)))
      (∫ r in Icc (0 : ℝ) (tm' : ℝ),
        (nfDrift K M_k r Φ0_k (truncProc R u_k r.toNNReal ω) -
          nfDrift K M_k r Φ0_k (truncProc R u r.toNNReal ω)))
      (∫ r in Icc (0 : ℝ) (t : ℝ),
        (nfDrift K M_k r Φ0_k (truncProc R u r.toNNReal ω) -
          nfDrift K M r Φ0 (truncProc R u r.toNNReal ω)))
      (Ju2 t ω) (Ju2 tm' ω) (Jd2 t ω)
      (Ju31 t ω) (Ju31 tm' ω) (Jd31 t ω)
      (Ju32 t ω) (Ju32 tm' ω) (Jd32 t ω)
      hdr_split
      (sub_add_sub_cancel (I2_k t ω) (I2' t ω) (I2 t ω)).symm
      (sub_add_sub_cancel (I31_k t ω) (I31' t ω) (I31 t ω)).symm
      (sub_add_sub_cancel (I32_k t ω) (I32' t ω) (I32 t ω)).symm
  rw [halg]
  have hb1 : ‖nfBoundary K M_k (t : ℝ) (truncProc R u_k t ω) -
      nfBoundary K M_k (t : ℝ) (truncProc R u t ω)‖ ≤ (1 / 10 : ℝ) * Δ1 :=
    (norm_nfBoundary_truncProc_sub_le hR hK M_k htT hu_k_c hu_c ω).trans
      (mul_le_mul_of_nonneg_left (hrun1 ht) (by norm_num))
  have hlen_le : (t : ℝ) - (tm' : ℝ) ≤ (t₂ : ℝ) - (t₁ : ℝ) := by
    by_cases ht1 : t ≤ t₁
    · rw [show tm' = t from min_eq_left ht1, sub_self]
      exact sub_nonneg.2 (NNReal.coe_le_coe.2 ht₁₂)
    · rw [show tm' = t₁ from min_eq_right (le_of_not_ge ht1)]
      exact sub_le_sub_right (NNReal.coe_le_coe.2 ht) _
  have hd_step : ‖(∫ r in Icc (0 : ℝ) (t : ℝ),
        (nfDrift K M_k r Φ0_k (truncProc R u_k r.toNNReal ω) -
          nfDrift K M_k r Φ0_k (truncProc R u r.toNNReal ω))) -
      ∫ r in Icc (0 : ℝ) (tm' : ℝ),
        (nfDrift K M_k r Φ0_k (truncProc R u_k r.toNNReal ω) -
          nfDrift K M_k r Φ0_k (truncProc R u r.toNNReal ω))‖ ≤
      ((t₂ : ℝ) - (t₁ : ℝ)) * LD_B * Δ1 := by
    have h1 := norm_setIntegral_Icc_sub_Icc_le htm'_le_t le_rfl htT (hc_dk.sub hc_du_k)
      (mul_nonneg hLD_B_nn hΔ1_nn) fun r hr ↦ by
        have hr0 : 0 ≤ r := (NNReal.coe_nonneg tm').trans hr.1
        have hr_t : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2
        have hd := norm_nfDrift_truncProc_sub_le hR hK1 M_k (hr_t.trans htT) hΦ_k hu_k_c hu_c ω
        rw [Real.coe_toNNReal r hr0] at hd
        exact hd.trans (mul_le_mul hLD_le (hrun1 (hr_t.trans ht))
          (runningSupNorm_nonneg _ _) hLD_B_nn)
    exact (h1.trans (mul_le_mul_of_nonneg_right hlen_le
      (mul_nonneg hLD_B_nn hΔ1_nn))).trans_eq (by ring)
  have hw_inc (Ju : ℝ≥0 → Ω → RealHSpaceZero 0)
      (hJu_c : ContinuousOn (fun q ↦ Ju q ω) (Iic T)) :
      ‖Ju t ω - Ju tm' ω‖ ≤ sSup ((fun q : ℝ≥0 ↦ ‖Ju q ω - Ju t₁ ω‖) '' Icc t₁ t₂) := by
    by_cases ht1 : t ≤ t₁
    · rw [show tm' = t from min_eq_left ht1, sub_self, norm_zero]
      exact Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
    · have hgt : t₁ < t := lt_of_not_ge ht1
      have hsub_Icc : Icc t₁ t₂ ⊆ Iic T := fun _ hq ↦ hq.2.trans ht₂T
      rw [show tm' = t₁ from min_eq_right hgt.le]
      exact le_csSup (isCompact_Icc.image_of_continuousOn
        (((hJu_c.sub continuousOn_const).mono hsub_Icc).norm)).bddAbove ⟨t, ⟨hgt.le, ht⟩, rfl⟩
  have hj2_s := hw_inc Ju2 hJu2_c
  have hj31_s := hw_inc Ju31 hJu31_c
  have hj32_s := hw_inc Ju32 hJu32_c
  have hb0_lip : ‖nfBoundary K M_k 0 (truncProc R u_k 0 ω) -
      nfBoundary K M_k 0 (truncProc R u 0 ω)‖ ≤ (1 / 10 : ℝ) * ‖u₀_k - u₀‖ := by
    have h1 := norm_nfBoundary_truncProc_sub_le hR hK M_k (zero_le : (0 : ℝ≥0) ≤ T) hu_k_c hu_c ω
    have hr0 : runningSupNorm (fun s ↦ u_k s ω - u s ω) 0 = ‖u₀_k - u₀‖ := by
      rw [runningSupNorm_def, iic_zero_nnreal, image_singleton, csSup_singleton, h0ω]
    rwa [hr0] at h1
  have hbd_t := hbd_def t htT
  have hbd_0 := hbd_def 0 (zero_le : (0 : ℝ≥0) ≤ T)
  have hdr_past : ‖∫ r in Icc (0 : ℝ) (tm' : ℝ),
      (nfDrift K M_k r Φ0_k (truncProc R u_k r.toNNReal ω) -
        nfDrift K M_k r Φ0_k (truncProc R u r.toNNReal ω))‖ ≤ (T : ℝ) * LD_B * Δ0 := by
    have hc := ((hc_dk.sub hc_du_k).mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 htm'_le_T)))
    calc ‖∫ r in Icc (0 : ℝ) (tm' : ℝ),
          (nfDrift K M_k r Φ0_k (truncProc R u_k r.toNNReal ω) -
            nfDrift K M_k r Φ0_k (truncProc R u r.toNNReal ω))‖
        ≤ ∫ r in Icc (0 : ℝ) (tm' : ℝ),
            ‖nfDrift K M_k r Φ0_k (truncProc R u_k r.toNNReal ω) -
              nfDrift K M_k r Φ0_k (truncProc R u r.toNNReal ω)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Icc (0 : ℝ) (tm' : ℝ), (LD_B * Δ0) :=
          setIntegral_mono_on hc.integrableOn_Icc.norm
            (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc fun r hr ↦ by
              have hr_tm : r.toNNReal ≤ tm' := Real.toNNReal_le_iff_le_coe.2 hr.2
              have hd := norm_nfDrift_truncProc_sub_le hR hK1 M_k
                (hr_tm.trans htm'_le_T) hΦ_k hu_k_c hu_c ω
              rw [Real.coe_toNNReal r hr.1] at hd
              exact hd.trans (mul_le_mul hLD_le (hrun0 (hr_tm.trans htm'_le_t1))
                (runningSupNorm_nonneg _ _) hLD_B_nn)
      _ = (tm' : ℝ) * (LD_B * Δ0) := by
          rw [setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le (NNReal.coe_nonneg tm'), sub_zero]
      _ ≤ (T : ℝ) * LD_B * Δ0 := by
          have hm1 := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 htm'_le_T)
            (mul_nonneg hLD_B_nn hΔ0_nn)
          exact hm1.trans_eq (by ring)
  have hdr_def_t : ‖∫ r in Icc (0 : ℝ) (t : ℝ),
      (nfDrift K M_k r Φ0_k (truncProc R u r.toNNReal ω) -
        nfDrift K M r Φ0 (truncProc R u r.toNNReal ω))‖ ≤ (T : ℝ) * bdef := by
    have hc := ((hc_du_k.sub hc_du).mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 htT)))
    calc ‖∫ r in Icc (0 : ℝ) (t : ℝ),
          (nfDrift K M_k r Φ0_k (truncProc R u r.toNNReal ω) -
            nfDrift K M r Φ0 (truncProc R u r.toNNReal ω))‖
        ≤ ∫ r in Icc (0 : ℝ) (t : ℝ),
            ‖nfDrift K M_k r Φ0_k (truncProc R u r.toNNReal ω) -
              nfDrift K M r Φ0 (truncProc R u r.toNNReal ω)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Icc (0 : ℝ) (t : ℝ), bdef :=
          setIntegral_mono_on hc.integrableOn_Icc.norm
            (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc fun r hr ↦ by
              have hd := hdr_def r.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans htT)
              rwa [Real.coe_toNNReal r hr.1] at hd
      _ = (t : ℝ) * bdef := by
          rw [setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le (NNReal.coe_nonneg t), sub_zero]
      _ ≤ (T : ℝ) * bdef := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 htT) hB_nn
  have hψ_le := norm_le_sSup_image_Iic htT hΨ_sub_c
  have hw_past (Ju : ℝ≥0 → Ω → RealHSpaceZero 0)
      (hJu_c : ContinuousOn (fun q ↦ Ju q ω) (Iic T)) :
      ‖Ju tm' ω‖ ≤ sSup ((fun q : ℝ≥0 ↦ ‖Ju (min q t₁) ω‖) '' Iic T) := by
    have hc_min : ContinuousOn (fun q : ℝ≥0 ↦ Ju (min q t₁) ω) (Iic T) :=
      hJu_c.comp (continuous_id.min continuous_const).continuousOn
        fun q _ ↦ (min_le_right q t₁).trans ht₁T
    have h1 := norm_le_sSup_image_Iic htm'_le_T hc_min
    rwa [min_eq_left htm'_le_t1] at h1
  have hju2_p := hw_past Ju2 hJu2_c
  have hju31_p := hw_past Ju31 hJu31_c
  have hju32_p := hw_past Ju32 hJu32_c
  have hjd2_t := norm_le_sSup_image_Iic htT hJd2_c
  have hjd31_t := norm_le_sSup_image_Iic htT hJd31_c
  have hjd32_t := norm_le_sSup_image_Iic htT hJd32_c
  have hpast_le := norm_past_sum13_le _ _ _ _ _ _ _ _ _ _ _ _ _ le_rfl hb0_lip hbd_t hbd_0
    hdr_past hdr_def_t hψ_le hju2_p hju31_p hju32_p hjd2_t hjd31_t hjd32_t
  exact norm_sum6_le _ _ _ _ _ _ hb1 hd_step hj2_s hj31_s hj32_s hpast_le

/-- **$M$-uniform quantitative $L^2(\Omega; C([0, T]; L^2_0(\mathbb{T})))$ stability bound**:
for fixed $(R, K, T, B_\Phi)$ with $R > 0$ and $K \ge K_*(R)$, there exists $C_{\mathrm{stab}} > 0$
independent of `M_k`, `M`, `(u₀_k, Φ_k, Ψ_k)`, and `(u₀, Φ, Ψ)` such that whenever
$\|\Phi_k\|_{\mathrm{HS}} \le B_\Phi$ and `B_def` bounds the pointwise operator defects evaluated on
the fixed reference truncated trajectory `w = truncProc R u`, we have
`E[sup_{t ≤ T} ‖u_k t - u t‖^2] ≤
  C_stab * (‖u₀_k - u₀‖^2 + E[sup_{t ≤ T} ‖Ψ_k t - Ψ t‖^2] + E[B_def^2])`. -/
theorem truncNF_stability_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {K : ℝ} {R : ℝ} (hR : 0 < R) (hK : truncNFModThreshold R ≤ K)
    (T : ℝ≥0) {B_Φ : ℝ} (hB_Φ : 0 ≤ B_Φ) :
    ∃ C_stab : ℝ, 0 < C_stab ∧
      ∀ (M_k M : Option ℕ) (u₀_k u₀ : RealHSpaceZero 0)
        {Φ_k Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0}
        (_hΦ_k : Φ_k.IsHilbertSchmidt) (_hΦ : Φ.IsHilbertSchmidt)
        (_hΦ_k_bd : Φ_k.hilbertSchmidtNorm ≤ B_Φ)
        {Ψ_k Ψ u_k u : ℝ≥0 → Ω → RealHSpaceZero 0}
        (_hΨ_k : IsStochConvInterZero ℱ P β 0 Φ_k T Ψ_k)
        (_hΨ : IsStochConvInterZero ℱ P β 0 Φ T Ψ)
        (_hu_k : HasContinuousSupMoment ℱ P T 2 u_k)
        (_hu : HasContinuousSupMoment ℱ P T 2 u)
        (_hsol_k : IsTruncStochNFSolOn ℱ P β K M_k R T u₀_k Φ_k Ψ_k u_k)
        (_hsol : IsTruncStochNFSolOn ℱ P β K M R T u₀ Φ Ψ u)
        {B_def : Ω → ℝ} (_hB_nn : ∀ ω, 0 ≤ B_def ω)
        (_hB_meas : Measurable B_def) (_hB_int : Integrable (fun ω ↦ B_def ω ^ 2) P)
        (_hbd_def : ∀ ω, ∀ r ≤ T,
          ‖nfBoundary K M_k (r : ℝ) (truncProc R u r ω) -
              nfBoundary K M (r : ℝ) (truncProc R u r ω)‖ ≤ B_def ω)
        (_hdr_def : ∀ ω, ∀ r ≤ T,
          ‖nfDrift K M_k (r : ℝ) ((zeroMeanInclusion 0).comp Φ_k) (truncProc R u r ω) -
              nfDrift K M (r : ℝ) ((zeroMeanInclusion 0).comp Φ) (truncProc R u r ω)‖ ≤ B_def ω)
        (_hg2_def : ∀ ω, ∀ r ≤ T,
          (opGamma2 K M_k (r : ℝ) (truncProc R u r ω) ((zeroMeanInclusion 0).comp Φ_k) -
              opGamma2 K M (r : ℝ) (truncProc R u r ω)
                ((zeroMeanInclusion 0).comp Φ)).hilbertSchmidtNorm ≤ B_def ω)
        (_hg31_def : ∀ ω, ∀ r ≤ T,
          (opGamma31 K M_k (r : ℝ) (truncProc R u r ω) (truncProc R u r ω)
                ((zeroMeanInclusion 0).comp Φ_k) -
              opGamma31 K M (r : ℝ) (truncProc R u r ω) (truncProc R u r ω)
                ((zeroMeanInclusion 0).comp Φ)).hilbertSchmidtNorm ≤ B_def ω)
        (_hg32_def : ∀ ω, ∀ r ≤ T,
          (opGamma32 K M_k (r : ℝ) (truncProc R u r ω) (truncProc R u r ω)
                ((zeroMeanInclusion 0).comp Φ_k) -
              opGamma32 K M (r : ℝ) (truncProc R u r ω) (truncProc R u r ω)
                ((zeroMeanInclusion 0).comp Φ)).hilbertSchmidtNorm ≤ B_def ω),
        ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖u_k t ω - u t ω‖) '' Iic T) ^ 2 ∂P ≤
          C_stab * (‖u₀_k - u₀‖ ^ 2 +
            (∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖Ψ_k t ω - Ψ t ω‖) '' Iic T) ^ 2 ∂P) +
            ∫ ω, B_def ω ^ 2 ∂P) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hK1 : 1 ≤ K := (one_le_truncNFModThreshold R).trans hK
  -- Uniform Lipschitz constants over `‖Φ_k‖_HS ≤ B_Φ`
  let LD_B : ℝ := (K * (4 * constN11 * R + 12 * constN21 * R ^ 2) +
      32 * (constN31 + constN32) * R ^ 3 +
      (constQ31 + constQ32) * B_Φ ^ 2) * truncOpLipConst
  let LΓ2_B : ℝ := ((constGamma2 * truncOpLipConst) ^ 2 +
      (4 * constGamma31 * R * truncOpLipConst) ^ 2 +
      (4 * constGamma32 * R * truncOpLipConst) ^ 2) * B_Φ ^ 2
  have hLD_B_nn : 0 ≤ LD_B := by
    dsimp only [LD_B]
    have hK0 : 0 ≤ K := by linarith
    positivity [constN11_pos, constN21_pos, constN31_pos, constN32_pos,
      constQ31_pos, constQ32_pos, truncOpLipConst_pos]
  have hLΓ2_B_nn : 0 ≤ LΓ2_B := by
    dsimp only [LΓ2_B]
    exact mul_nonneg (by positivity) (pow_nonneg hB_Φ 2)
  let denom : ℝ := 96 * LD_B + 192 * LΓ2_B + 1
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
      6 * ((grid (m + 1) : ℝ) - (grid m : ℝ)) ^ 2 * LD_B ^ 2 +
        24 * ((grid (m + 1) : ℝ) - (grid m : ℝ)) * LΓ2_B ≤ 1 / 4 := by
    have hdiff_eq : (grid (m + 1) : ℝ) - (grid m : ℝ) = (T : ℝ) / (N_steps : ℝ) := by
      dsimp only [grid]; push_cast; field_simp [hN_pos.ne']; ring
    rw [hdiff_eq]
    set δ : ℝ := (T : ℝ) / (N_steps : ℝ)
    have hδ_nn : 0 ≤ δ := div_nonneg (NNReal.coe_nonneg T) hN_pos.le
    have hδ_le : δ ≤ δ_star := by
      have hceil : (T : ℝ) / δ_star ≤ (N_steps : ℝ) := by
        dsimp only [N_steps]; push_cast; linarith [Nat.le_ceil ((T : ℝ) / δ_star)]
      exact (div_le_iff₀ hN_pos).2 (((div_le_iff₀ hδ_pos).1 hceil).trans_eq (mul_comm _ _))
    have hδ_LD : δ * LD_B ≤ 1 / 96 := by
      calc δ * LD_B ≤ δ_star * LD_B := mul_le_mul_of_nonneg_right hδ_le hLD_B_nn
        _ = LD_B / denom := by dsimp [δ_star]; ring
        _ ≤ 1 / 96 := (div_le_iff₀ hdenom_pos).2 (by dsimp [denom]; linarith)
    have hδ_LΓ : δ * LΓ2_B ≤ 1 / 192 := by
      calc δ * LΓ2_B ≤ δ_star * LΓ2_B := mul_le_mul_of_nonneg_right hδ_le hLΓ2_B_nn
        _ = LΓ2_B / denom := by dsimp [δ_star]; ring
        _ ≤ 1 / 192 := (div_le_iff₀ hdenom_pos).2 (by dsimp [denom]; linarith)
    have h1 : 6 * δ ^ 2 * LD_B ^ 2 ≤ 6 * (1 / 96 : ℝ) ^ 2 := by
      have hsq : (δ * LD_B) ^ 2 ≤ (1 / 96 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hδ_nn hLD_B_nn) hδ_LD 2
      calc 6 * δ ^ 2 * LD_B ^ 2 = 6 * (δ * LD_B) ^ 2 := by ring
        _ ≤ 6 * (1 / 96 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
    have h2 : 24 * δ * LΓ2_B ≤ 24 * (1 / 192 : ℝ) := by
      calc 24 * δ * LΓ2_B = 24 * (δ * LΓ2_B) := by ring
        _ ≤ 24 * (1 / 192 : ℝ) := mul_le_mul_of_nonneg_left hδ_LΓ (by norm_num)
    linarith [h1, h2, (by norm_num : 6 * (1 / 96 : ℝ) ^ 2 + 24 * (1 / 192 : ℝ) ≤ 1 / 4)]
  -- Step amplification constants
  let A_step : ℝ := 60 * ((T : ℝ) ^ 2 * LD_B ^ 2 + 4 * (T : ℝ) * LΓ2_B) + 1
  have hA_pos : 1 ≤ A_step := by
    dsimp [A_step]
    linarith [(by positivity : 0 ≤ 60 * ((T : ℝ) ^ 2 * LD_B ^ 2 + 4 * (T : ℝ) * LΓ2_B))]
  let C_err : ℝ := 360 * (2 + ((2 : ℝ) + (T : ℝ)) ^ 2 + 12 * (T : ℝ))
  have hCerr_pos : 0 < C_err := by dsimp [C_err]; positivity
  let C_stab : ℝ := A_step ^ N_steps * (1 + (N_steps : ℝ) * C_err)
  have hCstab_pos : 0 < C_stab := by dsimp [C_stab]; positivity
  refine ⟨C_stab, hCstab_pos, ?_⟩
  intro M_k M u₀_k u₀ Φ_k Φ hΦ_k hΦ hΦ_k_bd Ψ_k Ψ u_k u hΨ_k hΨ hu_k hu hsol_k hsol
    B_def hB_nn hB_meas hB_int hbd_def hdr_def hg2_def hg31_def hg32_def
  let Φ0_k := (zeroMeanInclusion 0).comp Φ_k
  let Φ0 := (zeroMeanInclusion 0).comp Φ
  have hΦ0_k : Φ0_k.IsHilbertSchmidt := (isHilbertSchmidt_zeroMeanInclusion_comp_iff Φ_k).2 hΦ_k
  have hΦ0 : Φ0.IsHilbertSchmidt := (isHilbertSchmidt_zeroMeanInclusion_comp_iff Φ).2 hΦ
  have hLD_le : truncNFDriftLip R K Φ_k ≤ LD_B := by
    unfold truncNFDriftLip
    rw [max_eq_left hR.le, max_eq_left hK1]
    have hsq : Φ_k.hilbertSchmidtNorm ^ 2 ≤ B_Φ ^ 2 :=
      pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hΦ_k_bd 2
    have hq_le : (constQ31 + constQ32) * Φ_k.hilbertSchmidtNorm ^ 2 ≤
        (constQ31 + constQ32) * B_Φ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (add_nonneg constQ31_pos.le constQ32_pos.le)
    dsimp only [LD_B]
    exact mul_le_mul_of_nonneg_right (by linarith) truncOpLipConst_pos.le
  have hLΓ2_le : truncNFNoiseLipSq R Φ_k ≤ LΓ2_B := by
    unfold truncNFNoiseLipSq
    rw [max_eq_left hR.le]
    have hsq : Φ_k.hilbertSchmidtNorm ^ 2 ≤ B_Φ ^ 2 :=
      pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hΦ_k_bd 2
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  obtain ⟨I2_k, I31_k, I32_k, hI2_k, hI31_k, hI32_k, heq_k⟩ := hsol_k
  obtain ⟨I2, I31, I32, hI2, hI31, hI32, heq⟩ := hsol
  -- Auxiliary Wiener integrals of `(M_k, Φ0_k)` evaluated on the reference `w = truncProc R u`
  obtain ⟨I2', I31', I32', hI2', hI31', hI32'⟩ :=
    exists_truncNF_wiener hβ K M_k hR hΦ0_k (fun t ht ↦ hu.stronglyAdapted ht) hu.continuousOn_path
  let Ju2 := fun t ω ↦ I2_k t ω - I2' t ω
  let Ju31 := fun t ω ↦ I31_k t ω - I31' t ω
  let Ju32 := fun t ω ↦ I32_k t ω - I32' t ω
  let Jd2 := fun t ω ↦ I2' t ω - I2 t ω
  let Jd31 := fun t ω ↦ I31' t ω - I31 t ω
  let Jd32 := fun t ω ↦ I32' t ω - I32 t ω
  have hJu2 : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ opGamma2 K M_k (r : ℝ) (truncProc R u_k r ω) Φ0_k -
        opGamma2 K M_k (r : ℝ) (truncProc R u r ω) Φ0_k) Ju2 := hI2_k.wSub hβ hI2'
  have hJu31 : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ opGamma31 K M_k (r : ℝ) (truncProc R u_k r ω) (truncProc R u_k r ω) Φ0_k -
        opGamma31 K M_k (r : ℝ) (truncProc R u r ω) (truncProc R u r ω) Φ0_k) Ju31 :=
    hI31_k.wSub hβ hI31'
  have hJu32 : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ opGamma32 K M_k (r : ℝ) (truncProc R u_k r ω) (truncProc R u_k r ω) Φ0_k -
        opGamma32 K M_k (r : ℝ) (truncProc R u r ω) (truncProc R u r ω) Φ0_k) Ju32 :=
    hI32_k.wSub hβ hI32'
  have hJd2 : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ opGamma2 K M_k (r : ℝ) (truncProc R u r ω) Φ0_k -
        opGamma2 K M (r : ℝ) (truncProc R u r ω) Φ0) Jd2 := hI2'.wSub hβ hI2
  have hJd31 : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ opGamma31 K M_k (r : ℝ) (truncProc R u r ω) (truncProc R u r ω) Φ0_k -
        opGamma31 K M (r : ℝ) (truncProc R u r ω) (truncProc R u r ω) Φ0) Jd31 :=
    hI31'.wSub hβ hI31
  have hJd32 : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ opGamma32 K M_k (r : ℝ) (truncProc R u r ω) (truncProc R u r ω) Φ0_k -
        opGamma32 K M (r : ℝ) (truncProc R u r ω) (truncProc R u r ω) Φ0) Jd32 :=
    hI32'.wSub hβ hI32
  -- Doob bounds on the three defect Wiener integrals `Jd2`, `Jd31`, `Jd32`
  have hτT_le : ∀ _ : Ω, T ≤ T := fun _ ↦ le_rfl
  have hτT_stop : ∀ r ≤ T, MeasurableSet[ℱ r] {_ω : Ω | T ≤ r} :=
    fun r hr ↦ measurableSet_det_stop_le T hr
  have hJd2_bd : ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖Jd2 t ω‖) '' Iic T) ^ 2 ∂P ≤
      4 * (T : ℝ) * ∫ ω, B_def ω ^ 2 ∂P := by
    obtain ⟨_, hbd⟩ := exists_and_sq_sSup_le_of_stopped_hs_bound hβ
      hJd2.isStronglyProgressiveOn (fun _ ht ω ↦ hJd2.isHilbertSchmidt ht ω)
      hτT_le hτT_stop hB_nn hB_meas hB_int (fun ω r hr ↦ hg2_def ω r hr)
    exact (hbd Jd2 (hJd2.congr_integrand fun r hr _ ↦ by simp [hr])).2
  have hJd31_bd : ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖Jd31 t ω‖) '' Iic T) ^ 2 ∂P ≤
      4 * (T : ℝ) * ∫ ω, B_def ω ^ 2 ∂P := by
    obtain ⟨_, hbd⟩ := exists_and_sq_sSup_le_of_stopped_hs_bound hβ
      hJd31.isStronglyProgressiveOn (fun _ ht ω ↦ hJd31.isHilbertSchmidt ht ω)
      hτT_le hτT_stop hB_nn hB_meas hB_int (fun ω r hr ↦ hg31_def ω r hr)
    exact (hbd Jd31 (hJd31.congr_integrand fun r hr _ ↦ by simp [hr])).2
  have hJd32_bd : ∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖Jd32 t ω‖) '' Iic T) ^ 2 ∂P ≤
      4 * (T : ℝ) * ∫ ω, B_def ω ^ 2 ∂P := by
    obtain ⟨_, hbd⟩ := exists_and_sq_sSup_le_of_stopped_hs_bound hβ
      hJd32.isStronglyProgressiveOn (fun _ ht ω ↦ hJd32.isHilbertSchmidt ht ω)
      hτT_le hτT_stop hB_nn hB_meas hB_int (fun ω r hr ↦ hg32_def ω r hr)
    exact (hbd Jd32 (hJd32.congr_integrand fun r hr _ ↦ by simp [hr])).2
  -- Total pathwise defect random variable `DefRV ω`
  let SΨ : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Ψ_k t ω - Ψ t ω‖) '' Iic T)
  let Sd2 : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Jd2 t ω‖) '' Iic T)
  let Sd31 : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Jd31 t ω‖) '' Iic T)
  let Sd32 : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Jd32 t ω‖) '' Iic T)
  have hSΨ_lp : MemLp SΨ 2 P :=
    ((isStochConvInterZero_iff.1 hΨ_k).hasContinuousSupMoment.sub
      (isStochConvInterZero_iff.1 hΨ).hasContinuousSupMoment).memLp_sSup_norm
  have hB_lp : MemLp B_def 2 P :=
    (memLp_two_iff_integrable_sq hB_meas.aestronglyMeasurable).2 hB_int
  let DefRV : Ω → ℝ := fun ω ↦
    (11 / 10 : ℝ) * ‖u₀_k - u₀‖ + SΨ ω + (2 + (T : ℝ)) * B_def ω +
      Sd2 ω + Sd31 ω + Sd32 ω
  have hDef_lp : MemLp DefRV 2 P :=
    (((((memLp_const ((11 / 10 : ℝ) * ‖u₀_k - u₀‖)).add hSΨ_lp).add
      (hB_lp.const_mul (2 + (T : ℝ)))).add hJd2.hasContinuousSupMoment.memLp_sSup_norm).add
      hJd31.hasContinuousSupMoment.memLp_sSup_norm).add
      hJd32.hasContinuousSupMoment.memLp_sSup_norm
  have hDef_int : Integrable (fun ω ↦ DefRV ω ^ 2) P := hDef_lp.integrable_sq
  let ErrTot : ℝ := ‖u₀_k - u₀‖ ^ 2 + (∫ ω, SΨ ω ^ 2 ∂P) + ∫ ω, B_def ω ^ 2 ∂P
  have hErr_nn : 0 ≤ ErrTot :=
    add_nonneg (add_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  have hDef_int_le : 60 * (∫ ω, DefRV ω ^ 2 ∂P) ≤ C_err * ErrTot := by
    have hpt (ω : Ω) : DefRV ω ^ 2 ≤
        6 * (((11 / 10 : ℝ) * ‖u₀_k - u₀‖) ^ 2 + SΨ ω ^ 2 + ((2 + (T : ℝ)) * B_def ω) ^ 2 +
          Sd2 ω ^ 2 + Sd31 ω ^ 2 + Sd32 ω ^ 2) :=
      sq_sum6_le_c _ _ _ _ _ _
    have hi_c : Integrable (fun _ : Ω ↦ ((11 / 10 : ℝ) * ‖u₀_k - u₀‖) ^ 2) P :=
      integrable_const _
    have hi_b : Integrable (fun ω ↦ ((2 + (T : ℝ)) * B_def ω) ^ 2) P := by
      have heq : (fun ω ↦ ((2 + (T : ℝ)) * B_def ω) ^ 2) =
          fun ω ↦ (2 + (T : ℝ)) ^ 2 * B_def ω ^ 2 := funext fun _ ↦ by ring
      rw [heq]; exact hB_int.const_mul _
    have hi_ψ := hSΨ_lp.integrable_sq
    have hi_2 := hJd2.hasContinuousSupMoment.memLp_sSup_norm.integrable_sq
    have hi_31 := hJd31.hasContinuousSupMoment.memLp_sSup_norm.integrable_sq
    have hi_32 := hJd32.hasContinuousSupMoment.memLp_sSup_norm.integrable_sq
    have hm := integral_le_six_mul_sum6_ae hDef_int hi_c hi_ψ hi_b hi_2 hi_31 hi_32
      (Eventually.of_forall hpt)
    rw [integral_const, probReal_univ, one_smul] at hm
    have hb_eq : (∫ ω, ((2 + (T : ℝ)) * B_def ω) ^ 2 ∂P) =
        (2 + (T : ℝ)) ^ 2 * ∫ ω, B_def ω ^ 2 ∂P := by
      rw [← integral_const_mul]; congr 1; funext _; ring
    rw [hb_eq] at hm
    change ∫ ω, Sd2 ω ^ 2 ∂P ≤ _ at hJd2_bd
    change ∫ ω, Sd31 ω ^ 2 ∂P ≤ _ at hJd31_bd
    change ∫ ω, Sd32 ω ^ 2 ∂P ≤ _ at hJd32_bd
    have hpsi_nn : 0 ≤ ∫ ω, SΨ ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hb_int_nn : 0 ≤ ∫ ω, B_def ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    dsimp only [C_err, ErrTot]
    nlinarith [sq_nonneg ‖u₀_k - u₀‖, NNReal.coe_nonneg T,
      mul_nonneg (NNReal.coe_nonneg T) hpsi_nn,
      mul_nonneg ((2 + (T : ℝ)) ^ 2 |> sq_nonneg |> fun _ ↦ by positivity :
        (0 : ℝ) ≤ (2 + (T : ℝ)) ^ 2 + 12 * (T : ℝ)) hpsi_nn,
      mul_nonneg (by positivity : (0 : ℝ) ≤ (2 + (T : ℝ)) ^ 2 + 12 * (T : ℝ))
        (sq_nonneg ‖u₀_k - u₀‖)]
  -- Running grid norm `Δ m ω = stoppedSupNorm (u_k - u) (grid m) ω`
  let Δ : ℕ → Ω → ℝ := fun m ↦
    stoppedSupNorm (fun t ω' ↦ u_k t ω' - u t ω') (fun _ ↦ grid m)
  have hΔ_meas {m : ℕ} (hm : m ≤ N_steps) : Measurable (Δ m) :=
    measurable_stoppedSupNorm P
      (fun t ht ↦ ((hu_k.stronglyAdapted ht).sub (hu.stronglyAdapted ht)))
      (fun ω ↦ (hu_k.continuousOn_path ω).sub (hu.continuousOn_path ω))
      (fun _ ↦ hgrid_le hm) (fun r hr ↦ measurableSet_det_stop_le (grid m) hr)
  have hΔ_lp {m : ℕ} (hm : m ≤ N_steps) : MemLp (Δ m) 2 P := by
    refine (hu_k.sub hu).memLp_sSup_norm.mono' (hΔ_meas hm).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (stoppedSupNorm_nonneg _ _ ω)]
    change sSup ((fun s : ℝ≥0 ↦ ‖u_k s ω - u s ω‖) '' Iic (grid m)) ≤ _
    refine csSup_le ⟨‖u_k 0 ω - u 0 ω‖, 0, (zero_le : (0 : ℝ≥0) ≤ grid m), rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact norm_le_sSup_image_Iic (hs.trans (hgrid_le hm))
      ((hu_k.sub hu).continuousOn_path ω)
  have hΔ_int {m : ℕ} (hm : m ≤ N_steps) : Integrable (fun ω ↦ Δ m ω ^ 2) P :=
    (hΔ_lp hm).integrable_sq
  have hrun_le_Δ {m : ℕ} (hm : m ≤ N_steps) (ω : Ω) {r : ℝ≥0} (hr : r ≤ grid m) :
      runningSupNorm (fun s ↦ u_k s ω - u s ω) r ≤ Δ m ω :=
    runningSupNorm_le_of_le (stoppedSupNorm_nonneg _ _ ω) fun s hs ↦
      norm_le_stoppedSupNorm (fun ω' ↦ (hu_k.continuousOn_path ω').sub (hu.continuousOn_path ω'))
        (fun _ ↦ hgrid_le hm) (hs.trans hr)
  -- Initial value `u_k 0 ω - u 0 ω = u₀_k - u₀` a.s., so `E[Δ 0 ^ 2] ≤ ErrTot`
  have hu0_diff_ae : ∀ᵐ ω ∂P, u_k 0 ω - u 0 ω = u₀_k - u₀ := by
    filter_upwards [heq_k, heq] with ω hkω hω
    have e1 := hkω 0 (zero_le : (0 : ℝ≥0) ≤ T)
    have e2 := hω 0 (zero_le : (0 : ℝ≥0) ≤ T)
    rw [truncNFRhs_zero K M_k R u₀_k Φ0_k ((isStochConvInterZero_iff.1 hΨ_k).eval_zero ω)
      (hI2_k.eval_zero ω) (hI31_k.eval_zero ω) (hI32_k.eval_zero ω)] at e1
    rw [truncNFRhs_zero K M R u₀ Φ0 ((isStochConvInterZero_iff.1 hΨ).eval_zero ω)
      (hI2.eval_zero ω) (hI31.eval_zero ω) (hI32.eval_zero ω)] at e2
    rw [e1, e2]
  have hE0_le : ∫ ω, Δ 0 ω ^ 2 ∂P ≤ ErrTot := by
    have hae_eq : (fun ω ↦ Δ 0 ω ^ 2) =ᵐ[P] fun _ ↦ ‖u₀_k - u₀‖ ^ 2 := by
      filter_upwards [hu0_diff_ae] with ω hω
      have h0 : Δ 0 ω = ‖u_k 0 ω - u 0 ω‖ := by
        change sSup ((fun s : ℝ≥0 ↦ ‖u_k s ω - u s ω‖) '' Iic (grid 0)) = _
        rw [hgrid_0, iic_zero_nnreal, image_singleton, csSup_singleton]
      rw [h0, hω]
    rw [integral_congr_ae hae_eq, integral_const, probReal_univ, one_smul]
    dsimp only [ErrTot]
    have h1_nn : 0 ≤ ∫ ω, SΨ ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have h2_nn : 0 ≤ ∫ ω, B_def ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    linarith [h1_nn, h2_nn]
  -- Step recurrence: `E[Δ (m + 1) ^ 2] ≤ A_step * E[Δ m ^ 2] + C_err * ErrTot`
  have hrec : ∀ m, m + 1 ≤ N_steps →
      ∫ ω, Δ (m + 1) ω ^ 2 ∂P ≤ A_step * (∫ ω, Δ m ω ^ 2 ∂P) + C_err * ErrTot := by
    intro m hm
    set t₁ := grid m
    set t₂ := grid (m + 1)
    have ht₁₂ : t₁ ≤ t₂ := hgrid_mono
    have ht₂T : t₂ ≤ T := hgrid_le hm
    have ht₁T : t₁ ≤ T := ht₁₂.trans ht₂T
    have hτ1_le : ∀ _ : Ω, t₁ ≤ T := fun _ ↦ ht₁T
    have hτ1_stop : ∀ r ≤ T, MeasurableSet[ℱ r] {_ω : Ω | t₁ ≤ r} :=
      fun r hr ↦ measurableSet_det_stop_le t₁ hr
    let C2 : ℝ := constGamma2 * truncOpLipConst * Φ_k.hilbertSchmidtNorm
    let C31 : ℝ := 4 * constGamma31 * max R 0 * truncOpLipConst * Φ_k.hilbertSchmidtNorm
    let C32 : ℝ := 4 * constGamma32 * max R 0 * truncOpLipConst * Φ_k.hilbertSchmidtNorm
    -- Past stopped Wiener pieces on `[0, t₁]`
    let S2_p : Ω → ℝ := fun ω ↦ sSup ((fun q : ℝ≥0 ↦ ‖Ju2 (min q t₁) ω‖) '' Iic T)
    let S31_p : Ω → ℝ := fun ω ↦ sSup ((fun q : ℝ≥0 ↦ ‖Ju31 (min q t₁) ω‖) '' Iic T)
    let S32_p : Ω → ℝ := fun ω ↦ sSup ((fun q : ℝ≥0 ↦ ‖Ju32 (min q t₁) ω‖) '' Iic T)
    have hJu2_p := hJu2.stopped hβ hτ1_le hτ1_stop
    have hJu31_p := hJu31.stopped hβ hτ1_le hτ1_stop
    have hJu32_p := hJu32.stopped hβ hτ1_le hτ1_stop
    have hBp_int (c : ℝ) : Integrable (fun ω ↦ (c * Δ m ω) ^ 2) P := by
      have heq : (fun ω ↦ (c * Δ m ω) ^ 2) = fun ω ↦ c ^ 2 * Δ m ω ^ 2 := funext fun _ ↦ by ring
      rw [heq]; exact (hΔ_int (Nat.le_of_succ_le hm)).const_mul (c ^ 2)
    have hBp_eq (c : ℝ) : (∫ ω, (c * Δ m ω) ^ 2 ∂P) = c ^ 2 * ∫ ω, Δ m ω ^ 2 ∂P := by
      rw [← integral_const_mul]; congr 1; funext _; ring
    have hC2_nn : 0 ≤ C2 := mul_nonneg (mul_nonneg constGamma2_pos.le truncOpLipConst_pos.le)
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ_k)
    have hC31_nn : 0 ≤ C31 := mul_nonneg (mul_nonneg (mul_nonneg
      (by positivity [constGamma31_pos]) (le_max_right R 0)) truncOpLipConst_pos.le)
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ_k)
    have hC32_nn : 0 ≤ C32 := mul_nonneg (mul_nonneg (mul_nonneg
      (by positivity [constGamma32_pos]) (le_max_right R 0)) truncOpLipConst_pos.le)
      (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ_k)
    have hdoob2_p : ∫ ω, S2_p ω ^ 2 ∂P ≤ 4 * (T : ℝ) * C2 ^ 2 * ∫ ω, Δ m ω ^ 2 ∂P := by
      obtain ⟨_, hbd⟩ := exists_and_sq_sSup_le_of_stopped_hs_bound hβ
        hJu2.isStronglyProgressiveOn (fun _ ht ω ↦ hJu2.isHilbertSchmidt ht ω)
        hτ1_le hτ1_stop
        (fun ω ↦ mul_nonneg hC2_nn (stoppedSupNorm_nonneg _ _ ω))
        ((hΔ_meas (Nat.le_of_succ_le hm)).const_mul C2) (hBp_int C2)
        (fun ω r hr ↦ ((hilbertSchmidtNorm_opGamma_truncProc_sub_le hR K M_k (hr.trans ht₁T) hΦ_k
          hu_k.continuousOn_path hu.continuousOn_path ω).1).trans
          (mul_le_mul_of_nonneg_left (hrun_le_Δ (Nat.le_of_succ_le hm) ω hr) hC2_nn))
      have h1 := (hbd _ hJu2_p).2
      rw [hBp_eq C2] at h1
      exact h1.trans_eq (by ring)
    have hdoob31_p : ∫ ω, S31_p ω ^ 2 ∂P ≤ 4 * (T : ℝ) * C31 ^ 2 * ∫ ω, Δ m ω ^ 2 ∂P := by
      obtain ⟨_, hbd⟩ := exists_and_sq_sSup_le_of_stopped_hs_bound hβ
        hJu31.isStronglyProgressiveOn (fun _ ht ω ↦ hJu31.isHilbertSchmidt ht ω)
        hτ1_le hτ1_stop
        (fun ω ↦ mul_nonneg hC31_nn (stoppedSupNorm_nonneg _ _ ω))
        ((hΔ_meas (Nat.le_of_succ_le hm)).const_mul C31) (hBp_int C31)
        (fun ω r hr ↦ ((hilbertSchmidtNorm_opGamma_truncProc_sub_le hR K M_k (hr.trans ht₁T) hΦ_k
          hu_k.continuousOn_path hu.continuousOn_path ω).2.1).trans
          (mul_le_mul_of_nonneg_left (hrun_le_Δ (Nat.le_of_succ_le hm) ω hr) hC31_nn))
      have h1 := (hbd _ hJu31_p).2
      rw [hBp_eq C31] at h1
      exact h1.trans_eq (by ring)
    have hdoob32_p : ∫ ω, S32_p ω ^ 2 ∂P ≤ 4 * (T : ℝ) * C32 ^ 2 * ∫ ω, Δ m ω ^ 2 ∂P := by
      obtain ⟨_, hbd⟩ := exists_and_sq_sSup_le_of_stopped_hs_bound hβ
        hJu32.isStronglyProgressiveOn (fun _ ht ω ↦ hJu32.isHilbertSchmidt ht ω)
        hτ1_le hτ1_stop
        (fun ω ↦ mul_nonneg hC32_nn (stoppedSupNorm_nonneg _ _ ω))
        ((hΔ_meas (Nat.le_of_succ_le hm)).const_mul C32) (hBp_int C32)
        (fun ω r hr ↦ ((hilbertSchmidtNorm_opGamma_truncProc_sub_le hR K M_k (hr.trans ht₁T) hΦ_k
          hu_k.continuousOn_path hu.continuousOn_path ω).2.2).trans
          (mul_le_mul_of_nonneg_left (hrun_le_Δ (Nat.le_of_succ_le hm) ω hr) hC32_nn))
      have h1 := (hbd _ hJu32_p).2
      rw [hBp_eq C32] at h1
      exact h1.trans_eq (by ring)
    -- Step increment Wiener pieces on `[t₁, t₂]`
    let S2_s : Ω → ℝ := fun ω ↦ sSup ((fun q : ℝ≥0 ↦ ‖Ju2 q ω - Ju2 t₁ ω‖) '' Icc t₁ t₂)
    let S31_s : Ω → ℝ := fun ω ↦ sSup ((fun q : ℝ≥0 ↦ ‖Ju31 q ω - Ju31 t₁ ω‖) '' Icc t₁ t₂)
    let S32_s : Ω → ℝ := fun ω ↦ sSup ((fun q : ℝ≥0 ↦ ‖Ju32 q ω - Ju32 t₁ ω‖) '' Icc t₁ t₂)
    have hS2s_int := integrable_sq_sSup_Icc_sub ht₁₂ ht₂T hJu2.hasContinuousSupMoment
    have hS31s_int := integrable_sq_sSup_Icc_sub ht₁₂ ht₂T hJu31.hasContinuousSupMoment
    have hS32s_int := integrable_sq_sSup_Icc_sub ht₁₂ ht₂T hJu32.hasContinuousSupMoment
    have hBs_int (c : ℝ) : Integrable (fun ω ↦ (c * Δ (m + 1) ω) ^ 2) P := by
      have heq : (fun ω ↦ (c * Δ (m + 1) ω) ^ 2) = fun ω ↦ c ^ 2 * Δ (m + 1) ω ^ 2 :=
        funext fun _ ↦ by ring
      rw [heq]; exact (hΔ_int hm).const_mul (c ^ 2)
    have hBs_eq (c : ℝ) : (∫ ω, (c * Δ (m + 1) ω) ^ 2 ∂P) = c ^ 2 * ∫ ω, Δ (m + 1) ω ^ 2 ∂P := by
      rw [← integral_const_mul]; congr 1; funext _; ring
    have hdoob2_s := integral_sq_sSup_Icc_sub_le hβ ht₁₂ ht₂T hJu2 (hBs_int C2)
      fun ω r hr ↦ ((hilbertSchmidtNorm_opGamma_truncProc_sub_le hR K M_k (hr.2.trans ht₂T) hΦ_k
        hu_k.continuousOn_path hu.continuousOn_path ω).1).trans
        (mul_le_mul_of_nonneg_left (hrun_le_Δ hm ω hr.2) hC2_nn)
    have hdoob31_s := integral_sq_sSup_Icc_sub_le hβ ht₁₂ ht₂T hJu31 (hBs_int C31)
      fun ω r hr ↦ ((hilbertSchmidtNorm_opGamma_truncProc_sub_le hR K M_k (hr.2.trans ht₂T) hΦ_k
        hu_k.continuousOn_path hu.continuousOn_path ω).2.1).trans
        (mul_le_mul_of_nonneg_left (hrun_le_Δ hm ω hr.2) hC31_nn)
    have hdoob32_s := integral_sq_sSup_Icc_sub_le hβ ht₁₂ ht₂T hJu32 (hBs_int C32)
      fun ω r hr ↦ ((hilbertSchmidtNorm_opGamma_truncProc_sub_le hR K M_k (hr.2.trans ht₂T) hΦ_k
        hu_k.continuousOn_path hu.continuousOn_path ω).2.2).trans
        (mul_le_mul_of_nonneg_left (hrun_le_Δ hm ω hr.2) hC32_nn)
    rw [hBs_eq C2] at hdoob2_s; rw [hBs_eq C31] at hdoob31_s; rw [hBs_eq C32] at hdoob32_s
    -- Past + Defect random variable `PastRV`
    let PastRV : Ω → ℝ := fun ω ↦
      (T : ℝ) * LD_B * Δ m ω + S2_p ω + S31_p ω + S32_p ω + DefRV ω
    have hPast_lp : MemLp PastRV 2 P :=
      (((((hΔ_lp (Nat.le_of_succ_le hm)).const_mul ((T : ℝ) * LD_B)).add
        hJu2_p.hasContinuousSupMoment.memLp_sSup_norm).add
        hJu31_p.hasContinuousSupMoment.memLp_sSup_norm).add
        hJu32_p.hasContinuousSupMoment.memLp_sSup_norm).add hDef_lp
    have hPast_int : Integrable (fun ω ↦ PastRV ω ^ 2) P := hPast_lp.integrable_sq
    have hPast_int_le : 6 * (∫ ω, PastRV ω ^ 2 ∂P) ≤
        30 * ((T : ℝ) ^ 2 * LD_B ^ 2 + 4 * (T : ℝ) * LΓ2_B) * (∫ ω, Δ m ω ^ 2 ∂P) +
          30 * (∫ ω, DefRV ω ^ 2 ∂P) := by
      have hpt (ω : Ω) : PastRV ω ^ 2 ≤
          5 * (((T : ℝ) * LD_B * Δ m ω) ^ 2 + S2_p ω ^ 2 + S31_p ω ^ 2 + S32_p ω ^ 2 +
            DefRV ω ^ 2) := sq_sum5_le_c _ _ _ _ _
      have hi1 := hBp_int ((T : ℝ) * LD_B)
      have hi2 := hJu2_p.hasContinuousSupMoment.memLp_sSup_norm.integrable_sq
      have hi3 := hJu31_p.hasContinuousSupMoment.memLp_sSup_norm.integrable_sq
      have hi4 := hJu32_p.hasContinuousSupMoment.memLp_sSup_norm.integrable_sq
      have hm_p := integral_le_five_mul_sum5 hPast_int hi1 hi2 hi3 hi4 hDef_int hpt
      rw [hBp_eq ((T : ℝ) * LD_B)] at hm_p
      have hnoise_le : C2 ^ 2 + C31 ^ 2 + C32 ^ 2 ≤ LΓ2_B := by
        have heq : C2 ^ 2 + C31 ^ 2 + C32 ^ 2 = truncNFNoiseLipSq R Φ_k := by
          dsimp only [C2, C31, C32, truncNFNoiseLipSq]; ring
        rwa [heq]
      have hΔm_nn : 0 ≤ ∫ ω, Δ m ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have hsum_p : (∫ ω, S2_p ω ^ 2 ∂P) + (∫ ω, S31_p ω ^ 2 ∂P) + (∫ ω, S32_p ω ^ 2 ∂P) ≤
          4 * (T : ℝ) * LΓ2_B * ∫ ω, Δ m ω ^ 2 ∂P := by
        calc (∫ ω, S2_p ω ^ 2 ∂P) + (∫ ω, S31_p ω ^ 2 ∂P) + (∫ ω, S32_p ω ^ 2 ∂P)
            ≤ 4 * (T : ℝ) * (C2 ^ 2 + C31 ^ 2 + C32 ^ 2) * ∫ ω, Δ m ω ^ 2 ∂P := by
              linarith [hdoob2_p, hdoob31_p, hdoob32_p]
          _ ≤ 4 * (T : ℝ) * LΓ2_B * ∫ ω, Δ m ω ^ 2 ∂P :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hnoise_le (by positivity)) hΔm_nn
      linarith [show ((T : ℝ) * LD_B) ^ 2 * ∫ ω, Δ m ω ^ 2 ∂P =
        (T : ℝ) ^ 2 * LD_B ^ 2 * ∫ ω, Δ m ω ^ 2 ∂P by ring]
    -- Pointwise bound on `Δ (m + 1) ω ^ 2`
    have hpt_ae : ∀ᵐ ω ∂P, Δ (m + 1) ω ^ 2 ≤
        6 * (((1 / 10 : ℝ) * Δ (m + 1) ω) ^ 2 +
          (((t₂ : ℝ) - (t₁ : ℝ)) * LD_B * Δ (m + 1) ω) ^ 2 +
          S2_s ω ^ 2 + S31_s ω ^ 2 + S32_s ω ^ 2 + PastRV ω ^ 2) := by
      filter_upwards [heq_k, heq, hu0_diff_ae] with ω hkω hω h0ω
      have hsup_le : Δ (m + 1) ω ≤
          (1 / 10 : ℝ) * Δ (m + 1) ω + ((t₂ : ℝ) - (t₁ : ℝ)) * LD_B * Δ (m + 1) ω +
            S2_s ω + S31_s ω + S32_s ω + PastRV ω :=
        truncNF_pathwise_step_bound hR hK hLD_B_nn hΦ_k hΦ hLD_le ht₁₂ ht₂T
          hu_k.continuousOn_path hu.continuousOn_path
          (((isStochConvInterZero_iff.1 hΨ_k).hasContinuousSupMoment.sub
            (isStochConvInterZero_iff.1 hΨ).hasContinuousSupMoment).continuousOn_path ω)
          (hJu2.hasContinuousSupMoment.continuousOn_path ω)
          (hJu31.hasContinuousSupMoment.continuousOn_path ω)
          (hJu32.hasContinuousSupMoment.continuousOn_path ω)
          (hJd2.hasContinuousSupMoment.continuousOn_path ω)
          (hJd31.hasContinuousSupMoment.continuousOn_path ω)
          (hJd32.hasContinuousSupMoment.continuousOn_path ω)
          hkω hω h0ω (hB_nn ω) (hbd_def ω) (hdr_def ω)
          (stoppedSupNorm_nonneg _ _ ω) (stoppedSupNorm_nonneg _ _ ω)
          (fun hr ↦ hrun_le_Δ hm ω hr)
          (fun hr ↦ hrun_le_Δ (Nat.le_of_succ_le hm) ω hr)
      exact (pow_le_pow_left₀ (stoppedSupNorm_nonneg _ _ ω) hsup_le 2).trans
        (sq_sum6_le_c _ _ _ _ _ _)
    -- Integrate `hpt_ae` and absorb `(1/2) * E[Δ (m + 1) ^ 2]`
    have hm_int := integral_le_six_mul_sum6_ae (hΔ_int hm)
      (hBs_int (1 / 10)) (hBs_int (((t₂ : ℝ) - (t₁ : ℝ)) * LD_B))
      hS2s_int hS31s_int hS32s_int hPast_int hpt_ae
    rw [hBs_eq (1 / 10), hBs_eq (((t₂ : ℝ) - (t₁ : ℝ)) * LD_B)] at hm_int
    change ∫ ω, S2_s ω ^ 2 ∂P ≤ _ at hdoob2_s
    change ∫ ω, S31_s ω ^ 2 ∂P ≤ _ at hdoob31_s
    change ∫ ω, S32_s ω ^ 2 ∂P ≤ _ at hdoob32_s
    have hnoise_le : C2 ^ 2 + C31 ^ 2 + C32 ^ 2 ≤ LΓ2_B := by
      have heq : C2 ^ 2 + C31 ^ 2 + C32 ^ 2 = truncNFNoiseLipSq R Φ_k := by
        dsimp only [C2, C31, C32, truncNFNoiseLipSq]; ring
      rwa [heq]
    have hΔs_nn : 0 ≤ ∫ ω, Δ (m + 1) ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hLΓ_s : (∫ ω, S2_s ω ^ 2 ∂P) + (∫ ω, S31_s ω ^ 2 ∂P) + (∫ ω, S32_s ω ^ 2 ∂P) ≤
        4 * ((t₂ : ℝ) - (t₁ : ℝ)) * LΓ2_B * ∫ ω, Δ (m + 1) ω ^ 2 ∂P := by
      calc (∫ ω, S2_s ω ^ 2 ∂P) + (∫ ω, S31_s ω ^ 2 ∂P) + (∫ ω, S32_s ω ^ 2 ∂P)
          ≤ 4 * ((t₂ : ℝ) - (t₁ : ℝ)) * (C2 ^ 2 + C31 ^ 2 + C32 ^ 2) *
              ∫ ω, Δ (m + 1) ω ^ 2 ∂P := by linarith [hdoob2_s, hdoob31_s, hdoob32_s]
        _ ≤ 4 * ((t₂ : ℝ) - (t₁ : ℝ)) * LΓ2_B * ∫ ω, Δ (m + 1) ω ^ 2 ∂P :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hnoise_le
                (mul_nonneg (by norm_num) (sub_nonneg.2 (NNReal.coe_le_coe.2 ht₁₂)))) hΔs_nn
    have hΔm_nn : 0 ≤ ∫ ω, Δ m ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have h12 : (∫ ω, Δ (m + 1) ω ^ 2 ∂P) ≤ 12 * (∫ ω, PastRV ω ^ 2 ∂P) :=
      step_gronwall_combine hLΓ_s hΔs_nn (hstep_small m) hm_int
    dsimp only [A_step]
    linarith [h12, hPast_int_le, hDef_int_le, hΔm_nn]
  -- Unroll the recurrence up to `N_steps`
  have hfinal := unroll_step_recurrence (ΔE := fun m ↦ ∫ ω, Δ m ω ^ 2 ∂P)
    hA_pos hCerr_pos.le hErr_nn hE0_le hrec N_steps le_rfl
  have heq_N : (fun ω ↦ Δ N_steps ω ^ 2) =
      fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖u_k t ω - u t ω‖) '' Iic T) ^ 2 := by
    funext ω
    change sSup ((fun t : ℝ≥0 ↦ ‖u_k t ω - u t ω‖) '' Iic (grid N_steps)) ^ 2 = _
    rw [hgrid_N]
  rwa [heq_N] at hfinal

end Stability

end Papers.arxiv_2610_29935
