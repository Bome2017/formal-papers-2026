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

public import Papers.arxiv_2610_29935.NormalFormDerivation
public import PaperLib.Probability.VariationalSPDE.GalerkinPicard

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 5.2 Truncated Stochastic Normal-Form Definitions and Threshold $K_*(R)$

This module defines the pathwise running-supremum truncation process `truncProc`, the global and
stopped solution predicates `IsTruncStochNFSolOn` and `IsTruncStochNFSolStopped` for the truncated
second-order stochastic normal-form equation eq. (5.17), and the explicit
$(M, T, \Phi)$-independent modulation threshold $K_*(R) \ge 1$ (`truncNFModThreshold`) together
with the Lipschitz constants on the $2 R$-ball.

## Main declarations

* `Papers.arxiv_2610_29935.truncProc`: pathwise running-supremum truncation process.
* `Papers.arxiv_2610_29935.IsTruncStochNFSolOn`: global-on-$[0, T]$ solution predicate for
  eq. (5.17).
* `Papers.arxiv_2610_29935.IsTruncStochNFSolStopped`: stopped solution predicate on $[0, \tau]$.
* `Papers.arxiv_2610_29935.truncNFModThreshold`: explicit modulation threshold $K_*(R) \ge 1$.

## Source correspondence

* Section 5.2, eq. (5.17), Lemma 5.4, and Remark 5.5 of `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace Interval

namespace Papers.arxiv_2610_29935

/-! ### Section 1: Pathwise Truncation Process and Elementary Subinterval Helpers -/

section TruncatedDefinitions

/-- Pathwise running-supremum truncation applied to a stochastic process:
`truncProc R u r ω = truncOp R (fun s ↦ u s ω) r`. -/
def truncProc {Ω : Type*} (R : ℝ) (u : ℝ≥0 → Ω → RealHSpaceZero 0)
    (r : ℝ≥0) (ω : Ω) : RealHSpaceZero 0 :=
  truncOp R (fun s ↦ u s ω) r

theorem truncProc_apply {Ω : Type*} (R : ℝ) (u : ℝ≥0 → Ω → RealHSpaceZero 0)
    (r : ℝ≥0) (ω : Ω) :
    truncProc R u r ω = truncOp R (fun s ↦ u s ω) r := rfl

theorem truncProc_stronglyAdapted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} (R : ℝ) {u : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hadapt : ∀ s ≤ T, StronglyMeasurable[ℱ s] (u s))
    (hcont : ∀ ω, ContinuousOn (fun s ↦ u s ω) (Iic T)) {t : ℝ≥0} (ht : t ≤ T) :
    StronglyMeasurable[ℱ t] (truncProc R u t) :=
  truncOp_stronglyAdapted R hadapt hcont ht

theorem truncProc_continuousOn {Ω : Type*} {R : ℝ} {T : ℝ≥0}
    {u : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hcont : ∀ ω, ContinuousOn (fun s ↦ u s ω) (Iic T)) (ω : Ω) :
    ContinuousOn (fun t ↦ truncProc R u t ω) (Iic T) :=
  truncOp_continuousOn (hcont ω)

theorem norm_truncProc_le {Ω : Type*} {R : ℝ} (hR : 0 < R) {T : ℝ≥0}
    {u : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hcont : ∀ ω, ContinuousOn (fun s ↦ u s ω) (Iic T)) {r : ℝ≥0} (hr : r ≤ T) (ω : Ω) :
    ‖truncProc R u r ω‖ ≤ 2 * R :=
  (truncOp_norm_le hR (hcont ω) hr).trans
    (mul_le_mul_of_nonneg_left (min_le_left R _) zero_le_two)

theorem norm_truncProc_sub_le {Ω : Type*} {R : ℝ} (hR : 0 < R) {T : ℝ≥0}
    {u v : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hu : ∀ ω, ContinuousOn (fun s ↦ u s ω) (Iic T))
    (hv : ∀ ω, ContinuousOn (fun s ↦ v s ω) (Iic T))
    {r : ℝ≥0} (hr : r ≤ T) (ω : Ω) :
    ‖truncProc R u r ω - truncProc R v r ω‖ ≤
      truncOpLipConst * runningSupNorm (fun s ↦ u s ω - v s ω) r :=
  truncOp_sub_norm_le hR (hu ω) (hv ω) hr

theorem truncProc_eq_of_eq_on_Iic {Ω : Type*} (R : ℝ)
    {u v : ℝ≥0 → Ω → RealHSpaceZero 0} {t : ℝ≥0} {ω : Ω}
    (huv : ∀ s ≤ t, u s ω = v s ω) :
    truncProc R u t ω = truncProc R v t ω :=
  truncOp_eq_of_eq_on_Iic R huv

/-- Difference of Bochner integrals on `[0, t']` and `[0, t₁]` (`t₁ ≤ t' ≤ t₂`) bounded by
`(t₂ - t₁) * C`. -/
theorem norm_setIntegral_Icc_sub_Icc_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t₁ t' t₂ : ℝ≥0} (ht₁ : t₁ ≤ t') (ht' : t' ≤ t₂) (ht₂ : t₂ ≤ T)
    {g : ℝ → E} (hg : ContinuousOn g (Icc (0 : ℝ) T))
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ r ∈ Icc (t₁ : ℝ) (t' : ℝ), ‖g r‖ ≤ C) :
    ‖(∫ r in Icc (0 : ℝ) t', g r) - ∫ r in Icc (0 : ℝ) t₁, g r‖ ≤
      ((t₂ : ℝ) - (t₁ : ℝ)) * C := by
  have ht₁_le_r : (t₁ : ℝ) ≤ (t' : ℝ) := NNReal.coe_le_coe.2 ht₁
  have ht'_le_T : (t' : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.2 (ht'.trans ht₂)
  have ht₁_le_T : (t₁ : ℝ) ≤ (T : ℝ) := ht₁_le_r.trans ht'_le_T
  have hint_01 : IntervalIntegrable g volume 0 (t₁ : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_nonneg t₁)).2
      (hg.mono (Icc_subset_Icc_right ht₁_le_T)).integrableOn_Icc
  have hint_1t : IntervalIntegrable g volume (t₁ : ℝ) (t' : ℝ) := by
    have hsub_1t : Icc (t₁ : ℝ) (t' : ℝ) ⊆ Icc (0 : ℝ) T :=
      fun r hr ↦ ⟨(NNReal.coe_nonneg t₁).trans hr.1, hr.2.trans ht'_le_T⟩
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁_le_r).2
      (hg.mono hsub_1t).integrableOn_Icc
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint_01 hint_1t
  have hsub_eq : (∫ r in Icc (0 : ℝ) t', g r) - (∫ r in Icc (0 : ℝ) t₁, g r) =
      ∫ r in Ioc (t₁ : ℝ) (t' : ℝ), g r := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (NNReal.coe_nonneg t'),
      ← intervalIntegral.integral_of_le (NNReal.coe_nonneg t₁),
      ← intervalIntegral.integral_of_le ht₁_le_r, ← hadj, add_sub_cancel_left]
  rw [hsub_eq]
  have hioc : IntegrableOn g (Ioc (t₁ : ℝ) (t' : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁_le_r).1 hint_1t
  calc ‖∫ r in Ioc (t₁ : ℝ) (t' : ℝ), g r‖
      ≤ ∫ r in Ioc (t₁ : ℝ) (t' : ℝ), ‖g r‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Ioc (t₁ : ℝ) (t' : ℝ), C :=
        setIntegral_mono_on hioc.norm (integrableOn_const measure_Ioc_lt_top.ne)
          measurableSet_Ioc fun r hr ↦ hbd r ⟨hr.1.le, hr.2⟩
    _ = ((t' : ℝ) - (t₁ : ℝ)) * C := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht₁_le_r]
    _ ≤ ((t₂ : ℝ) - (t₁ : ℝ)) * C :=
        mul_le_mul_of_nonneg_right
          (sub_le_sub_right (NNReal.coe_le_coe.2 ht') _) hC

/-- Global `[0, T]` square-integrable cylindrical Wiener integrals of `opGamma2`, `opGamma31`,
and `opGamma32` evaluated on `truncProc R u` exist for ANY adapted continuous process `u`. -/
theorem exists_truncNF_wiener {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (K : ℝ) (M : Option ℕ)
    {R : ℝ} (hR : 0 < R) {T : ℝ≥0}
    {Φ0 : RealHSpace 0 →L[ℝ] RealHSpace 0} (hΦ0 : Φ0.IsHilbertSchmidt)
    {u : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hadapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u t))
    (hcont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T)) :
    ∃ I2 I31 I32 : ℝ≥0 → Ω → RealHSpaceZero 0,
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ opGamma2 K M (r : ℝ) (truncProc R u r ω) Φ0) I2 ∧
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ opGamma31 K M (r : ℝ) (truncProc R u r ω) (truncProc R u r ω) Φ0) I31 ∧
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun r ω ↦ opGamma32 K M (r : ℝ) (truncProc R u r ω) (truncProc R u r ω) Φ0) I32 := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let w := truncProc R u
  have hw_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (w t) :=
    fun t ht ↦ truncProc_stronglyAdapted R hadapt hcont ht
  have hw_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ w t ω) (Iic T) :=
    truncProc_continuousOn hcont
  let τT : Ω → ℝ≥0 := fun _ ↦ T
  have hτ_le : ∀ ω, τT ω ≤ T := fun _ ↦ le_rfl
  have hτ_stop : ∀ r ≤ T, MeasurableSet[ℱ r] {ω | τT ω ≤ r} := fun r _ ↦ by
    by_cases h : T ≤ r
    · have : {ω : Ω | τT ω ≤ r} = univ := eq_univ_of_forall fun _ ↦ h
      rw [this]; exact @MeasurableSet.univ Ω (ℱ r)
    · have : {ω : Ω | τT ω ≤ r} = ∅ := eq_empty_of_forall_notMem fun _ hr ↦ h hr
      rw [this]; exact @MeasurableSet.empty Ω (ℱ r)
  have hw_sup : ∀ ω, stoppedSupNorm w τT ω ≤ 2 * R := fun ω ↦ by
    unfold stoppedSupNorm
    refine csSup_le ⟨‖w 0 ω‖, 0, (zero_le : (0 : ℝ≥0) ≤ T), rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    exact norm_truncProc_le hR hcont hr ω
  have hm_sup := measurable_stoppedSupNorm P hw_adapt hw_cont hτ_le hτ_stop
  have hw_int2 : Integrable (fun ω ↦ stoppedSupNorm w τT ω ^ 2) P :=
    (integrable_const ((2 * R) ^ 2)).mono' (hm_sup.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (stoppedSupNorm_nonneg w τT ω) (hw_sup ω) 2)
  have hw_int4 : Integrable (fun ω ↦ stoppedSupNorm w τT ω ^ 4) P :=
    (integrable_const ((2 * R) ^ 4)).mono' (hm_sup.pow_const 4).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (stoppedSupNorm_nonneg w τT ω) 4)]
        exact pow_le_pow_left₀ (stoppedSupNorm_nonneg w τT ω) (hw_sup ω) 4)
  obtain ⟨⟨I2, hI2⟩, _⟩ := exists_stopped_stochInt_opGamma2 hβ K M hΦ0 hτ_le hτ_stop
    hw_adapt hw_cont hw_int2
  obtain ⟨⟨I31, hI31⟩, _⟩ := exists_stopped_stochInt_opGamma31 hβ K M hΦ0 hτ_le hτ_stop
    hw_adapt hw_cont hw_int4
  obtain ⟨⟨I32, hI32⟩, _⟩ := exists_stopped_stochInt_opGamma32 hβ K M hΦ0 hτ_le hτ_stop
    hw_adapt hw_cont hw_int4
  exact ⟨I2, I31, I32,
    hI2.congr_integrand (fun _ hr _ ↦ by simp [w, τT, hr]),
    hI31.congr_integrand (fun _ hr _ ↦ by simp [w, τT, hr]),
    hI32.congr_integrand (fun _ hr _ ↦ by simp [w, τT, hr])⟩

/-- Right-hand side expression of the truncated stochastic normal-form equation eq. (5.17). -/
def truncNFRhs {Ω : Type*} (K : ℝ) (M : Option ℕ) (R : ℝ) (u₀ : RealHSpaceZero 0)
    (Φ0 : RealHSpace 0 →L[ℝ] RealHSpace 0)
    (Ψinter I2 I31 I32 u : ℝ≥0 → Ω → RealHSpaceZero 0) (t : ℝ≥0) (ω : Ω) : RealHSpaceZero 0 :=
  u₀ + (nfBoundary K M (t : ℝ) (truncProc R u t ω) -
      nfBoundary K M 0 (truncProc R u 0 ω)) +
    (∫ r in Icc (0 : ℝ) (t : ℝ), nfDrift K M r Φ0 (truncProc R u r.toNNReal ω)) +
    Ψinter t ω + I2 t ω + I31 t ω + I32 t ω

theorem truncNFRhs_zero {Ω : Type*} (K : ℝ) (M : Option ℕ) (R : ℝ) (u₀ : RealHSpaceZero 0)
    (Φ0 : RealHSpace 0 →L[ℝ] RealHSpace 0)
    {Ψinter I2 I31 I32 u : ℝ≥0 → Ω → RealHSpaceZero 0} {ω : Ω}
    (hΨ0 : Ψinter 0 ω = 0) (h2 : I2 0 ω = 0) (h31 : I31 0 ω = 0) (h32 : I32 0 ω = 0) :
    truncNFRhs K M R u₀ Φ0 Ψinter I2 I31 I32 u 0 ω = u₀ := by
  unfold truncNFRhs
  simp [hΨ0, h2, h31, h32]

/-- For ANY adapted continuous `u` on `[0, T]`, `truncNFRhs ... u` belongs to
$L^2(\Omega; C([0, T]; L^2_0(\mathbb{T})))$ (`HasContinuousSupMoment ℱ P T 2`). -/
theorem hasContinuousSupMoment_truncNFRhs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℝ} (hK : 1 ≤ K) (M : Option ℕ) {R : ℝ} (hR : 0 < R) {T : ℝ≥0}
    (u₀ : RealHSpaceZero 0) {Φ0 : RealHSpace 0 →L[ℝ] RealHSpace 0} (hΦ0 : Φ0.IsHilbertSchmidt)
    {Ψinter I2 I31 I32 u : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hΨ : HasContinuousSupMoment ℱ P T 2 Ψinter)
    (hI2 : HasContinuousSupMoment ℱ P T 2 I2)
    (hI31 : HasContinuousSupMoment ℱ P T 2 I31)
    (hI32 : HasContinuousSupMoment ℱ P T 2 I32)
    (hadapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u t))
    (hcont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T)) :
    HasContinuousSupMoment ℱ P T 2 (truncNFRhs K M R u₀ Φ0 Ψinter I2 I31 I32 u) := by
  let w := truncProc R u
  have hw_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (w t) :=
    fun t ht ↦ truncProc_stronglyAdapted R hadapt hcont ht
  have hw_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ w t ω) (Iic T) :=
    truncProc_continuousOn hcont
  have hu₀_sup : HasContinuousSupMoment ℱ P T 2 (fun _ _ ↦ u₀) := by
    refine ⟨fun _ _ ↦ stronglyMeasurable_const, fun _ ↦ continuousOn_const, ?_⟩
    have heq : (fun _ : Ω ↦ sSup ((fun _ : ℝ≥0 ↦ ‖u₀‖) '' Iic T)) = fun _ ↦ ‖u₀‖ := by
      funext _; rw [(nonempty_Iic (a := T)).image_const ‖u₀‖, csSup_singleton]
    rw [heq]; exact memLp_const ‖u₀‖
  let Bd : ℝ≥0 → Ω → RealHSpaceZero 0 := fun t ω ↦
    nfBoundary K M (t : ℝ) (w t ω) - nfBoundary K M 0 (w 0 ω)
  have hBd_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (Bd t) := fun t ht ↦ by
    have h1 : StronglyMeasurable[ℱ t] (fun ω ↦ nfBoundary K M (t : ℝ) (w t ω)) :=
      (continuous_nfBoundary_apply le_rfl hK M (t : ℝ)).comp_stronglyMeasurable (hw_adapt t ht)
    have h0 : StronglyMeasurable[ℱ t] (fun ω ↦ nfBoundary K M 0 (w 0 ω)) :=
      ((continuous_nfBoundary_apply le_rfl hK M 0).comp_stronglyMeasurable
        (hw_adapt 0 (zero_le : (0 : ℝ≥0) ≤ T))).mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t))
    exact h1.sub h0
  have hBd_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ Bd t ω) (Iic T) := fun ω ↦
    (continuousOn_nfBoundary_curve le_rfl hK M (hw_cont ω)).sub continuousOn_const
  let CB : ℝ := 2 * ((constB2 * (2 * R) ^ 2 + constB3 * (2 * R) ^ 3) * K ^ (-(1 / 8 : ℝ)))
  have hCB_nn : 0 ≤ CB := by
    dsimp only [CB]
    have hK0 : 0 ≤ K := by linarith
    positivity [constB2_pos, constB3_pos, Real.rpow_nonneg hK0 (-(1 / 8 : ℝ))]
  have hBd_sup : HasContinuousSupMoment ℱ P T 2 Bd := by
    refine ⟨hBd_adapt, hBd_cont, ?_⟩
    have hm := measurable_sSup_norm_image_Iic
      (fun t ht ↦ (hBd_adapt t ht).mono (ℱ.le t)) hBd_cont
    refine (memLp_const CB).mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖Bd t ω‖) '' Iic T) :=
      Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have h1 := norm_nfBoundary_le_of_ball le_rfl hK (by positivity : 0 ≤ 2 * R) M (t : ℝ)
      (norm_truncProc_le hR hcont ht ω)
    have h2 := norm_nfBoundary_le_of_ball le_rfl hK (by positivity : 0 ≤ 2 * R) M 0
      (norm_truncProc_le hR hcont (zero_le : (0 : ℝ≥0) ≤ T) ω)
    exact (norm_sub_le _ _).trans (by dsimp only [CB]; linarith)
  let Dr : ℝ≥0 → Ω → RealHSpaceZero 0 := fun t ω ↦
    ∫ r in Icc (0 : ℝ) (t : ℝ), nfDrift K M r Φ0 (w r.toNNReal ω)
  have hDr_integrand_adapt : ∀ r ≤ T,
      StronglyMeasurable[ℱ r] (fun ω ↦ nfDrift K M (r : ℝ) Φ0 (w r ω)) := fun r hr ↦
    (continuous_nfDrift_apply le_rfl hK M hΦ0 (r : ℝ)).comp_stronglyMeasurable (hw_adapt r hr)
  have hDr_integrand_cont : ∀ ω,
      ContinuousOn (fun r : ℝ≥0 ↦ nfDrift K M (r : ℝ) Φ0 (w r ω)) (Iic T) := fun ω ↦
    continuousOn_nfDrift_curve_nnreal le_rfl hK M hΦ0 (hw_cont ω)
  have hDr_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (Dr t) := fun t ht ↦ by
    have hsm := stronglyMeasurable_bochner_integral_Icc P ht
      hDr_integrand_adapt hDr_integrand_cont
    have heq : Dr t = fun ω ↦
        ∫ r in Icc (0 : ℝ) (t : ℝ), nfDrift K M (r.toNNReal : ℝ) Φ0 (w r.toNNReal ω) :=
      funext fun ω ↦ setIntegral_congr_fun measurableSet_Icc fun r hr ↦ by
        rw [Real.coe_toNNReal r hr.1]
    rwa [heq]
  have hDr_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ Dr t ω) (Iic T) := fun ω ↦
    continuousOn_bochner_integral_Icc (continuousOn_nfDrift_curve_Icc le_rfl hK M hΦ0 (hw_cont ω))
  let CD : ℝ := K * (constN11 * (2 * R) ^ 2 + constN21 * (2 * R) ^ 3) +
    (constN31 + constN32) * (2 * R) ^ 4 +
    (constQ2 + (constQ31 + constQ32) * (2 * R)) * Φ0.hilbertSchmidtNorm ^ 2
  have hCD_nn : 0 ≤ CD := by
    dsimp only [CD]
    have hK0 : 0 ≤ K := by linarith
    positivity [constN11_pos, constN21_pos, constN31_pos, constN32_pos,
      constQ2_pos, constQ31_pos, constQ32_pos]
  have hDr_sup : HasContinuousSupMoment ℱ P T 2 Dr := by
    refine ⟨hDr_adapt, hDr_cont, ?_⟩
    have hm := measurable_sSup_norm_image_Iic
      (fun t ht ↦ (hDr_adapt t ht).mono (ℱ.le t)) hDr_cont
    refine (memLp_const ((T : ℝ) * CD)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖Dr t ω‖) '' Iic T) :=
      Real.sSup_nonneg fun _ hy ↦ by rcases hy with ⟨_, _, rfl⟩; exact norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have hc_Icc : ContinuousOn (fun r : ℝ ↦ nfDrift K M r Φ0 (w r.toNNReal ω)) (Icc (0 : ℝ) t) :=
      (continuousOn_nfDrift_curve_Icc le_rfl hK M hΦ0 (hw_cont ω)).mono
        (Icc_subset_Icc_right (NNReal.coe_le_coe.2 ht))
    calc ‖Dr t ω‖
        ≤ ∫ r in Icc (0 : ℝ) (t : ℝ), ‖nfDrift K M r Φ0 (w r.toNNReal ω)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Icc (0 : ℝ) (t : ℝ), CD :=
          setIntegral_mono_on hc_Icc.integrableOn_Icc.norm
            (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc fun r hr ↦
            norm_nfDrift_le_of_ball le_rfl hK (by positivity : 0 ≤ 2 * R) M r hΦ0
              (norm_truncProc_le hR hcont ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans ht) ω)
      _ = (t : ℝ) * CD := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (NNReal.coe_nonneg t)]
          ring
      _ ≤ (T : ℝ) * CD := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 ht) hCD_nn
  exact (((((hu₀_sup.add hBd_sup).add hDr_sup).add hΨ).add hI2).add hI31).add hI32

/-- **Global-on-$[0, T]$ solution predicate for the truncated stochastic normal-form equation
eq. (5.17)**. -/
def IsTruncStochNFSolOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (β : ℤ → ℝ≥0 → Ω → ℝ)
    (K : ℝ) (M : Option ℕ) (R : ℝ) (T : ℝ≥0)
    (u₀ : RealHSpaceZero 0) (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0)
    (Ψinter u : ℝ≥0 → Ω → RealHSpaceZero 0) : Prop :=
  let Φ0 : RealHSpace 0 →L[ℝ] RealHSpace 0 := (zeroMeanInclusion 0).comp Φ
  ∃ I2 I31 I32 : ℝ≥0 → Ω → RealHSpaceZero 0,
    IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ opGamma2 K M (r : ℝ) (truncProc R u r ω) Φ0) I2 ∧
    IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ opGamma31 K M (r : ℝ) (truncProc R u r ω) (truncProc R u r ω) Φ0) I31 ∧
    IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ opGamma32 K M (r : ℝ) (truncProc R u r ω) (truncProc R u r ω) Φ0) I32 ∧
    (∀ᵐ ω ∂P, ∀ t ≤ T,
      u t ω = truncNFRhs K M R u₀ Φ0 Ψinter I2 I31 I32 u t ω)

/-- **Stopped solution predicate on $[0, \tau]$ (`\tau \le T`) for the truncated stochastic
normal-form equation eq. (5.17) (`\label{R2}`, Remark 5.5 `\label{REM:uniq2}`)**. -/
def IsTruncStochNFSolStopped {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (β : ℤ → ℝ≥0 → Ω → ℝ)
    (K : ℝ) (M : Option ℕ) (R : ℝ) (T : ℝ≥0) (τ : Ω → ℝ≥0)
    (u₀ : RealHSpaceZero 0) (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0)
    (Ψinter u : ℝ≥0 → Ω → RealHSpaceZero 0) : Prop :=
  let Φ0 : RealHSpace 0 →L[ℝ] RealHSpace 0 := (zeroMeanInclusion 0).comp Φ
  ∃ I2 I31 I32 : ℝ≥0 → Ω → RealHSpaceZero 0,
    IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ if r ≤ τ ω then opGamma2 K M (r : ℝ) (truncProc R u r ω) Φ0 else 0) I2 ∧
    IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ if r ≤ τ ω then
        opGamma31 K M (r : ℝ) (truncProc R u r ω) (truncProc R u r ω) Φ0 else 0) I31 ∧
    IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun r ω ↦ if r ≤ τ ω then
        opGamma32 K M (r : ℝ) (truncProc R u r ω) (truncProc R u r ω) Φ0 else 0) I32 ∧
    (∀ᵐ ω ∂P, ∀ t ≤ T,
      u (min t (τ ω)) ω =
        u₀ + (nfBoundary K M ((min t (τ ω) : ℝ≥0) : ℝ) (truncProc R u (min t (τ ω)) ω) -
            nfBoundary K M 0 (truncProc R u 0 ω)) +
          (∫ r in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
            nfDrift K M r Φ0 (truncProc R u r.toNNReal ω)) +
          Ψinter (min t (τ ω)) ω + I2 t ω + I31 t ω + I32 t ω)

/-- Any global-on-$[0, T]$ solution `IsTruncStochNFSolOn` restricts to a stopped solution
`IsTruncStochNFSolStopped` at any bounded `ℱ`-stopping time `τ ≤ T`. -/
theorem IsTruncStochNFSolOn.toStopped {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {K : ℝ} {M : Option ℕ} {R : ℝ} {T : ℝ≥0}
    {u₀ : RealHSpaceZero 0} {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0}
    {Ψinter u : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hsol : IsTruncStochNFSolOn ℱ P β K M R T u₀ Φ Ψinter u)
    {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T)
    (hτ_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) :
    IsTruncStochNFSolStopped ℱ P β K M R T τ u₀ Φ Ψinter u := by
  obtain ⟨I2, I31, I32, hI2, hI31, hI32, heq⟩ := hsol
  refine ⟨fun t ω ↦ I2 (min t (τ ω)) ω,
    fun t ω ↦ I31 (min t (τ ω)) ω,
    fun t ω ↦ I32 (min t (τ ω)) ω,
    hI2.stopped hβ hτ_le hτ_stop,
    hI31.stopped hβ hτ_le hτ_stop,
    hI32.stopped hβ hτ_le hτ_stop, ?_⟩
  filter_upwards [heq] with ω hω t _
  exact hω (min t (τ ω)) ((min_le_right t (τ ω)).trans (hτ_le ω))

/-- Any stopped stochastic normal-form solution `IsStoppedStochNFOn` whose norm on `[0, τ ω]` is
bounded by `R > 0` (with `‖u₀‖ ≤ R` and `v 0 = u₀` a.s.) satisfies `IsTruncStochNFSolStopped`. -/
theorem IsStoppedStochNFOn.toTruncStopped {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    {K : ℝ} {M : Option ℕ} {R : ℝ} (hR : 0 < R) {T : ℝ≥0} {τ : Ω → ℝ≥0}
    {u₀ : RealHSpaceZero 0} (hu₀ : ‖u₀‖ ≤ R)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0}
    {Ψinter v : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hv0 : ∀ᵐ ω ∂P, v 0 ω = u₀)
    (hv_bd : ∀ ω, ∀ s ≤ τ ω, ‖v s ω‖ ≤ R)
    (hnf : IsStoppedStochNFOn ℱ P β K M T τ u₀ Φ Ψinter v) :
    IsTruncStochNFSolStopped ℱ P β K M R T τ u₀ Φ Ψinter v := by
  have htr_eq : ∀ ω, ∀ r ≤ τ ω, truncProc R v r ω = v r ω := fun ω r hr ↦
    truncOp_eq_self_of_le hR (runningSupNorm_le_of_le hR.le fun s hs ↦ hv_bd ω s (hs.trans hr))
  obtain ⟨I2, I31, I32, hI2, hI31, hI32, heq⟩ := hnf
  refine ⟨I2, I31, I32,
    hI2.congr_integrand (fun r _ ω ↦ by
      split_ifs with h
      · rw [htr_eq ω r h]
      · rfl),
    hI31.congr_integrand (fun r _ ω ↦ by
      split_ifs with h
      · rw [htr_eq ω r h]
      · rfl),
    hI32.congr_integrand (fun r _ ω ↦ by
      split_ifs with h
      · rw [htr_eq ω r h]
      · rfl), ?_⟩
  have _ := hu₀
  filter_upwards [heq, hv0] with ω hω hv0ω t ht
  have h0_tr : truncProc R v 0 ω = u₀ :=
    (htr_eq ω 0 (zero_le : (0 : ℝ≥0) ≤ τ ω)).trans hv0ω
  have hm_tr : truncProc R v (min t (τ ω)) ω = v (min t (τ ω)) ω :=
    htr_eq ω (min t (τ ω)) (min_le_right t (τ ω))
  have hint_tr : (∫ r in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
        nfDrift K M r ((zeroMeanInclusion 0).comp Φ) (truncProc R v r.toNNReal ω)) =
      ∫ r in Icc (0 : ℝ) ((min t (τ ω) : ℝ≥0) : ℝ),
        nfDrift K M r ((zeroMeanInclusion 0).comp Φ) (v r.toNNReal ω) :=
    setIntegral_congr_fun measurableSet_Icc fun r hr ↦ by
      rw [htr_eq ω r.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans (min_le_right t (τ ω)))]
  rw [h0_tr, hm_tr, hint_tr]
  exact hω t ht

end TruncatedDefinitions

/-! ### Section 2: Modulation Threshold $K_*(R)$ and Subinterval Contraction Constants -/

section ModulationThreshold

/-- Boundary Lipschitz prefactor on the $2 R$-ball for `truncProc R`. -/
def truncNFBoundaryLip (R : ℝ) : ℝ :=
  (4 * constB2 * max R 0 + 12 * constB3 * (max R 0) ^ 2) * truncOpLipConst

theorem truncNFBoundaryLip_nonneg (R : ℝ) : 0 ≤ truncNFBoundaryLip R := by
  unfold truncNFBoundaryLip
  positivity [constB2_pos, constB3_pos, truncOpLipConst_pos]

/-- Explicit $(M, T, \Phi)$-independent modulation threshold $K_*(R) \ge 1$ for Lemma 5.4,
chosen so `truncNFBoundaryLip R * K ^ (-1/8) ≤ 1/10` for $K \ge K_*(R)$. -/
def truncNFModThreshold (R : ℝ) : ℝ :=
  max 1 ((10 * truncNFBoundaryLip R + 1) ^ (8 : ℕ))

theorem one_le_truncNFModThreshold (R : ℝ) : 1 ≤ truncNFModThreshold R :=
  le_max_left 1 _

theorem truncNFModThreshold_mono {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    truncNFModThreshold R₁ ≤ truncNFModThreshold R₂ := by
  unfold truncNFModThreshold
  refine max_le_max le_rfl (pow_le_pow_left₀ (by positivity [truncNFBoundaryLip_nonneg R₁]) ?_ 8)
  have hm : max R₁ 0 ≤ max R₂ 0 := max_le_max h le_rfl
  have hm2 : (max R₁ 0) ^ 2 ≤ (max R₂ 0) ^ 2 := pow_le_pow_left₀ (le_max_right R₁ 0) hm 2
  have hlip : truncNFBoundaryLip R₁ ≤ truncNFBoundaryLip R₂ := by
    unfold truncNFBoundaryLip
    exact mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity [constB2_pos]))
        (mul_le_mul_of_nonneg_left hm2 (by positivity [constB3_pos])))
      truncOpLipConst_pos.le
  linarith

theorem truncNFBoundaryLip_mul_rpow_le {R K : ℝ} (hK : truncNFModThreshold R ≤ K) :
    truncNFBoundaryLip R * K ^ (-(1 / 8 : ℝ)) ≤ 1 / 10 := by
  let A : ℝ := 10 * truncNFBoundaryLip R + 1
  have hA1 : 1 ≤ A := by dsimp [A]; linarith [truncNFBoundaryLip_nonneg R]
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  have hA8_le : A ^ (8 : ℕ) ≤ K := (le_max_right 1 (A ^ (8 : ℕ))).trans hK
  have hK_nn : 0 ≤ K := (zero_le_one.trans (one_le_truncNFModThreshold R)).trans hK
  have hA_le_K8 : A ≤ K ^ (1 / 8 : ℝ) := by
    have h1 : (A ^ (8 : ℝ)) ^ (1 / 8 : ℝ) ≤ K ^ (1 / 8 : ℝ) := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast A 8]
      exact Real.rpow_le_rpow (by positivity) hA8_le (by norm_num)
    have h2 : (A ^ (8 : ℝ)) ^ (1 / 8 : ℝ) = A := by
      rw [← Real.rpow_mul hA_pos.le, show (8 : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one]
    rwa [h2] at h1
  have hK_pow_le : K ^ (-(1 / 8 : ℝ)) ≤ A⁻¹ := by
    rw [Real.rpow_neg hK_nn]
    exact inv_anti₀ hA_pos hA_le_K8
  calc truncNFBoundaryLip R * K ^ (-(1 / 8 : ℝ))
      ≤ truncNFBoundaryLip R * A⁻¹ :=
        mul_le_mul_of_nonneg_left hK_pow_le (truncNFBoundaryLip_nonneg R)
    _ = truncNFBoundaryLip R / A := div_eq_mul_inv _ _ |>.symm
    _ ≤ 1 / 10 := (div_le_iff₀ hA_pos).2 (by dsimp [A]; linarith)

/-- Drift Lipschitz constant on the $2 R$-ball for `truncProc R`. -/
def truncNFDriftLip (R K : ℝ) (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0) : ℝ :=
  (max K 1 * (4 * constN11 * max R 0 + 12 * constN21 * (max R 0) ^ 2) +
    32 * (constN31 + constN32) * (max R 0) ^ 3 +
    (constQ31 + constQ32) * Φ.hilbertSchmidtNorm ^ 2) * truncOpLipConst

theorem truncNFDriftLip_nonneg (R K : ℝ) (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0) :
    0 ≤ truncNFDriftLip R K Φ := by
  unfold truncNFDriftLip
  have hK1 : 0 ≤ max K 1 := zero_le_one.trans (le_max_right K 1)
  positivity [constN11_pos, constN21_pos, constN31_pos, constN32_pos,
    constQ31_pos, constQ32_pos, truncOpLipConst_pos]

/-- Sum of squared Hilbert–Schmidt Lipschitz constants of `opGamma2`, `opGamma31`, and `opGamma32`
on the $2 R$-ball for `truncProc R`. -/
def truncNFNoiseLipSq (R : ℝ) (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0) : ℝ :=
  ((constGamma2 * truncOpLipConst) ^ 2 +
    (4 * constGamma31 * max R 0 * truncOpLipConst) ^ 2 +
    (4 * constGamma32 * max R 0 * truncOpLipConst) ^ 2) * Φ.hilbertSchmidtNorm ^ 2

theorem truncNFNoiseLipSq_nonneg (R : ℝ) (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0) :
    0 ≤ truncNFNoiseLipSq R Φ := by
  unfold truncNFNoiseLipSq; positivity

/-- Pointwise boundary difference bound on `truncProc R` for $K \ge K_*(R)$. -/
theorem norm_nfBoundary_truncProc_sub_le {Ω : Type*} {R K : ℝ} (hR : 0 < R)
    (hK : truncNFModThreshold R ≤ K) (M : Option ℕ) {T r : ℝ≥0} (hr : r ≤ T)
    {u v : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hu : ∀ ω, ContinuousOn (fun s ↦ u s ω) (Iic T))
    (hv : ∀ ω, ContinuousOn (fun s ↦ v s ω) (Iic T)) (ω : Ω) :
    ‖nfBoundary K M (r : ℝ) (truncProc R u r ω) -
        nfBoundary K M (r : ℝ) (truncProc R v r ω)‖ ≤
      (1 / 10 : ℝ) * runningSupNorm (fun s ↦ u s ω - v s ω) r := by
  have hK1 : 1 ≤ K := (one_le_truncNFModThreshold R).trans hK
  have h1 := norm_nfBoundary_sub_le_of_ball le_rfl hK1 (by positivity : 0 ≤ 2 * R) M (r : ℝ)
    (norm_truncProc_le hR hu hr ω) (norm_truncProc_le hR hv hr ω)
  have h2 := norm_truncProc_sub_le hR hu hv hr ω
  have hRmax : max R 0 = R := max_eq_left hR.le
  have hK0 : 0 ≤ K := by linarith
  have hpre : 0 ≤ (2 * constB2 * (2 * R) + 3 * constB3 * (2 * R) ^ 2) * K ^ (-(1 / 8 : ℝ)) := by
    positivity [constB2_pos, constB3_pos, Real.rpow_nonneg hK0 (-(1 / 8 : ℝ))]
  calc ‖nfBoundary K M (r : ℝ) (truncProc R u r ω) -
          nfBoundary K M (r : ℝ) (truncProc R v r ω)‖
      ≤ ((2 * constB2 * (2 * R) + 3 * constB3 * (2 * R) ^ 2) * K ^ (-(1 / 8 : ℝ))) *
          (truncOpLipConst * runningSupNorm (fun s ↦ u s ω - v s ω) r) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hpre)
    _ = (truncNFBoundaryLip R * K ^ (-(1 / 8 : ℝ))) *
          runningSupNorm (fun s ↦ u s ω - v s ω) r := by
        unfold truncNFBoundaryLip; rw [hRmax]; ring
    _ ≤ (1 / 10 : ℝ) * runningSupNorm (fun s ↦ u s ω - v s ω) r :=
        mul_le_mul_of_nonneg_right (truncNFBoundaryLip_mul_rpow_le hK)
          (runningSupNorm_nonneg _ r)

/-- Pointwise drift difference bound on `truncProc R` for $K \ge 1$. -/
theorem norm_nfDrift_truncProc_sub_le {Ω : Type*} {R K : ℝ} (hR : 0 < R)
    (hK : 1 ≤ K) (M : Option ℕ) {T r : ℝ≥0} (hr : r ≤ T)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    {u v : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hu : ∀ ω, ContinuousOn (fun s ↦ u s ω) (Iic T))
    (hv : ∀ ω, ContinuousOn (fun s ↦ v s ω) (Iic T)) (ω : Ω) :
    ‖nfDrift K M (r : ℝ) ((zeroMeanInclusion 0).comp Φ) (truncProc R u r ω) -
        nfDrift K M (r : ℝ) ((zeroMeanInclusion 0).comp Φ) (truncProc R v r ω)‖ ≤
      truncNFDriftLip R K Φ * runningSupNorm (fun s ↦ u s ω - v s ω) r := by
  let Φ0 := (zeroMeanInclusion 0).comp Φ
  have hΦ0 : Φ0.IsHilbertSchmidt := (isHilbertSchmidt_zeroMeanInclusion_comp_iff Φ).2 hΦ
  have hhs_eq : Φ0.hilbertSchmidtNorm = Φ.hilbertSchmidtNorm :=
    hilbertSchmidtNorm_zeroMeanInclusion_comp Φ
  have h1 := norm_nfDrift_sub_le_of_ball le_rfl hK (by positivity : 0 ≤ 2 * R) M (r : ℝ) hΦ0
    (norm_truncProc_le hR hu hr ω) (norm_truncProc_le hR hv hr ω)
  have h2 := norm_truncProc_sub_le hR hu hv hr ω
  have hRmax : max R 0 = R := max_eq_left hR.le
  have hKmax : max K 1 = K := max_eq_left hK
  have hpre : 0 ≤ K * (2 * constN11 * (2 * R) + 3 * constN21 * (2 * R) ^ 2) +
      4 * (constN31 + constN32) * (2 * R) ^ 3 +
      (constQ31 + constQ32) * Φ0.hilbertSchmidtNorm ^ 2 := by
    have hK0 : 0 ≤ K := by linarith
    positivity [constN11_pos, constN21_pos, constN31_pos, constN32_pos,
      constQ31_pos, constQ32_pos]
  calc ‖nfDrift K M (r : ℝ) Φ0 (truncProc R u r ω) -
          nfDrift K M (r : ℝ) Φ0 (truncProc R v r ω)‖
      ≤ (K * (2 * constN11 * (2 * R) + 3 * constN21 * (2 * R) ^ 2) +
          4 * (constN31 + constN32) * (2 * R) ^ 3 +
          (constQ31 + constQ32) * Φ0.hilbertSchmidtNorm ^ 2) *
          (truncOpLipConst * runningSupNorm (fun s ↦ u s ω - v s ω) r) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hpre)
    _ = truncNFDriftLip R K Φ * runningSupNorm (fun s ↦ u s ω - v s ω) r := by
        unfold truncNFDriftLip; rw [hRmax, hKmax, hhs_eq]; ring

/-- Pointwise Hilbert–Schmidt difference bounds for `opGamma2`, `opGamma31`, and `opGamma32` on
`truncProc R`. -/
theorem hilbertSchmidtNorm_opGamma_truncProc_sub_le {Ω : Type*} {R : ℝ} (hR : 0 < R)
    (K : ℝ) (M : Option ℕ) {T r : ℝ≥0} (hr : r ≤ T)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0} (hΦ : Φ.IsHilbertSchmidt)
    {u v : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hu : ∀ ω, ContinuousOn (fun s ↦ u s ω) (Iic T))
    (hv : ∀ ω, ContinuousOn (fun s ↦ v s ω) (Iic T)) (ω : Ω) :
    let Φ0 := (zeroMeanInclusion 0).comp Φ
    let δ := runningSupNorm (fun s ↦ u s ω - v s ω) r
    (opGamma2 K M (r : ℝ) (truncProc R u r ω) Φ0 -
        opGamma2 K M (r : ℝ) (truncProc R v r ω) Φ0).hilbertSchmidtNorm ≤
      (constGamma2 * truncOpLipConst * Φ.hilbertSchmidtNorm) * δ ∧
    (opGamma31 K M (r : ℝ) (truncProc R u r ω) (truncProc R u r ω) Φ0 -
        opGamma31 K M (r : ℝ) (truncProc R v r ω) (truncProc R v r ω) Φ0).hilbertSchmidtNorm ≤
      (4 * constGamma31 * max R 0 * truncOpLipConst * Φ.hilbertSchmidtNorm) * δ ∧
    (opGamma32 K M (r : ℝ) (truncProc R u r ω) (truncProc R u r ω) Φ0 -
        opGamma32 K M (r : ℝ) (truncProc R v r ω) (truncProc R v r ω) Φ0).hilbertSchmidtNorm ≤
      (4 * constGamma32 * max R 0 * truncOpLipConst * Φ.hilbertSchmidtNorm) * δ := by
  let Φ0 := (zeroMeanInclusion 0).comp Φ
  have hΦ0 : Φ0.IsHilbertSchmidt := (isHilbertSchmidt_zeroMeanInclusion_comp_iff Φ).2 hΦ
  have hhs_eq : Φ0.hilbertSchmidtNorm = Φ.hilbertSchmidtNorm :=
    hilbertSchmidtNorm_zeroMeanInclusion_comp Φ
  have hRmax : max R 0 = R := max_eq_left hR.le
  have htr := norm_truncProc_sub_le hR hu hv hr ω
  have hsum : ‖truncProc R u r ω‖ + ‖truncProc R v r ω‖ ≤ 4 * R := by
    linarith [norm_truncProc_le hR hu hr ω, norm_truncProc_le hR hv hr ω]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hilbertSchmidtNorm_opGamma2_sub_u_le K M (r : ℝ)
      (truncProc R u r ω) (truncProc R v r ω) hΦ0
    have hc : 0 ≤ constGamma2 * Φ0.hilbertSchmidtNorm :=
      mul_nonneg constGamma2_pos.le (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ0)
    exact (h1.trans (mul_le_mul_of_nonneg_left htr hc)).trans_eq (by rw [hhs_eq]; ring)
  · have h1 := hilbertSchmidtNorm_opGamma31_diag_sub_le K M (r : ℝ)
      (truncProc R u r ω) (truncProc R v r ω) hΦ0
    have hc : 0 ≤ constGamma31 * Φ0.hilbertSchmidtNorm :=
      mul_nonneg constGamma31_pos.le (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ0)
    have h2 : constGamma31 * Φ0.hilbertSchmidtNorm *
        (‖truncProc R u r ω‖ + ‖truncProc R v r ω‖) *
        ‖truncProc R u r ω - truncProc R v r ω‖ ≤
        constGamma31 * Φ0.hilbertSchmidtNorm * (4 * R) *
          (truncOpLipConst * runningSupNorm (fun s ↦ u s ω - v s ω) r) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsum hc) htr (norm_nonneg _)
        (mul_nonneg hc (by positivity))
    exact (h1.trans h2).trans_eq (by rw [hhs_eq, hRmax]; ring)
  · have h1 := hilbertSchmidtNorm_opGamma32_diag_sub_le K M (r : ℝ)
      (truncProc R u r ω) (truncProc R v r ω) hΦ0
    have hc : 0 ≤ constGamma32 * Φ0.hilbertSchmidtNorm :=
      mul_nonneg constGamma32_pos.le (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ0)
    have h2 : constGamma32 * Φ0.hilbertSchmidtNorm *
        (‖truncProc R u r ω‖ + ‖truncProc R v r ω‖) *
        ‖truncProc R u r ω - truncProc R v r ω‖ ≤
        constGamma32 * Φ0.hilbertSchmidtNorm * (4 * R) *
          (truncOpLipConst * runningSupNorm (fun s ↦ u s ω - v s ω) r) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsum hc) htr (norm_nonneg _)
        (mul_nonneg hc (by positivity))
    exact (h1.trans h2).trans_eq (by rw [hhs_eq, hRmax]; ring)

end ModulationThreshold

end Papers.arxiv_2610_29935
