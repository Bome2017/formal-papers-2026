/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongrong Chen, Guokuan Shao, Jujie Wu, Wei
   Xia, "Energy asymptotics of holomorphic functions with application to Calderón-Zygmund theory in
   $\mathbb{C}$", arXiv:2609.02601, https://arxiv.org/abs/2609.02601. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2609_02601.Basic
public import Papers.arxiv_2609_02601.DifferentialIdentities
public import Papers.arxiv_2609_02601.LogLogSobolev
public import TauCeti.Analysis.Complex.Wirtinger.Weak
public import TauCeti.Analysis.Sobolev.Local.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Papers.arxiv_2609_02601.AnnulusGreen
import Papers.arxiv_2609_02601.Removability
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Wirtinger.Basic

/-!
# First-order Sobolev regularity and weak Laplacian of `(log(-log|f|²))⁻¹` (Theorem 1.5(1)–(3))

Formalization of continuity, `L^∞`, first-order Sobolev regularity (`W^{1,2}_{loc}` and
non-membership in `W^{1,p}_{loc}` for `p > 2`), `L¹_{loc}` integrability of `g_v = Δ v`, and the
distributional identity `Δ v = g_v` for the reciprocal profile `v = (log(-log|f|²))⁻¹` in
**Theorem 1.5** of `arXiv:2609.02601`.

## Main declarations

* `Papers.arxiv_2609_02601.recipLogLogV_continuousOn`: continuity of `v` across `Z(f)`.
* `Papers.arxiv_2609_02601.recipLogLogV_memLp_top` and `recipLogLogV_memLpLoc_top`: `v ∈ L^∞(Ω)`.
* `Papers.arxiv_2609_02601.recipLogLogVDeriv_memLpLoc_two`: `∂_z v ∈ L²_{loc}(Ω)`.
* `Papers.arxiv_2609_02601.hasWeakConjWirtingerDerivOn_recipLogLogV` and
  `Papers.arxiv_2609_02601.hasWeakFDerivOn_recipLogLogV`: weak derivatives of `v`.
* `Papers.arxiv_2609_02601.recipLogLogV_memWkpLoc_two`: **Theorem 1.5(1)** (`v ∈ W^{1,2}_{loc}`).
* `Papers.arxiv_2609_02601.recipLogLogV_not_memWkpLoc_gt_two`: **Theorem 1.5(1)** failure of
  `W^{1,p}_{loc}` near `Z(f)` for `p > 2`.
* `Papers.arxiv_2609_02601.recipLogLogG_memLpLoc_one`: **Theorem 1.5(2)** (`g_v ∈ L¹_{loc}`).
* `Papers.arxiv_2609_02601.recipLogLogV_hasWeakLaplacianOn`: **Theorem 1.5(3)** (`Δ v = g_v`).
-/

public noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Laplacian Topology

namespace Papers.arxiv_2609_02601

section Helpers

private def wirtingerOfRealFDerivCLM : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ :=
  (2 : ℝ)⁻¹ • (Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)) -
    (I • Complex.ofRealCLM).comp (ContinuousLinearMap.apply ℝ ℝ (I : ℂ)))

private lemma wirtingerOfRealFDerivCLM_realFDerivOfWirtinger (w : ℂ) :
    wirtingerOfRealFDerivCLM (realFDerivOfWirtingerCLM w) = w := by
  apply Complex.ext
  · simp [wirtingerOfRealFDerivCLM, realFDerivOfWirtingerCLM_apply, two_smul]
    ring
  · simp [wirtingerOfRealFDerivCLM, realFDerivOfWirtingerCLM_apply, two_smul]
    ring

private lemma one_lt_exp_one : (1 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (one_ne_zero)]

private lemma exists_isolated_zero_ball {f : ℂ → ℂ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hf : DifferentiableOn ℂ f Ω) (hf_nz : ∃ z ∈ Ω, f z ≠ 0)
    {z : ℂ} (hzΩ : z ∈ Ω) :
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall z R ⊆ Ω ∧ ∀ w ∈ Metric.ball z R, f w = 0 → w = z := by
  obtain ⟨r_cmp, hr_cmp, hcb_Ω⟩ := Metric.mem_nhds_iff.mp (hΩo.mem_nhds hzΩ)
  let r₁ := r_cmp / 2
  have hr₁ : 0 < r₁ := half_pos hr_cmp
  have hcb₁ : Metric.closedBall z r₁ ⊆ Ω := fun w hw ↦
    hcb_Ω (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt (half_lt_self hr_cmp)))
  obtain ⟨hfin, _⟩ := finite_zeros_of_isCompact hΩo hΩc hf hf_nz
    (isCompact_closedBall z r₁) hcb₁
  classical
  let S : Finset ℂ := hfin.toFinset.erase z
  let R : ℝ := if hS : S.Nonempty then min r₁ ((S.inf' hS fun w ↦ dist w z) / 2) else r₁
  have hR_pos : 0 < R := by
    dsimp only [R]; split_ifs with hS
    · refine lt_min hr₁ (half_pos ?_)
      rw [Finset.lt_inf'_iff]; intro w hw
      exact dist_pos.mpr (Finset.mem_erase.mp hw).1
    · exact hr₁
  have hR_le : R ≤ r₁ := by
    dsimp only [R]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  refine ⟨R, hR_pos, (Metric.closedBall_subset_closedBall hR_le).trans hcb₁, fun w hw hfw ↦ ?_⟩
  by_contra hne
  have hw1 : w ∈ Metric.closedBall z r₁ :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball hR_le hw)
  have hwS : w ∈ S := Finset.mem_erase.mpr ⟨hne, hfin.mem_toFinset.mpr ⟨hw1, hfw⟩⟩
  have hS_ne : S.Nonempty := ⟨w, hwS⟩
  have hdist : dist w z < R := Metric.mem_ball.mp hw
  have hR_le_half : R ≤ (S.inf' hS_ne fun y ↦ dist y z) / 2 := by
    dsimp only [R]; simp only [hS_ne, ↓reduceDIte]; exact min_le_right _ _
  have hinf_le : S.inf' hS_ne (fun y ↦ dist y z) ≤ dist w z :=
    Finset.inf'_le (fun y ↦ dist y z) hwS
  linarith [dist_pos.mpr hne]

end Helpers

section ContinuityAndBounds

/-- **Theorem 1.5(1) continuity**: extending `v(z) = (log(-log|f(z)|²))⁻¹` by `0` on `Z(f)` yields
a continuous function on `Ω`. -/
theorem recipLogLogV_continuousOn {f : ℂ → ℂ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) (hbd : ∀ z ∈ Ω, ‖f z‖ < 1 / 10) :
    ContinuousOn (recipLogLogV f) Ω := by
  have hfan := hf.analyticOnNhd hΩo
  intro z hzΩ
  by_cases hfz : f z = 0
  · refine ContinuousAt.continuousWithinAt ?_
    rw [Metric.continuousAt_iff, recipLogLogV_of_eq_zero hfz]
    intro ε hε
    let δ : ℝ := Real.exp (-(Real.exp ε⁻¹ / 2))
    have hδ_pos : 0 < δ := Real.exp_pos _
    have hfc : ContinuousAt f z := (hfan z hzΩ).continuousAt
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hfc δ hδ_pos
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhds_iff.mp (hΩo.mem_nhds hzΩ)
    refine ⟨min ρ r₁, lt_min hρ_pos hr₁_pos, fun y hy ↦ ?_⟩
    have hyΩ : y ∈ Ω := hr₁ (lt_of_lt_of_le hy (min_le_right ρ r₁))
    have hfy_lt : ‖f y‖ < δ := by
      simpa [dist_eq_norm, hfz] using hρ (lt_of_lt_of_le hy (min_le_left ρ r₁))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (recipLogLogV_nonneg (hbd y hyΩ))]
    by_cases hfy0 : f y = 0
    · simpa [hfy0] using hε
    · have hfn_pos : 0 < ‖f y‖ := norm_pos_iff.mpr hfy0
      have hsq_lt : ‖f y‖ ^ 2 < Real.exp (-Real.exp ε⁻¹) := by
        have h1 : ‖f y‖ ^ 2 < δ ^ 2 := by nlinarith
        have hδ2 : δ ^ 2 = Real.exp (-Real.exp ε⁻¹) := by
          dsimp only [δ]
          rw [sq, ← Real.exp_add]
          ring_nf
        exact hδ2 ▸ h1
      have hlog_lt : Real.log (‖f y‖ ^ 2) < -Real.exp ε⁻¹ :=
        (Real.log_lt_iff_lt_exp (sq_pos_of_pos hfn_pos)).mpr hsq_lt
      have hneg_gt : Real.exp ε⁻¹ < -Real.log (‖f y‖ ^ 2) := by linarith
      have hu_gt : ε⁻¹ < logLogU f y := by
        rw [logLogU_def, Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos ε⁻¹])]
        exact hneg_gt
      rw [recipLogLogV_of_ne_zero hfy0]
      exact inv_lt_of_inv_lt₀ hε hu_gt
  · exact ((recipLogLogV_contDiffAt_of_ne_zero (hfan z hzΩ) hfz
      (hbd z hzΩ) (n := 1)).continuousAt).continuousWithinAt

/-- **Theorem 1.5(1) boundedness**: `v ∈ L^∞(Ω)` on `Ω`. -/
theorem recipLogLogV_memLp_top {f : ℂ → ℂ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) (hbd : ∀ z ∈ Ω, ‖f z‖ < 1 / 10) :
    MemLp (recipLogLogV f) ⊤ (volume.restrict Ω) := by
  have haes : AEStronglyMeasurable (recipLogLogV f) (volume.restrict Ω) :=
    (recipLogLogV_continuousOn hΩo hf hbd).aestronglyMeasurable hΩo.measurableSet
  refine memLp_top_of_bound haes (Real.log (Real.log 100))⁻¹ ?_
  rw [ae_restrict_iff' hΩo.measurableSet]
  refine Eventually.of_forall fun z hz ↦ ?_
  rw [Real.norm_of_nonneg (recipLogLogV_nonneg (hbd z hz))]
  exact recipLogLogV_le (hbd z hz)

/-- **Theorem 1.5(1) local boundedness**: `v ∈ L^∞_{loc}(Ω)`. -/
theorem recipLogLogV_memLpLoc_top {f : ℂ → ℂ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) (hbd : ∀ z ∈ Ω, ‖f z‖ < 1 / 10) :
    TauCeti.MemLpLoc ⊤ Ω (recipLogLogV f) :=
  (recipLogLogV_continuousOn hΩo hf hbd).memLpLoc

end ContinuityAndBounds

section FirstOrderSobolev

/-- `∂_z v = -(∂_z u) · v²` belongs to `L²_{loc}(Ω)`. -/
theorem recipLogLogVDeriv_memLpLoc_two {f : ℂ → ℂ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hf : DifferentiableOn ℂ f Ω) (hf_nz : ∃ z ∈ Ω, f z ≠ 0)
    (hbd : ∀ z ∈ Ω, ‖f z‖ < 1 / 10) :
    TauCeti.MemLpLoc 2 Ω (recipLogLogVDeriv f) := by
  have hdu := logLogUDeriv_memLpLoc_two hΩo hΩc hf hf_nz hbd
  have hv_cont := recipLogLogV_continuousOn hΩo hf hbd
  have hsmul := hdu.continuousOn_smul ((hv_cont.pow 2).neg)
  refine hsmul.congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [Pi.neg_apply, Pi.pow_apply]
  rw [recipLogLogVDeriv_eq, neg_smul, Complex.real_smul]
  push_cast
  ring

/-- Distributional `∂_z̄ v = star (∂_z v)` on `Ω` for `v = (log(-log|f|²))⁻¹`, proved via
Lemma 3.1 across each isolated zero. -/
theorem hasWeakConjWirtingerDerivOn_recipLogLogV {f : ℂ → ℂ} {Ω : Opens ℂ}
    (hΩc : IsPreconnected (Ω : Set ℂ)) (hf : DifferentiableOn ℂ f Ω)
    (hf_nz : ∃ z ∈ (Ω : Set ℂ), f z ≠ 0) (hbd : ∀ z ∈ (Ω : Set ℂ), ‖f z‖ < 1 / 10) :
    TauCeti.HasWeakConjWirtingerDerivOn volume Ω
      (fun z ↦ (recipLogLogV f z : ℂ)) (fun z ↦ star (recipLogLogVDeriv f z)) := by
  rw [hasWeakConjWirtingerDerivOn_iff_locally]
  intro z hzΩ
  have hfan := hf.analyticOnNhd Ω.isOpen
  by_cases hfz : f z ≠ 0
  · obtain ⟨r, hr, hbr⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (Ω.isOpen.mem_nhds hzΩ)
      ((hf.continuousOn.continuousAt (Ω.isOpen.mem_nhds hzΩ)).eventually_ne hfz))
    let V : Opens ℂ := ⟨Metric.ball z r, Metric.isOpen_ball⟩
    refine ⟨V, Metric.mem_ball_self hr, ?_⟩
    have hv_cd : ContDiffOn ℝ 1 (fun w ↦ (recipLogLogV f w : ℂ)) V :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        (recipLogLogV_contDiffOn_of_ne_zero (n := 1) V.isOpen (hf.mono fun _ hw ↦ (hbr hw).1)
          (fun _ hw ↦ (hbr hw).2) (fun _ hw ↦ hbd _ (hbr hw).1))
    refine (TauCeti.hasWeakConjWirtingerDerivOn_of_contDiffOn hv_cd).congr_ae_deriv ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' V.isOpen.measurableSet]
    exact Eventually.of_forall fun w hw ↦
      conjWirtingerDeriv_recipLogLogV_of_ne_zero (hfan w (hbr hw).1) (hbr hw).2 (hbd w (hbr hw).1)
  · push Not at hfz
    obtain ⟨R, hR_pos, hcb_R, huniq⟩ := exists_isolated_zero_ball Ω.isOpen hΩc hf hf_nz hzΩ
    let B : Opens ℂ := ⟨Metric.ball z R, Metric.isOpen_ball⟩
    let B₀ : Opens ℂ := ⟨Metric.ball z R \ {z}, Metric.isOpen_ball.sdiff isClosed_singleton⟩
    have hw_punc : TauCeti.HasWeakConjWirtingerDerivOn volume B₀
        (fun w ↦ (recipLogLogV f w : ℂ)) (fun w ↦ star (recipLogLogVDeriv f w)) := by
      rw [hasWeakConjWirtingerDerivOn_iff_locally]
      intro y hy
      have hfy : f y ≠ 0 := fun h0 ↦ hy.2 (huniq y hy.1 h0)
      obtain ⟨r', hr', hbr'⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (B₀.isOpen.mem_nhds hy)
        ((hf.continuousOn.continuousAt
          (Ω.isOpen.mem_nhds (hcb_R (ball_subset_closedBall hy.1)))).eventually_ne hfy))
      let W : Opens ℂ := ⟨Metric.ball y r', Metric.isOpen_ball⟩
      refine ⟨W, Metric.mem_ball_self hr', ?_⟩
      have hW_Ω : (W : Set ℂ) ⊆ Ω := fun w hw ↦
        hcb_R (ball_subset_closedBall ((hbr' hw).1.1))
      have hv_cd : ContDiffOn ℝ 1 (fun w ↦ (recipLogLogV f w : ℂ)) W :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn
          (recipLogLogV_contDiffOn_of_ne_zero (n := 1) W.isOpen (hf.mono hW_Ω)
            (fun _ hw ↦ (hbr' hw).2) (fun _ hw ↦ hbd _ (hW_Ω hw)))
      refine (TauCeti.hasWeakConjWirtingerDerivOn_of_contDiffOn hv_cd).congr_ae_deriv ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' W.isOpen.measurableSet]
      exact Eventually.of_forall fun w hw ↦
        conjWirtingerDeriv_recipLogLogV_of_ne_zero (hfan w (hW_Ω hw)) (hbr' hw).2 (hbd w (hW_Ω hw))
    have hv_mem : MemLp (fun w ↦ (recipLogLogV f w : ℂ)) 2 (volume.restrict (Metric.ball z R)) := by
      have h_v := ((recipLogLogV_memLpLoc_top Ω.isOpen hf hbd).mono_exponent
        (by norm_num : (2 : ℝ≥0∞) ≤ ⊤)).clm_comp Complex.ofRealCLM
      exact (TauCeti.memLpLoc_iff.1 h_v (Metric.closedBall z R) hcb_R
        (isCompact_closedBall z R)).mono_measure
        (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
    have hdv_int : IntegrableOn (fun w ↦ star (recipLogLogVDeriv f w)) (Metric.ball z R) := by
      have h_dv := ((recipLogLogVDeriv_memLpLoc_two Ω.isOpen hΩc hf hf_nz hbd).mono_exponent
        one_le_two).clm_comp Complex.conjCLE.toContinuousLinearMap
      exact memLp_one_iff_integrable.mp ((TauCeti.memLpLoc_iff.1 h_dv (Metric.closedBall z R)
        hcb_R (isCompact_closedBall z R)).mono_measure
        (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl))
    exact ⟨B, Metric.mem_ball_self hR_pos,
      hasWeakConjWirtingerDerivOn_ball_of_punctured_of_memLp hR_pos hv_mem hdv_int hw_punc⟩

/-- Distributional Fréchet derivative `realFDerivOfWirtingerCLM ∘ recipLogLogVDeriv f` of
`v = (log(-log|f|²))⁻¹` on `Ω`. -/
theorem hasWeakFDerivOn_recipLogLogV {f : ℂ → ℂ} {Ω : Opens ℂ}
    (hΩc : IsPreconnected (Ω : Set ℂ)) (hf : DifferentiableOn ℂ f Ω)
    (hf_nz : ∃ z ∈ (Ω : Set ℂ), f z ≠ 0) (hbd : ∀ z ∈ (Ω : Set ℂ), ‖f z‖ < 1 / 10) :
    TauCeti.HasWeakFDerivOn volume Ω (recipLogLogV f)
      (fun z ↦ realFDerivOfWirtingerCLM (recipLogLogVDeriv f z)) := by
  have hw := hasWeakFDerivOn_of_hasWeakConjWirtingerDerivOn_ofReal
    (hasWeakConjWirtingerDerivOn_recipLogLogV hΩc hf hf_nz hbd)
  refine hw.congr_ae_deriv (Eventually.of_forall fun z ↦ ?_)
  exact (realFDerivOfWirtingerCLM_apply (recipLogLogVDeriv f z)).symm

/-- **Theorem 1.5(1)**: `v ∈ W^{1,2}_{loc}(Ω)`. -/
theorem recipLogLogV_memWkpLoc_two {f : ℂ → ℂ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hf : DifferentiableOn ℂ f Ω) (hf_nz : ∃ z ∈ Ω, f z ≠ 0)
    (hbd : ∀ z ∈ Ω, ‖f z‖ < 1 / 10) :
    TauCeti.MemWkpLoc 2 Ω 1 (recipLogLogV f) := by
  let Ω₀ : Opens ℂ := ⟨Ω, hΩo⟩
  change TauCeti.MemWkpLoc 2 (Ω₀ : Set ℂ) 1 (recipLogLogV f)
  rw [TauCeti.memWkpLoc_succ_iff_of_isOpen]
  refine ⟨(recipLogLogV_memLpLoc_top hΩo hf hbd).mono_exponent (by norm_num),
    fun z ↦ realFDerivOfWirtingerCLM (recipLogLogVDeriv f z),
    hasWeakFDerivOn_recipLogLogV hΩc hf hf_nz hbd, TauCeti.memWkpLoc_zero_iff.mpr ?_⟩
  exact (recipLogLogVDeriv_memLpLoc_two hΩo hΩc hf hf_nz hbd).clm_comp realFDerivOfWirtingerCLM

/-- **Theorem 1.5(1) sharpness**: `v ∉ W^{1,p}_{loc}(V)` for every `p > 2` on any open subset
`V ⊆ Ω` intersecting `Z(f)`. -/
theorem recipLogLogV_not_memWkpLoc_gt_two {f : ℂ → ℂ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hf : DifferentiableOn ℂ f Ω) (hf_nz : ∃ z ∈ Ω, f z ≠ 0)
    (hbd : ∀ z ∈ Ω, ‖f z‖ < 1 / 10) {p : ℝ≥0∞} (hp : 2 < p)
    {V : Opens ℂ} (hVΩ : (V : Set ℂ) ⊆ Ω) (hV_zero : ∃ a ∈ (V : Set ℂ), f a = 0) :
    ¬ TauCeti.MemWkpLoc p V 1 (recipLogLogV f) := by
  intro hv_w
  suffices hfin_fail : ∀ {q₀ : ℝ≥0∞}, 2 < q₀ → q₀ ≠ ⊤ →
      ¬ TauCeti.MemWkpLoc q₀ V 1 (recipLogLogV f) by
    by_cases htop : p = ⊤
    · exact hfin_fail (by norm_num : (2 : ℝ≥0∞) < 3) ENNReal.ofNat_ne_top
        (hv_w.mono_exponent (htop ▸ le_top))
    · exact hfin_fail hp htop hv_w
  intro q₀ hq₀ hq₀_top hq₀_w
  let q : ℝ := q₀.toReal
  have h2_lt_q : 2 < q := by
    have := (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hq₀_top).mpr hq₀
    simpa [q] using this
  obtain ⟨a, haV, hfa⟩ := hV_zero
  have haΩ : a ∈ Ω := hVΩ haV
  obtain ⟨r_cmp, hr_cmp, hcb_Ω⟩ := Metric.mem_nhds_iff.mp (hΩo.mem_nhds haΩ)
  have hcb_sub : Metric.closedBall a (r_cmp / 2) ⊆ Ω := fun z hz ↦
    hcb_Ω (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hr_cmp)))
  obtain ⟨_, hord⟩ := finite_zeros_of_isCompact hΩo hΩc hf hf_nz
    (isCompact_closedBall a (r_cmp / 2)) hcb_sub
  obtain ⟨hm_pos, hntop⟩ := hord a haΩ hfa
  obtain ⟨r₀, e, hr₀_pos, hr₀_exp, _, _, he_subV, he_tgt, _, hesa, hpow, _, hds_ne,
      ⟨c₁, c₂, hc₁, hc₁c₂, _, hds_bd⟩, hK_cmp, hK_sub⟩ :=
    exists_local_normalForm_ball hΩo hf haΩ hfa hm_pos hntop (V.isOpen.mem_nhds haV)
  let B : Opens ℂ := ⟨e.source, e.open_source⟩
  let Ω₀ : Opens ℂ := ⟨Ω, hΩo⟩
  have hB_V : B ≤ V := he_subV
  have hB_Ω : (B : Set ℂ) ⊆ Ω := he_subV.trans hVΩ
  obtain ⟨D', hD', hD'_loc⟩ :=
    (TauCeti.memWkpLoc_succ_iff_of_isOpen.mp (hq₀_w.mono hB_V)).2
  have hD_eq : D' =ᵐ[volume.restrict B]
      fun z ↦ realFDerivOfWirtingerCLM (recipLogLogVDeriv f z) :=
    hD'.ae_eq ((hasWeakFDerivOn_recipLogLogV (Ω := Ω₀) hΩc hf hf_nz hbd).mono hB_Ω)
  have hD_loc : TauCeti.MemLpLoc q₀ B
      (fun z ↦ realFDerivOfWirtingerCLM (recipLogLogVDeriv f z)) :=
    (TauCeti.memWkpLoc_zero_iff.mp hD'_loc).congr_ae hD_eq
  have hdv_loc : TauCeti.MemLpLoc q₀ B (recipLogLogVDeriv f) := by
    have hc := hD_loc.clm_comp wirtingerOfRealFDerivCLM
    refine hc.congr_ae (Eventually.of_forall fun z ↦ ?_)
    exact wirtingerOfRealFDerivCLM_realFDerivOfWirtinger (recipLogLogVDeriv f z)
  let K : Set ℂ := e.symm '' Metric.closedBall 0 (r₀ / 2)
  have hmem_K : MemLp (recipLogLogVDeriv f) q₀ (volume.restrict K) :=
    TauCeti.memLpLoc_iff.1 hdv_loc K hK_sub hK_cmp
  have hball_half_sub : Metric.ball (0 : ℂ) (r₀ / 2) ⊆ Metric.closedBall 0 (r₀ / 2) :=
    Metric.ball_subset_closedBall
  have hmem_ball : MemLp (recipLogLogVDeriv f) q₀
      (volume.restrict (e.symm '' Metric.ball (0 : ℂ) (r₀ / 2))) :=
    hmem_K.mono_measure (Measure.restrict_mono (Set.image_mono hball_half_sub) le_rfl)
  have hq₀_ne_zero : q₀ ≠ 0 := (lt_trans (by norm_num) hq₀).ne'
  have hint_src : IntegrableOn (fun z ↦ ‖recipLogLogVDeriv f z‖ ^ q)
      (e.symm '' Metric.ball (0 : ℂ) (r₀ / 2)) :=
    hmem_ball.integrable_norm_rpow hq₀_ne_zero hq₀_top
  have hball_half_in : Metric.ball (0 : ℂ) (r₀ / 2) ⊆ Metric.ball 0 r₀ :=
    Metric.ball_subset_ball (half_le_self hr₀_pos.le)
  have hint_w : IntegrableOn
      (fun w ↦ ‖deriv e.symm w‖ ^ 2 * ‖recipLogLogVDeriv f (e.symm w)‖ ^ q)
      (Metric.ball (0 : ℂ) (r₀ / 2)) := by
    change IntegrableOn (fun z ↦ ‖recipLogLogVDeriv f z‖ ^ q)
      (e.symm '' Metric.ball (0 : ℂ) (r₀ / 2)) at hint_src
    rw [TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
      (fun w hw ↦ (hesa w (hball_half_in hw)).differentiableAt) Metric.isOpen_ball.measurableSet
      (e.symm.injOn.mono (by rw [e.symm_source, he_tgt]; exact hball_half_in))] at hint_src
    simpa only [smul_eq_mul] using hint_src
  let m : ℕ := analyticOrderNatAt f a
  let Km : ℝ := Real.log (2 * (m : ℝ)) + 1
  have hm_ge : (1 : ℝ) ≤ 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_pos
    linarith
  have hKm_ge : 1 ≤ Km := by linarith [Real.log_nonneg hm_ge]
  have hKm_pos : 0 < Km := by linarith
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁c₂
  let M₀ : ℝ := 2 * c₂ * Km ^ 2
  have hM₀_pos : 0 < M₀ := by positivity
  let C : ℝ := c₁ ^ 2 * M₀ ^ (-q)
  have hC_pos : 0 < C := mul_pos (pow_pos hc₁ 2) (Real.rpow_pos_of_pos hM₀_pos (-q))
  have hrad_int : IntegrableOn
      (fun w : ℂ ↦ (‖w‖ ^ q * |Real.log ‖w‖| ^ q * (Real.log (-Real.log ‖w‖)) ^ (2 * q))⁻¹)
      (Metric.ball (0 : ℂ) (r₀ / 2)) := by
    have hmeas : Measurable (fun w : ℂ ↦
        (‖w‖ ^ q * |Real.log ‖w‖| ^ q * (Real.log (-Real.log ‖w‖)) ^ (2 * q))⁻¹) :=
      ((((continuous_norm.measurable.pow_const q).mul
          ((continuous_abs.measurable.comp (Real.measurable_log.comp
            continuous_norm.measurable)).pow_const q)).mul
        ((Real.measurable_log.comp (measurable_neg.comp
          (Real.measurable_log.comp continuous_norm.measurable))).pow_const (2 * q)))).inv
    have hmaj : IntegrableOn (fun w ↦ C⁻¹ * (‖deriv e.symm w‖ ^ 2 *
        ‖recipLogLogVDeriv f (e.symm w)‖ ^ q)) (Metric.ball (0 : ℂ) (r₀ / 2)) :=
      hint_w.const_mul C⁻¹
    refine hmaj.mono' hmeas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with w hw0 hwb
    have hw_punc : w ∈ Metric.ball (0 : ℂ) r₀ \ {0} := ⟨hball_half_in hwb, hw0⟩
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hwn_exp : ‖w‖ < Real.exp (-Real.exp 1) :=
      (dist_zero_right w ▸ Metric.mem_ball.mp (hball_half_in hwb)).trans hr₀_exp
    have hlog_lt : Real.log ‖w‖ < -Real.exp 1 := (Real.log_lt_iff_lt_exp hw_norm_pos).mpr hwn_exp
    have hneg_gt_exp : Real.exp 1 < -Real.log ‖w‖ := by linarith
    have h1_lt_ll : 1 < Real.log (-Real.log ‖w‖) := by
      rw [Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos 1])]
      exact hneg_gt_exp
    obtain ⟨hu_eq, h1_neg, hll_pos, hlog2m_nn, hu_pos⟩ :=
      logLogU_comp_symm_eq hm_pos hr₀_exp.le he_tgt hpow hw_punc
    have hu_le : logLogU f (e.symm w) ≤ Km * Real.log (-Real.log ‖w‖) := by
      rw [hu_eq]
      dsimp only [Km, m]
      nlinarith
    have hv_eq : recipLogLogV f (e.symm w) = (logLogU f (e.symm w))⁻¹ := by
      rw [recipLogLogV_eq_inv]
    have hv_ge : (Km * Real.log (-Real.log ‖w‖))⁻¹ ≤ recipLogLogV f (e.symm w) := by
      rw [hv_eq]
      exact inv_anti₀ hu_pos hu_le
    have hnds_pos : 0 < ‖deriv e.symm w‖ := norm_pos_iff.mpr (hds_ne w (hball_half_in hwb))
    have hds_bd_w := hds_bd w (hball_half_in hwb)
    have hlog_ne : Real.log ‖w‖ ≠ 0 := by linarith
    have hden_pos : 0 < 2 * ‖w‖ * |Real.log ‖w‖| * ‖deriv e.symm w‖ := by
      positivity [hw_norm_pos, abs_pos.mpr hlog_ne, hnds_pos]
    have hden_le : 2 * ‖w‖ * |Real.log ‖w‖| * ‖deriv e.symm w‖ ≤ 2 * c₂ * ‖w‖ * |Real.log ‖w‖| := by
      calc 2 * ‖w‖ * |Real.log ‖w‖| * ‖deriv e.symm w‖
          ≤ 2 * ‖w‖ * |Real.log ‖w‖| * c₂ := by gcongr; exact hds_bd_w.2
        _ = 2 * c₂ * ‖w‖ * |Real.log ‖w‖| := by ring
    have hdu_ge : (2 * c₂ * ‖w‖ * |Real.log ‖w‖|)⁻¹ ≤ ‖logLogUDeriv f (e.symm w)‖ := by
      rw [norm_logLogUDeriv_comp_symm hΩo hf hm_pos hB_Ω he_tgt hesa hpow hw_punc]
      exact inv_anti₀ hden_pos hden_le
    have hwt : w ∈ e.target := he_tgt ▸ hball_half_in hwb
    have hzΩ : e.symm w ∈ Ω := hB_Ω (e.map_target hwt)
    have hdv_norm_eq : ‖recipLogLogVDeriv f (e.symm w)‖ =
        ‖logLogUDeriv f (e.symm w)‖ * (recipLogLogV f (e.symm w)) ^ 2 := by
      rw [recipLogLogVDeriv_eq, norm_neg, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (recipLogLogV_nonneg (hbd _ hzΩ))]
    have hv_sq_ge : (Km * Real.log (-Real.log ‖w‖))⁻¹ ^ 2 ≤ (recipLogLogV f (e.symm w)) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (mul_nonneg hKm_pos.le hll_pos.le)) hv_ge 2
    have hdv_ge : (M₀ * (‖w‖ * |Real.log ‖w‖| * (Real.log (-Real.log ‖w‖)) ^ 2))⁻¹ ≤
        ‖recipLogLogVDeriv f (e.symm w)‖ := by
      rw [hdv_norm_eq]
      calc (M₀ * (‖w‖ * |Real.log ‖w‖| * (Real.log (-Real.log ‖w‖)) ^ 2))⁻¹
          = (2 * c₂ * ‖w‖ * |Real.log ‖w‖|)⁻¹ * (Km * Real.log (-Real.log ‖w‖))⁻¹ ^ 2 := by
            dsimp only [M₀]; ring
        _ ≤ ‖logLogUDeriv f (e.symm w)‖ * (recipLogLogV f (e.symm w)) ^ 2 :=
            mul_le_mul hdu_ge hv_sq_ge (by positivity) (norm_nonneg _)
    have hrpow_ge : (M₀ * (‖w‖ * |Real.log ‖w‖| * (Real.log (-Real.log ‖w‖)) ^ 2))⁻¹ ^ q ≤
        ‖recipLogLogVDeriv f (e.symm w)‖ ^ q :=
      Real.rpow_le_rpow (inv_nonneg.mpr (by positivity)) hdv_ge (by linarith)
    have hsplit : (M₀ * (‖w‖ * |Real.log ‖w‖| * (Real.log (-Real.log ‖w‖)) ^ 2))⁻¹ ^ q =
        M₀ ^ (-q) * (‖w‖ ^ q * |Real.log ‖w‖| ^ q * (Real.log (-Real.log ‖w‖)) ^ (2 * q))⁻¹ := by
      rw [Real.inv_rpow (by positivity),
        Real.mul_rpow hM₀_pos.le (by positivity),
        Real.mul_rpow (mul_nonneg hw_norm_pos.le (abs_nonneg _)) (sq_nonneg _),
        Real.mul_rpow hw_norm_pos.le (abs_nonneg _),
        ← Real.rpow_natCast (Real.log (-Real.log ‖w‖)) 2,
        ← Real.rpow_mul hll_pos.le, Nat.cast_ofNat, mul_comm 2 q, mul_inv,
        ← Real.rpow_neg hM₀_pos.le]
    have hc1_sq : c₁ ^ 2 ≤ ‖deriv e.symm w‖ ^ 2 := pow_le_pow_left₀ hc₁.le hds_bd_w.1 2
    have hmul_ge : C * (‖w‖ ^ q * |Real.log ‖w‖| ^ q *
          (Real.log (-Real.log ‖w‖)) ^ (2 * q))⁻¹ ≤
        ‖deriv e.symm w‖ ^ 2 * ‖recipLogLogVDeriv f (e.symm w)‖ ^ q := by
      calc C * (‖w‖ ^ q * |Real.log ‖w‖| ^ q * (Real.log (-Real.log ‖w‖)) ^ (2 * q))⁻¹
          = c₁ ^ 2 * ((M₀ * (‖w‖ * |Real.log ‖w‖| *
              (Real.log (-Real.log ‖w‖)) ^ 2))⁻¹ ^ q) := by
            rw [hsplit]; dsimp only [C]; ring
        _ ≤ ‖deriv e.symm w‖ ^ 2 * ‖recipLogLogVDeriv f (e.symm w)‖ ^ q :=
            mul_le_mul hc1_sq hrpow_ge (Real.rpow_nonneg (inv_nonneg.mpr (by positivity)) _)
              (sq_nonneg _)
    rw [Real.norm_of_nonneg (by positivity)]
    calc (‖w‖ ^ q * |Real.log ‖w‖| ^ q * (Real.log (-Real.log ‖w‖)) ^ (2 * q))⁻¹
        = C⁻¹ * (C * (‖w‖ ^ q * |Real.log ‖w‖| ^ q *
            (Real.log (-Real.log ‖w‖)) ^ (2 * q))⁻¹) := by field_simp [hC_pos.ne']
      _ ≤ C⁻¹ * (‖deriv e.symm w‖ ^ 2 * ‖recipLogLogVDeriv f (e.symm w)‖ ^ q) :=
          mul_le_mul_of_nonneg_left hmul_ge (inv_nonneg.mpr hC_pos.le)
  have hrad_meas : Measurable (fun r : ℝ ↦
      (r ^ q * |Real.log r| ^ q * (Real.log (-Real.log r)) ^ (2 * q))⁻¹) :=
    (((measurable_id.pow_const q).mul
        ((continuous_abs.measurable.comp Real.measurable_log).pow_const q)).mul
      ((Real.measurable_log.comp (measurable_neg.comp Real.measurable_log)).pow_const
        (2 * q))).inv
  rw [integrableOn_ball_radial_iff (g := fun r : ℝ ↦
      (r ^ q * |Real.log r| ^ q * (Real.log (-Real.log r)) ^ (2 * q))⁻¹) hrad_meas] at hrad_int
  let rad : ℝ → ℝ := fun r ↦
    (r ^ (1 + (q - 2)) * |Real.log r| ^ q * (Real.log (-Real.log r)) ^ (2 * q))⁻¹
  have hrad_eq : EqOn (fun r : ℝ ↦
      r * (r ^ q * |Real.log r| ^ q * (Real.log (-Real.log r)) ^ (2 * q))⁻¹) rad
      (Ioo 0 (r₀ / 2)) := fun r hr ↦ by
    have hr0 : 0 < r := hr.1
    simp only [rad, show 1 + (q - 2) = q - 1 by ring, Real.rpow_sub hr0, Real.rpow_one]
    field_simp [hr0.ne']
  exact not_integrableOn_Ioo_rpow_mul_log (r₀ := r₀ / 2) (α := q - 2) (β := q) (γ := 2 * q)
    (half_pos hr₀_pos) (by linarith) (hrad_int.congr_fun hrad_eq measurableSet_Ioo)

end FirstOrderSobolev

section WeakLaplacian

/-- **Theorem 1.5(2)**: `g_v = Δ v` (`0` on `Z(f)`) belongs to `L¹_{loc}(Ω)`. -/
theorem recipLogLogG_memLpLoc_one {f : ℂ → ℂ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hf : DifferentiableOn ℂ f Ω) (hf_nz : ∃ z ∈ Ω, f z ≠ 0)
    (hbd : ∀ z ∈ Ω, ‖f z‖ < 1 / 10) :
    TauCeti.MemLpLoc 1 Ω (recipLogLogG f) := by
  have hfan := hf.analyticOnNhd hΩo
  have hdu := logLogUDeriv_memLpLoc_two hΩo hΩc hf hf_nz hbd
  have hv_cont := recipLogLogV_continuousOn hΩo hf hbd
  let Cv : ℝ := (Real.log (Real.log 100))⁻¹
  have hCv_nn : 0 ≤ Cv := inv_nonneg.mpr log_log_100_pos.le
  rw [TauCeti.memLpLoc_iff]
  intro K hKΩ hKc
  have hmem2 : MemLp (logLogUDeriv f) 2 (volume.restrict K) :=
    TauCeti.memLpLoc_iff.1 hdu K hKΩ hKc
  have hsq : Integrable (fun z ↦ ‖logLogUDeriv f z‖ ^ 2) (volume.restrict K) :=
    (memLp_two_iff_integrable_sq_norm hmem2.aestronglyMeasurable).mp hmem2
  have hmaj : Integrable (fun z ↦ (4 * (Cv ^ 2 + 2 * Cv ^ 3)) * ‖logLogUDeriv f z‖ ^ 2)
      (volume.restrict K) :=
    hsq.const_mul _
  have hv_aes : AEStronglyMeasurable
      (fun z ↦ recipLogLogV f z ^ 2 + 2 * recipLogLogV f z ^ 3) (volume.restrict K) :=
    ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 + 2 * x ^ 3).comp_continuousOn
      (hv_cont.mono hKΩ)).aestronglyMeasurable hKc.measurableSet
  have hrhs_aes : AEStronglyMeasurable
      (fun z ↦ 4 * ‖logLogUDeriv f z‖ ^ 2 *
        (recipLogLogV f z ^ 2 + 2 * recipLogLogV f z ^ 3)) (volume.restrict K) :=
    (hsq.aestronglyMeasurable.const_mul 4).mul hv_aes
  have hrhs_int : Integrable
      (fun z ↦ 4 * ‖logLogUDeriv f z‖ ^ 2 *
        (recipLogLogV f z ^ 2 + 2 * recipLogLogV f z ^ 3)) (volume.restrict K) := by
    refine hmaj.mono' hrhs_aes ?_
    rw [ae_restrict_iff' hKc.measurableSet]
    refine Eventually.of_forall fun z hzK ↦ ?_
    have hv_nn := recipLogLogV_nonneg (hbd z (hKΩ hzK))
    have hv_le : recipLogLogV f z ≤ Cv := recipLogLogV_le (hbd z (hKΩ hzK))
    have hpoly_nn : 0 ≤ recipLogLogV f z ^ 2 + 2 * recipLogLogV f z ^ 3 := by positivity
    have hpoly_le : recipLogLogV f z ^ 2 + 2 * recipLogLogV f z ^ 3 ≤ Cv ^ 2 + 2 * Cv ^ 3 := by
      gcongr
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg ‖logLogUDeriv f z‖]
  refine memLp_one_iff_integrable.mpr (hrhs_int.congr ?_)
  rw [Filter.EventuallyEq, ae_restrict_iff' hKc.measurableSet]
  exact Eventually.of_forall fun z hzK ↦
    (recipLogLogG_eq (hbd z (hKΩ hzK)) (hfan z (hKΩ hzK))).symm

/-- **Theorem 1.5(3)**: `Δ v = g_v` holds in the sense of distributions on `Ω`. -/
theorem recipLogLogV_hasWeakLaplacianOn {f : ℂ → ℂ} {Ω : Opens ℂ}
    (hΩc : IsPreconnected (Ω : Set ℂ)) (hf : DifferentiableOn ℂ f Ω)
    (hf_nz : ∃ z ∈ (Ω : Set ℂ), f z ≠ 0) (hbd : ∀ z ∈ (Ω : Set ℂ), ‖f z‖ < 1 / 10) :
    HasWeakLaplacianOn Ω (recipLogLogV f) (recipLogLogG f) := by
  rw [hasWeakLaplacianOn_iff_locally]
  intro z₀ hz₀
  by_cases hfz : f z₀ ≠ 0
  · obtain ⟨r, hr, hbr⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (Ω.isOpen.mem_nhds hz₀)
      ((hf.continuousOn.continuousAt (Ω.isOpen.mem_nhds hz₀)).eventually_ne hfz))
    let V : Opens ℂ := ⟨Metric.ball z₀ r, Metric.isOpen_ball⟩
    refine ⟨V, Metric.mem_ball_self hr, ?_⟩
    have hv2 : ContDiffOn ℝ 2 (recipLogLogV f) V :=
      recipLogLogV_contDiffOn_of_ne_zero V.isOpen (hf.mono fun _ hw ↦ (hbr hw).1)
        (fun _ hw ↦ (hbr hw).2) (fun _ hw ↦ hbd _ (hbr hw).1)
    refine (hasWeakLaplacianOn_of_contDiffOn hv2).congr_ae EventuallyEq.rfl ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' V.isOpen.measurableSet]
    exact Eventually.of_forall fun w hw ↦ (recipLogLogG_of_ne_zero (hbr hw).2).symm
  · obtain ⟨R, hR_pos, hcb_R, huniq⟩ := exists_isolated_zero_ball Ω.isOpen hΩc hf hf_nz hz₀
    let B : Opens ℂ := ⟨Metric.ball z₀ R, Metric.isOpen_ball⟩
    let B₀ : Opens ℂ := ⟨Metric.ball z₀ R \ {z₀}, Metric.isOpen_ball.sdiff isClosed_singleton⟩
    have hv_punc : HasWeakLaplacianOn B₀ (recipLogLogV f) (recipLogLogG f) := by
      rw [hasWeakLaplacianOn_iff_locally]
      intro y hy
      have hfy : f y ≠ 0 := fun h0 ↦ hy.2 (huniq y hy.1 h0)
      obtain ⟨r', hr', hbr'⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (B₀.isOpen.mem_nhds hy)
        ((hf.continuousOn.continuousAt
          (Ω.isOpen.mem_nhds (hcb_R (ball_subset_closedBall hy.1)))).eventually_ne hfy))
      let W : Opens ℂ := ⟨Metric.ball y r', Metric.isOpen_ball⟩
      refine ⟨W, Metric.mem_ball_self hr', ?_⟩
      have hW_Ω : (W : Set ℂ) ⊆ Ω := fun w hw ↦
        hcb_R (ball_subset_closedBall ((hbr' hw).1.1))
      have hv2 : ContDiffOn ℝ 2 (recipLogLogV f) W :=
        recipLogLogV_contDiffOn_of_ne_zero W.isOpen (hf.mono hW_Ω)
          (fun _ hw ↦ (hbr' hw).2) (fun _ hw ↦ hbd _ (hW_Ω hw))
      refine (hasWeakLaplacianOn_of_contDiffOn hv2).congr_ae EventuallyEq.rfl ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' W.isOpen.measurableSet]
      exact Eventually.of_forall fun w hw ↦ (recipLogLogG_of_ne_zero (hbr' hw).2).symm
    have hv_cont : ContinuousOn (recipLogLogV f) (Metric.ball z₀ R) :=
      (recipLogLogV_continuousOn Ω.isOpen hf hbd).mono
        (Metric.ball_subset_closedBall.trans hcb_R)
    have hg_loc : LocallyIntegrableOn (recipLogLogG f) (Metric.ball z₀ R) volume :=
      (recipLogLogG_memLpLoc_one Ω.isOpen hΩc hf hf_nz hbd).locallyIntegrableOn
        le_rfl Ω.isOpen.isLocallyClosed |>.mono_set (Metric.ball_subset_closedBall.trans hcb_R)
    exact ⟨B, Metric.mem_ball_self hR_pos,
      hasWeakLaplacianOn_ball_of_punctured_of_continuousOn hR_pos hv_cont hg_loc hv_punc⟩

end WeakLaplacian

end Papers.arxiv_2609_02601
