module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pang Ern Thang, "A Modular Form Proof of
   the Irrationality of $ζ\left(3\right)$", arXiv:2607.17123, https://arxiv.org/abs/2607.17123.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17123.AperySeries
public import Papers.arxiv_2607_17123.RegionIBoundary

import PaperLib.NumberTheory.ModularForms.BolIdentity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Non-Extension of the Apéry Power Series Past $(\sqrt{2} + 1)^4$

Formalizes the upper bound on the radius of convergence of `aperyHSeriesC` from Section 5 of
Pang Ern Thang's *A Modular Form Proof of the Irrationality of $\zeta(3)$*
(`main__2_.tex`, `arXiv:2607.17123v1`), proved under standard Lean axioms:

1. If `aperyHSeriesC` converged beyond $(\sqrt{2} + 1)^4$, its sum `Htilde` would analytically
   extend `aperyH ∘ sI` and `aperyH ∘ sII` on `Metric.ball 0 R` intersected with the upper and
   lower half-planes.
2. Continuation across `tauOne = 2/5 + i/(5√6)` forces `aperyH (matB⁻¹ • τ) = aperyH τ` on `ℍ`.
3. Cancelling `aperyE` and conjugating `T * matB⁻¹ = cuspHalfSL * T⁻³ * cuspHalfSL⁻¹` makes
   `G := (aperyEichlerF - ζ(3)) ∣[-2] cuspHalfSL` invariant under `T⁻³`, hence `3`-periodic.
4. By Bol's identity (`D^[3] G = aperyF ∣[4] cuspHalfSL`) and the fundamental theorem of calculus
   on `[0, 3]` at large imaginary part, the cusp constant term `-2/3` of `aperyF` at `cuspHalfSL`
   is forced to vanish, a contradiction (`not_lt_radius_aperyHSeriesC`).

## Source correspondence

- `main__2_.tex` (`arXiv:2607.17123v1`), Section 2, non-extension of $H(t)$ past $(\sqrt{2}+1)^4$.
-/

public noncomputable section

open Complex CongruenceSubgroup Filter Function Matrix Matrix.SpecialLinearGroup MulAction
open Set Topology UpperHalfPlane
open scoped Derivative ENNReal Manifold MatrixGroups ModularForm NNReal PowerSeries

namespace Papers.arxiv_2607_17123

private lemma analyticOnNhd_coe_section {U : Set ℍ} {V : Set ℂ} {s : ℂ → ℍ}
    (hU : IsOpen U) (hV : IsOpen V) (hsU : ∀ w ∈ V, s w ∈ U) (hts : ∀ w ∈ V, tMod (s w) = w)
    (hinj : Set.InjOn tMod U)
    (hder : ∀ τ ∈ U, deriv (tMod ∘ UpperHalfPlane.ofComplex) τ ≠ 0) :
    AnalyticOnNhd ℂ (fun w ↦ (s w : ℂ)) V := by
  intro w₀ hw₀
  let τ₀ : ℍ := s w₀
  have hτ₀U : τ₀ ∈ U := hsU w₀ hw₀
  let f : ℂ → ℂ := tMod ∘ UpperHalfPlane.ofComplex
  have hf_an : AnalyticAt ℂ f (τ₀ : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex tMod_mdifferentiable τ₀.im_pos
  have hf'_ne : deriv f (τ₀ : ℂ) ≠ 0 := hder τ₀ hτ₀U
  have hf_sd : HasStrictDerivAt f (deriv f (τ₀ : ℂ)) (τ₀ : ℂ) := hf_an.hasStrictDerivAt
  let g : ℂ → ℂ := hf_sd.localInverse f (deriv f (τ₀ : ℂ)) (τ₀ : ℂ) hf'_ne
  have hfw₀ : f (τ₀ : ℂ) = w₀ := by
    simp only [f, Function.comp_apply, UpperHalfPlane.ofComplex_apply]
    exact hts w₀ hw₀
  have hg_an : AnalyticAt ℂ g w₀ := by
    simpa [g, hfw₀] using hf_an.analyticAt_localInverse hf'_ne
  have hg₀ : g w₀ = (τ₀ : ℂ) := by
    simpa [g, hfw₀] using
      HasStrictFDerivAt.localInverse_apply_image (hf_sd.hasStrictFDerivAt_equiv hf'_ne)
  have hright : ∀ᶠ w in 𝓝 w₀, f (g w) = w := by
    simpa [g, hfw₀] using hf_sd.eventually_right_inverse hf'_ne
  have hcoeU_open : IsOpen (UpperHalfPlane.coe '' U) :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
  have hgU : ∀ᶠ w in 𝓝 w₀, g w ∈ UpperHalfPlane.coe '' U :=
    hg_an.continuousAt.eventually_mem (hcoeU_open.mem_nhds (hg₀ ▸ ⟨τ₀, hτ₀U, rfl⟩))
  have heq : (fun w ↦ (s w : ℂ)) =ᶠ[𝓝 w₀] g := by
    filter_upwards [hV.mem_nhds hw₀, hright, hgU] with w hwV hfg ⟨τ, hτU, hτeq⟩
    have hτ_of : UpperHalfPlane.ofComplex (g w) = τ := by
      rw [← hτeq, UpperHalfPlane.ofComplex_apply]
    have htsw : tMod (s w) = tMod τ := by
      rw [hts w hwV, ← hfg]
      simp [f, hτ_of]
    rw [hinj (hsU w hwV) hτU htsw, hτeq]
  exact hg_an.congr heq.symm

private lemma analyticOnNhd_coe_sI :
    AnalyticOnNhd ℂ (fun w ↦ (sI w : ℂ)) {w : ℂ | 0 < w.im} :=
  analyticOnNhd_coe_section isOpen_regionI (isOpen_Ioi.preimage Complex.continuous_im)
    (fun _ hw ↦ sI_mem_regionI hw) (fun _ hw ↦ tMod_sI hw) tMod_injOn_regionI
    fun _ hτ ↦ deriv_tMod_comp_ofComplex_ne_zero_of_mem_regionI hτ

private lemma analyticOnNhd_coe_sII :
    AnalyticOnNhd ℂ (fun w ↦ (sII w : ℂ)) {w : ℂ | w.im < 0} :=
  analyticOnNhd_coe_section isOpen_regionII (isOpen_Iio.preimage Complex.continuous_im)
    (fun _ hw ↦ sII_mem_regionII hw) (fun _ hw ↦ tMod_sII hw) tMod_injOn_regionII
    fun _ hτ ↦ deriv_tMod_comp_ofComplex_ne_zero_of_mem_regionII hτ

private lemma analyticOnNhd_comp_ofComplex {F : ℍ → ℂ} (hF : MDiff F) :
    AnalyticOnNhd ℂ (F ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
  fun _ hz ↦ TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hF hz

private lemma analyticOnNhd_aperyH_sI :
    AnalyticOnNhd ℂ (fun w ↦ aperyH (sI w)) {w : ℂ | 0 < w.im} := by
  have hcomp : AnalyticOnNhd ℂ ((aperyH ∘ UpperHalfPlane.ofComplex) ∘ fun w ↦ (sI w : ℂ))
      {w : ℂ | 0 < w.im} :=
    (analyticOnNhd_comp_ofComplex aperyH_mdifferentiable).comp analyticOnNhd_coe_sI
      fun w _ ↦ (sI w).im_pos
  exact fun w hw ↦ (hcomp w hw).congr (Eventually.of_forall fun z ↦ by
    simp [UpperHalfPlane.ofComplex_apply])

private lemma analyticOnNhd_aperyH_sII :
    AnalyticOnNhd ℂ (fun w ↦ aperyH (sII w)) {w : ℂ | w.im < 0} := by
  have hcomp : AnalyticOnNhd ℂ ((aperyH ∘ UpperHalfPlane.ofComplex) ∘ fun w ↦ (sII w : ℂ))
      {w : ℂ | w.im < 0} :=
    (analyticOnNhd_comp_ofComplex aperyH_mdifferentiable).comp analyticOnNhd_coe_sII
      fun w _ ↦ (sII w).im_pos
  exact fun w hw ↦ (hcomp w hw).congr (Eventually.of_forall fun z ↦ by
    simp [UpperHalfPlane.ofComplex_apply])

private lemma mem_eball_zero_of_mem_ball {R : ℝ} (hR : 0 < R) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) R) : w ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) := by
  rwa [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hR]

private lemma evalAt_eq_aperyH_sections {R : ℝ} (hR : 0 < R)
    (hle : ENNReal.ofReal R ≤ aperyHSeriesC.radius) :
    (∀ w ∈ Metric.ball (0 : ℂ) R ∩ {w : ℂ | 0 < w.im},
      aperyHSeriesC.evalAt w = aperyH (sI w)) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) R ∩ {w : ℂ | w.im < 0},
      aperyHSeriesC.evalAt w = aperyH (sII w)) := by
  let Htilde : ℂ → ℂ := aperyHSeriesC.evalAt
  have hdisc : aperyHSeriesC.OnOpenDisc R := PowerSeries.onOpenDisc_of_le_radius hle
  have hH_ana : AnalyticOnNhd ℂ Htilde (Metric.ball 0 R) := fun _ hw ↦
    (PowerSeries.hasFPowerSeriesOnBall_evalAt_of_onOpenDisc hR hdisc).analyticAt_of_mem
      (mem_eball_zero_of_mem_ball hR hw)
  obtain ⟨r₀, hr₀_pos, _, _, hhasSum⟩ := exists_ball_hasSum_aperyHSeriesC
  obtain ⟨_, _, _, _, _, ⟨δ, hδ_pos, _, hq_inv⟩⟩ := exists_ball_qLocInv
  have hq_ev : ∀ᶠ w in 𝓝[{w : ℂ | 0 < w.im}] 0,
      Function.Periodic.qParam 1 (sI w) ∈ Metric.ball (0 : ℂ) δ :=
    qParam_sI_tendsto_zero (Metric.ball_mem_nhds 0 hδ_pos)
  obtain ⟨U, hU, hqU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hq_ev
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhds_iff.mp hU
  let r₁ : ℝ := min r₂ (min r₀ R)
  have hr₁_pos : 0 < r₁ := lt_min hr₂_pos (lt_min hr₀_pos hR)
  have heval_eq : ∀ w ∈ Metric.ball (0 : ℂ) r₀ ∩ Metric.ball (0 : ℂ) R,
      Htilde w = aperyHQ (qLocInv w) := fun w ⟨hw0, hwR⟩ ↦
    (hdisc.hasSum_evalAt (by simpa [Metric.mem_ball, dist_zero_right] using hwR)).unique
      (hhasSum w hw0).2.2
  have hI_small : ∀ w ∈ Metric.ball (0 : ℂ) r₁ ∩ {w : ℂ | 0 < w.im},
      Htilde w = aperyH (sI w) := fun w ⟨hw1, hw_im⟩ ↦ by
    have hwr0 : w ∈ Metric.ball 0 r₀ := Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_left _ _)) hw1
    have hwrR : w ∈ Metric.ball 0 R := Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_right _ _)) hw1
    have hwr2 : w ∈ Metric.ball 0 r₂ := Metric.ball_subset_ball (min_le_left _ _) hw1
    have hq_ball : Function.Periodic.qParam 1 (sI w) ∈ Metric.ball 0 δ :=
      hqU ⟨hr₂ hwr2, hw_im⟩
    have hql : qLocInv w = Function.Periodic.qParam 1 (sI w) := by
      have htq : tProdQ (Function.Periodic.qParam 1 (sI w)) = w := by
        rw [← tMod_eq_tProdQ, tMod_sI hw_im]
      calc
        qLocInv w = qLocInv (tProdQ (Function.Periodic.qParam 1 (sI w))) := by rw [htq]
        _ = Function.Periodic.qParam 1 (sI w) := hq_inv _ hq_ball
    rw [heval_eq w ⟨hwr0, hwrR⟩, hql, aperyHQ_qParam]
  have hII_small : ∀ w ∈ Metric.ball (0 : ℂ) r₁ ∩ {w : ℂ | w.im < 0},
      Htilde w = aperyH (sII w) := fun w ⟨hw1, hw_im⟩ ↦ by
    have hwr0 : w ∈ Metric.ball 0 r₀ := Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_left _ _)) hw1
    have hwrR : w ∈ Metric.ball 0 R := Metric.ball_subset_ball
      ((min_le_right _ _).trans (min_le_right _ _)) hw1
    let wc : ℂ := starRingEnd ℂ w
    have hwc_ball : wc ∈ Metric.ball 0 r₂ := by
      simpa [wc, Metric.mem_ball, dist_zero_right] using
        (Metric.ball_subset_ball (min_le_left _ _) hw1)
    have hwc_im : 0 < wc.im := neg_pos.mpr hw_im
    have hq_ball : Function.Periodic.qParam 1 (sII w) ∈ Metric.ball 0 δ := by
      rw [Metric.mem_ball, dist_zero_right, sII_def, qParam_reflUHP, Complex.norm_conj]
      simpa [wc, Metric.mem_ball, dist_zero_right] using hqU ⟨hr₂ hwc_ball, hwc_im⟩
    have hql : qLocInv w = Function.Periodic.qParam 1 (sII w) := by
      have htq : tProdQ (Function.Periodic.qParam 1 (sII w)) = w := by
        rw [← tMod_eq_tProdQ, tMod_sII hw_im]
      calc
        qLocInv w = qLocInv (tProdQ (Function.Periodic.qParam 1 (sII w))) := by rw [htq]
        _ = Function.Periodic.qParam 1 (sII w) := hq_inv _ hq_ball
    rw [heval_eq w ⟨hwr0, hwrR⟩, hql, aperyHQ_qParam]
  have hr₁_le : r₁ ≤ R := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨?_, ?_⟩
  · let w₁ : ℂ := ((r₁ / 2 : ℝ) : ℂ) * Complex.I
    have hw₁_ball : w₁ ∈ Metric.ball 0 r₁ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_mul, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith
    have hw₁_im : 0 < w₁.im := by simp [w₁]; linarith
    have hw₁_mem : w₁ ∈ Metric.ball 0 r₁ ∩ {w : ℂ | 0 < w.im} := ⟨hw₁_ball, hw₁_im⟩
    have hpre : IsPreconnected (Metric.ball (0 : ℂ) R ∩ {w : ℂ | 0 < w.im}) :=
      ((convex_ball (0 : ℂ) R).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hev : Htilde =ᶠ[𝓝 w₁] fun w ↦ aperyH (sI w) := by
      have hopen : IsOpen (Metric.ball (0 : ℂ) r₁ ∩ {w : ℂ | 0 < w.im}) :=
        Metric.isOpen_ball.inter (isOpen_Ioi.preimage Complex.continuous_im)
      filter_upwards [hopen.mem_nhds hw₁_mem] with w hw using hI_small w hw
    exact fun w hw ↦ (hH_ana.mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_aperyH_sI.mono Set.inter_subset_right) hpre
      ⟨Metric.ball_subset_ball hr₁_le hw₁_ball, hw₁_im⟩ hev hw
  · let w₂ : ℂ := -(((r₁ / 2 : ℝ) : ℂ) * Complex.I)
    have hw₂_ball : w₂ ∈ Metric.ball 0 r₁ := by
      rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_mul, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith
    have hw₂_im : w₂.im < 0 := by simp [w₂]; linarith
    have hw₂_mem : w₂ ∈ Metric.ball 0 r₁ ∩ {w : ℂ | w.im < 0} := ⟨hw₂_ball, hw₂_im⟩
    have hpre : IsPreconnected (Metric.ball (0 : ℂ) R ∩ {w : ℂ | w.im < 0}) :=
      ((convex_ball (0 : ℂ) R).inter (convex_halfSpace_im_lt 0)).isPreconnected
    have hev : Htilde =ᶠ[𝓝 w₂] fun w ↦ aperyH (sII w) := by
      have hopen : IsOpen (Metric.ball (0 : ℂ) r₁ ∩ {w : ℂ | w.im < 0}) :=
        Metric.isOpen_ball.inter (isOpen_Iio.preimage Complex.continuous_im)
      filter_upwards [hopen.mem_nhds hw₂_mem] with w hw using hII_small w hw
    exact fun w hw ↦ (hH_ana.mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_aperyH_sII.mono Set.inter_subset_right) hpre
      ⟨Metric.ball_subset_ball hr₁_le hw₂_ball, hw₂_im⟩ hev hw

private lemma mdifferentiable_SL_smul (γ : SL(2, ℤ)) : MDiff (fun τ : ℍ ↦ γ • τ) := by
  have hfun : (fun τ : ℍ ↦ γ • τ) = fun τ : ℍ ↦ (γ : GL (Fin 2) ℝ) • τ := by
    ext1 τ; rw [MulAction.compHom_smul_def]; rfl
  rw [hfun]
  have hdet : 0 < (γ : GL (Fin 2) ℝ).det.val := by
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    exact (SpecialLinearGroup.map (Int.castRingHom ℝ) γ).det_coe.symm ▸ zero_lt_one
  exact UpperHalfPlane.mdifferentiable_smul hdet

private lemma aperyH_matB_inv_smul {R : ℝ} (hR : (Real.sqrt 2 + 1) ^ 4 < R)
    (hle : ENNReal.ofReal R ≤ aperyHSeriesC.radius) :
    ∀ τ : ℍ, aperyH (matB⁻¹ • τ) = aperyH τ := by
  have hR_pos : 0 < R := lt_trans (by positivity) hR
  obtain ⟨hI_eq, hII_eq⟩ := evalAt_eq_aperyH_sections hR_pos hle
  let Htilde : ℂ → ℂ := aperyHSeriesC.evalAt
  have hdisc : aperyHSeriesC.OnOpenDisc R := PowerSeries.onOpenDisc_of_le_radius hle
  have hH_ana : AnalyticOnNhd ℂ Htilde (Metric.ball 0 R) := fun _ hw ↦
    (PowerSeries.hasFPowerSeriesOnBall_evalAt_of_onOpenDisc hR_pos hdisc).analyticAt_of_mem
      (mem_eball_zero_of_mem_ball hR_pos hw)
  have ht1_mem : (tMod ∘ UpperHalfPlane.ofComplex) (tauOne : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply, Metric.mem_ball, dist_zero_right,
      tMod_tauOne, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact hR
  have htMod_an : AnalyticAt ℂ (tMod ∘ UpperHalfPlane.ofComplex) (tauOne : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex tMod_mdifferentiable tauOne.im_pos
  have hnhds : Metric.ball (tauOne : ℂ) 1 ∩ {z : ℂ | 0 < z.im} ∩
      (tMod ∘ UpperHalfPlane.ofComplex) ⁻¹' Metric.ball (0 : ℂ) R ∈ 𝓝 (tauOne : ℂ) :=
    Filter.inter_mem
      (Filter.inter_mem (Metric.ball_mem_nhds (tauOne : ℂ) one_pos)
        ((isOpen_Ioi.preimage Complex.continuous_im).mem_nhds tauOne.im_pos))
      (htMod_an.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ht1_mem))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let U₁ : Set ℂ := Metric.ball (tauOne : ℂ) r
  have hU₁_im : ∀ z ∈ U₁, 0 < z.im := fun z hz ↦ (hr_sub hz).1.2
  have hU₁_ball : ∀ z ∈ U₁, tMod (UpperHalfPlane.ofComplex z) ∈ Metric.ball (0 : ℂ) R :=
    fun z hz ↦ (hr_sub hz).2
  have hHt_comp_ana :
      AnalyticOnNhd ℂ (fun z ↦ Htilde (tMod (UpperHalfPlane.ofComplex z))) U₁ :=
    hH_ana.comp ((analyticOnNhd_comp_ofComplex tMod_mdifferentiable).mono hU₁_im) hU₁_ball
  have hU₂_open : IsOpen (U₁ ∩ UpperHalfPlane.coe '' regionI) :=
    Metric.isOpen_ball.inter (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap regionI isOpen_regionI)
  have hcl_I : (tauOne : ℂ) ∈ closure (UpperHalfPlane.coe '' regionI) :=
    image_closure_subset_closure_image UpperHalfPlane.continuous_coe
      ⟨tauOne, tauOne_mem_closure_regionI, rfl⟩
  obtain ⟨z₀, hz₀_U₁, τ₀, hτ₀I, hτ₀eq⟩ := mem_closure_iff_nhds.mp hcl_I U₁
    (Metric.ball_mem_nhds (tauOne : ℂ) hr_pos)
  have hz₀_U₂ : z₀ ∈ U₁ ∩ UpperHalfPlane.coe '' regionI := ⟨hz₀_U₁, τ₀, hτ₀I, hτ₀eq⟩
  have hHt_ev : (fun z ↦ Htilde (tMod (UpperHalfPlane.ofComplex z))) =ᶠ[𝓝 z₀]
      (aperyH ∘ UpperHalfPlane.ofComplex) := by
    filter_upwards [hU₂_open.mem_nhds hz₀_U₂] with z ⟨hz1, τ, hτI, hτeq⟩
    have hof : UpperHalfPlane.ofComplex z = τ := by
      rw [← hτeq, UpperHalfPlane.ofComplex_apply]
    dsimp only [Htilde]
    rw [Function.comp_apply, hof, hI_eq _ ⟨hof ▸ hU₁_ball z hz1, tMod_im_pos_of_mem_regionI hτI⟩,
      sI_tMod hτI]
  have hHt_eq : ∀ z ∈ U₁,
      Htilde (tMod (UpperHalfPlane.ofComplex z)) = aperyH (UpperHalfPlane.ofComplex z) :=
    fun z hz ↦ hHt_comp_ana.eqOn_of_preconnected_of_eventuallyEq
      ((analyticOnNhd_comp_ofComplex aperyH_mdifferentiable).mono hU₁_im)
      (convex_ball (tauOne : ℂ) r).isPreconnected hz₀_U₁ hHt_ev hz
  have hns : Complex.normSq ((tauOne : ℂ) - 5 / 12) = 1 / 144 := by
    rw [normSq_sub_five_twelfths, tauOne_coords.1, tauOne_coords.2, inv_pow, mul_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hrefl_smul : matB⁻¹ • tauOne = reflUHP tauOne := matB_inv_smul_reflUHP_of_normSq hns
  have hrefl_cl : reflUHP tauOne ∈ closure regionII :=
    reflUHP_mem_closure_regionII_iff.mpr tauOne_mem_closure_regionI
  have hB_cont : Continuous (fun τ₂ : ℍ ↦ ((matB • τ₂ : ℍ) : ℂ)) :=
    UpperHalfPlane.continuous_coe.comp (mdifferentiable_SL_smul matB).continuous
  let V₂ : Set ℍ := (fun τ₂ : ℍ ↦ ((matB • τ₂ : ℍ) : ℂ)) ⁻¹' U₁
  have hV₂_open : IsOpen V₂ := Metric.isOpen_ball.preimage hB_cont
  have hrefl_V₂ : reflUHP tauOne ∈ V₂ := by
    change ((matB • reflUHP tauOne : ℍ) : ℂ) ∈ U₁
    rw [← hrefl_smul, smul_inv_smul]
    exact Metric.mem_ball_self hr_pos
  obtain ⟨τ₂, hτ₂V₂, hτ₂II⟩ := mem_closure_iff_nhds.mp hrefl_cl V₂ (hV₂_open.mem_nhds hrefl_V₂)
  let τ₁ : ℍ := matB • τ₂
  have hτ₁_U₁ : (τ₁ : ℂ) ∈ U₁ := by change ((matB • τ₂ : ℍ) : ℂ) ∈ U₁ at hτ₂V₂; exact hτ₂V₂
  have hτ₁_II : matB⁻¹ • τ₁ ∈ regionII := by
    rwa [show matB⁻¹ • τ₁ = τ₂ from inv_smul_smul matB τ₂]
  let S : Set ℍ := (fun τ : ℍ ↦ matB⁻¹ • τ) ⁻¹' regionII
  have hS_open : IsOpen S := isOpen_regionII.preimage (mdifferentiable_SL_smul matB⁻¹).continuous
  let W : Set ℂ := U₁ ∩ UpperHalfPlane.coe '' S
  have hW_open : IsOpen W :=
    Metric.isOpen_ball.inter (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap S hS_open)
  have hτ₁_W : (τ₁ : ℂ) ∈ W := ⟨hτ₁_U₁, τ₁, hτ₁_II, rfl⟩
  have hB_ev : (fun z ↦ aperyH (matB⁻¹ • UpperHalfPlane.ofComplex z)) =ᶠ[𝓝 (τ₁ : ℂ)]
      (aperyH ∘ UpperHalfPlane.ofComplex) := by
    filter_upwards [hW_open.mem_nhds hτ₁_W] with z ⟨hz1, τ, hτS, hτeq⟩
    have hof : UpperHalfPlane.ofComplex z = τ := by
      rw [← hτeq, UpperHalfPlane.ofComplex_apply]
    have hτS' : matB⁻¹ • τ ∈ regionII := hτS
    have ht_eq : tMod (matB⁻¹ • τ) = tMod τ := tMod_smul_Gamma1_six matB_inv_mem_Gamma1_six τ
    have hτ'_mem : tMod (matB⁻¹ • τ) ∈ Metric.ball (0 : ℂ) R ∩ {w : ℂ | w.im < 0} :=
      ⟨ht_eq ▸ hof ▸ hU₁_ball z hz1, tMod_im_neg_of_mem_regionII hτS'⟩
    have hII : Htilde (tMod (matB⁻¹ • τ)) = aperyH (sII (tMod (matB⁻¹ • τ))) := hII_eq _ hτ'_mem
    rw [Function.comp_apply, hof, ← sII_tMod hτS', ← hII, ht_eq, ← hof, hHt_eq z hz1, hof]
  have hB_ana : AnalyticOnNhd ℂ (fun z ↦ aperyH (matB⁻¹ • UpperHalfPlane.ofComplex z))
      {z : ℂ | 0 < z.im} :=
    analyticOnNhd_comp_ofComplex (aperyH_mdifferentiable.comp (mdifferentiable_SL_smul matB⁻¹))
  intro τ
  have heq := hB_ana.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_comp_ofComplex aperyH_mdifferentiable)
    (convex_halfSpace_im_gt 0).isPreconnected τ₁.im_pos hB_ev τ.im_pos
  dsimp only [Function.comp_apply] at heq
  simpa [UpperHalfPlane.ofComplex_apply] using heq

private lemma periodic_three_cuspHalfSL {R : ℝ} (hR : (Real.sqrt 2 + 1) ^ 4 < R)
    (hle : ENNReal.ofReal R ≤ aperyHSeriesC.radius) :
    Function.Periodic
      (((fun τ : ℍ ↦ aperyEichlerF τ - riemannZeta 3) ∣[(-2 : ℤ)] cuspHalfSL) ∘
        UpperHalfPlane.ofComplex) 3 := by
  let g : ℍ → ℂ := fun τ ↦ aperyEichlerF τ - riemannZeta 3
  have hg_mdiff : MDiff g := aperyEichlerF_mdifferentiable.sub mdifferentiable_const
  have hg_slash_mdiff : MDiff (g ∣[(-2 : ℤ)] matB⁻¹) := by
    rw [ModularForm.SL_slash]
    exact hg_mdiff.slash (-2) _
  have hE_aut := (modularForm_Gamma_iff.mp ⟨aperyE, rfl⟩).2.1 matB⁻¹
    (Gamma1_in_Gamma0 6 matB_inv_mem_Gamma1_six)
  have hprod_zero : ∀ τ : ℍ, aperyE τ * ((g ∣[(-2 : ℤ)] matB⁻¹) τ - g τ) = 0 := fun τ ↦ by
    have hH_eq : ∀ z : ℍ, aperyE z * g z = aperyH z := fun z ↦ by simp [g, aperyH_def]
    rw [ModularForm.SL_slash_apply, neg_neg, mul_sub,
      show aperyE τ * (g (matB⁻¹ • τ) * denom _ τ ^ (2 : ℤ)) =
        denom _ τ ^ (2 : ℤ) * aperyE τ * g (matB⁻¹ • τ) by ring,
      ← hE_aut τ, hH_eq, hH_eq, aperyH_matB_inv_smul hR hle τ, sub_self]
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : ℍ, aperyE τ₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact aperyE_ne_zero (DFunLike.ext aperyE 0 h)
  have hE_cont : ContinuousAt (aperyE ∘ UpperHalfPlane.ofComplex) (τ₀ : ℂ) :=
    (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex (ModularFormClass.holo aperyE)
      τ₀.im_pos).continuousAt
  have hE_ne : ∀ᶠ z in 𝓝 (τ₀ : ℂ), (aperyE ∘ UpperHalfPlane.ofComplex) z ≠ 0 :=
    hE_cont.eventually_ne (by simpa [UpperHalfPlane.ofComplex_apply] using hτ₀)
  have hgB_ev : ((g ∣[(-2 : ℤ)] matB⁻¹) ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ₀ : ℂ)]
      (g ∘ UpperHalfPlane.ofComplex) := by
    filter_upwards [hE_ne] with z hz
    have h0 := hprod_zero (UpperHalfPlane.ofComplex z)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hz)
  have hgB : g ∣[(-2 : ℤ)] matB⁻¹ = g := by
    ext τ
    have heq := (analyticOnNhd_comp_ofComplex hg_slash_mdiff).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_comp_ofComplex hg_mdiff) (convex_halfSpace_im_gt 0).isPreconnected
      τ₀.im_pos hgB_ev τ.im_pos
    simpa [Function.comp_apply, UpperHalfPlane.ofComplex_apply] using heq
  have hgT : g ∣[(-2 : ℤ)] ModularGroup.T = g := by
    ext τ
    rw [← zpow_one ModularGroup.T, TauCeti.ModularForm.slash_T_zpow_apply, Int.cast_one]
    have hp := aperyEichlerF_periodic (τ : ℂ)
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply] at hp
    have hv : UpperHalfPlane.ofComplex ((τ : ℂ) + 1) = (1 : ℝ) +ᵥ τ :=
      UpperHalfPlane.coe_injective (by
        rw [coe_ofComplex_eq (by simpa using τ.im_pos), UpperHalfPlane.coe_vadd]
        push_cast; ring)
    rw [hv] at hp
    simp only [g, hp]
  have hgl_eq : ∀ γ : SL(2, ℤ), (γ : GL (Fin 2) ℝ) = mapGL ℝ γ := fun γ ↦
    Units.ext (Matrix.ext fun i j ↦ by simp)
  have hTB : g ∣[(-2 : ℤ)] (ModularGroup.T * matB⁻¹) = g := by
    rw [ModularForm.SL_slash, hgl_eq, map_mul, SlashAction.slash_mul,
      ← hgl_eq ModularGroup.T, ← ModularForm.SL_slash, hgT,
      ← hgl_eq matB⁻¹, ← ModularForm.SL_slash, hgB]
  have hT_neg3 :
      (g ∣[(-2 : ℤ)] cuspHalfSL) ∣[(-2 : ℤ)] (ModularGroup.T ^ (-3 : ℤ) : SL(2, ℤ)) =
        g ∣[(-2 : ℤ)] cuspHalfSL := by
    have hassoc : cuspHalfSL * ModularGroup.T ^ (-3 : ℤ) =
        (cuspHalfSL * ModularGroup.T ^ (-3 : ℤ) * cuspHalfSL⁻¹) * cuspHalfSL := by group
    simp only [ModularForm.SL_slash, hgl_eq]
    rw [← SlashAction.slash_mul, ← map_mul, hassoc, map_mul, SlashAction.slash_mul,
      ← T_mul_matB_inv_eq, ← hgl_eq (ModularGroup.T * matB⁻¹), ← ModularForm.SL_slash, hTB]
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  have hτ := congrFun hT_neg3 ((3 : ℝ) +ᵥ τ)
  rw [TauCeti.ModularForm.slash_T_zpow_apply, Int.cast_neg, Int.cast_ofNat, vadd_vadd] at hτ
  norm_num at hτ
  exact hτ.symm

private lemma periodic_normalizedDeriv_comp_ofComplex {F : ℍ → ℂ} {p : ℝ}
    (hF : Function.Periodic (F ∘ UpperHalfPlane.ofComplex) p) :
    Function.Periodic ((D F) ∘ UpperHalfPlane.ofComplex) p := by
  intro w
  by_cases hw : 0 < w.im
  · have hwp : 0 < (w + (p : ℂ)).im := by simp [hw]
    have hfun : (fun z : ℂ ↦ (F ∘ UpperHalfPlane.ofComplex) (z + (p : ℂ))) =
        F ∘ UpperHalfPlane.ofComplex := funext fun z ↦ hF z
    have hder : deriv (F ∘ UpperHalfPlane.ofComplex) (w + (p : ℂ)) =
        deriv (F ∘ UpperHalfPlane.ofComplex) w := by
      conv_rhs => rw [← hfun]
      exact (deriv_comp_add_const (F ∘ UpperHalfPlane.ofComplex) (p : ℂ) w).symm
    simp only [Function.comp_apply, Derivative.normalizedDerivOfComplex,
      coe_ofComplex_eq hwp, coe_ofComplex_eq hw, hder]
  · have hw_le : w.im ≤ 0 := not_lt.mp hw
    have hwp_le : (w + (p : ℂ)).im ≤ 0 := by simpa using hw_le
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_eq_of_im_nonpos hwp_le hw_le]

private lemma integral_aperyF_slash_cuspHalfSL_eq_zero {R : ℝ} (hR : (Real.sqrt 2 + 1) ^ 4 < R)
    (hle : ENNReal.ofReal R ≤ aperyHSeriesC.radius) {y : ℝ} (hy : 0 < y) :
    ∫ x in (0 : ℝ)..3,
      (⇑aperyF ∣[(4 : ℤ)] cuspHalfSL)
        (UpperHalfPlane.ofComplex ((x : ℂ) + Complex.I * y)) = 0 := by
  let g : ℍ → ℂ := fun τ ↦ aperyEichlerF τ - riemannZeta 3
  let G : ℍ → ℂ := g ∣[(-2 : ℤ)] cuspHalfSL
  let H₂ : ℍ → ℂ := D^[2] G
  have hg_mdiff : MDiff g := aperyEichlerF_mdifferentiable.sub mdifferentiable_const
  have hG_mdiff : MDiff G := by
    dsimp only [G]
    rw [ModularForm.SL_slash]
    exact hg_mdiff.slash (-2) _
  have hH₂_mdiff : MDiff H₂ :=
    Derivative.iterate_normalizedDerivOfComplex_mdifferentiable hG_mdiff 2
  have hG_per : Function.Periodic (G ∘ UpperHalfPlane.ofComplex) 3 :=
    periodic_three_cuspHalfSL hR hle
  have hH₂_per : Function.Periodic (H₂ ∘ UpperHalfPlane.ofComplex) 3 :=
    periodic_normalizedDeriv_comp_ofComplex (periodic_normalizedDeriv_comp_ofComplex hG_per)
  have hbol : D H₂ = ⇑aperyF ∣[(4 : ℤ)] cuspHalfSL := by
    change D^[3] (g ∣[(-2 : ℤ)] cuspHalfSL) = _
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl,
      Derivative.bol_identity_SL_slash hg_mdiff 2 cuspHalfSL,
      show ((2 : ℕ) : ℤ) + 2 = (4 : ℤ) by norm_num]
    have hd3g : D^[3] g = ⇑aperyF := by
      change D^[3] (aperyEichlerF - fun _ : ℍ ↦ riemannZeta 3) = ⇑aperyF
      rw [Derivative.iterate_normalizedDerivOfComplex_sub aperyEichlerF_mdifferentiable
        mdifferentiable_const 3, iterate_normalizedDeriv_aperyEichlerF,
        Derivative.iterate_normalizedDerivOfComplex_const _ (by decide : 1 ≤ 3), sub_zero]
    rw [hd3g]
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc_ne : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero]
  have hy_im : ∀ x : ℝ, 0 < ((x : ℂ) + Complex.I * y).im := fun x ↦ by simpa using hy
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 3,
      HasDerivAt (fun t : ℝ ↦ H₂ (UpperHalfPlane.ofComplex ((t : ℂ) + Complex.I * y)))
        (c * (⇑aperyF ∣[(4 : ℤ)] cuspHalfSL)
          (UpperHalfPlane.ofComplex ((x : ℂ) + Complex.I * y))) x := fun x _ ↦ by
    let ψ : ℂ → ℂ := H₂ ∘ UpperHalfPlane.ofComplex
    have hψ_at : HasDerivAt ψ (deriv ψ ((x : ℂ) + Complex.I * y)) ((x : ℂ) + Complex.I * y) :=
      (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hH₂_mdiff
        (hy_im x)).differentiableAt.hasDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + Complex.I * y) (1 : ℂ) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (Complex.I * y)
    have hcomp : HasDerivAt (fun t : ℝ ↦ ψ ((t : ℂ) + Complex.I * y))
        (deriv ψ ((x : ℂ) + Complex.I * y)) x := by
      simpa [Function.comp_def, one_smul] using hψ_at.scomp x hline
    have hd_val : deriv ψ ((x : ℂ) + Complex.I * y) =
        c * (⇑aperyF ∣[(4 : ℤ)] cuspHalfSL)
          (UpperHalfPlane.ofComplex ((x : ℂ) + Complex.I * y)) := by
      rw [← hbol, Derivative.normalizedDerivOfComplex, coe_ofComplex_eq (hy_im x)]
      change deriv ψ ((x : ℂ) + Complex.I * y) = c * (c⁻¹ * deriv ψ ((x : ℂ) + Complex.I * y))
      rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
    exact hd_val ▸ hcomp
  have hF_mdiff : MDiff (⇑aperyF ∣[(4 : ℤ)] cuspHalfSL) := by
    rw [ModularForm.SL_slash]
    exact (ModularFormClass.holo aperyF).slash 4 _
  have hcont_ray : Continuous (fun t : ℝ ↦ UpperHalfPlane.ofComplex ((t : ℂ) + Complex.I * y)) :=
    UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr <|
      (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) + Complex.I * y).congr fun t ↦
        (coe_ofComplex_eq (hy_im t)).symm
  have hcont_int : Continuous (fun t : ℝ ↦
      c * (⇑aperyF ∣[(4 : ℤ)] cuspHalfSL) (UpperHalfPlane.ofComplex ((t : ℂ) + Complex.I * y))) :=
    continuous_const.mul (hF_mdiff.continuous.comp hcont_ray)
  have hint :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_int.intervalIntegrable 0 3)
  have hper_eq : H₂ (UpperHalfPlane.ofComplex (((3 : ℝ) : ℂ) + Complex.I * y)) =
      H₂ (UpperHalfPlane.ofComplex (((0 : ℝ) : ℂ) + Complex.I * y)) := by
    have hp := hH₂_per (Complex.I * y)
    simp only [Function.comp_apply] at hp
    simpa [add_comm] using hp
  rw [intervalIntegral.integral_const_mul, hper_eq, sub_self, mul_eq_zero] at hint
  exact hint.resolve_left hc_ne

/-- **Non-extension of `aperyHSeriesC`**: the radius of convergence of `aperyHSeriesC` cannot
strictly exceed `(√2 + 1)^4`. -/
theorem not_lt_radius_aperyHSeriesC :
    ¬ ENNReal.ofReal ((Real.sqrt 2 + 1) ^ 4) < aperyHSeriesC.radius := by
  intro hrho
  obtain ⟨R₀, hR₀_gt, hR₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hrho
  let R : ℝ := (R₀ : ℝ)
  have hR₀_eq : (R₀ : ℝ≥0∞) = ENNReal.ofReal R := ENNReal.ofReal_coe_nnreal.symm
  have h0 : (0 : ℝ≥0∞) < ENNReal.ofReal ((Real.sqrt 2 + 1) ^ 4) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hR₀_pos : 0 < R := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (h0.trans hR₀_gt))
  have hR_gt : (Real.sqrt 2 + 1) ^ 4 < R :=
    (ENNReal.ofReal_lt_ofReal_iff hR₀_pos).mp (hR₀_eq ▸ hR₀_gt)
  have hle : ENNReal.ofReal R ≤ aperyHSeriesC.radius := hR₀_eq ▸ hR₀_lt.le
  obtain ⟨B, hB⟩ := (UpperHalfPlane.atImInfty_mem _).mp <|
    aperyF_slash_cuspHalfSL_tendsto_const (Metric.closedBall_mem_nhds (-2 / 3 : ℂ)
      (by norm_num : (0 : ℝ) < 1 / 2))
  let y : ℝ := max B 1
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hBy : B ≤ y := le_max_left B 1
  have hy_im : ∀ x : ℝ, 0 < ((x : ℂ) + Complex.I * y).im := fun x ↦ by simpa using hy_pos
  let f : ℝ → ℂ := fun x ↦
    (⇑aperyF ∣[(4 : ℤ)] cuspHalfSL) (UpperHalfPlane.ofComplex ((x : ℂ) + Complex.I * y))
  have hf_cont : Continuous f := by
    have hF_mdiff : MDiff (⇑aperyF ∣[(4 : ℤ)] cuspHalfSL) := by
      rw [ModularForm.SL_slash]
      exact (ModularFormClass.holo aperyF).slash 4 _
    have hray : Continuous (fun t : ℝ ↦ UpperHalfPlane.ofComplex ((t : ℂ) + Complex.I * y)) :=
      UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr <|
        (by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) + Complex.I * y).congr fun t ↦
          (coe_ofComplex_eq (hy_im t)).symm
    exact hF_mdiff.continuous.comp hray
  have hf_int0 : ∫ x in (0 : ℝ)..3, f x = 0 :=
    integral_aperyF_slash_cuspHalfSL_eq_zero hR_gt hle hy_pos
  have hbound : ∀ x ∈ Set.uIoc (0 : ℝ) 3, ‖f x - (-2 / 3 : ℂ)‖ ≤ (1 / 2 : ℝ) := fun x _ ↦ by
    have him : B ≤ (UpperHalfPlane.ofComplex ((x : ℂ) + Complex.I * y)).im := by
      rw [← UpperHalfPlane.coe_im, coe_ofComplex_eq (hy_im x)]
      simpa using hBy
    simpa [f, Metric.mem_closedBall, Complex.dist_eq] using hB _ him
  have hnorm_le : ‖∫ x in (0 : ℝ)..3, (f x - (-2 / 3 : ℂ))‖ ≤ (1 / 2 : ℝ) * |(3 : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hint_sub : ∫ x in (0 : ℝ)..3, (f x - (-2 / 3 : ℂ)) = (2 : ℂ) := by
    rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable 0 3)
      (continuous_const.intervalIntegrable 0 3), hf_int0, intervalIntegral.integral_const,
      sub_zero, Complex.real_smul]
    norm_num
  rw [hint_sub, Complex.norm_ofNat] at hnorm_le
  norm_num at hnorm_le

end Papers.arxiv_2607_17123
