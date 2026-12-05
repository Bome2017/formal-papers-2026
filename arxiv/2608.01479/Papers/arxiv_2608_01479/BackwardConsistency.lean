module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola F. Zaugg, Lech A. Grzelak, "The
   VIX-Derived Volatility Model: A VIX-first Joint SPX-VIX Framework", arXiv:2608.01479 (v1),
   https://arxiv.org/abs/2608.01479v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01479.Defs
public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.MarkovianBSDEDiffusion.FeynmanKac
public import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeLine

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.BrownianMotion.Martingale

/-!
# Backward Consistency of the VIX-Derived Volatility Coupling Function

Formalizes the tower property, rolling-window Feynman–Kac PDE, backward consistency relation,
polynomial-growth parabolic uniqueness, backward consistency lemma, and a non-degenerate
Brownian joint witness for `arXiv:2608.01479v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2608_01479.rollingVarianceIntegral_ae_eq_of_isConsistentVDV`
* `Papers.arxiv_2608_01479.fixedHorizonVarianceIntegral_hasDerivAt_s`,
  `Papers.arxiv_2608_01479.fixedHorizonVarianceIntegral_pde`
* `Papers.arxiv_2608_01479.rollingVarianceIntegral_hasDerivAt_t`,
  `Papers.arxiv_2608_01479.rollingVarianceIntegral_pde`
* `Papers.arxiv_2608_01479.hasVDVBackwardRelation_of_rollingVarianceIntegral_eq`
* `Papers.arxiv_2608_01479.consistentTerminalCurve_backward_consistency`,
  `Papers.arxiv_2608_01479.consistentTerminalCurve_backward_consistency_ae`,
  `Papers.arxiv_2608_01479.exists_backwardConsistency_joint_witness`

## Source correspondence

* `main_after_refactor.tex` (`arXiv:2608.01479v1`), Section 2.2
  (`sec:coupling`, `lem:rolling`, `eq:diff_1`, `eq:backwards_main`, `lem:consistent`,
  lines 282–398).

## Formalization Notes

None in Section 2.2.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal Topology Interval

namespace Papers.arxiv_2608_01479

/-! ### 1. Tower Property for `I_t(X_t) = \Theta X_t^2` -/

/-- Tower property (`L337–342`): `\Theta X_t^2 = I_t(X_t)` almost surely. -/
theorem rollingVarianceIntegral_ae_eq_of_isConsistentVDV {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {Q : ℝ → ℝ → Kernel ℝ ℝ}
    {t₀ : ℝ≥0} {Θ : ℝ} {X : ℝ≥0 → Ω → ℝ} {ψ : ℝ → ℝ → ℝ} (hcons : IsConsistentVDV ℱ P t₀ Θ X ψ)
    {t : ℝ≥0} (ht : t₀ ≤ t) (hmX : Measurable[ℱ t] (X t)) (hmarkov : P[fun ω ↦
      ∫ u in (t : ℝ)..((t : ℝ) + Θ), ψ u (X u.toNNReal ω) |
      MeasurableSpace.comap (X t) inferInstance] =ᵐ[P]
      fun ω ↦ rollingVarianceIntegral Q ψ Θ t (X t ω)) :
    (fun ω ↦ Θ * X t ω ^ 2) =ᵐ[P] fun ω ↦ rollingVarianceIntegral Q ψ Θ t (X t ω) := by
  obtain ⟨hΘ, hce_all⟩ := isConsistentVDV_iff.mp hcons; have hce := hce_all t ht
  have hself : P[fun ω ↦ Θ * X t ω ^ 2 | MeasurableSpace.comap (X t) inferInstance] =
      fun ω ↦ Θ * X t ω ^ 2 :=
    condExp_of_stronglyMeasurable (hmX.comap_le.trans (ℱ.le t)) ((continuous_const.mul
      (continuous_pow 2)).measurable.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
      ((integrable_condExp.congr hce.symm).const_mul Θ)
  have hfav_eq : (Θ • forwardAvgVariance Θ (fun u ω' ↦ ψ (u : ℝ) (X u ω')) t) =
      fun ω ↦ ∫ u in (t : ℝ)..((t : ℝ) + Θ), ψ u (X u.toNNReal ω) := by
    ext ω; simp only [Pi.smul_apply, smul_eq_mul, forwardAvgVariance_apply, ← mul_assoc,
      mul_inv_cancel₀ hΘ.ne', one_mul]
    exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le (by linarith)] at hu; rw [Real.coe_toNNReal u (t.coe_nonneg.trans hu.1)]
  have hmul_ft : (fun ω ↦ Θ * X t ω ^ 2) =ᵐ[P]
      P[fun ω ↦ ∫ u in (t : ℝ)..((t : ℝ) + Θ), ψ u (X u.toNNReal ω) | ℱ t] := by
    rw [← hfav_eq]; exact EventuallyEq.trans (hce.mono fun ω hω ↦ congrArg (Θ * ·) hω)
      (condExp_smul Θ _ (ℱ t)).symm
  exact (EventuallyEq.of_eq hself.symm).trans ((condExp_congr_ae hmul_ft).trans
    ((condExp_condExp_of_le (μ := P) hmX.comap_le (ℱ.le t)).trans hmarkov))

/-! ### 2. Feynman–Kac PDE for `W(s, t, x)` and Lemma `lem:rolling` -/

private lemma tendsto_inv_mul_intervalIntegral_zero_right {f : ℝ → ℝ} {c δ : ℝ}
    (hδ : 0 < δ) (hint : IntervalIntegrable f volume 0 δ) (hcont : Tendsto f (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun h ↦ h⁻¹ * ∫ r in (0 : ℝ)..h, f r) (𝓝[>] 0) (𝓝 c) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hcont (ε / 2) (half_pos hε)
  refine ⟨min δ η, lt_min hδ hη_pos, fun h hh hd ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hh] at hd
  have hih : IntervalIntegrable f volume 0 h := hint.mono_set (by
    rw [uIcc_of_le hh.le, uIcc_of_le hδ.le]
    exact Icc_subset_Icc_right (hd.trans_le (min_le_left _ _)).le)
  have hnorm : ‖∫ r in (0 : ℝ)..h, (f r - c)‖ ≤ (ε / 2) * h := by
    simpa only [sub_zero, abs_of_pos hh] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := h) (f := fun r ↦ f r - c) (C := ε / 2) fun r hr ↦ by
        rw [uIoc_of_le hh.le] at hr; refine (hη hr.1 ?_).le
        rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; linarith [hr.2, min_le_right δ η]
  rw [Real.dist_eq, show h⁻¹ * (∫ r in (0 : ℝ)..h, f r) - c = h⁻¹ * ∫ r in (0 : ℝ)..h, (f r - c)
    by rw [intervalIntegral.integral_sub hih intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [hh.ne'],
    abs_mul, abs_of_pos (inv_pos.mpr hh), ← Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hh.le)).trans_lt (by
    rw [mul_left_comm, inv_mul_cancel₀ hh.ne', mul_one]; exact half_lt_self hε)

/-- Fundamental theorem of calculus for `s ↦ W(s, t, x)` (`L320`). -/
theorem fixedHorizonVarianceIntegral_hasDerivAt_s (Q : ℝ → ℝ → Kernel ℝ ℝ) (ψ : ℝ → ℝ → ℝ)
    {a b s t x : ℝ} (hs : s ∈ Ioo a b)
    (hint : IntervalIntegrable (fun u ↦ twoParamSemigroupOp Q t u (ψ u) x) volume t s)
    (hcont : ContinuousOn (fun u ↦ twoParamSemigroupOp Q t u (ψ u) x) (Icc a b)) :
    HasDerivAt (fun s' ↦ fixedHorizonVarianceIntegral Q ψ s' t x)
      (twoParamSemigroupOp Q t s (ψ s) x) s := by
  have hco := hcont.mono Ioo_subset_Icc_self
  simpa only [fixedHorizonVarianceIntegral_apply] using intervalIntegral.integral_hasDerivAt_right
    hint (hco.stronglyMeasurableAtFilter isOpen_Ioo s hs)
    (hco.continuousAt (Ioo_mem_nhds hs.1 hs.2))

/-- Chapman–Kolmogorov and Fubini decomposition for `W(s, t, x)`. -/
theorem fixedHorizonVarianceIntegral_chapman_step {Q : ℝ → ℝ → Kernel ℝ ℝ}
    (hQ : IsTwoParamMarkovSemigroup Q) (ψ : ℝ → ℝ → ℝ) {s t h x : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h)
    (hths : t + h ≤ s) (hψ_int : ∀ u ∈ Ioc (t + h) s, Integrable (ψ u) (Q t u x))
    (hprod_int : Integrable (Function.uncurry fun u y ↦ twoParamSemigroupOp Q (t + h) u (ψ u) y)
      ((volume.restrict (Ioc (t + h) s)).prod (Q t (t + h) x)))
    (hint₁ : IntervalIntegrable (fun u ↦ twoParamSemigroupOp Q t u (ψ u) x) volume t (t + h))
    (hint₂ : IntervalIntegrable (fun u ↦ twoParamSemigroupOp Q t u (ψ u) x) volume (t + h) s) :
    fixedHorizonVarianceIntegral Q ψ s t x =
      (∫ u in t..(t + h), twoParamSemigroupOp Q t u (ψ u) x) +
        twoParamSemigroupOp Q t (t + h) (fixedHorizonVarianceIntegral Q ψ s (t + h)) x := by
  have : IsMarkovKernel (Q t (t + h)) := hQ.isMarkovKernel ht (by linarith)
  rw [fixedHorizonVarianceIntegral_apply, ← intervalIntegral.integral_add_adjacent_intervals
    hint₁ hint₂, intervalIntegral.integral_of_le hths, setIntegral_congr_fun measurableSet_Ioc
      (fun u hu ↦ by rw [twoParamSemigroupOp_comp hQ ht (by linarith) hu.1.le (hψ_int u hu),
        twoParamSemigroupOp_apply]), MeasureTheory.integral_integral_swap hprod_int,
    twoParamSemigroupOp_apply]
  exact congrArg _ (integral_congr_ae (.of_forall fun y ↦ by
    rw [fixedHorizonVarianceIntegral_apply, intervalIntegral.integral_of_le hths]))

/-- Fixed-horizon Feynman–Kac PDE (`L314`) via `SolvesSpaceTimeDynkinOn`, C-K, Fubini, and DCT. -/
theorem fixedHorizonVarianceIntegral_pde {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {Q : ℝ → ℝ → Kernel ℝ ℝ}
    (hQ : IsTwoParamMarkovSemigroup Q) (μ σ ψ : ℝ → ℝ → ℝ) {s t x : ℝ} {T : ℝ≥0}
    {X : ℝ≥0 → Ω → ℝ} (ht0 : 0 ≤ t) (hts : t < s) (hT_pos : 0 < (T : ℝ)) (hTs : t + (T : ℝ) ≤ s)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = x)
    (hX_cont : ∀ᵐ ω ∂P, ContinuousWithinAt (fun r : ℝ ↦ X r.toNNReal ω) (Ici 0) 0)
    (hX_meas : ∀ h ∈ Ioc 0 (T : ℝ), AEMeasurable (X h.toNNReal) P)
    (hX_law : ∀ h ∈ Ioc 0 (T : ℝ), Measure.map (X h.toNNReal) P = Q t (t + h) x)
    (hDynkin : SolvesSpaceTimeDynkinOn (fun r y ↦ μ (t + r) y) (fun r y ↦ σ (t + r) y) ℱ P T X
      (fun r y ↦ fixedHorizonVarianceIntegral Q ψ s (t + r) y))
    (hW_cont_x : ∀ h ∈ Ioc 0 (T : ℝ), Continuous (fixedHorizonVarianceIntegral Q ψ s (t + h)))
    (hψ_int : ∀ h ∈ Ioc 0 (T : ℝ), ∀ u ∈ Ioc (t + h) s, Integrable (ψ u) (Q t u x))
    (hprod_int : ∀ h ∈ Ioc 0 (T : ℝ), Integrable (Function.uncurry fun u y ↦
      twoParamSemigroupOp Q (t + h) u (ψ u) y)
      ((volume.restrict (Ioc (t + h) s)).prod (Q t (t + h) x)))
    (hQψ_cont : ContinuousOn (fun u ↦ twoParamSemigroupOp Q t u (ψ u) x) (Icc t s))
    (hG_cont : ContinuousWithinAt (Function.uncurry
      (spaceTimeItoGenerator μ σ (fixedHorizonVarianceIntegral Q ψ s))) (Ici t ×ˢ univ) (t, x))
    (hdom : ∃ δ ∈ Ioc 0 (T : ℝ), ∃ M : Ω → ℝ, Integrable M P ∧ ∀ᵐ ω ∂P, ∀ r ∈ Icc 0 δ,
      |spaceTimeItoGenerator μ σ (fixedHorizonVarianceIntegral Q ψ s) (t + r) (X r.toNNReal ω)| ≤
        M ω) :
    deriv (fun r ↦ fixedHorizonVarianceIntegral Q ψ s r x) t +
      itoGenerator (μ t) (σ t) (fixedHorizonVarianceIntegral Q ψ s t) x + ψ t x = 0 := by
  let W := fixedHorizonVarianceIntegral Q ψ; let G := spaceTimeItoGenerator μ σ (W s)
  have hshift (r y) : spaceTimeItoGenerator (fun r' y' ↦ μ (t + r') y')
      (fun r' y' ↦ σ (t + r') y') (fun r' y' ↦ W s (t + r') y') r y = G (t + r) y := by
    simp only [G, spaceTimeItoGenerator_apply, itoGenerator_apply]
    rw [deriv_comp_const_add (fun r' ↦ W s r' y) t r]
  have hid_eq : ∀ h ∈ Ioc 0 (T : ℝ), h⁻¹ * (∫ u in t..(t + h),
      twoParamSemigroupOp Q t u (ψ u) x) +
      ∫ ω, h⁻¹ * (∫ r in (0 : ℝ)..h, G (t + r) (X r.toNNReal ω)) ∂P = 0 := fun h hh ↦ by
    have hdyn := hDynkin.integral_eval_sub_eq (Real.toNNReal_le_iff_le_coe.mpr hh.2)
    have hths : t + h ≤ s := by linarith [hh.2, hTs]
    have hm := (integral_map (hX_meas h hh)
      (by rw [hX_law h hh]; exact (hW_cont_x h hh).aestronglyMeasurable)).symm
    have hae : (fun ω ↦ W s (t + 0) (X 0 ω)) =ᵐ[P] fun _ ↦ W s t x :=
      hX0.mono fun ω hω ↦ by simp only [hω, add_zero]
    have hck := fixedHorizonVarianceIntegral_chapman_step hQ ψ ht0 hh.1.le hths (hψ_int h hh)
      (hprod_int h hh) ((hQψ_cont.mono (Icc_subset_Icc le_rfl hths)).intervalIntegrable_of_Icc
        (by linarith [hh.1]))
      ((hQψ_cont.mono (Icc_subset_Icc (by linarith [hh.1]) le_rfl)).intervalIntegrable_of_Icc hths)
    have hrhs : (∫ ω, (∫ r in (0 : ℝ)..h, spaceTimeItoGenerator (fun r' y' ↦ μ (t + r') y')
          (fun r' y' ↦ σ (t + r') y') (fun r' y' ↦ W s (t + r') y') r (X r.toNNReal ω)) ∂P) =
        ∫ ω, (∫ r in (0 : ℝ)..h, G (t + r) (X r.toNNReal ω)) ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ intervalIntegral.integral_congr fun r _ ↦ hshift r _)
    rw [hX_law h hh] at hm; rw [twoParamSemigroupOp_apply] at hck
    rw [Real.coe_toNNReal h hh.1.le, hm, integral_congr_ae hae, integral_const, probReal_univ,
      one_smul, hrhs] at hdyn
    dsimp only [W] at hdyn; rw [integral_const_mul, ← mul_add, show (∫ u in t..(t + h),
      twoParamSemigroupOp Q t u (ψ u) x) + (∫ ω, (∫ r in (0 : ℝ)..h,
      G (t + r) (X r.toNNReal ω)) ∂P) = 0 by linarith [hck, hdyn], mul_zero]
  have hcomp : ContinuousOn (fun r ↦ twoParamSemigroupOp Q t (t + r) (ψ (t + r)) x)
      (Icc 0 (s - t)) := hQψ_cont.comp (by fun_prop : Continuous fun r : ℝ ↦ t + r).continuousOn
    fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hcw := (hcomp.continuousWithinAt ⟨le_rfl, (sub_pos.mpr hts).le⟩).tendsto
  rw [add_zero, twoParamSemigroupOp_apply, hQ.self_eq_id ht0, Kernel.id_apply,
    integral_dirac] at hcw
  have hlim_psi : Tendsto (fun h ↦ h⁻¹ * ∫ u in t..(t + h), twoParamSemigroupOp Q t u (ψ u) x)
      (𝓝[>] 0) (𝓝 (ψ t x)) := by
    simp_rw [fun h : ℝ ↦ show (∫ u in t..(t + h), twoParamSemigroupOp Q t u (ψ u) x) =
      ∫ r in (0 : ℝ)..h, twoParamSemigroupOp Q t (t + r) (ψ (t + r)) x by simpa using
        (intervalIntegral.integral_comp_add_left (fun u ↦ twoParamSemigroupOp Q t u (ψ u) x)
          t (a := 0) (b := h)).symm]
    exact tendsto_inv_mul_intervalIntegral_zero_right (sub_pos.mpr hts)
      (hcomp.intervalIntegrable_of_Icc (sub_nonneg.mpr hts.le))
      (hcw.mono_left (nhdsWithin_le_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsGT (sub_pos.mpr hts)) Ioo_subset_Icc_self)))
  obtain ⟨δ, ⟨hδ_pos, hδ_le⟩, M, hM_int, hM_bound⟩ := hdom
  have hae_int_δ := hDynkin.ae_intervalIntegrable (Real.toNNReal_le_iff_le_coe.mpr hδ_le)
  rw [Real.coe_toNNReal δ hδ_pos.le] at hae_int_δ
  have hlim_G := tendsto_integral_filter_of_dominated_convergence M (by
    filter_upwards [Ioo_mem_nhdsGT hT_pos] with h hh
    have hg := hDynkin.integrable_generator_integral (Real.toNNReal_le_iff_le_coe.mpr hh.2.le)
    rw [Real.coe_toNNReal h hh.1.le] at hg
    exact (hg.congr (.of_forall fun ω ↦ intervalIntegral.integral_congr fun r _ ↦
      hshift r _)).aestronglyMeasurable.const_mul h⁻¹) (by
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with h hh; filter_upwards [hM_bound] with ω hω
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := h)
      (f := fun r ↦ G (t + r) (X r.toNNReal ω)) (C := M ω) fun r hr ↦ by
        rw [uIoc_of_le hh.1.le] at hr; exact hω r ⟨hr.1.le, hr.2.trans hh.2.le⟩
    rw [sub_zero, abs_of_pos hh.1] at hnorm
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh.1)]
    exact (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hh.1.le)).trans_eq
      (by field_simp [hh.1.ne'])) hM_int (by
    filter_upwards [hX0, hX_cont, hae_int_δ] with ω hω0 hω_cont hω_int
    have hpath : Tendsto (fun r : ℝ ↦ (t + r, X r.toNNReal ω)) (𝓝[>] 0)
        (𝓝[Ici t ×ˢ univ] (t, x)) := tendsto_nhdsWithin_iff.mpr ⟨by
      have h1 : Tendsto (fun r : ℝ ↦ t + r) (𝓝[>] 0) (𝓝 (t + 0)) :=
        (continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 := hω_cont.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      rw [add_zero] at h1; rw [Real.toNNReal_zero, hω0] at h2; exact h1.prodMk_nhds h2,
      by filter_upwards [self_mem_nhdsWithin] with r hr using
        ⟨le_add_of_nonneg_right (mem_Ioi.mp hr).le, mem_univ _⟩⟩
    exact tendsto_inv_mul_intervalIntegral_zero_right hδ_pos
      (hω_int.congr fun r _ ↦ hshift r _) (hG_cont.tendsto.comp hpath))
  rw [integral_const, probReal_univ, one_smul] at hlim_G
  have h0_eq := tendsto_nhds_unique tendsto_const_nhds ((hlim_psi.add hlim_G).congr' (by
    filter_upwards [Ioo_mem_nhdsGT hT_pos] with h hh using hid_eq h ⟨hh.1, hh.2.le⟩))
  rw [Function.uncurry_apply_pair, spaceTimeItoGenerator_apply] at h0_eq; linarith

/-- Moving-horizon derivative formula (`L324`). -/
theorem rollingVarianceIntegral_hasDerivAt_t (Q : ℝ → ℝ → Kernel ℝ ℝ) (ψ : ℝ → ℝ → ℝ)
    {a b Θ t x : ℝ} (ht : t ∈ Ioo a b) (hΘ : 0 < Θ)
    (hQψ_cont : ContinuousOn (Function.uncurry fun r u ↦ twoParamSemigroupOp Q r u (ψ u) x)
      (Icc a b ×ˢ Icc a (b + Θ)))
    (hW_diff : DifferentiableAt ℝ (fun r ↦ fixedHorizonVarianceIntegral Q ψ (t + Θ) r x) t) :
    HasDerivAt (fun r ↦ rollingVarianceIntegral Q ψ Θ r x)
      (deriv (fun r ↦ fixedHorizonVarianceIntegral Q ψ (t + Θ) r x) t +
        horizonExpectation Q ψ Θ t x) t := by
  let G_tail : ℝ → ℝ := fun r ↦ ∫ u in (t + Θ)..(r + Θ), twoParamSemigroupOp Q r u (ψ u) x
  let η : ℝ := min (min (t - a) (b - t)) Θ
  have hη_pos : 0 < η := lt_min (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)) hΘ
  have hr_bounds : ∀ {r : ℝ}, dist r t < η → r ∈ Icc a b ∧ |r - t| < Θ := fun {r} hr ↦ by
    rw [Real.dist_eq, abs_lt] at hr
    have h1 : η ≤ t - a := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : η ≤ b - t := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : η ≤ Θ := min_le_right _ _
    exact ⟨⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hcu_tail : ∀ {r : ℝ}, dist r t < η →
      ContinuousOn (fun u ↦ twoParamSemigroupOp Q r u (ψ u) x) (uIcc (t + Θ) (r + Θ)) :=
    fun {r} hr ↦ hQψ_cont.comp (by fun_prop : Continuous fun u : ℝ ↦ (r, u)).continuousOn
      fun u hu ↦ ⟨(hr_bounds hr).1, ⟨(le_min (by linarith [ht.1, hΘ])
        (by linarith [(hr_bounds hr).1.1, hΘ])).trans hu.1,
        hu.2.trans (max_le (by linarith [ht.2]) (by linarith [(hr_bounds hr).1.2]))⟩⟩
  have htail_deriv : HasDerivAt G_tail (horizonExpectation Q ψ Θ t x) t := by
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    have hmem : Icc a b ×ˢ Icc a (b + Θ) ∈ 𝓝 (t, t + Θ) := by
      rw [← mem_interior_iff_mem_nhds, interior_prod_eq, interior_Icc, interior_Icc]
      exact ⟨ht, ⟨by linarith [ht.1, hΘ], by linarith [ht.2]⟩⟩
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp (hQψ_cont.continuousAt hmem) (ε / 2) (half_pos hε)
    refine ⟨min δ η, lt_min hδ_pos hη_pos, fun r hr_ne hr_dist ↦ ?_⟩
    have hslope : slope G_tail t r - horizonExpectation Q ψ Θ t x = (r - t)⁻¹ * ∫ u in
        (t + Θ)..(r + Θ), (twoParamSemigroupOp Q r u (ψ u) x - horizonExpectation Q ψ Θ t x) := by
      rw [slope_def_field, div_eq_inv_mul, show G_tail t = 0 from intervalIntegral.integral_same,
        sub_zero, intervalIntegral.integral_sub (hcu_tail (hr_dist.trans_le
          (min_le_right δ η))).intervalIntegrable intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, show r + Θ - (t + Θ) = r - t by ring,
        mul_sub, inv_mul_cancel_left₀ (sub_ne_zero.mpr hr_ne)]
    have hnorm : ‖∫ u in (t + Θ)..(r + Θ), (twoParamSemigroupOp Q r u (ψ u) x -
          horizonExpectation Q ψ Θ t x)‖ ≤ (ε / 2) * |r - t| := by
      rw [show |r - t| = |(r + Θ) - (t + Θ)| by ring_nf]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
      have hu_dist : dist u (t + Θ) ≤ dist r t := by
        rw [Real.dist_eq, Real.dist_eq, abs_le]; have h0 := abs_nonneg (r - t)
        rcases mem_uIcc.mp (uIoc_subset_uIcc hu) with ⟨_, _⟩ | ⟨_, _⟩ <;>
          exact ⟨by linarith [neg_abs_le (r - t)], by linarith [le_abs_self (r - t)]⟩
      have hdist_pair : dist (r, u) (t, t + Θ) < δ := by
        rw [Prod.dist_eq]; exact max_lt (hr_dist.trans_le (min_le_left δ η))
          (hu_dist.trans_lt (hr_dist.trans_le (min_le_left δ η)))
      simpa only [Function.uncurry_apply_pair, Real.norm_eq_abs, ← Real.dist_eq,
        horizonExpectation_apply] using (hδ hdist_pair).le
    rw [Real.dist_eq, hslope, abs_mul, abs_inv, ← Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (abs_nonneg _))).trans_lt (by
      rw [mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.mpr (sub_ne_zero.mpr hr_ne)), mul_one]
      linarith)
  have hdecomp : (fun r ↦ rollingVarianceIntegral Q ψ Θ r x) =ᶠ[𝓝 t]
      fun r ↦ fixedHorizonVarianceIntegral Q ψ (t + Θ) r x + G_tail r := by
    filter_upwards [Metric.ball_mem_nhds t hη_pos] with r hr
    have hr' := Metric.mem_ball.mp hr; obtain ⟨hr_ab, hr_Θ⟩ := hr_bounds hr'; rw [abs_lt] at hr_Θ
    have hcu_main : ContinuousOn (fun u ↦ twoParamSemigroupOp Q r u (ψ u) x) (uIcc r (t + Θ)) :=
      hQψ_cont.comp (by fun_prop : Continuous fun u : ℝ ↦ (r, u)).continuousOn fun u hu ↦ by
        rw [uIcc_of_le (by linarith)] at hu
        exact ⟨hr_ab, ⟨hr_ab.1.trans hu.1, hu.2.trans (by linarith [ht.2])⟩⟩
    rw [rollingVarianceIntegral_apply, fixedHorizonVarianceIntegral_apply]
    exact (intervalIntegral.integral_add_adjacent_intervals
      hcu_main.intervalIntegrable (hcu_tail hr').intervalIntegrable).symm
  exact (hW_diff.hasDerivAt.add htail_deriv).congr_of_eventuallyEq hdecomp

/-- Rolling-window backward equation (`lem:rolling`, `eq:diff_1`, lines 293–335). -/
theorem rollingVarianceIntegral_pde {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {Q : ℝ → ℝ → Kernel ℝ ℝ}
    (hQ : IsTwoParamMarkovSemigroup Q) (μ σ ψ : ℝ → ℝ → ℝ) {a b Θ t x : ℝ} {T : ℝ≥0}
    {X : ℝ≥0 → Ω → ℝ} (ha : 0 ≤ a) (ht : t ∈ Ioo a b) (hΘ : 0 < Θ) (hT_pos : 0 < (T : ℝ))
    (hTs : (T : ℝ) ≤ Θ) (hX0 : ∀ᵐ ω ∂P, X 0 ω = x)
    (hX_cont : ∀ᵐ ω ∂P, ContinuousWithinAt (fun r : ℝ ↦ X r.toNNReal ω) (Ici 0) 0)
    (hX_meas : ∀ h ∈ Ioc 0 (T : ℝ), AEMeasurable (X h.toNNReal) P)
    (hX_law : ∀ h ∈ Ioc 0 (T : ℝ), Measure.map (X h.toNNReal) P = Q t (t + h) x)
    (hDynkin : SolvesSpaceTimeDynkinOn (fun r y ↦ μ (t + r) y) (fun r y ↦ σ (t + r) y) ℱ P T X
      (fun r y ↦ fixedHorizonVarianceIntegral Q ψ (t + Θ) (t + r) y))
    (hW_diff : DifferentiableAt ℝ (fun r ↦ fixedHorizonVarianceIntegral Q ψ (t + Θ) r x) t)
    (hW_cont_x : ∀ h ∈ Ioc 0 (T : ℝ),
      Continuous (fixedHorizonVarianceIntegral Q ψ (t + Θ) (t + h)))
    (hψ_int : ∀ h ∈ Ioc 0 (T : ℝ), ∀ u ∈ Ioc (t + h) (t + Θ), Integrable (ψ u) (Q t u x))
    (hprod_int : ∀ h ∈ Ioc 0 (T : ℝ), Integrable (Function.uncurry fun u y ↦
      twoParamSemigroupOp Q (t + h) u (ψ u) y)
      ((volume.restrict (Ioc (t + h) (t + Θ))).prod (Q t (t + h) x)))
    (hQψ_cont : ContinuousOn (Function.uncurry fun r u ↦ twoParamSemigroupOp Q r u (ψ u) x)
      (Icc a b ×ˢ Icc a (b + Θ)))
    (hG_cont : ContinuousWithinAt (Function.uncurry (spaceTimeItoGenerator μ σ
      (fixedHorizonVarianceIntegral Q ψ (t + Θ)))) (Ici t ×ˢ univ) (t, x))
    (hdom : ∃ δ ∈ Ioc 0 (T : ℝ), ∃ M : Ω → ℝ, Integrable M P ∧ ∀ᵐ ω ∂P, ∀ r ∈ Icc 0 δ,
      |spaceTimeItoGenerator μ σ (fixedHorizonVarianceIntegral Q ψ (t + Θ)) (t + r)
        (X r.toNNReal ω)| ≤ M ω) :
    deriv (fun r ↦ rollingVarianceIntegral Q ψ Θ r x) t +
      μ t x * deriv (rollingVarianceIntegral Q ψ Θ t) x +
      (1 / 2 : ℝ) * σ t x ^ 2 * deriv (deriv (rollingVarianceIntegral Q ψ Θ t)) x +
      ψ t x - horizonExpectation Q ψ Θ t x = 0 := by
  have hpde := fixedHorizonVarianceIntegral_pde hQ μ σ ψ (s := t + Θ) (ha.trans ht.1.le)
    (by linarith) hT_pos (by linarith) hX0 hX_cont hX_meas hX_law hDynkin hW_cont_x hψ_int
    hprod_int (hQψ_cont.comp (by fun_prop : Continuous fun u : ℝ ↦ (t, u)).continuousOn
      fun u hu ↦ ⟨⟨ht.1.le, ht.2.le⟩, ⟨ht.1.le.trans hu.1, by linarith [hu.2, ht.2]⟩⟩)
    hG_cont hdom
  rw [(rollingVarianceIntegral_hasDerivAt_t Q ψ ht hΘ hQψ_cont hW_diff).deriv,
    rollingVarianceIntegral_def]; rw [itoGenerator_apply] at hpde; linarith

/-! ### 3. Backward Consistency Relation (`eq:backwards_main`) -/

/-- Corollary (`eq:backwards_main`, L344–357): `I_r(y) = \Theta y^2` near `(t, x)` implies
`\psi_t(x) = \phi_t(x) - \Theta(2 x \mu + \sigma^2)`. -/
theorem hasVDVBackwardRelation_of_rollingVarianceIntegral_eventuallyEq {Q : ℝ → ℝ → Kernel ℝ ℝ}
    {Θ : ℝ} {μ σ ψ : ℝ → ℝ → ℝ} {t x : ℝ}
    (ht_eq : (fun r ↦ rollingVarianceIntegral Q ψ Θ r x) =ᶠ[𝓝 t] fun _ ↦ Θ * x ^ 2)
    (hx_eq : rollingVarianceIntegral Q ψ Θ t =ᶠ[𝓝 x] fun y ↦ Θ * y ^ 2)
    (hpde : deriv (fun r ↦ rollingVarianceIntegral Q ψ Θ r x) t +
      μ t x * deriv (rollingVarianceIntegral Q ψ Θ t) x +
      (1 / 2 : ℝ) * σ t x ^ 2 * deriv (deriv (rollingVarianceIntegral Q ψ Θ t)) x +
      ψ t x - horizonExpectation Q ψ Θ t x = 0) :
    HasVDVBackwardRelation Q Θ μ σ ψ t x := by
  have hd (y : ℝ) : HasDerivAt (fun z : ℝ ↦ Θ * z ^ 2) (2 * Θ * y) y := by
    convert ((hasDerivAt_id' y).pow 2).const_mul Θ using 1; ring
  have hdxx : deriv (deriv (rollingVarianceIntegral Q ψ Θ t)) x = 2 * Θ := by
    rw [hx_eq.deriv.deriv_eq, show deriv (fun y : ℝ ↦ Θ * y ^ 2) = fun y ↦ 2 * Θ * y from
      funext fun y ↦ (hd y).deriv, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
  rw [ht_eq.deriv_eq, deriv_const, hx_eq.deriv_eq.trans (hd x).deriv, hdxx] at hpde
  rw [hasVDVBackwardRelation_iff]; linarith

/-- Global/open-interval form of `eq:backwards_main`. -/
theorem hasVDVBackwardRelation_of_rollingVarianceIntegral_eq {Q : ℝ → ℝ → Kernel ℝ ℝ} {Θ : ℝ}
    {μ σ ψ : ℝ → ℝ → ℝ} {a b t x : ℝ} (ht : t ∈ Ioo a b)
    (hI : ∀ r ∈ Ioo a b, ∀ y, rollingVarianceIntegral Q ψ Θ r y = Θ * y ^ 2)
    (hpde : deriv (fun r ↦ rollingVarianceIntegral Q ψ Θ r x) t +
      μ t x * deriv (rollingVarianceIntegral Q ψ Θ t) x +
      (1 / 2 : ℝ) * σ t x ^ 2 * deriv (deriv (rollingVarianceIntegral Q ψ Θ t)) x +
      ψ t x - horizonExpectation Q ψ Θ t x = 0) :
    HasVDVBackwardRelation Q Θ μ σ ψ t x :=
  hasVDVBackwardRelation_of_rollingVarianceIntegral_eventuallyEq
    (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr using hI r hr x)
    (.of_forall fun y ↦ hI t ht y) hpde

/-! ### 4. Polynomial-Growth Backward Parabolic Uniqueness and `lem:consistent` -/

private def polyWeight (p : ℕ) (x : ℝ) : ℝ := (1 + x ^ 2) ^ (p + 1)
private lemma contDiff_polyWeight (p : ℕ) : ContDiff ℝ 2 (polyWeight p) := by
  unfold polyWeight; fun_prop

private lemma deriv_polyWeight (p : ℕ) (x : ℝ) :
    deriv (polyWeight p) x = 2 * ((p : ℝ) + 1) * x * (1 + x ^ 2) ^ p := by
  have hb : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    convert (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id' x).pow 2) using 1; ring
  exact ((hb.pow (p + 1)).congr_deriv (by simp; ring) :
    HasDerivAt (polyWeight p) (2 * ((p : ℝ) + 1) * x * (1 + x ^ 2) ^ p) x).deriv

private lemma deriv_deriv_polyWeight_bounds (p : ℕ) (x : ℝ) :
    0 ≤ deriv (deriv (polyWeight p)) x ∧ (1 + x ^ 2) * deriv (deriv (polyWeight p)) x ≤
      (4 * (p : ℝ) + 2) * ((p : ℝ) + 1) * polyWeight p x := by
  have hAB : HasDerivAt (fun y : ℝ ↦ (2 * ((p : ℝ) + 1) * y) * (1 + y ^ 2) ^ p)
      (2 * ((p : ℝ) + 1) * (1 + x ^ 2) ^ p +
        4 * ((p : ℝ) + 1) * (p : ℝ) * x ^ 2 * (1 + x ^ 2) ^ (p - 1)) x := by
    have hA : HasDerivAt (fun y : ℝ ↦ 2 * ((p : ℝ) + 1) * y) (2 * ((p : ℝ) + 1)) x := by
      convert (hasDerivAt_id' x).const_mul (2 * ((p : ℝ) + 1)) using 1; ring
    have hb : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
      convert (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id' x).pow 2) using 1; ring
    exact (hA.mul (hb.pow p)).congr_deriv (by simp only [Pi.pow_apply]; ring)
  rw [show deriv (polyWeight p) = _ from funext (deriv_polyWeight p), hAB.deriv]
  refine ⟨by positivity, ?_⟩
  have hp : (p : ℝ) * (1 + x ^ 2) ^ (p - 1) * (1 + x ^ 2) = (p : ℝ) * (1 + x ^ 2) ^ p := by
    cases p <;> simp [pow_succ, mul_assoc]
  have hle : 4 * ((p : ℝ) + 1) * x ^ 2 * ((p : ℝ) * (1 + x ^ 2) ^ p) ≤
      4 * ((p : ℝ) + 1) * (1 + x ^ 2) * ((p : ℝ) * (1 + x ^ 2) ^ p) := by gcongr; linarith
  linarith [show (1 + x ^ 2) * (2 * ((p : ℝ) + 1) * (1 + x ^ 2) ^ p + 4 * ((p : ℝ) + 1) * (p : ℝ) *
      x ^ 2 * (1 + x ^ 2) ^ (p - 1)) = 2 * ((p : ℝ) + 1) * polyWeight p x + 4 * ((p : ℝ) + 1) *
      x ^ 2 * ((p : ℝ) * (1 + x ^ 2) ^ p) by rw [← hp, polyWeight, pow_succ _ p]; ring,
    show 2 * ((p : ℝ) + 1) * polyWeight p x + 4 * ((p : ℝ) + 1) * (1 + x ^ 2) * ((p : ℝ) *
      (1 + x ^ 2) ^ p) = (4 * (p : ℝ) + 2) * ((p : ℝ) + 1) * polyWeight p x by
      rw [polyWeight, pow_succ _ p]; ring]

private lemma deriv_deriv_mul_at {f g : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) : deriv (deriv (fun y ↦ f y * g y)) x =
      deriv (deriv f) x * g x + 2 * deriv f x * deriv g x + f x * deriv (deriv g) x := by
  have hfe := (hf.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero
  have hge := (hg.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero
  have hf₂ := (hf.derivWithin (by norm_num)).differentiableAt one_ne_zero
  have hg₂ := (hg.derivWithin (by norm_num)).differentiableAt one_ne_zero
  have hd1 : deriv (fun y ↦ f y * g y) =ᶠ[𝓝 x] fun y ↦ deriv f y * g y + f y * deriv g y :=
    (hfe.and hge).mono fun y ⟨hyf, hyg⟩ ↦ deriv_fun_mul hyf hyg
  rw [hd1.deriv_eq, deriv_fun_add (hf₂.fun_mul hge.self_of_nhds) (hfe.self_of_nhds.fun_mul hg₂),
    deriv_fun_mul hf₂ hge.self_of_nhds, deriv_fun_mul hfe.self_of_nhds hg₂]; ring

/-- Polynomial-growth backward parabolic uniqueness (`L395`): classical solutions of
`\partial_t w + \mu\,\partial_x w + \frac{1}{2}\sigma^2\,\partial_{xx} w = 0` on `[t₀, TF] × ℝ`
vanishing at `TF` with `|w(t, x)| ≤ C (1 + x^2)^p` vanish. -/
theorem eq_of_backward_parabolic_polyGrowth {t₀ TF Lam β C : ℝ} {p : ℕ} {μ σ w : ℝ → ℝ → ℝ}
    (ht₀ : t₀ < TF)
    (hσ : ∀ ⦃t⦄, t ∈ Ioo t₀ TF → ∀ x, (1 / 2 : ℝ) * σ t x ^ 2 ≤ Lam * (1 + x ^ 2))
    (hμ : ∀ ⦃t⦄, t ∈ Ioo t₀ TF → ∀ x, |μ t x| ≤ β * (1 + |x|))
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc t₀ TF ×ˢ univ))
    (hw_cd : ∀ ⦃t⦄, t ∈ Ioo t₀ TF → ∀ x, ContDiffAt ℝ 2 (w t) x)
    (hw_diff : ∀ ⦃t⦄, t ∈ Ioo t₀ TF → ∀ x, DifferentiableAt ℝ (fun s ↦ w s x) t)
    (hw_pde : ∀ ⦃t⦄, t ∈ Ioo t₀ TF → ∀ x, deriv (fun s ↦ w s x) t +
      μ t x * deriv (w t) x + (1 / 2 : ℝ) * σ t x ^ 2 * deriv (deriv (w t)) x = 0)
    (hw_term : ∀ x, w TF x = 0)
    (hw_growth : ∀ ⦃t⦄, t ∈ Icc t₀ TF → ∀ x, |w t x| ≤ C * (1 + x ^ 2) ^ p) :
    ∀ ⦃t⦄, t ∈ Icc t₀ TF → ∀ x, w t x = 0 := by
  let T : ℝ := TF - t₀; have hmid : (t₀ + TF) / 2 ∈ Ioo t₀ TF := ⟨by linarith, by linarith⟩
  have hLam_nonneg : 0 ≤ Lam := by have := hσ hmid 0; nlinarith [sq_nonneg (σ ((t₀ + TF) / 2) 0)]
  have hβ_nonneg : 0 ≤ β := (abs_nonneg _).trans (by simpa using hμ hmid 0)
  have hC_nonneg : 0 ≤ C := (abs_nonneg _).trans (by simpa using hw_growth ⟨ht₀.le, le_rfl⟩ 0)
  let q := polyWeight p; let z : ℝ → ℝ → ℝ := 0; let u (τ x) := w (TF - τ) x / q x
  let a (τ x) := (1 / 2 : ℝ) * σ (TF - τ) x ^ 2
  let b (τ x) := μ (TF - τ) x + 2 * a τ x * (deriv q x / q x)
  let c (τ x) := μ (TF - τ) x * (deriv q x / q x) + a τ x * (deriv (deriv q) x / q x)
  have hq_pos (x) : 0 < q x := by dsimp [q, polyWeight]; positivity
  have hq_ne (x) := (hq_pos x).ne'
  have hratio1_abs (x : ℝ) : |deriv q x / q x| = 2 * ((p : ℝ) + 1) * |x| / (1 + x ^ 2) := by
    have h1x : 0 < 1 + x ^ 2 := by positivity
    rw [show deriv q x / q x = 2 * ((p : ℝ) + 1) * x / (1 + x ^ 2) by
      rw [div_eq_div_iff (hq_ne x) h1x.ne', deriv_polyWeight]; dsimp [q, polyWeight]
      rw [pow_succ _ p]; ring, abs_div, abs_of_pos h1x, abs_mul, abs_mul,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have ha_nonneg : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ x, 0 ≤ a τ x := fun _ _ x ↦ by dsimp [a]; positivity
  have ha_ub : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ x, a τ x ≤ Lam * (1 + x ^ 2) :=
    fun τ hτ x ↦ hσ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ x
  have hb_ub : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ x, |b τ x| ≤ (β + 4 * ((p : ℝ) + 1) * Lam) * (1 + |x|) := by
    intro τ hτ x; have h1x : 0 < 1 + x ^ 2 := by positivity
    have ht2 : |2 * a τ x * (deriv q x / q x)| ≤ 4 * ((p : ℝ) + 1) * Lam * (1 + |x|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (ha_nonneg hτ x), hratio1_abs x]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha_ub hτ x) (by norm_num))
        (by positivity)).trans ?_
      rw [show 2 * (Lam * (1 + x ^ 2)) * (2 * ((p : ℝ) + 1) * |x| / (1 + x ^ 2)) =
        4 * ((p : ℝ) + 1) * Lam * |x| by field_simp [h1x.ne']; ring]; gcongr; linarith
    exact (abs_add_le _ _).trans
      ((add_le_add (hμ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ x) ht2).trans_eq (by ring))
  have hc_ub : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ x,
      c τ x ≤ 4 * ((p : ℝ) + 1) * β + Lam * (4 * (p : ℝ) + 2) * ((p : ℝ) + 1) := fun τ hτ x ↦ by
    have h1x : 0 < 1 + x ^ 2 := by positivity
    have hxy : (1 + |x|) * |x| ≤ 2 * (1 + x ^ 2) := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
    have hbounds := deriv_deriv_polyWeight_bounds p x
    have ht1 : μ (TF - τ) x * (deriv q x / q x) ≤ 4 * ((p : ℝ) + 1) * β := by
      refine (le_abs_self _).trans ?_; rw [abs_mul, hratio1_abs x]
      refine (mul_le_mul_of_nonneg_right (hμ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ x)
        (by positivity)).trans ?_
      rw [show β * (1 + |x|) * (2 * ((p : ℝ) + 1) * |x| / (1 + x ^ 2)) =
        2 * ((p : ℝ) + 1) * β * ((1 + |x|) * |x| / (1 + x ^ 2)) by ring]
      exact (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hxy h1x.le).trans_eq
        (by field_simp [h1x.ne'])) (by positivity)).trans_eq (by ring)
    have hq2 : deriv (deriv q) x / q x ≤ (4 * (p : ℝ) + 2) * ((p : ℝ) + 1) / (1 + x ^ 2) :=
      (div_le_div_iff₀ (hq_pos x) h1x).mpr (by linarith [hbounds.2])
    exact add_le_add ht1 ((mul_le_mul (ha_ub hτ x) hq2 (div_nonneg hbounds.1 (hq_pos x).le)
      (by positivity)).trans_eq (by field_simp [h1x.ne']))
  have hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) :=
    (hw_cont.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
      fun ⟨_, _⟩ ⟨hτ, _⟩ ↦ ⟨⟨by dsimp; linarith [hτ.2], by dsimp; linarith [hτ.1]⟩, mem_univ _⟩).div
      ((contDiff_polyWeight p).continuous.comp continuous_snd).continuousOn fun r _ ↦ hq_ne r.2
  have hu_bdd : Bornology.IsBounded (Function.uncurry (u - z) '' (Icc 0 T ×ˢ univ)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩; rintro _ ⟨⟨τ, x⟩, ⟨hτ, _⟩, rfl⟩
    simp only [Function.uncurry_apply_pair, z, sub_zero, Real.norm_eq_abs]
    rw [abs_div, abs_of_pos (hq_pos x), div_le_iff₀ (hq_pos x)]
    have hpow : (1 + x ^ 2) ^ p ≤ q x := by
      dsimp [q, polyWeight]; rw [pow_succ _ p]
      exact le_mul_of_one_le_right (pow_nonneg (by nlinarith [sq_nonneg x]) p)
        (by nlinarith [sq_nonneg x])
    exact (hw_growth (t := TF - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ x).trans
      (mul_le_mul_of_nonneg_left hpow hC_nonneg)
  have hu_cd : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u τ) x := fun τ hτ x ↦
    (hw_cd ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ x).div
      (contDiff_polyWeight p).contDiffAt (hq_ne x)
  have hu_diff : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) τ := fun τ hτ x ↦
    ((hw_diff (t := TF - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ x).comp τ
      ((differentiableAt_const TF).fun_sub differentiableAt_id)).div_const (q x)
  have hu_P : ∀ ⦃τ⦄, τ ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) τ - (a τ x * deriv (deriv (u τ)) x +
      b τ x * deriv (u τ) x + c τ x * u τ x) = deriv (fun s ↦ z s x) τ -
      (a τ x * deriv (deriv (z τ)) x + b τ x * deriv (z τ) x + c τ x * z τ x) := fun τ hτ x ↦ by
    have ht_mem : TF - τ ∈ Ioo t₀ TF := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hc : HasDerivAt (fun s ↦ w (TF - s) x) (deriv (fun r ↦ w r x) (TF - τ) * (-1)) τ :=
      (hw_diff ht_mem x).hasDerivAt.comp τ
        (((hasDerivAt_const τ TF).fun_sub (hasDerivAt_id' τ)).congr_deriv (by ring))
    have hprod : w (TF - τ) = fun y ↦ q y * u τ y := by ext y; dsimp [u]; field_simp [hq_ne y]
    rw [show deriv (fun s ↦ z s x) τ - (a τ x * deriv (deriv (z τ)) x + b τ x * deriv (z τ) x +
        c τ x * z τ x) = 0 by simp [z, Pi.zero_def, deriv_const] ]
    refine (mul_eq_zero.mp ?_).resolve_left (hq_ne x)
    rw [show q x * (deriv (fun s ↦ u s x) τ - (a τ x * deriv (deriv (u τ)) x +
        b τ x * deriv (u τ) x + c τ x * u τ x)) = -(deriv (fun r ↦ w r x) (TF - τ) +
        μ (TF - τ) x * deriv (w (TF - τ)) x + a τ x * deriv (deriv (w (TF - τ))) x) by
      rw [(hc.div_const (q x)).deriv, hprod,
        deriv_fun_mul ((contDiff_polyWeight p).contDiffAt.differentiableAt two_ne_zero)
          ((hu_cd hτ x).differentiableAt two_ne_zero),
        deriv_deriv_mul_at (contDiff_polyWeight p).contDiffAt (hu_cd hτ x)]
      dsimp only [b, c]; field_simp [hq_ne x]; ring]
    dsimp only [a]; linarith [hw_pde ht_mem x]
  intro t ht x
  have hux := (TauCeti.PDE.eq_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_eq_of_eq_initial
    ha_nonneg ha_ub hb_ub hc_ub hu_cont continuousOn_const hu_bdd hu_cd
    (fun _ _ _ ↦ contDiffAt_const) hu_diff (fun _ _ _ ↦ differentiableAt_const _) hu_P
    (fun x ↦ by simp [u, z, hw_term x])) (t := TF - t)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩ x
  simp only [u, z, Pi.zero_apply, sub_sub_cancel, div_eq_zero_iff] at hux
  exact hux.resolve_right (hq_ne x)

/-- Backward consistency from the rolling-window PDE (`lem:consistent`, lines 383–398). -/
theorem rollingVarianceIntegral_eq_of_rollingPDE {Q : ℝ → ℝ → Kernel ℝ ℝ} {t₀ TF Θ Lam β C : ℝ}
    {p : ℕ} {μ σ ψ : ℝ → ℝ → ℝ} (hle : t₀ ≤ TF) (hcurve : IsConsistentTerminalCurve Q Θ TF μ σ ψ)
    (hrel : ∀ ⦃t⦄, t ∈ Ioo t₀ TF → ∀ x, HasVDVBackwardRelation Q Θ μ σ ψ t x)
    (hσ_growth : ∀ ⦃t⦄, t ∈ Ioo t₀ TF → ∀ x, (1 / 2 : ℝ) * σ t x ^ 2 ≤ Lam * (1 + x ^ 2))
    (hμ_growth : ∀ ⦃t⦄, t ∈ Ioo t₀ TF → ∀ x, |μ t x| ≤ β * (1 + |x|))
    (hI_cont : ContinuousOn (Function.uncurry (rollingVarianceIntegral Q ψ Θ)) (Icc t₀ TF ×ˢ univ))
    (hI_cd : ∀ ⦃t⦄, t ∈ Ioo t₀ TF → ∀ x, ContDiffAt ℝ 2 (rollingVarianceIntegral Q ψ Θ t) x)
    (hI_diff : ∀ ⦃t⦄, t ∈ Ioo t₀ TF → ∀ x,
      DifferentiableAt ℝ (fun r ↦ rollingVarianceIntegral Q ψ Θ r x) t)
    (hpde : ∀ ⦃t⦄, t ∈ Ioo t₀ TF → ∀ x, deriv (fun r ↦ rollingVarianceIntegral Q ψ Θ r x) t +
      μ t x * deriv (rollingVarianceIntegral Q ψ Θ t) x + (1 / 2 : ℝ) * σ t x ^ 2 *
      deriv (deriv (rollingVarianceIntegral Q ψ Θ t)) x + ψ t x - horizonExpectation Q ψ Θ t x = 0)
    (hgrowth : ∀ ⦃t⦄, t ∈ Icc t₀ TF → ∀ x,
      |rollingVarianceIntegral Q ψ Θ t x - Θ * x ^ 2| ≤ C * (1 + x ^ 2) ^ p) :
    ∀ ⦃t⦄, t ∈ Icc t₀ TF → ∀ x, rollingVarianceIntegral Q ψ Θ t x = Θ * x ^ 2 := by
  rw [isConsistentTerminalCurve_iff] at hcurve; rcases eq_or_lt_of_le hle with rfl | ht₀
  · intro t ht x; rw [le_antisymm ht.2 ht.1]; exact hcurve.2.2.2.2 x
  · let w : ℝ → ℝ → ℝ := fun t x ↦ rollingVarianceIntegral Q ψ Θ t x - Θ * x ^ 2
    have hw_cont : ContinuousOn (Function.uncurry w) (Icc t₀ TF ×ˢ univ) :=
      hI_cont.fun_sub (by fun_prop : Continuous fun p : ℝ × ℝ ↦ Θ * p.2 ^ 2).continuousOn
    have hw_pde : ∀ ⦃t⦄, t ∈ Ioo t₀ TF → ∀ x, deriv (fun s ↦ w s x) t + μ t x * deriv (w t) x +
        (1 / 2 : ℝ) * σ t x ^ 2 * deriv (deriv (w t)) x = 0 := fun t ht x ↦ by
      have hdq (y : ℝ) : HasDerivAt (fun z : ℝ ↦ Θ * z ^ 2) (2 * Θ * y) y := by
        convert ((hasDerivAt_id' y).pow 2).const_mul Θ using 1; ring
      have hdx_ev : deriv (w t) =ᶠ[𝓝 x]
          fun y ↦ deriv (rollingVarianceIntegral Q ψ Θ t) y - 2 * Θ * y :=
        ((hI_cd ht x).eventually (by simp)).mono fun y hy ↦ (deriv_fun_sub
          (hy.differentiableAt two_ne_zero) (hdq y).differentiableAt).trans (by rw [(hdq y).deriv])
      have hdxx : deriv (deriv (w t)) x =
          deriv (deriv (rollingVarianceIntegral Q ψ Θ t)) x - 2 * Θ := by
        rw [hdx_ev.deriv_eq, deriv_fun_sub
          (((hI_cd ht x).derivWithin (by norm_num)).differentiableAt one_ne_zero) (by fun_prop),
          deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
      rw [deriv_sub_const (Θ * x ^ 2) (f := fun s ↦ rollingVarianceIntegral Q ψ Θ s x),
        hdx_ev.self_of_nhds, hdxx]
      linarith [hpde ht x, hasVDVBackwardRelation_iff.mp (hrel ht x)]
    exact fun t ht x ↦ sub_eq_zero.mp (eq_of_backward_parabolic_polyGrowth ht₀ hσ_growth hμ_growth
      hw_cont (fun t ht x ↦ (hI_cd ht x).sub (by fun_prop))
      (fun t ht x ↦ (hI_diff ht x).sub (differentiableAt_const _))
      hw_pde (fun x ↦ sub_eq_zero.mpr (hcurve.2.2.2.2 x)) hgrowth ht x)

/-- Full Markov-diffusion backward consistency (`lem:consistent`, lines 383–398). -/
theorem consistentTerminalCurve_backward_consistency.{u} {Q : ℝ → ℝ → Kernel ℝ ℝ}
    (hQ : IsTwoParamMarkovSemigroup Q) {t₀ TF Θ Lam β C : ℝ} {p : ℕ} {μ σ ψ : ℝ → ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hle : t₀ ≤ TF) (hcurve : IsConsistentTerminalCurve Q Θ TF μ σ ψ)
    (hrel : ∀ ⦃t⦄, t ∈ Ioo t₀ TF → ∀ x, HasVDVBackwardRelation Q Θ μ σ ψ t x)
    (hσ_growth : ∀ ⦃t⦄, t ∈ Ioo t₀ TF → ∀ x, (1 / 2 : ℝ) * σ t x ^ 2 ≤ Lam * (1 + x ^ 2))
    (hμ_growth : ∀ ⦃t⦄, t ∈ Ioo t₀ TF → ∀ x, |μ t x| ≤ β * (1 + |x|))
    (hI_cont : ContinuousOn (Function.uncurry (rollingVarianceIntegral Q ψ Θ)) (Icc t₀ TF ×ˢ univ))
    (hI_cd : ∀ ⦃t⦄, t ∈ Ioo t₀ TF → ∀ x, ContDiffAt ℝ 2 (rollingVarianceIntegral Q ψ Θ t) x)
    (hI_growth : ∀ ⦃t⦄, t ∈ Icc t₀ TF → ∀ x,
      |rollingVarianceIntegral Q ψ Θ t x - Θ * x ^ 2| ≤ C * (1 + x ^ 2) ^ p)
    (hQψ_cont : ∀ x, ContinuousOn (Function.uncurry fun r u ↦ twoParamSemigroupOp Q r u (ψ u) x)
      (Icc t₀ TF ×ˢ Icc t₀ (TF + Θ)))
    (hdyn_real : ∀ ⦃t⦄, t ∈ Ioo t₀ TF → ∀ x, ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω)
      (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (_ : IsProbabilityMeasure P) (T : ℝ≥0)
      (X : ℝ≥0 → Ω → ℝ), 0 < (T : ℝ) ∧ (T : ℝ) ≤ Θ ∧ (∀ᵐ ω ∂P, X 0 ω = x) ∧
      (∀ᵐ ω ∂P, ContinuousWithinAt (fun r : ℝ ↦ X r.toNNReal ω) (Ici 0) 0) ∧
      (∀ h ∈ Ioc 0 (T : ℝ), AEMeasurable (X h.toNNReal) P) ∧ (∀ h ∈ Ioc 0 (T : ℝ),
        Measure.map (X h.toNNReal) P = Q t (t + h) x) ∧ SolvesSpaceTimeDynkinOn
        (fun r y ↦ μ (t + r) y) (fun r y ↦ σ (t + r) y) ℱ P T X (fun r y ↦
          fixedHorizonVarianceIntegral Q ψ (t + Θ) (t + r) y) ∧ DifferentiableAt ℝ
        (fun r ↦ fixedHorizonVarianceIntegral Q ψ (t + Θ) r x) t ∧ (∀ h ∈ Ioc 0 (T : ℝ),
          Continuous (fixedHorizonVarianceIntegral Q ψ (t + Θ) (t + h))) ∧ (∀ h ∈ Ioc 0 (T : ℝ),
          ∀ u ∈ Ioc (t + h) (t + Θ), Integrable (ψ u) (Q t u x)) ∧ (∀ h ∈ Ioc 0 (T : ℝ),
          Integrable (Function.uncurry fun u y ↦ twoParamSemigroupOp Q (t + h) u (ψ u) y)
            ((volume.restrict (Ioc (t + h) (t + Θ))).prod (Q t (t + h) x))) ∧ ContinuousWithinAt
        (Function.uncurry (spaceTimeItoGenerator μ σ (fixedHorizonVarianceIntegral Q ψ (t + Θ))))
        (Ici t ×ˢ univ) (t, x) ∧ ∃ δ ∈ Ioc 0 (T : ℝ), ∃ M : Ω → ℝ, Integrable M P ∧
        ∀ᵐ ω ∂P, ∀ r ∈ Icc 0 δ, |spaceTimeItoGenerator μ σ
          (fixedHorizonVarianceIntegral Q ψ (t + Θ)) (t + r) (X r.toNNReal ω)| ≤ M ω) :
    ∀ ⦃t⦄, t ∈ Icc t₀ TF → ∀ x, rollingVarianceIntegral Q ψ Θ t x = Θ * x ^ 2 := by
  have hΘ : 0 < Θ := (isConsistentTerminalCurve_iff.mp hcurve).1
  refine rollingVarianceIntegral_eq_of_rollingPDE hle hcurve hrel hσ_growth hμ_growth hI_cont hI_cd
    (fun t ht x ↦ let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hWd, _⟩ := hdyn_real ht x
      (rollingVarianceIntegral_hasDerivAt_t Q ψ ht hΘ (hQψ_cont x) hWd).differentiableAt)
    (fun t ht x ↦ let ⟨_, _, _, _, _, _, _, hT, hTs, hX0, hXc, hXm, hXl, hD, hWd, hWc, hψ, hp, hG,
      hdom⟩ := hdyn_real ht x
      rollingVarianceIntegral_pde hQ μ σ ψ ht₀ ht hΘ hT hTs hX0 hXc hXm hXl hD hWd hWc hψ hp
        (hQψ_cont x) hG hdom) hI_growth

/-- Conditional-expectation form of `lem:consistent` (`main_after_refactor.tex`, line 387):
from `rollingVarianceIntegral Q ψ Θ t x = Θ * x^2` and the Markov representation
`E[\int_t^{t+\Theta} \psi_u(X_u)\,du \mid X_t] = I_t(X_t)`, we obtain
`X_t^2 = E[\bar{v}_t \mid X_t]` almost surely. -/
theorem consistentTerminalCurve_backward_consistency_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Q : ℝ → ℝ → Kernel ℝ ℝ} {Θ : ℝ} (hΘ : 0 < Θ) {ψ : ℝ → ℝ → ℝ}
    {X : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hI : ∀ x : ℝ, rollingVarianceIntegral Q ψ Θ (t : ℝ) x = Θ * x ^ 2)
    (hmarkov : P[fun ω ↦ ∫ u in (t : ℝ)..((t : ℝ) + Θ), ψ u (X u.toNNReal ω) |
        MeasurableSpace.comap (X t) inferInstance] =ᵐ[P]
      fun ω ↦ rollingVarianceIntegral Q ψ Θ (t : ℝ) (X t ω)) :
    (fun ω ↦ X t ω ^ 2) =ᵐ[P]
      P[forwardAvgVariance Θ (fun u ω' ↦ ψ (u : ℝ) (X u ω')) t |
        MeasurableSpace.comap (X t) inferInstance] := by
  have hfav : forwardAvgVariance Θ (fun u ω' ↦ ψ (u : ℝ) (X u ω')) t =
      Θ⁻¹ • fun ω ↦ ∫ u in (t : ℝ)..((t : ℝ) + Θ), ψ u (X u.toNNReal ω) := by
    ext ω; simp only [forwardAvgVariance_apply, Pi.smul_apply, smul_eq_mul]
    congr 1; exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le (by linarith)] at hu; rw [Real.coe_toNNReal u (t.coe_nonneg.trans hu.1)]
  rw [hfav]
  filter_upwards [condExp_smul (μ := P) Θ⁻¹
      (fun ω ↦ ∫ u in (t : ℝ)..((t : ℝ) + Θ), ψ u (X u.toNNReal ω))
      (MeasurableSpace.comap (X t) inferInstance), hmarkov] with ω hsm hm
  rw [hsm, Pi.smul_apply, smul_eq_mul, hm, hI (X t ω)]
  field_simp [hΘ.ne']

/-! ### 5. Nontrivial Non-Degenerate Brownian Joint Satisfiability Witness -/

private noncomputable def bmStepKernel (v : ℝ≥0) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal 0 v)).map (fun p ↦ p.1 + p.2)

private lemma bmStepKernel_apply (v : ℝ≥0) (x : ℝ) : bmStepKernel v x = gaussianReal x v := by
  rw [bmStepKernel, Kernel.map_apply _ (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
  have hconv : ((Measure.dirac x).prod (gaussianReal 0 v)).map (fun p : ℝ × ℝ ↦ p.1 + p.2) =
      (gaussianReal x 0) ∗ (gaussianReal 0 v) := by
    rw [gaussianReal_zero_var]; rfl
  rw [hconv, gaussianReal_conv_gaussianReal, add_zero, zero_add]

private lemma instIsMarkovKernel_bmStepKernel (v : ℝ≥0) : IsMarkovKernel (bmStepKernel v) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2)

private lemma isMarkovSemigroup_bmStepKernel :
    IsMarkovSemigroup (fun r : ℝ ↦ bmStepKernel r.toNNReal) := by
  refine isMarkovSemigroup_iff.mpr
    ⟨fun r _ ↦ instIsMarkovKernel_bmStepKernel r.toNNReal, ?_, fun s hs t ht ↦ ?_⟩
  · ext x s' hs'; simp [bmStepKernel_apply, gaussianReal_zero_var, Kernel.id_apply]
  · have _ : IsMarkovKernel (bmStepKernel s.toNNReal) := instIsMarkovKernel_bmStepKernel _
    have _ : IsMarkovKernel (bmStepKernel t.toNNReal) := instIsMarkovKernel_bmStepKernel _
    ext x E hE
    rw [Kernel.comp_apply' _ _ _ hE, bmStepKernel_apply, bmStepKernel_apply,
      Real.toNNReal_add hs ht]
    have hbind : (∫⁻ y, bmStepKernel t.toNNReal y E ∂gaussianReal x s.toNNReal) =
        ((gaussianReal x s.toNNReal).prod (gaussianReal 0 t.toNNReal)).map
          (fun p : ℝ × ℝ ↦ p.1 + p.2) E := by
      simp_rw [bmStepKernel_apply]
      rw [Measure.map_apply (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2) hE,
        Measure.prod_apply ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2) hE)]
      refine lintegral_congr fun y ↦ ?_
      have hshift := gaussianReal_map_const_add (μ := 0) (v := t.toNNReal) y
      rw [zero_add] at hshift
      rw [← hshift, Measure.map_apply (measurable_const_add y) hE]; rfl
    rw [hbind]
    have hconv : ((gaussianReal x s.toNNReal).prod (gaussianReal 0 t.toNNReal)).map
        (fun p : ℝ × ℝ ↦ p.1 + p.2) =
        (gaussianReal x s.toNNReal) ∗ (gaussianReal 0 t.toNNReal) := rfl
    rw [hconv, gaussianReal_conv_gaussianReal, add_zero]

private lemma stronglyMeasurable_intervalIntegral_of_continuous {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) {f : ℝ≥0 → Ω → ℝ}
    (hf_ad : StronglyAdapted ℱ f) (hf_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ f t ω))
    (T : ℝ≥0) : StronglyMeasurable[ℱ T] (fun ω ↦ ∫ s in (0 : ℝ)..(T : ℝ), f s.toNNReal ω) := by
  let S : ℕ → Ω → ℝ := fun n ω ↦ ((T : ℝ) / ((n : ℝ) + 1)) *
    ∑ k ∈ Finset.range (n + 1), f (((k : ℝ) * ((T : ℝ) / ((n : ℝ) + 1))).toNNReal) ω
  have hS_sm : ∀ n : ℕ, StronglyMeasurable[ℱ T] (S n) := fun n ↦ by
    refine StronglyMeasurable.const_mul ?_ _
    rw [show (fun ω ↦ ∑ k ∈ Finset.range (n + 1),
        f (((k : ℝ) * ((T : ℝ) / ((n : ℝ) + 1))).toNNReal) ω) =
        ∑ k ∈ Finset.range (n + 1),
          fun ω ↦ f (((k : ℝ) * ((T : ℝ) / ((n : ℝ) + 1))).toNNReal) ω from
      funext fun _ ↦ (Finset.sum_apply _ _ _).symm]
    refine Finset.stronglyMeasurable_sum _ fun k hk ↦ ?_
    have hk_le : ((k : ℝ) * ((T : ℝ) / ((n : ℝ) + 1))).toNNReal ≤ T := by
      refine Real.toNNReal_le_iff_le_coe.mpr ?_
      have hk1 : (k : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.le_succ n)
      calc (k : ℝ) * ((T : ℝ) / ((n : ℝ) + 1))
          ≤ ((n : ℝ) + 1) * ((T : ℝ) / ((n : ℝ) + 1)) := by gcongr
        _ = (T : ℝ) := mul_div_cancel₀ _ (by positivity)
    exact (hf_ad _).mono (ℱ.mono hk_le)
  refine stronglyMeasurable_of_tendsto atTop hS_sm (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  rcases eq_or_ne T 0 with rfl | hTne
  · simp only [S, NNReal.coe_zero, zero_div, zero_mul, intervalIntegral.integral_same]
    exact tendsto_const_nhds
  · have hTpos : 0 < T := pos_iff_ne_zero.mpr hTne
    rw [Metric.tendsto_atTop]
    intro ε hε
    let g : ℝ → ℝ := fun s ↦ f s.toNNReal ω
    have hg_c : Continuous g := (hf_cont ω).comp continuous_real_toNNReal
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hg_c.continuousOn)
      (ε / (2 * (T : ℝ))) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / δ)
    refine ⟨N, fun n hn ↦ ?_⟩
    let h : ℝ := (T : ℝ) / ((n : ℝ) + 1)
    have hh_pos : 0 < h := by dsimp [h]; positivity
    have hh_lt : h < δ := by
      have hn1 : (T : ℝ) / δ < (n : ℝ) + 1 :=
        hN.trans_le (by exact_mod_cast (hn.trans (Nat.le_succ n)))
      exact (div_lt_comm₀ (by positivity) hδ_pos).mpr hn1
    have hsplit : ∫ s in (0 : ℝ)..(T : ℝ), g s =
        ∑ k ∈ Finset.range (n + 1), ∫ s in ((k : ℝ) * h)..(((k : ℝ) + 1) * h), g s := by
      let a : ℕ → ℝ := fun k ↦ (k : ℝ) * h
      have h0 : a 0 = 0 := by simp [a]
      have hn1 : a (n + 1) = (T : ℝ) := by dsimp [a, h]; push_cast; field_simp
      rw [← h0, ← hn1, ← (intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (a := a) (n := n + 1) fun _ _ ↦ hg_c.intervalIntegrable _ _)]
      refine Finset.sum_congr rfl fun k _ ↦ by dsimp [a]; push_cast; rfl
    have hsum_c : S n ω = ∑ k ∈ Finset.range (n + 1),
        ∫ _s in ((k : ℝ) * h)..(((k : ℝ) + 1) * h), g ((k : ℝ) * h) := by
      simp only [S, g, h, intervalIntegral.integral_const, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub : ((k : ℝ) + 1) * ((T : ℝ) / ((n : ℝ) + 1)) -
          (k : ℝ) * ((T : ℝ) / ((n : ℝ) + 1)) = (T : ℝ) / ((n : ℝ) + 1) := by ring
      rw [hsub]
    rw [Real.dist_eq, hsum_c, hsplit, ← Finset.sum_sub_distrib]
    have hnorm : |∑ k ∈ Finset.range (n + 1), ((∫ s in ((k : ℝ) * h)..(((k : ℝ) + 1) * h), g s) -
          ∫ _s in ((k : ℝ) * h)..(((k : ℝ) + 1) * h), g ((k : ℝ) * h))| ≤
        ∑ k ∈ Finset.range (n + 1), h * (ε / (2 * (T : ℝ))) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      have hk_le : ((k : ℝ) + 1) * h ≤ (T : ℝ) := by
        have hk1 : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
        calc ((k : ℝ) + 1) * h ≤ ((n : ℝ) + 1) * ((T : ℝ) / ((n : ℝ) + 1)) := by
              gcongr
          _ = (T : ℝ) := mul_div_cancel₀ _ (by positivity)
      have hle_kh : (k : ℝ) * h ≤ ((k : ℝ) + 1) * h := by nlinarith
      rw [← intervalIntegral.integral_sub (hg_c.intervalIntegrable _ _) intervalIntegrable_const]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (k : ℝ) * h)
        (b := ((k : ℝ) + 1) * h) (C := ε / (2 * (T : ℝ))) fun s hs ↦ by
        rw [uIoc_of_le hle_kh] at hs
        have hs_mem : s ∈ Icc (0 : ℝ) (T : ℝ) :=
          ⟨(mul_nonneg (Nat.cast_nonneg k) hh_pos.le).trans hs.1.le, hs.2.trans hk_le⟩
        have hk_mem : (k : ℝ) * h ∈ Icc (0 : ℝ) (T : ℝ) :=
          ⟨mul_nonneg (Nat.cast_nonneg k) hh_pos.le, hle_kh.trans hk_le⟩
        have hdist : dist s ((k : ℝ) * h) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
          linarith [hs.2]
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact (hδ s hs_mem ((k : ℝ) * h) hk_mem hdist).le
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_kh)] at hbd
      rw [show ((k : ℝ) + 1) * h - (k : ℝ) * h = h by ring] at hbd
      linarith [hbd]
    have hsum_eq : ∑ _k ∈ Finset.range (n + 1), h * (ε / (2 * (T : ℝ))) = ε / 2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h]
      push_cast; field_simp
    have hneg : |∑ x ∈ Finset.range (n + 1),
          ((∫ _s in (x : ℝ) * h..((x : ℝ) + 1) * h, g ((x : ℝ) * h)) -
            ∫ s in (x : ℝ) * h..((x : ℝ) + 1) * h, g s)| =
        |∑ k ∈ Finset.range (n + 1),
          ((∫ s in (k : ℝ) * h..((k : ℝ) + 1) * h, g s) -
            ∫ _s in (k : ℝ) * h..((k : ℝ) + 1) * h, g ((k : ℝ) * h))| := by
      rw [← abs_neg, ← Finset.sum_neg_distrib]
      refine congrArg abs (Finset.sum_congr rfl fun k _ ↦ neg_sub _ _)
    rw [hneg]; linarith [hnorm, hsum_eq]

/-- Explicit non-degenerate Brownian joint witness (`\sigma = 1`, Wiener space
`stdWienerInfinitePi`) jointly satisfying `IsTwoParamMarkovSemigroup`,
`IsConsistentTerminalCurve`, `HasVDVBackwardRelation`, `eq_of_backward_parabolic_polyGrowth`,
and `consistentTerminalCurve_backward_consistency` (`lem:consistent`). -/
theorem exists_backwardConsistency_joint_witness :
    ∃ (Q : ℝ → ℝ → Kernel ℝ ℝ) (μ σ ψ : ℝ → ℝ → ℝ) (t₀ TF Θ : ℝ), Q 0 1 ≠ Kernel.id ∧
      (∀ t x, σ t x ≠ 0) ∧ 0 ≤ t₀ ∧ t₀ < TF ∧ 0 < Θ ∧ IsTwoParamMarkovSemigroup Q ∧
      IsConsistentTerminalCurve Q Θ TF μ σ ψ ∧
      (∀ t ∈ Icc t₀ TF, ∀ x, HasVDVBackwardRelation Q Θ μ σ ψ t x) ∧
      (∀ t ∈ Icc t₀ TF, ∀ x, rollingVarianceIntegral Q ψ Θ t x = Θ * x ^ 2) := by
  let Q : ℝ → ℝ → Kernel ℝ ℝ := twoParamSemigroupOfSemigroup (fun r ↦ bmStepKernel r.toNNReal)
  let μ : ℝ → ℝ → ℝ := 0; let σ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let ψ : ℝ → ℝ → ℝ := fun _ x ↦ x ^ 2 - 1 / 2
  have hQ : IsTwoParamMarkovSemigroup Q :=
    isTwoParamMarkovSemigroup_twoParamSemigroupOfSemigroup isMarkovSemigroup_bmStepKernel
  have hQ_ne : Q 0 1 ≠ Kernel.id := fun h ↦ by
    have h0 := congrArg (fun K : Kernel ℝ ℝ ↦ Var[id; K 0]) h
    have hv : Var[id; (Q 0 1) 0] = 1 := by
      rw [twoParamSemigroupOfSemigroup_apply, sub_zero, Real.toNNReal_one, bmStepKernel_apply,
        variance_id_gaussianReal, NNReal.coe_one]
    have hkid : (Kernel.id (0 : ℝ) : Measure ℝ) = Measure.dirac 0 := Kernel.id_apply 0
    have hd : Var[id; (Kernel.id : Kernel ℝ ℝ) 0] = 0 := by rw [hkid, variance_dirac]
    linarith
  have hQ_sq : ∀ (v : ℝ≥0) (x : ℝ), ∫ y, y ^ 2 ∂gaussianReal x v = x ^ 2 + (v : ℝ) := fun v x ↦ by
    have hsub := variance_eq_sub (memLp_id_gaussianReal (μ := x) (v := v) 2)
    simp only [Pi.pow_apply, id_eq] at hsub
    rw [variance_id_gaussianReal, integral_id_gaussianReal] at hsub
    linarith
  have hker : ∀ s u x : ℝ,
      twoParamSemigroupOp Q s u (ψ u) x = x ^ 2 + max (u - s) 0 - 1 / 2 := fun s u x ↦ by
    rw [twoParamSemigroupOp_apply, twoParamSemigroupOfSemigroup_apply, bmStepKernel_apply]
    have hint2 : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal x (u - s).toNNReal) :=
      (memLp_id_gaussianReal 2).integrable_sq
    rw [integral_sub hint2 (integrable_const _), integral_const, probReal_univ, one_smul,
      hQ_sq, Real.coe_toNNReal']
  have hfixed : ∀ s₁ s₂ x : ℝ, s₁ ≤ s₂ → fixedHorizonVarianceIntegral Q ψ s₂ s₁ x =
      (s₂ - s₁) * x ^ 2 - (s₂ - s₁) * (1 - (s₂ - s₁)) / 2 := fun s₁ s₂ x hle ↦ by
    rw [fixedHorizonVarianceIntegral_apply]
    have hint_eq : ∫ u in s₁..s₂, twoParamSemigroupOp Q s₁ u (ψ u) x =
        ∫ u in s₁..s₂, (x ^ 2 + (u - s₁) - 1 / 2) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le hle] at hu
        rw [hker, max_eq_left (sub_nonneg.mpr hu.1)]
    have hd : ∀ u ∈ uIcc s₁ s₂, HasDerivAt
        (fun r ↦ (r - s₁) * (x ^ 2 - 1 / 2) + (r - s₁) ^ 2 / 2) (x ^ 2 + (u - s₁) - 1 / 2) u :=
      fun u _ ↦ by
        have hr := (hasDerivAt_id' u).sub_const s₁
        convert (hr.mul_const (x ^ 2 - 1 / 2)).add ((hr.pow 2).div_const 2) using 1; ring
    rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun u : ℝ ↦ x ^ 2 + (u - s₁) - 1 / 2).intervalIntegrable s₁ s₂)]
    ring
  have hI_eval (t x : ℝ) : rollingVarianceIntegral Q ψ 1 t x = 1 * x ^ 2 := by
    rw [rollingVarianceIntegral_apply, ← fixedHorizonVarianceIntegral_apply,
      hfixed t (t + 1) x (by linarith)]
    ring
  have hrel_all (t x : ℝ) : HasVDVBackwardRelation Q 1 μ σ ψ t x := by
    rw [hasVDVBackwardRelation_iff, horizonExpectation_apply, hker, max_eq_left (by norm_num)]
    dsimp [μ, σ, ψ]; ring
  have hcurve : IsConsistentTerminalCurve Q 1 1 μ σ ψ := isConsistentTerminalCurve_iff.mpr
    ⟨zero_lt_one, fun _ _ ↦ by dsimp [ψ]; fun_prop, (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      p.2 ^ 2 - 1 / 2).continuousOn, hrel_all 1, hI_eval 1⟩
  have hcons := consistentTerminalCurve_backward_consistency.{0} (Lam := 1) (β := 0) hQ le_rfl
    zero_le_one hcurve (fun t _ x ↦ hrel_all t x)
    (fun _ _ x ↦ by dsimp [σ]; nlinarith [sq_nonneg x]) (fun _ _ _ ↦ by dsimp [μ]; simp)
    (by simp_rw [show rollingVarianceIntegral Q ψ 1 = fun _ y ↦ 1 * y ^ 2 from funext₂ hI_eval]
        exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 1 * p.2 ^ 2).continuousOn)
    (fun _ _ _ ↦ by
      simp_rw [show rollingVarianceIntegral Q ψ 1 = fun _ y ↦ 1 * y ^ 2 from funext₂ hI_eval]
      fun_prop)
    (C := 0) (p := 0) (fun t _ x ↦ by rw [hI_eval t x, sub_self, abs_zero]; positivity)
    (fun x ↦ by
      simp_rw [hker]
      exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        x ^ 2 + max (p.2 - p.1) 0 - 1 / 2).continuousOn)
    (fun t ht x ↦ by
      have hm : ∀ r : ℝ≥0, Measurable (gluedWienerProcess r) := measurable_gluedWienerProcess
      let ℱ := Filtration.natural gluedWienerProcess (fun r ↦ (hm r).stronglyMeasurable)
      let W := gluedWienerProcess
      have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
        (fun r ↦ (hm r).stronglyMeasurable)
      let T : ℝ≥0 := 1 / 2
      let X : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun r ω ↦ x + W r ω
      have hT_pos : 0 < (T : ℝ) := by norm_num [T]
      have hT_le : (T : ℝ) ≤ 1 := by norm_num [T]
      have hX_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ X r ω) :=
        fun ω ↦ continuous_const.add (continuous_gluedWienerProcess ω)
      have hX_ad : StronglyAdapted ℱ X :=
        fun r ↦ stronglyMeasurable_const.add (hW.adapted r).stronglyMeasurable
      have hX_law : ∀ h ∈ Ioc (0 : ℝ) (T : ℝ),
          Measure.map (X h.toNNReal) stdWienerInfinitePi = Q t (t + h) x := fun h hh ↦ by
        have hsub : (fun ω ↦ x + W h.toNNReal ω) =
            (x + ·) ∘ (W h.toNNReal - W 0) := by
          ext ω; simp [W, gluedWienerProcess_zero]
        have hlaw := hasLaw_sub_gluedWienerProcess (zero_le (a := h.toNNReal))
        rw [tsub_zero] at hlaw
        rw [show X h.toNNReal = (x + ·) ∘ (W h.toNNReal - W 0) from hsub,
          ← AEMeasurable.map_map_of_aemeasurable (measurable_const_add x).aemeasurable
            hlaw.aemeasurable, hlaw.map_eq, gaussianReal_map_const_add, zero_add,
          twoParamSemigroupOfSemigroup_apply, add_sub_cancel_left, bmStepKernel_apply]
      have hgen_fixed : ∀ r y : ℝ, r < t + 1 →
          spaceTimeItoGenerator μ σ (fixedHorizonVarianceIntegral Q ψ (t + 1)) r y =
            -(y ^ 2) + 1 / 2 := fun r y hr ↦ by
        let w : ℝ → ℝ → ℝ := fun s z ↦
          (t + 1 - s) * z ^ 2 - (t + 1 - s) * (1 - (t + 1 - s)) / 2
        have hwev : ∀ q < t + 1, ∀ z : ℝ, fixedHorizonVarianceIntegral Q ψ (t + 1) q z = w q z :=
          fun q hq z ↦ hfixed q (t + 1) z hq.le
        have hd_t : HasDerivAt (fun s ↦ fixedHorizonVarianceIntegral Q ψ (t + 1) s y)
            (-(y ^ 2) + (r - t) - 1 / 2) r := by
          refine HasDerivAt.congr_of_eventuallyEq ?_ (eventually_of_mem (Iio_mem_nhds hr)
            fun q hq ↦ hwev q hq y)
          have hlin : HasDerivAt (fun s ↦ t + 1 - s) (-1) r := by
            convert (hasDerivAt_const r (t + 1)).sub (hasDerivAt_id' r) using 1; ring
          convert (hlin.mul_const (y ^ 2)).sub
            (((hlin.mul ((hasDerivAt_const r 1).sub hlin)).div_const 2)) using 1
          simp only [Pi.sub_apply]; ring
        have hd_x : ∀ z : ℝ, HasDerivAt (fixedHorizonVarianceIntegral Q ψ (t + 1) r)
            (2 * (t + 1 - r) * z) z := fun z ↦ by
          rw [show fixedHorizonVarianceIntegral Q ψ (t + 1) r = w r from
            funext fun z' ↦ hwev r hr z']
          convert ((hasDerivAt_pow 2 z).const_mul (t + 1 - r)).sub_const
            ((t + 1 - r) * (1 - (t + 1 - r)) / 2) using 1; ring
        have hdd_x : HasDerivAt (deriv (fixedHorizonVarianceIntegral Q ψ (t + 1) r))
            (2 * (t + 1 - r)) y := by
          rw [show deriv (fixedHorizonVarianceIntegral Q ψ (t + 1) r) =
            fun z ↦ 2 * (t + 1 - r) * z from funext fun z ↦ (hd_x z).deriv]
          simpa using (hasDerivAt_id' y).const_mul (2 * (t + 1 - r))
        rw [spaceTimeItoGenerator_apply, hd_t.deriv, itoGenerator_apply, hdd_x.deriv]
        dsimp [μ, σ]; ring
      have hgen_shift : ∀ s y : ℝ, s < 1 →
          spaceTimeItoGenerator (fun _ y' ↦ μ (t + s) y') (fun _ y' ↦ σ (t + s) y')
            (fun r z ↦ fixedHorizonVarianceIntegral Q ψ (t + 1) (t + r) z) s y =
            -(y ^ 2) + 1 / 2 := fun s y hs ↦ by
        have htr : t + s < t + 1 := by linarith
        have hf := hgen_fixed (t + s) y htr
        rw [spaceTimeItoGenerator_apply] at hf
        have hdt : deriv (fun r ↦ fixedHorizonVarianceIntegral Q ψ (t + 1) (t + r) y) s =
            deriv (fun q ↦ fixedHorizonVarianceIntegral Q ψ (t + 1) q y) (t + s) :=
          deriv_comp_const_add (fun q ↦ fixedHorizonVarianceIntegral Q ψ (t + 1) q y) t s
        dsimp only [μ, σ] at hf ⊢
        rw [spaceTimeItoGenerator_apply, hdt]
        exact hf
      have hM_mart : Martingale (fun r ω ↦ X r ω ^ 2 - (r : ℝ)) ℱ stdWienerInfinitePi := by
        have hM_sq := hW.martingale_sq_sub
        have hM_lin := (hW.martingale.smul (2 * x)).add
          (martingale_const_fun ℱ stdWienerInfinitePi (stronglyMeasurable_const :
            StronglyMeasurable[ℱ 0] (fun _ ↦ x ^ 2)) (integrable_const _))
        rw [show (fun r ω ↦ X r ω ^ 2 - (r : ℝ)) =
            (fun r ω ↦ W r ω ^ 2 - (r : ℝ)) +
              ((2 * x) • W + fun _ _ ↦ x ^ 2) from funext₂ fun r ω ↦ by
            simp only [X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
        exact hM_sq.add hM_lin
      have hM_cont : ∀ ω, Continuous (fun r : ℝ≥0 ↦ X r ω ^ 2 - (r : ℝ)) := fun ω ↦
        ((hX_cont ω).pow 2).sub NNReal.continuous_coe
      have hM_mem2 : MemLp (fun ω ↦ X T ω ^ 2 - (T : ℝ)) 2 stdWienerInfinitePi := by
        have hlawT := hW.toIsPreBrownianReal.hasLaw_eval T
        have hW2 : MemLp (W T) 2 stdWienerInfinitePi :=
          (memLp_map_measure_iff aestronglyMeasurable_id hlawT.aemeasurable).mp
            (by rw [hlawT.map_eq]; exact memLp_id_gaussianReal 2)
        have hW4 : MemLp (W T) 4 stdWienerInfinitePi :=
          (memLp_map_measure_iff aestronglyMeasurable_id hlawT.aemeasurable).mp
            (by rw [hlawT.map_eq]; exact memLp_id_gaussianReal 4)
        have : ENNReal.HolderTriple (4 : ENNReal) 4 2 := ⟨by
          rw [← ENNReal.coe_ofNat, ← ENNReal.coe_ofNat, ← ENNReal.coe_inv (by norm_num),
            ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
          exact congrArg ((↑) : NNReal → ENNReal) (by norm_num)⟩
        have hsq : MemLp (fun ω ↦ W T ω ^ 2) 2 stdWienerInfinitePi := by
          simpa [sq, Pi.mul_def] using hW4.mul hW4
        rw [show (fun ω ↦ X T ω ^ 2 - (T : ℝ)) =
            (fun ω ↦ x ^ 2 - (T : ℝ)) + (fun ω ↦ 2 * x * W T ω) + fun ω ↦ W T ω ^ 2 from
          funext fun ω ↦ by dsimp [X]; ring]
        exact ((memLp_const _).add (hW2.const_mul (2 * x))).add hsq
      have hsup_mem2 := hM_mart.memLp_sSup_abs_Icc (.of_forall hM_cont) T hM_mem2
      let Mdom : (ℕ → C(unitInterval, ℝ)) → ℝ :=
        fun ω ↦ (sSup ((fun r ↦ |X r ω ^ 2 - (r : ℝ)|) '' Icc 0 T) + 1) ^ 2 + 1 / 2
      have hMdom_int : Integrable Mdom stdWienerInfinitePi :=
        ((hsup_mem2.add (memLp_const 1)).integrable_sq).add (integrable_const _)
      have hM_le_dom : ∀ r : ℝ≥0, r ≤ T → ∀ ω, |X r ω ^ 2 - (r : ℝ)| ≤ Mdom ω := fun r hr ω ↦ by
        have hbdd : BddAbove ((fun r ↦ |X r ω ^ 2 - (r : ℝ)|) '' Icc 0 T) :=
          (isCompact_Icc.image (hM_cont ω).abs).bddAbove
        have hle := le_csSup hbdd ⟨r, ⟨bot_le, hr⟩, rfl⟩
        have hle_nn : 0 ≤ sSup ((fun r ↦ |X r ω ^ 2 - (r : ℝ)|) '' Icc 0 T) :=
          (abs_nonneg _).trans (le_csSup hbdd ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩)
        dsimp only [Mdom]
        nlinarith [sq_nonneg (sSup ((fun r ↦ |X r ω ^ 2 - (r : ℝ)|) '' Icc 0 T) + 1)]
      have hDyn : SolvesSpaceTimeDynkinOn (fun r y ↦ μ (t + r) y) (fun r y ↦ σ (t + r) y)
          ℱ stdWienerInfinitePi T X
          (fun r y ↦ fixedHorizonVarianceIntegral Q ψ (t + 1) (t + r) y) := by
        let M : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun r ω ↦ X r ω ^ 2 - (r : ℝ)
        have hI_int : ∀ r : ℝ≥0, r ≤ T →
            Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(r : ℝ), M s.toNNReal ω) stdWienerInfinitePi :=
          fun r hr ↦ by
            refine hMdom_int.const_mul (r : ℝ) |>.mono'
              ((stronglyMeasurable_intervalIntegral_of_continuous ℱ hM_mart.stronglyAdapted
                hM_cont r).mono (ℱ.le r)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
            have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
              (b := (r : ℝ)) (C := Mdom ω) fun s hs ↦ by
              rw [uIoc_of_le r.coe_nonneg] at hs
              have hs_nn : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr
                (hs.2.trans (NNReal.coe_le_coe.mpr hr))
              exact (Real.norm_eq_abs _).trans_le (hM_le_dom s.toNNReal hs_nn ω)
            rw [sub_zero, abs_of_nonneg r.coe_nonneg, mul_comm] at hbd
            exact (Real.norm_eq_abs _).trans_le hbd
        have hDyn_id : ∀ (r : ℝ≥0) (hr : r ≤ T) ω,
            spaceTimeDynkinProcess (fun s y ↦ μ (t + s) y) (fun s y ↦ σ (t + s) y) X
              (fun s y ↦ fixedHorizonVarianceIntegral Q ψ (t + 1) (t + s) y) r ω =
            (1 - (r : ℝ)) * M r ω + (∫ s in (0 : ℝ)..(r : ℝ), M s.toNNReal ω) - x ^ 2 :=
          fun r hr ω ↦ by
            have hr1 : (r : ℝ) ≤ 1 := (NNReal.coe_le_coe.mpr hr).trans hT_le
            have hT_lt : (T : ℝ) < 1 := by norm_num [T]
            have hint_gen : ∫ s in (0 : ℝ)..(r : ℝ),
                spaceTimeItoGenerator (fun q y ↦ μ (t + q) y) (fun q y ↦ σ (t + q) y)
                  (fun q z ↦ fixedHorizonVarianceIntegral Q ψ (t + 1) (t + q) z) s
                  (X s.toNNReal ω) =
                ∫ s in (0 : ℝ)..(r : ℝ), (-X s.toNNReal ω ^ 2 + 1 / 2) :=
              intervalIntegral.integral_congr fun s hs ↦ by
                rw [uIcc_of_le r.coe_nonneg] at hs
                exact hgen_shift s (X s.toNNReal ω)
                  (hs.2.trans_lt ((NNReal.coe_le_coe.mpr hr).trans_lt hT_lt))
            have hM_c : Continuous fun s : ℝ ↦ M s.toNNReal ω :=
              (hM_cont ω).comp continuous_real_toNNReal
            have hid_c : Continuous fun s : ℝ ↦ s - 1 / 2 := continuous_id.sub continuous_const
            have hlin_int : ∫ s in (0 : ℝ)..(r : ℝ), (s - 1 / 2) =
                (r : ℝ) ^ 2 / 2 - (r : ℝ) / 2 := by
              have hd : ∀ s ∈ uIcc (0 : ℝ) (r : ℝ),
                  HasDerivAt (fun q : ℝ ↦ q ^ 2 / 2 - q / 2) (s - 1 / 2) s := fun s _ ↦ by
                convert ((hasDerivAt_pow 2 s).div_const 2).sub
                  ((hasDerivAt_id' s).div_const 2) using 1; ring
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hid_c.intervalIntegrable _ _)]
              ring
            have hM_eq : EqOn (fun s : ℝ ↦ -(X s.toNNReal ω ^ 2) + 1 / 2)
                (fun s ↦ (-M s.toNNReal ω) - (s - 1 / 2)) (uIcc 0 (r : ℝ)) := fun s hs ↦ by
              rw [uIcc_of_le r.coe_nonneg] at hs
              simp only [M]; rw [Real.coe_toNNReal s hs.1]; ring
            have hint_sub : ∫ s in (0 : ℝ)..(r : ℝ), -(X s.toNNReal ω ^ 2) + 1 / 2 =
                -(∫ s in (0 : ℝ)..(r : ℝ), M s.toNNReal ω) - ((r : ℝ) ^ 2 / 2 - (r : ℝ) / 2) := by
              rw [intervalIntegral.integral_congr hM_eq,
                intervalIntegral.integral_sub (f := fun s ↦ -M s.toNNReal ω)
                  (g := fun s ↦ s - 1 / 2) (hM_c.neg.intervalIntegrable _ _)
                  (hid_c.intervalIntegrable _ _), intervalIntegral.integral_neg, hlin_int]
            have hX0 : X 0 ω = x := by simp [X, W, gluedWienerProcess_zero]
            have hM_coe : X r ω ^ 2 = M r ω + (r : ℝ) := by simp [M]
            rw [spaceTimeDynkinProcess_apply, hint_gen, hint_sub,
              hfixed (t + (r : ℝ)) (t + 1) (X r ω) (by linarith),
              hfixed (t + 0) (t + 1) (X 0 ω) (by linarith), hX0, hM_coe]
            ring
        have hM_pred :=
          (hM_mart.stronglyAdapted.isStronglyPredictable_of_continuous hM_cont).mono
            ℱ.predictable_le_prod
        have hM_prod_int : Integrable (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦ M p.1.toNNReal p.2)
            ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod stdWienerInfinitePi) := by
          let μ0T : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
          have _ : IsFiniteMeasure μ0T :=
            ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
          have hsm : StronglyMeasurable
              (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦ M p.1.toNNReal p.2) :=
            hM_pred.comp_measurable (continuous_real_toNNReal.measurable.prodMap measurable_id)
          refine (hMdom_int.comp_snd (μ := μ0T)).mono' hsm.aestronglyMeasurable ?_
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae
            (ae_restrict_mem measurableSet_Ioc)] with ⟨s, ω⟩ hs
          have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
          exact (Real.norm_eq_abs _).trans_le (hM_le_dom s.toNNReal hsT ω)
        refine ⟨⟨fun r ↦ ?_, fun r hr ↦ ?_⟩, fun r hr ↦ ?_, ?_⟩
        · have hc_eq : (fun ω ↦ fixedHorizonVarianceIntegral Q ψ (t + 1) (t + r) (X r ω)) =
              fun ω ↦ ((t + 1) - (t + r)) * X r ω ^ 2 +
                ∫ u in (t + (r : ℝ))..(t + 1), (max (u - (t + (r : ℝ))) 0 - 1 / 2) :=
            funext fun ω ↦ by
              rw [fixedHorizonVarianceIntegral_apply]
              simp_rw [hker]
              have hci : IntervalIntegrable (fun u : ℝ ↦ max (u - (t + (r : ℝ))) 0 - 1 / 2)
                  volume (t + (r : ℝ)) (t + 1) :=
                (by fun_prop : Continuous fun u : ℝ ↦
                  max (u - (t + (r : ℝ))) 0 - 1 / 2).intervalIntegrable _ _
              rw [show (fun u ↦ X r ω ^ 2 + max (u - (t + (r : ℝ))) 0 - 1 / 2) =
                  fun u ↦ X r ω ^ 2 + (max (u - (t + (r : ℝ))) 0 - 1 / 2) from
                funext fun _ ↦ by ring,
                intervalIntegral.integral_add intervalIntegrable_const hci,
                intervalIntegral.integral_const, smul_eq_mul]
          dsimp only
          rw [hc_eq]
          exact (((hX_ad r).pow 2).const_mul _).add stronglyMeasurable_const
        · have heq_m : (fun ω ↦ fixedHorizonVarianceIntegral Q ψ (t + 1) (t + r) (X r ω)) =
              fun ω ↦ (1 - (r : ℝ)) * (M r ω + (r : ℝ)) - (1 - (r : ℝ)) * (r : ℝ) / 2 :=
            funext fun ω ↦ by
              rw [hfixed (t + (r : ℝ)) (t + 1) (X r ω)
                (by linarith [NNReal.coe_le_coe.mpr hr, hT_le])]
              simp [M]
          rw [heq_m]
          dsimp only [M]
          exact (((hM_mart.integrable r).add (integrable_const _)).const_mul _).sub
            (integrable_const _)
        · have hT_lt : (T : ℝ) < 1 := by norm_num [T]
          have h1 : ∀ ω, IntervalIntegrable (fun s : ℝ ↦
              spaceTimeItoGenerator (fun q y ↦ μ (t + q) y) (fun q y ↦ σ (t + q) y)
                (fun q z ↦ fixedHorizonVarianceIntegral Q ψ (t + 1) (t + q) z) s
                (X s.toNNReal ω)) volume 0 (r : ℝ) := fun ω ↦
            IntervalIntegrable.congr (fun s hs ↦ by
              rw [uIoc_of_le r.coe_nonneg] at hs
              exact (hgen_shift s (X s.toNNReal ω)
                (hs.2.trans_lt ((NNReal.coe_le_coe.mpr hr).trans_lt hT_lt))).symm)
              ((by fun_prop : Continuous fun s : ℝ ↦
                -(X s.toNNReal ω ^ 2) + 1 / 2).intervalIntegrable (0 : ℝ) (r : ℝ))
          refine ⟨.of_forall h1, ?_⟩
          have heq_i : (fun ω ↦ ∫ s in (0 : ℝ)..(r : ℝ),
              spaceTimeItoGenerator (fun q y ↦ μ (t + q) y) (fun q y ↦ σ (t + q) y)
                (fun q z ↦ fixedHorizonVarianceIntegral Q ψ (t + 1) (t + q) z) s
                (X s.toNNReal ω)) =
              fun ω ↦ -(∫ s in (0 : ℝ)..(r : ℝ), M s.toNNReal ω) -
                ((r : ℝ) ^ 2 / 2 - (r : ℝ) / 2) := funext fun ω ↦ by
            have hg1 : ∫ s in (0 : ℝ)..(r : ℝ),
                spaceTimeItoGenerator (fun q y ↦ μ (t + q) y) (fun q y ↦ σ (t + q) y)
                  (fun q z ↦ fixedHorizonVarianceIntegral Q ψ (t + 1) (t + q) z) s
                  (X s.toNNReal ω) =
                ∫ s in (0 : ℝ)..(r : ℝ), (-(X s.toNNReal ω ^ 2) + 1 / 2) :=
              intervalIntegral.integral_congr fun s hs ↦ by
                rw [uIcc_of_le r.coe_nonneg] at hs
                exact hgen_shift s (X s.toNNReal ω)
                  (hs.2.trans_lt ((NNReal.coe_le_coe.mpr hr).trans_lt hT_lt))
            have hg2 : EqOn (fun s : ℝ ↦ -(X s.toNNReal ω ^ 2) + 1 / 2)
                (fun s ↦ (-M s.toNNReal ω) - (s - 1 / 2)) (uIcc 0 (r : ℝ)) := fun s hs ↦ by
              rw [uIcc_of_le r.coe_nonneg] at hs
              simp only [M]; rw [Real.coe_toNNReal s hs.1]; ring
            have hMc : Continuous fun s : ℝ ↦ M s.toNNReal ω :=
              (hM_cont ω).comp continuous_real_toNNReal
            have hlin : ∫ s in (0 : ℝ)..(r : ℝ), (s - 1 / 2) = (r : ℝ) ^ 2 / 2 - (r : ℝ) / 2 := by
              have hd : ∀ s ∈ uIcc (0 : ℝ) (r : ℝ),
                  HasDerivAt (fun q : ℝ ↦ q ^ 2 / 2 - q / 2) (s - 1 / 2) s := fun s _ ↦ by
                convert ((hasDerivAt_pow 2 s).div_const 2).sub
                  ((hasDerivAt_id' s).div_const 2) using 1; ring
              exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
                ((continuous_id.sub continuous_const).intervalIntegrable _ _) |>.trans (by ring)
            rw [hg1, intervalIntegral.integral_congr hg2,
              intervalIntegral.integral_sub (f := fun s ↦ -M s.toNNReal ω)
                (g := fun s ↦ s - 1 / 2) (hMc.neg.intervalIntegrable _ _)
                ((continuous_id.sub continuous_const).intervalIntegrable _ _),
              intervalIntegral.integral_neg, hlin]
          rw [heq_i]
          exact (hI_int r hr).neg.sub (integrable_const _)
        · let N : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun r ω ↦
            (1 - ((min r T : ℝ≥0) : ℝ)) * M (min r T) ω +
              (∫ s in (0 : ℝ)..((min r T : ℝ≥0) : ℝ), M s.toNNReal ω) - x ^ 2
          rw [show (fun r ω ↦ spaceTimeDynkinProcess (fun s y ↦ μ (t + s) y)
              (fun s y ↦ σ (t + s) y) X
              (fun s y ↦ fixedHorizonVarianceIntegral Q ψ (t + 1) (t + s) y) (min r T) ω) = N
            from funext₂ fun r ω ↦ hDyn_id (min r T) (min_le_right r T) ω]
          have hN_ad : StronglyAdapted ℱ N := fun r ↦ by
            have hc : min r T ≤ r := min_le_left r T
            exact (((((hM_mart.stronglyAdapted (min r T)).mono (ℱ.mono hc)).const_mul _).add
              ((stronglyMeasurable_intervalIntegral_of_continuous ℱ hM_mart.stronglyAdapted
                hM_cont (min r T)).mono (ℱ.mono hc))).sub stronglyMeasurable_const)
          refine ⟨hN_ad, fun r₁ r₂ hr₁₂ ↦ ?_⟩
          rcases le_total T r₁ with hTr₁ | hr₁T
          · have hmin1 : min r₁ T = T := min_eq_right hTr₁
            have hmin2 : min r₂ T = T := min_eq_right (hTr₁.trans hr₁₂)
            have heq : N r₂ = N r₁ := by ext ω; dsimp only [N]; rw [hmin1, hmin2]
            rw [heq]
            exact (condExp_of_stronglyMeasurable (ℱ.le r₁) (hN_ad r₁)
              ((((hM_mart.integrable (min r₁ T)).const_mul _).add
                (hI_int (min r₁ T) (min_le_right r₁ T))).sub (integrable_const _))).eventuallyEq
          · let b : ℝ≥0 := min r₂ T
            have hrb : r₁ ≤ b := le_min hr₁₂ hr₁T
            have hbT : b ≤ T := min_le_right r₂ T
            have hr1_min : min r₁ T = r₁ := min_eq_left hr₁T
            have hNb_int : Integrable (N r₂) stdWienerInfinitePi :=
              (((hM_mart.integrable b).const_mul _).add (hI_int b hbT)).sub (integrable_const _)
            have hNr1_int : Integrable (N r₁) stdWienerInfinitePi := by
              have hNr1_eq : N r₁ = fun ω ↦ (1 - (r₁ : ℝ)) * M r₁ ω +
                  (∫ s in (0 : ℝ)..(r₁ : ℝ), M s.toNNReal ω) - x ^ 2 := by
                ext ω; dsimp only [N]; rw [hr1_min]
              rw [hNr1_eq]
              exact (((hM_mart.integrable r₁).const_mul _).add (hI_int r₁ hr₁T)).sub
                (integrable_const _)
            refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le r₁) hNb_int
              (fun _ _ _ ↦ hNr1_int.integrableOn)
              (fun A hA _ ↦ ?_) (hN_ad r₁).aestronglyMeasurable).symm
            have hA' : MeasurableSet A := ℱ.le r₁ _ hA
            have hMc_all : ∀ ω, Continuous fun s : ℝ ↦ M s.toNNReal ω :=
              fun ω ↦ (hM_cont ω).comp continuous_real_toNNReal
            have hsplit : ∀ ω, (∫ s in (0 : ℝ)..(b : ℝ), M s.toNNReal ω) =
                (∫ s in (0 : ℝ)..(r₁ : ℝ), M s.toNNReal ω) +
                  ∫ s in (r₁ : ℝ)..(b : ℝ), M s.toNNReal ω := fun ω ↦
              (intervalIntegral.integral_add_adjacent_intervals
                ((hMc_all ω).intervalIntegrable _ _)
                ((hMc_all ω).intervalIntegrable _ _)).symm
            have htail_int : Integrable (fun ω ↦ ∫ s in (r₁ : ℝ)..(b : ℝ), M s.toNNReal ω)
                stdWienerInfinitePi := by
              rw [show (fun ω ↦ ∫ s in (r₁ : ℝ)..(b : ℝ), M s.toNNReal ω) =
                  (fun ω ↦ ∫ s in (0 : ℝ)..(b : ℝ), M s.toNNReal ω) -
                    fun ω ↦ ∫ s in (0 : ℝ)..(r₁ : ℝ), M s.toNNReal ω from funext fun ω ↦ by
                  simp only [Pi.sub_apply, hsplit ω]; ring]
              exact (hI_int b hbT).sub (hI_int r₁ hr₁T)
            have hprod_sub : Integrable
                (fun p : ℝ × (ℕ → C(unitInterval, ℝ)) ↦ M p.1.toNNReal p.2)
                ((volume.restrict (Ioc (r₁ : ℝ) (b : ℝ))).prod
                  (stdWienerInfinitePi.restrict A)) :=
              hM_prod_int.mono_measure (Measure.prod_mono
                (Measure.restrict_mono (Ioc_subset_Ioc r₁.coe_nonneg (NNReal.coe_le_coe.mpr hbT))
                  le_rfl) Measure.restrict_le_self)
            have htail_swap : ∫ ω in A, (∫ s in (r₁ : ℝ)..(b : ℝ), M s.toNNReal ω)
                  ∂stdWienerInfinitePi =
                ((b : ℝ) - (r₁ : ℝ)) * ∫ ω in A, M r₁ ω ∂stdWienerInfinitePi := by
              simp_rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hrb)]
              rw [← MeasureTheory.integral_integral_swap hprod_sub]
              have hslice : ∀ s ∈ Ioc (r₁ : ℝ) (b : ℝ),
                  ∫ ω in A, M s.toNNReal ω ∂stdWienerInfinitePi =
                    ∫ ω in A, M r₁ ω ∂stdWienerInfinitePi := fun s hs ↦
                (hM_mart.setIntegral_eq
                  ((Real.le_toNNReal_iff_coe_le (r₁.coe_nonneg.trans hs.1.le)).mpr hs.1.le)
                  hA).symm
              rw [setIntegral_congr_fun measurableSet_Ioc hslice, setIntegral_const, smul_eq_mul,
                Measure.real_def, Real.volume_Ioc,
                ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hrb))]
            have hMb : ∫ ω in A, M b ω ∂stdWienerInfinitePi =
                ∫ ω in A, M r₁ ω ∂stdWienerInfinitePi := (hM_mart.setIntegral_eq hrb hA).symm
            have hM_int : ∀ r : ℝ≥0, Integrable (M r) stdWienerInfinitePi :=
              fun r ↦ hM_mart.integrable r
            have hLHS_eq : ∫ ω in A, N r₂ ω ∂stdWienerInfinitePi =
                (1 - (b : ℝ)) * ∫ ω in A, M b ω ∂stdWienerInfinitePi +
                  ((∫ ω in A, (∫ s in (0 : ℝ)..(r₁ : ℝ), M s.toNNReal ω)
                      ∂stdWienerInfinitePi) +
                    ∫ ω in A, (∫ s in (r₁ : ℝ)..(b : ℝ), M s.toNNReal ω)
                      ∂stdWienerInfinitePi) -
                  x ^ 2 * stdWienerInfinitePi.real A := by
              change ∫ ω in A, ((1 - (b : ℝ)) * M b ω +
                  (∫ s in (0 : ℝ)..(b : ℝ), M s.toNNReal ω)) - x ^ 2 ∂stdWienerInfinitePi = _
              rw [integral_sub
                  (f := fun ω ↦ (1 - (b : ℝ)) * M b ω +
                    ∫ s in (0 : ℝ)..(b : ℝ), M s.toNNReal ω) (g := fun _ ↦ x ^ 2)
                  (((hM_int b).const_mul _).add (hI_int b hbT)).integrableOn
                  (integrable_const _).integrableOn,
                integral_add (f := fun ω ↦ (1 - (b : ℝ)) * M b ω)
                  (g := fun ω ↦ ∫ s in (0 : ℝ)..(b : ℝ), M s.toNNReal ω)
                  ((hM_int b).const_mul _).integrableOn (hI_int b hbT).integrableOn,
                integral_const_mul, setIntegral_const, smul_eq_mul,
                mul_comm (stdWienerInfinitePi.real A)]
              simp_rw [hsplit]
              rw [integral_add (f := fun ω ↦ ∫ s in (0 : ℝ)..(r₁ : ℝ), M s.toNNReal ω)
                (g := fun ω ↦ ∫ s in (r₁ : ℝ)..(b : ℝ), M s.toNNReal ω)
                (hI_int r₁ hr₁T).integrableOn htail_int.integrableOn]
            have hRHS_eq : ∫ ω in A, N r₁ ω ∂stdWienerInfinitePi =
                (1 - (r₁ : ℝ)) * ∫ ω in A, M r₁ ω ∂stdWienerInfinitePi +
                  (∫ ω in A, (∫ s in (0 : ℝ)..(r₁ : ℝ), M s.toNNReal ω)
                      ∂stdWienerInfinitePi) -
                  x ^ 2 * stdWienerInfinitePi.real A := by
              dsimp only [N]; rw [hr1_min]
              rw [integral_sub
                  (f := fun ω ↦ (1 - (r₁ : ℝ)) * M r₁ ω +
                    ∫ s in (0 : ℝ)..(r₁ : ℝ), M s.toNNReal ω) (g := fun _ ↦ x ^ 2)
                  (((hM_int r₁).const_mul _).add (hI_int r₁ hr₁T)).integrableOn
                  (integrable_const _).integrableOn,
                integral_add (f := fun ω ↦ (1 - (r₁ : ℝ)) * M r₁ ω)
                  (g := fun ω ↦ ∫ s in (0 : ℝ)..(r₁ : ℝ), M s.toNNReal ω)
                  ((hM_int r₁).const_mul _).integrableOn (hI_int r₁ hr₁T).integrableOn,
                integral_const_mul, setIntegral_const, smul_eq_mul,
                mul_comm (stdWienerInfinitePi.real A)]
            rw [hLHS_eq, hRHS_eq, hMb, htail_swap]; ring
      refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, ℱ, stdWienerInfinitePi, inferInstance, T, X,
        hT_pos, hT_le, .of_forall fun _ ↦ by simp [X, W, gluedWienerProcess_zero],
        .of_forall fun ω ↦ (hX_cont ω).continuousAt.comp_continuousWithinAt
          (continuous_real_toNNReal.continuousWithinAt),
        fun h _ ↦ (measurable_const.add (hm h.toNNReal)).aemeasurable, hX_law, hDyn, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · refine DifferentiableAt.congr_of_eventuallyEq (f := fun r ↦
            (t + 1 - r) * x ^ 2 - (t + 1 - r) * (1 - (t + 1 - r)) / 2) ?_
          (eventually_of_mem (Iio_mem_nhds (by linarith : t < t + 1)) fun r hr ↦
            hfixed r (t + 1) x (le_of_lt hr))
        fun_prop
      · intro h hh
        rw [show fixedHorizonVarianceIntegral Q ψ (t + 1) (t + h) =
            fun y ↦ (1 - h) * y ^ 2 - (1 - h) * (1 - (1 - h)) / 2 from funext fun y ↦ by
          simpa using hfixed (t + h) (t + 1) y (by linarith [hh.2, hT_le])]
        fun_prop
      · intro h _ u _
        rw [twoParamSemigroupOfSemigroup_apply, bmStepKernel_apply]
        exact ((memLp_id_gaussianReal 2).integrable_sq).sub (integrable_const _)
      · intro h hh
        let μu : Measure ℝ := volume.restrict (Ioc (t + h) (t + 1))
        let νy : Measure ℝ := Q t (t + h) x
        have _ : IsFiniteMeasure μu :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        have _ : IsProbabilityMeasure νy := by
          dsimp only [νy]
          rw [twoParamSemigroupOfSemigroup_apply, add_sub_cancel_left, bmStepKernel_apply]
          infer_instance
        have hker_meas : Measurable (Function.uncurry fun u y ↦
            twoParamSemigroupOp Q (t + h) u (ψ u) y) := by
          simp_rw [Function.uncurry_def, hker]
          exact ((continuous_snd.pow 2).add ((continuous_fst.sub continuous_const).max
            continuous_const)).sub continuous_const |>.measurable
        have hbound_int : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2 + 2) (μu.prod νy) := by
          have hint2 : Integrable (fun y : ℝ ↦ y ^ 2) νy := by
            dsimp [νy]
            rw [twoParamSemigroupOfSemigroup_apply, add_sub_cancel_left, bmStepKernel_apply]
            exact (memLp_id_gaussianReal 2).integrable_sq
          exact (hint2.comp_snd (μ := μu)).add (integrable_const _)
        refine hbound_int.mono' hker_meas.aestronglyMeasurable ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (ae_restrict_mem measurableSet_Ioc)] with ⟨u, y⟩ hu
        rw [Function.uncurry_apply_pair, hker, Real.norm_eq_abs]
        have hm0 : 0 ≤ max (u - (t + h)) 0 := le_max_right _ _
        have hm1 : max (u - (t + h)) 0 ≤ 1 := max_le (by linarith [hu.2, hh.1]) zero_le_one
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg y]
      · refine ContinuousAt.continuousWithinAt (ContinuousAt.congr_of_eventuallyEq
          (f := fun p : ℝ × ℝ ↦ -(p.2 ^ 2) + 1 / 2) (by fun_prop) ?_)
        exact eventually_of_mem ((isOpen_Iio.preimage continuous_fst).mem_nhds
          (show ((t, x) : ℝ × ℝ).1 ∈ Iio (t + 1) by simp)) fun ⟨r, y⟩ hr ↦ hgen_fixed r y hr
      · have hT_lt : (T : ℝ) < 1 := by norm_num [T]
        refine ⟨(T : ℝ), ⟨hT_pos, le_rfl⟩, fun ω ↦ Mdom ω + 1, hMdom_int.add (integrable_const _),
          .of_forall fun ω r hr ↦ ?_⟩
        have htr : t + r < t + 1 := by linarith [hr.2, hT_lt]
        rw [hgen_fixed (t + r) (X r.toNNReal ω) htr]
        have hr_le : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
        have hbd := hM_le_dom r.toNNReal hr_le ω
        rw [show -(X r.toNNReal ω ^ 2) + 1 / 2 =
            -(X r.toNNReal ω ^ 2 - (r.toNNReal : ℝ)) - r + 1 / 2 by
            rw [Real.coe_toNNReal r hr.1]; ring]
        have hr1 : |(-r + 1 / 2 : ℝ)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [hr.1, hr.2, hT_le]
        calc |-(X r.toNNReal ω ^ 2 - (r.toNNReal : ℝ)) - r + 1 / 2|
            = |-(X r.toNNReal ω ^ 2 - (r.toNNReal : ℝ)) + (-r + 1 / 2)| := by ring_nf
          _ ≤ |-(X r.toNNReal ω ^ 2 - (r.toNNReal : ℝ))| + |(-r + 1 / 2 : ℝ)| := abs_add_le _ _
          _ ≤ Mdom ω + 1 := by rw [abs_neg]; exact add_le_add hbd hr1)
  exact ⟨Q, μ, σ, ψ, 0, 1, 1, hQ_ne, fun _ _ ↦ one_ne_zero, le_rfl, zero_lt_one, zero_lt_one,
    hQ, hcurve, fun t _ x ↦ hrel_all t x, hcons⟩

end Papers.arxiv_2608_01479

end
