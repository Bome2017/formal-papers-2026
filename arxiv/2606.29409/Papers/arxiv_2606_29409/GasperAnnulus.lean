module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilmar Gahramanov, Tuğba Hırlı, R. Semih
   Kanber, Hjalmar Rosengren, "New Beta Integral from Supersymmetric Gauge Theory on Projective
   Space", arXiv:2606.29409 (v1), https://arxiv.org/abs/2606.29409. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29409.GasperCircle
import PaperLib.Analysis.SeveralComplexVariables.HolomorphicIntegral
import TauCeti.Analysis.Complex.Annulus.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# Analytic Continuation and Scaling of Gasper's Contour Integral

Extends the specialized Gasper contour integral identity `\eqref{gci}` from generic unit-disk
parameters (`gasperIntegral_circle_generic`) to arbitrary nonzero parameters in the unit disk via
one-variable-at-a-time analytic continuation, and deduces the general circle-cycle version on
`circleCycle 0 R` under `SeparatesPoles`.

## Main declarations

* `Papers.arxiv_2606_29409.analyticOnNhd_contourIntegral`: complex-analyticity of normalized
  contour integrals `u ↦ contourIntegral C (G u)` in a holomorphic parameter `u ∈ Ω`.
* `Papers.arxiv_2606_29409.contourIntegral_circleCycle_scale`: radius scaling for normalized
  contour integrals around `0`.
* `Papers.arxiv_2606_29409.gasperIntegral_circle_unit`: specialized Gasper identity on
  `circleCycle 0 1` without `a i * b j ∉ q ^ ℤ` or `‖a 0‖, ‖b 0‖ < 1` hypotheses.
* `Papers.arxiv_2606_29409.gasperIntegral_circle`: specialized Gasper identity on
  `circleCycle 0 R` for any `R > 0` satisfying `SeparatesPoles`.
-/

public section

namespace Papers.arxiv_2606_29409

open Complex Filter MeasureTheory Metric Set TauCeti TauCeti.Contour
open scoped Real Topology

/-! ### Analyticity of holomorphic parameter contour integrals -/

private lemma differentiableOn_intervalIntegral_contour {C : Cycle}
    (hz0 : (0 : ℂ) ∉ Cycle.trace C) {Ω : Set ℂ} (hΩ : IsOpen Ω) {G : ℂ → ℂ → ℂ}
    (hcont : ContinuousOn (Function.uncurry G) (Ω ×ˢ Cycle.trace C))
    (hholo : ∀ z ∈ Cycle.trace C, DifferentiableOn ℂ (fun u ↦ G u z) Ω)
    {γ : PiecewiseC1ClosedCurve} (hγ : γ ∈ FreeAbelianGroup.support C)
    {p q : ℝ} (hpq : p ≤ q) (hsub : Ioc p q ⊆ uIcc γ.a γ.b)
    (hderiv_int : IntervalIntegrable (fun t ↦ deriv γ t) volume p q)
    (hG_int : ∀ u ∈ Ω, IntervalIntegrable
      (fun t ↦ deriv γ t • ((2 * Real.pi * Complex.I * γ t)⁻¹ * G u (γ t))) volume p q) :
    DifferentiableOn ℂ
      (fun u ↦ ∫ t in Ioc p q, deriv γ t • ((2 * Real.pi * Complex.I * γ t)⁻¹ * G u (γ t)))
      Ω := by
  let e : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  let Ω₁ : Set (Fin 1 → ℂ) := e ⁻¹' Ω
  have hΩ₁ : IsOpen Ω₁ := hΩ.preimage e.continuous
  let μ : Measure ℝ := volume.restrict (Ioc p q)
  let F : ℝ → (Fin 1 → ℂ) → ℂ :=
    fun t w ↦ deriv γ t • ((2 * Real.pi * Complex.I * γ t)⁻¹ * G (w 0) (γ t))
  have he_apply : ∀ w : Fin 1 → ℂ, e w = w 0 := fun _ ↦ rfl
  have hint : ∀ w ∈ Ω₁, Integrable (fun t ↦ F t w) μ := fun w hw ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).mp (hG_int (w 0) hw)
  have hholo₁ : ∀ᵐ t ∂μ, DifferentiableOn ℂ (F t) Ω₁ := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦ ?_)
    have hγt : γ t ∈ Cycle.trace C := Cycle.mem_trace_iff.mpr ⟨γ, hγ, ⟨t, hsub ht, rfl⟩⟩
    have hGt : DifferentiableOn ℂ (fun u ↦ G u (γ t)) Ω := hholo (γ t) hγt
    exact ((hGt.const_mul (2 * Real.pi * Complex.I * γ t)⁻¹).const_smul (deriv γ t)).comp
      (e.differentiable.differentiableOn (s := Ω₁)) (fun _ hw ↦ hw)
  have hbound : ∀ w₀ ∈ Ω₁, ∃ δ > 0, ∃ M : ℝ,
      ∀ w ∈ closedBall w₀ δ ∩ Ω₁, ∫ t, ‖F t w‖ ∂μ ≤ M := by
    intro w₀ hw₀
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hΩ (w₀ 0) hw₀
    let δ : ℝ := r / 2
    have hδ : 0 < δ := half_pos hr
    have hball_sub : closedBall (w₀ 0) δ ⊆ Ω :=
      (closedBall_subset_ball (half_lt_self hr)).trans hr_sub
    let K : Set (ℂ × ℂ) := closedBall (w₀ 0) δ ×ˢ Cycle.trace C
    have hK : IsCompact K := (isCompact_closedBall (w₀ 0) δ).prod (Cycle.isCompact_trace C)
    let H : ℂ × ℂ → ℂ := fun z ↦ (2 * Real.pi * Complex.I * z.2)⁻¹ * G z.1 z.2
    have hH_cont : ContinuousOn H K := by
      have hK_sub : K ⊆ Ω ×ˢ Cycle.trace C := Set.prod_mono hball_sub Subset.rfl
      have hinv : ContinuousOn (fun z : ℂ × ℂ ↦ (2 * Real.pi * Complex.I * z.2)⁻¹) K := by
        refine ContinuousOn.inv₀ (continuousOn_const.mul continuousOn_snd) fun z hz ↦ ?_
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero) ?_
        · exact ofReal_ne_zero.mpr Real.pi_ne_zero
        · exact fun h0 ↦ hz0 (h0 ▸ hz.2)
      exact hinv.mul (hcont.mono hK_sub)
    obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hH_cont
    let C₁ : ℝ := max C₀ 0
    have hC₁_nn : 0 ≤ C₁ := le_max_right C₀ 0
    have hC₁ : ∀ z ∈ K, ‖H z‖ ≤ C₁ := fun z hz ↦ (hC₀ z hz).trans (le_max_left C₀ 0)
    have hderiv_on : Integrable (fun t ↦ ‖deriv γ t‖ * C₁) μ :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).mp hderiv_int.norm).mul_const C₁
    refine ⟨δ, hδ, ∫ t, ‖deriv γ t‖ * C₁ ∂μ, fun w hw ↦ ?_⟩
    have hw_ball : w 0 ∈ closedBall (w₀ 0) δ := by
      have hw1 : w ∈ closedBall w₀ δ := hw.1
      rw [mem_closedBall, dist_eq_norm] at hw1 ⊢
      exact (norm_le_pi_norm (w - w₀) 0).trans hw1
    refine integral_mono_ae (hint w hw.2).norm hderiv_on ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦ ?_)
    have hγt : γ t ∈ Cycle.trace C := Cycle.mem_trace_iff.mpr ⟨γ, hγ, ⟨t, hsub ht, rfl⟩⟩
    have hle := hC₁ (w 0, γ t) ⟨hw_ball, hγt⟩
    dsimp only [F, H] at hle ⊢
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  have hdiff₁ := Complex.differentiableOn_integral_of_norm_le hΩ₁ hint hholo₁ hbound
  have hcomp : (fun u ↦ ∫ t in Ioc p q,
        deriv γ t • ((2 * Real.pi * Complex.I * γ t)⁻¹ * G u (γ t))) =
      (fun w ↦ ∫ t, F t w ∂μ) ∘ e.symm := rfl
  rw [hcomp]
  exact hdiff₁.comp e.symm.differentiable.differentiableOn fun u hu ↦ by
    change e (e.symm u) ∈ Ω
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hu

/-- If `(0 : ℂ) ∉ Cycle.trace C`, `G` is jointly continuous on `Ω ×ˢ Cycle.trace C`, and
`u ↦ G u z` is holomorphic on the open set `Ω` for every `z ∈ Cycle.trace C`, then
`u ↦ contourIntegral C (G u)` is complex-analytic on `Ω`. -/
theorem analyticOnNhd_contourIntegral {C : Cycle} (hz0 : (0 : ℂ) ∉ Cycle.trace C)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {G : ℂ → ℂ → ℂ}
    (hcont : ContinuousOn (Function.uncurry G) (Ω ×ˢ Cycle.trace C))
    (hholo : ∀ z ∈ Cycle.trace C, DifferentiableOn ℂ (fun u ↦ G u z) Ω) :
    AnalyticOnNhd ℂ (fun u ↦ contourIntegral C (G u)) Ω := by
  refine DifferentiableOn.analyticOnNhd ?_ hΩ
  have hcongr : (fun u ↦ contourIntegral C (G u)) = fun u ↦ ∑ γ ∈ FreeAbelianGroup.support C,
      (FreeAbelianGroup.coeff γ C : ℂ) *
        ∫ t in γ.a..γ.b, deriv γ t • ((2 * Real.pi * Complex.I * γ t)⁻¹ * G u (γ t)) := by
    ext u
    rw [contourIntegral_def, Cycle.integral_eq_sum_support]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [zsmul_eq_mul]
  rw [hcongr]
  refine DifferentiableOn.fun_sum fun γ hγ ↦ DifferentiableOn.const_mul ?_ _
  have hG_ab : ∀ u ∈ Ω, IntervalIntegrable
      (fun t ↦ deriv γ t • ((2 * Real.pi * Complex.I * γ t)⁻¹ * G u (γ t))) volume γ.a γ.b := by
    intro u hu
    have hinv : ContinuousOn (fun z : ℂ ↦ (2 * Real.pi * Complex.I * z)⁻¹) (Cycle.trace C) := by
      refine ContinuousOn.inv₀ (continuousOn_const.mul continuousOn_id) fun z hz ↦ ?_
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero) ?_
      · exact ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact fun h0 ↦ hz0 (h0 ▸ hz)
    have hGz : ContinuousOn (fun z ↦ G u z) (Cycle.trace C) :=
      hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦ ⟨hu, hz⟩
    exact Cycle.intervalIntegrable_of_mem_support (hinv.mul hGz) hγ
  rcases le_or_gt γ.a γ.b with hab | hba
  · have heq : (fun u ↦ ∫ t in γ.a..γ.b,
          deriv γ t • ((2 * Real.pi * Complex.I * γ t)⁻¹ * G u (γ t))) =
        fun u ↦ ∫ t in Ioc γ.a γ.b,
          deriv γ t • ((2 * Real.pi * Complex.I * γ t)⁻¹ * G u (γ t)) := by
      ext u
      exact intervalIntegral.integral_of_le hab
    rw [heq]
    exact differentiableOn_intervalIntegral_contour hz0 hΩ hcont hholo hγ hab
      (Ioc_subset_Icc_self.trans (by rw [uIcc_of_le hab])) γ.intervalIntegrable_deriv hG_ab
  · have heq : (fun u ↦ ∫ t in γ.a..γ.b,
          deriv γ t • ((2 * Real.pi * Complex.I * γ t)⁻¹ * G u (γ t))) =
        fun u ↦ -∫ t in Ioc γ.b γ.a,
          deriv γ t • ((2 * Real.pi * Complex.I * γ t)⁻¹ * G u (γ t)) := by
      ext u
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hba.le]
    rw [heq]
    refine DifferentiableOn.neg ?_
    exact differentiableOn_intervalIntegral_contour hz0 hΩ hcont hholo hγ hba.le
      (Ioc_subset_Icc_self.trans (by rw [uIcc_of_ge hba.le]))
      γ.intervalIntegrable_deriv.symm (fun u hu ↦ (hG_ab u hu).symm)

/-! ### Circle-cycle scaling -/

/-- Radius scaling for the normalized contour integral along `circleCycle 0 R` (`R > 0`). -/
theorem contourIntegral_circleCycle_scale {R : ℝ} (hR : 0 < R) (g : ℂ → ℂ) :
    contourIntegral (circleCycle 0 R) g =
      contourIntegral (circleCycle 0 1) (fun w ↦ g ((R : ℂ) * w)) := by
  have hR0 : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  rw [contourIntegral_circleCycle, contourIntegral_circleCycle, circleIntegral_def_Icc,
    circleIntegral_def_Icc]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  have hcm_eq : circleMap 0 R θ = (R : ℂ) * circleMap 0 1 θ := by
    simp only [circleMap, zero_add, ofReal_one, one_mul]
  have hderiv_eq : deriv (circleMap 0 R) θ = (R : ℂ) * deriv (circleMap 0 1) θ := by
    rw [deriv_circleMap, deriv_circleMap, hcm_eq]
    ring
  have hcm1_ne : circleMap 0 1 θ ≠ 0 := circleMap_ne_center one_ne_zero
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, hcm_eq, hderiv_eq]
  field_simp [hR0, hcm1_ne, Real.pi_ne_zero]

/-! ### Analytic continuation of Gasper's identity on the unit circle -/

private lemma frequently_mem_diff_countable {V S : Set ℂ} (hV : IsOpen V) (hS : S.Countable)
    {w : ℂ} (hw : w ∈ V) : ∃ᶠ u in 𝓝[≠] w, u ∈ V \ S := by
  rw [Filter.frequently_iff]
  intro T hT
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hT
  have hopen : IsOpen (ball w δ ∩ V) := isOpen_ball.inter hV
  have hne : (ball w δ ∩ V).Nonempty := ⟨w, mem_ball_self hδ, hw⟩
  have hdense : Dense (insert w S)ᶜ := (hS.insert w).dense_compl ℂ
  obtain ⟨u, hu_compl, hu_open⟩ := hdense.exists_mem_open hopen hne
  have hu_ne : u ≠ w := fun h ↦ hu_compl (by simp [h])
  have hu_notS : u ∉ S := fun h ↦ hu_compl (Or.inr h)
  exact ⟨u, hδ_sub ⟨hu_open.1, hu_ne⟩, hu_open.2, hu_notS⟩

private lemma exists_radius_pow_four_gt {q : ℂ} (hq1 : ‖q‖ < 1) :
    ∃ r₀ : ℝ, r₀ ∈ Ioo 0 1 ∧ ‖q‖ < r₀ ^ 4 := by
  have htend : Tendsto (fun t : ℝ ↦ t ^ 4) (𝓝[<] 1) (𝓝 ((1 : ℝ) ^ 4)) :=
    ((continuous_pow 4).tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_pow] at htend
  have hev_lt : ∀ᶠ t : ℝ in 𝓝[<] 1, ‖q‖ < t ^ 4 :=
    tendsto_const_nhds.eventually_lt htend hq1
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[<] 1, (0 : ℝ) < t :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_const_lt zero_lt_one
  have hev_lt1 : ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 := eventually_nhdsWithin_of_forall fun _ ht ↦ ht
  obtain ⟨r₀, hr₀_gt, hr₀_pos, hr₀_lt1⟩ := (hev_lt.and (hev_pos.and hev_lt1)).exists
  exact ⟨r₀, ⟨hr₀_pos, hr₀_lt1⟩, hr₀_gt⟩

private lemma analyticOnNhd_gasper_lhs_and_rhs {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {a b : ℂ → Fin 3 → ℂ}
    (ha_diff : ∀ i, DifferentiableOn ℂ (fun u ↦ a u i) Ω)
    (hb_diff : ∀ j, DifferentiableOn ℂ (fun u ↦ b u j) Ω)
    (ha0 : ∀ u ∈ Ω, ∀ i, a u i ≠ 0) (hb0 : ∀ u ∈ Ω, ∀ j, b u j ≠ 0)
    (ha1 : ∀ u ∈ Ω, ‖a u 1‖ < 1) (ha2 : ∀ u ∈ Ω, ‖a u 2‖ < 1)
    (hb1 : ∀ u ∈ Ω, ‖b u 1‖ < 1) (hb2 : ∀ u ∈ Ω, ‖b u 2‖ < 1) :
    AnalyticOnNhd ℂ (fun u ↦ contourIntegral (circleCycle 0 1) (gasperIntegrand q (a u) (b u)))
        Ω ∧
      AnalyticOnNhd ℂ (fun u ↦ gasperRHS q (a u) (b u)) Ω := by
  have hz0 : (0 : ℂ) ∉ Cycle.trace (circleCycle 0 1) := by
    rw [Cycle.trace_circleCycle]; simp
  have htrace_norm : ∀ z ∈ Cycle.trace (circleCycle 0 1), ‖z‖ = 1 := fun z hz ↦ by
    rwa [Cycle.trace_circleCycle, abs_one, mem_sphere_zero_iff_norm] at hz
  have htrace_ne : ∀ z ∈ Cycle.trace (circleCycle 0 1), z ≠ 0 :=
    fun z hz h0 ↦ hz0 (h0 ▸ hz)
  have hnorm_lt : ∀ {x y : ℂ}, ‖x‖ < 1 → ‖y‖ < 1 → ‖x * y‖ < 1 := fun hx hy ↦ by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hy.le).trans_lt hx
  have hPoch_diff : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f Ω →
      DifferentiableOn ℂ (fun u ↦ qPochhammerInf (f u) q) Ω := fun hf ↦
    (differentiable_qPochhammerInf_left hq1).differentiableOn.comp hf (fun _ _ ↦ mem_univ _)
  have hPoch_cont : ∀ {f : ℂ × ℂ → ℂ} {S : Set (ℂ × ℂ)}, ContinuousOn f S →
      ContinuousOn (fun p ↦ qPochhammerInf (f p) q) S := fun hf ↦
    (continuous_qPochhammerInf_left hq1).continuousOn.comp hf (fun _ _ ↦ mem_univ _)
  have hden_trace_ne : ∀ z ∈ Cycle.trace (circleCycle 0 1), ∀ u ∈ Ω,
      qPochhammerInf (z * a u 1) q * qPochhammerInf (z * a u 2) q *
        qPochhammerInf (b u 1 * z⁻¹) q * qPochhammerInf (b u 2 * z⁻¹) q ≠ 0 := by
    intro z hz u hu
    have hzn := htrace_norm z hz
    have hzinvn : ‖z⁻¹‖ = 1 := by rw [norm_inv, hzn, inv_one]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by simpa [norm_mul, hzn] using ha1 u hu))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by simpa [norm_mul, hzn] using ha2 u hu)))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by simpa [norm_mul, hzinvn] using hb1 u hu)))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by simpa [norm_mul, hzinvn] using hb2 u hu))
  have hainv : ∀ i, DifferentiableOn ℂ (fun u ↦ (a u i)⁻¹) Ω := fun i ↦
    (ha_diff i).inv fun u hu ↦ ha0 u hu i
  have hbinv : ∀ j, DifferentiableOn ℂ (fun u ↦ (b u j)⁻¹) Ω := fun j ↦
    (hb_diff j).inv fun u hu ↦ hb0 u hu j
  have hLHS : AnalyticOnNhd ℂ
      (fun u ↦ contourIntegral (circleCycle 0 1) (gasperIntegrand q (a u) (b u))) Ω := by
    let G : ℂ → ℂ → ℂ := fun u z ↦ gasperIntegrand q (a u) (b u) z
    refine analyticOnNhd_contourIntegral hz0 hΩ (G := G) ?_ ?_
    · let K := Ω ×ˢ Cycle.trace (circleCycle 0 1)
      have ha_cont : ∀ i, ContinuousOn (fun p : ℂ × ℂ ↦ a p.1 i) K := fun i ↦
        (ha_diff i).continuousOn.comp continuousOn_fst (fun _ hp ↦ hp.1)
      have hb_cont : ∀ j, ContinuousOn (fun p : ℂ × ℂ ↦ b p.1 j) K := fun j ↦
        (hb_diff j).continuousOn.comp continuousOn_fst (fun _ hp ↦ hp.1)
      have hainv_cont : ∀ i, ContinuousOn (fun p : ℂ × ℂ ↦ (a p.1 i)⁻¹) K := fun i ↦
        (ha_cont i).inv₀ fun p hp ↦ ha0 p.1 hp.1 i
      have hbinv_cont : ∀ j, ContinuousOn (fun p : ℂ × ℂ ↦ (b p.1 j)⁻¹) K := fun j ↦
        (hb_cont j).inv₀ fun p hp ↦ hb0 p.1 hp.1 j
      have hz_cont : ContinuousOn (fun p : ℂ × ℂ ↦ p.2) K := continuousOn_snd
      have hzinv_cont : ContinuousOn (fun p : ℂ × ℂ ↦ p.2⁻¹) K :=
        hz_cont.inv₀ fun p hp ↦ htrace_ne p.2 hp.2
      have hth_cont : ContinuousOn
          (fun p : ℂ × ℂ ↦ qTheta q (p.2 * q * (a p.1 0)⁻¹ * (b p.1 1)⁻¹ * (b p.1 2)⁻¹)) K := by
        refine (differentiableOn_qTheta hq1).continuousOn.comp
          ((((hz_cont.mul continuousOn_const).mul (hainv_cont 0)).mul (hbinv_cont 1)).mul
            (hbinv_cont 2)) fun p hp ↦ ?_
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (htrace_ne p.2 hp.2) hq0)
          (inv_ne_zero (ha0 p.1 hp.1 0))) (inv_ne_zero (hb0 p.1 hp.1 1)))
          (inv_ne_zero (hb0 p.1 hp.1 2))
      have hnum : ContinuousOn (fun p : ℂ × ℂ ↦
          qPochhammerInf (p.2 * q * (b p.1 0)⁻¹) q * qPochhammerInf (q * p.2⁻¹ * (a p.1 0)⁻¹) q *
            qTheta q (p.2 * q * (a p.1 0)⁻¹ * (b p.1 1)⁻¹ * (b p.1 2)⁻¹)) K :=
        ((hPoch_cont ((hz_cont.mul continuousOn_const).mul (hbinv_cont 0))).mul
          (hPoch_cont ((continuousOn_const.mul hzinv_cont).mul (hainv_cont 0)))).mul hth_cont
      have hden : ContinuousOn (fun p : ℂ × ℂ ↦
          qPochhammerInf (p.2 * a p.1 1) q * qPochhammerInf (p.2 * a p.1 2) q *
            qPochhammerInf (b p.1 1 * p.2⁻¹) q * qPochhammerInf (b p.1 2 * p.2⁻¹) q) K :=
        (((hPoch_cont (hz_cont.mul (ha_cont 1))).mul (hPoch_cont (hz_cont.mul (ha_cont 2)))).mul
          (hPoch_cont ((hb_cont 1).mul hzinv_cont))).mul
          (hPoch_cont ((hb_cont 2).mul hzinv_cont))
      have hfun : Function.uncurry G = fun p : ℂ × ℂ ↦
          (qPochhammerInf (p.2 * q * (b p.1 0)⁻¹) q * qPochhammerInf (q * p.2⁻¹ * (a p.1 0)⁻¹) q *
            qTheta q (p.2 * q * (a p.1 0)⁻¹ * (b p.1 1)⁻¹ * (b p.1 2)⁻¹)) /
          (qPochhammerInf (p.2 * a p.1 1) q * qPochhammerInf (p.2 * a p.1 2) q *
            qPochhammerInf (b p.1 1 * p.2⁻¹) q * qPochhammerInf (b p.1 2 * p.2⁻¹) q) := by
        ext ⟨u, z⟩; exact gasperIntegrand_def q (a u) (b u) z
      rw [hfun]
      exact hnum.div hden fun p hp ↦ hden_trace_ne p.2 hp.2 p.1 hp.1
    · intro z hz
      have hz_ne := htrace_ne z hz
      have hth_diff : DifferentiableOn ℂ
          (fun u ↦ qTheta q (z * q * (a u 0)⁻¹ * (b u 1)⁻¹ * (b u 2)⁻¹)) Ω := by
        refine (differentiableOn_qTheta hq1).comp
          ((((hainv 0).const_mul (z * q)).mul (hbinv 1)).mul (hbinv 2)) fun u hu ↦ ?_
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz_ne hq0)
          (inv_ne_zero (ha0 u hu 0))) (inv_ne_zero (hb0 u hu 1))) (inv_ne_zero (hb0 u hu 2))
      have hnum : DifferentiableOn ℂ (fun u ↦
          qPochhammerInf (z * q * (b u 0)⁻¹) q * qPochhammerInf (q * z⁻¹ * (a u 0)⁻¹) q *
            qTheta q (z * q * (a u 0)⁻¹ * (b u 1)⁻¹ * (b u 2)⁻¹)) Ω :=
        ((hPoch_diff ((hbinv 0).const_mul (z * q))).mul
          (hPoch_diff ((hainv 0).const_mul (q * z⁻¹)))).mul hth_diff
      have hden : DifferentiableOn ℂ (fun u ↦
          qPochhammerInf (z * a u 1) q * qPochhammerInf (z * a u 2) q *
            qPochhammerInf (b u 1 * z⁻¹) q * qPochhammerInf (b u 2 * z⁻¹) q) Ω :=
        (((hPoch_diff ((ha_diff 1).const_mul z)).mul
          (hPoch_diff ((ha_diff 2).const_mul z))).mul
          (hPoch_diff ((hb_diff 1).mul_const z⁻¹))).mul
          (hPoch_diff ((hb_diff 2).mul_const z⁻¹))
      have hfun : (fun u ↦ G u z) = fun u ↦
          (qPochhammerInf (z * q * (b u 0)⁻¹) q * qPochhammerInf (q * z⁻¹ * (a u 0)⁻¹) q *
            qTheta q (z * q * (a u 0)⁻¹ * (b u 1)⁻¹ * (b u 2)⁻¹)) /
          (qPochhammerInf (z * a u 1) q * qPochhammerInf (z * a u 2) q *
            qPochhammerInf (b u 1 * z⁻¹) q * qPochhammerInf (b u 2 * z⁻¹) q) := by
        ext u; exact gasperIntegrand_def q (a u) (b u) z
      rw [hfun]
      exact hnum.div hden fun u hu ↦ hden_trace_ne z hz u hu
  have hRHS : AnalyticOnNhd ℂ (fun u ↦ gasperRHS q (a u) (b u)) Ω := by
    refine DifferentiableOn.analyticOnNhd ?_ hΩ
    have hnum : DifferentiableOn ℂ (fun u ↦
        qPochhammerInf (q * (a u 0)⁻¹ * (b u 0)⁻¹) q *
          qPochhammerInf (q * (a u 1)⁻¹ * (b u 0)⁻¹) q *
          qPochhammerInf (q * (a u 2)⁻¹ * (b u 0)⁻¹) q *
          qPochhammerInf (q * (a u 0)⁻¹ * (b u 1)⁻¹) q *
          qPochhammerInf (q * (a u 0)⁻¹ * (b u 2)⁻¹) q) Ω :=
      ((((hPoch_diff (((hainv 0).const_mul q).mul (hbinv 0))).mul
        (hPoch_diff (((hainv 1).const_mul q).mul (hbinv 0)))).mul
        (hPoch_diff (((hainv 2).const_mul q).mul (hbinv 0)))).mul
        (hPoch_diff (((hainv 0).const_mul q).mul (hbinv 1)))).mul
        (hPoch_diff (((hainv 0).const_mul q).mul (hbinv 2)))
    have hden : DifferentiableOn ℂ (fun u ↦
        qPochhammerInf q q *
          qPochhammerInf (a u 1 * b u 1) q * qPochhammerInf (a u 2 * b u 1) q *
          qPochhammerInf (a u 1 * b u 2) q * qPochhammerInf (a u 2 * b u 2) q) Ω :=
      ((((differentiableOn_const _).mul
        (hPoch_diff ((ha_diff 1).mul (hb_diff 1)))).mul
        (hPoch_diff ((ha_diff 2).mul (hb_diff 1)))).mul
        (hPoch_diff ((ha_diff 1).mul (hb_diff 2)))).mul
        (hPoch_diff ((ha_diff 2).mul (hb_diff 2)))
    have hfun : (fun u ↦ gasperRHS q (a u) (b u)) = fun u ↦
        (qPochhammerInf (q * (a u 0)⁻¹ * (b u 0)⁻¹) q *
          qPochhammerInf (q * (a u 1)⁻¹ * (b u 0)⁻¹) q *
          qPochhammerInf (q * (a u 2)⁻¹ * (b u 0)⁻¹) q *
          qPochhammerInf (q * (a u 0)⁻¹ * (b u 1)⁻¹) q *
          qPochhammerInf (q * (a u 0)⁻¹ * (b u 2)⁻¹) q) /
        (qPochhammerInf q q *
          qPochhammerInf (a u 1 * b u 1) q * qPochhammerInf (a u 2 * b u 1) q *
          qPochhammerInf (a u 1 * b u 2) q * qPochhammerInf (a u 2 * b u 2) q) := by
      ext u; exact gasperRHS_def q (a u) (b u)
    rw [hfun]
    refine hnum.div hden fun u hu ↦ ?_
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (qPochhammerInf_ne_zero_of_norm_lt_one hq1 hq1)
      (qPochhammerInf_ne_zero_of_norm_lt_one hq1 (hnorm_lt (ha1 u hu) (hb1 u hu))))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq1 (hnorm_lt (ha2 u hu) (hb1 u hu))))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq1 (hnorm_lt (ha1 u hu) (hb2 u hu))))
      (qPochhammerInf_ne_zero_of_norm_lt_one hq1 (hnorm_lt (ha2 u hu) (hb2 u hu)))
  exact ⟨hLHS, hRHS⟩

private lemma gasper_eq_on_of_frequently {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    {Ω V : Set ℂ} (hΩ : IsOpen Ω) (hpre : IsPreconnected Ω) (hV : IsOpen V)
    {w₀ : ℂ} (hw₀V : w₀ ∈ V) (hVΩ : w₀ ∈ Ω) {S : Set ℂ} (hS : S.Countable)
    {a b : ℂ → Fin 3 → ℂ}
    (ha_diff : ∀ i, DifferentiableOn ℂ (fun u ↦ a u i) Ω)
    (hb_diff : ∀ j, DifferentiableOn ℂ (fun u ↦ b u j) Ω)
    (ha0 : ∀ u ∈ Ω, ∀ i, a u i ≠ 0) (hb0 : ∀ u ∈ Ω, ∀ j, b u j ≠ 0)
    (ha1 : ∀ u ∈ Ω, ‖a u 1‖ < 1) (ha2 : ∀ u ∈ Ω, ‖a u 2‖ < 1)
    (hb1 : ∀ u ∈ Ω, ‖b u 1‖ < 1) (hb2 : ∀ u ∈ Ω, ‖b u 2‖ < 1)
    (hstep : ∀ u ∈ V \ S,
      contourIntegral (circleCycle 0 1) (gasperIntegrand q (a u) (b u)) =
        gasperRHS q (a u) (b u)) :
    ∀ u ∈ Ω,
      contourIntegral (circleCycle 0 1) (gasperIntegrand q (a u) (b u)) =
        gasperRHS q (a u) (b u) := by
  have han := analyticOnNhd_gasper_lhs_and_rhs hq0 hq1 hΩ ha_diff hb_diff ha0 hb0 ha1 ha2 hb1 hb2
  exact fun u hu ↦ han.1.eqOn_of_preconnected_of_frequently_eq han.2 hpre hVΩ
    ((frequently_mem_diff_countable hV hS hw₀V).mono hstep) hu

/-- Evaluation of the specialized Gasper contour integral on the unit circle for all nonzero
parameters satisfying `‖a 1‖, ‖a 2‖, ‖b 1‖, ‖b 2‖ < 1` and the balancing condition
`∏ i, a i * b i = q` (removing `‖a 0‖, ‖b 0‖ < 1` and `a i * b j ∉ q ^ ℤ`). -/
theorem gasperIntegral_circle_unit {q : ℂ} {a b : Fin 3 → ℂ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : ∀ i, a i ≠ 0) (hb0 : ∀ i, b i ≠ 0)
    (hbal : ∏ i : Fin 3, a i * b i = q)
    (ha1 : ‖a 1‖ < 1) (ha2 : ‖a 2‖ < 1)
    (hb1 : ‖b 1‖ < 1) (hb2 : ‖b 2‖ < 1) :
    contourIntegral (circleCycle 0 1) (gasperIntegrand q a b) = gasperRHS q a b := by
  obtain ⟨r₀, hr₀, hq_lt_r₀⟩ := exists_radius_pow_four_gt hq1
  let m₀ : ℝ := ‖q‖ / r₀ ^ 4
  have hm₀_nn : 0 ≤ m₀ := div_nonneg (norm_nonneg q) (pow_nonneg hr₀.1.le 4)
  have hm₀_lt1 : m₀ < 1 := (div_lt_one (pow_pos hr₀.1 4)).mpr hq_lt_r₀
  let A₀ : Set ℂ := ball (0 : ℂ) 1 \ closedBall 0 r₀
  let D₀ : Set ℂ := ball (0 : ℂ) 1 \ closedBall 0 m₀
  let D₁ : Set ℂ := ball (0 : ℂ) 1 \ closedBall 0 0
  let U₀ : Set ℂ := {(0 : ℂ)}ᶜ
  have hA₀_open : IsOpen A₀ := isOpen_ball.sdiff isClosed_closedBall
  have hD₀_open : IsOpen D₀ := isOpen_ball.sdiff isClosed_closedBall
  have hD₁_open : IsOpen D₁ := isOpen_ball.sdiff isClosed_closedBall
  have hU₀_open : IsOpen U₀ := isOpen_compl_singleton
  have hD₁_pre : IsPreconnected D₁ := TauCeti.Complex.isPreconnected_ball_diff_closedBall le_rfl 1
  have hU₀_pre : IsPreconnected U₀ :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ)).isPreconnected
  have hA₀_sub_D₁ : A₀ ⊆ D₁ := fun x hx ↦
    ⟨hx.1, fun hx0 ↦ hx.2 (closedBall_subset_closedBall hr₀.1.le hx0)⟩
  have hD₀_sub_U₀ : D₀ ⊆ U₀ := fun x hx h0 ↦
    hx.2 (by
      rw [mem_singleton_iff] at h0
      simpa [h0, mem_closedBall] using hm₀_nn)
  have hD₁_mem : ∀ {x : ℂ}, x ∈ D₁ → x ≠ 0 ∧ ‖x‖ < 1 := fun {x} hx ↦
    ⟨fun h0 ↦ hx.2 (by simp [h0]), by simpa [mem_ball, dist_zero_right] using hx.1⟩
  have hann_mem : ∀ {r : ℝ} {x : ℂ}, 0 ≤ r → x ∈ ball (0 : ℂ) 1 \ closedBall 0 r →
      x ≠ 0 ∧ r < ‖x‖ ∧ ‖x‖ < 1 := fun {r x} hr hx ↦ by
    have hlt : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx.1
    have hgt : r < ‖x‖ := by
      have hnot := hx.2
      rw [mem_closedBall, dist_zero_right, not_le] at hnot
      exact hnot
    exact ⟨norm_pos_iff.mp (hr.trans_lt hgt), hgt, hlt⟩
  have hw_mem : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      (((r + 1) / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 \ closedBall 0 r := fun {r} hr0 hr1 ↦ by
    have h1 : r < (r + 1) / 2 := by linarith
    have h2 : (r + 1) / 2 < 1 := by linarith
    have hn : ‖(((r + 1) / 2 : ℝ) : ℂ)‖ = (r + 1) / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨by rw [mem_ball, dist_zero_right, hn]; exact h2,
      by rw [mem_closedBall, dist_zero_right, hn, not_le]; exact h1⟩
  let wA : ℂ := ((r₀ + 1) / 2 : ℝ)
  have hwA : wA ∈ A₀ := hw_mem hr₀.1.le hr₀.2
  let wD : ℂ := ((m₀ + 1) / 2 : ℝ)
  have hwD : wD ∈ D₀ := hw_mem hm₀_nn hm₀_lt1
  let P : ℂ → ℂ → ℂ → ℂ → ℂ → Prop := fun x₀ x₁ x₂ y₁ y₂ ↦
    contourIntegral (circleCycle 0 1)
        (gasperIntegrand q ![x₀, x₁, x₂] ![q / (x₀ * x₁ * x₂ * y₁ * y₂), y₁, y₂]) =
      gasperRHS q ![x₀, x₁, x₂] ![q / (x₀ * x₁ * x₂ * y₁ * y₂), y₁, y₂]
  -- Step 1: analytic continuation in a₀ from D₀ \ S₀ to U₀ = {0}ᶜ
  have hstep1 : ∀ x₁ ∈ A₀, ∀ x₂ ∈ A₀, ∀ y₁ ∈ A₀, ∀ y₂ ∈ A₀,
      (∀ k : ℤ, x₁ * y₁ ≠ q ^ k) → (∀ k : ℤ, x₁ * y₂ ≠ q ^ k) →
      (∀ k : ℤ, x₂ * y₁ ≠ q ^ k) → (∀ k : ℤ, x₂ * y₂ ≠ q ^ k) →
      (∀ k : ℤ, x₁ * x₂ * y₁ * y₂ ≠ q ^ k) →
      ∀ x₀ ∈ U₀, P x₀ x₁ x₂ y₁ y₂ := by
    intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂ h11 h12 h21 h22 hprod x₀ hx₀
    obtain ⟨hx₁0, hx₁r, hx₁1⟩ := hann_mem hr₀.1.le hx₁
    obtain ⟨hx₂0, hx₂r, hx₂1⟩ := hann_mem hr₀.1.le hx₂
    obtain ⟨hy₁0, hy₁r, hy₁1⟩ := hann_mem hr₀.1.le hy₁
    obtain ⟨hy₂0, hy₂r, hy₂1⟩ := hann_mem hr₀.1.le hy₂
    let S₀ : Set ℂ :=
      Set.range (fun k : ℤ ↦ q ^ k / y₁) ∪ Set.range (fun k : ℤ ↦ q ^ k / y₂) ∪
        Set.range (fun k : ℤ ↦ q ^ (1 - k) / (x₂ * y₁ * y₂)) ∪
        Set.range (fun k : ℤ ↦ q ^ (1 - k) / (x₁ * y₁ * y₂))
    have hS₀ : S₀.Countable :=
      (((Set.countable_range _).union (Set.countable_range _)).union
        (Set.countable_range _)).union (Set.countable_range _)
    refine gasper_eq_on_of_frequently hq0 hq1 hU₀_open hU₀_pre hD₀_open hwD (hD₀_sub_U₀ hwD) hS₀
      (a := fun u ↦ ![u, x₁, x₂])
      (b := fun u ↦ ![q / (u * x₁ * x₂ * y₁ * y₂), y₁, y₂])
      (fun i ↦ by
        fin_cases i <;> first | exact differentiableOn_id | exact differentiableOn_const _)
      (fun j ↦ by
        fin_cases j
        · refine (differentiableOn_const q).div ?_ fun u hu ↦
            mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
              (mem_compl_singleton_iff.mp hu) hx₁0) hx₂0) hy₁0) hy₂0
          exact (((differentiableOn_id.mul_const _).mul_const _).mul_const _).mul_const _
        · exact differentiableOn_const _
        · exact differentiableOn_const _)
      (fun u hu i ↦ by
        have hu0 : u ≠ 0 := mem_compl_singleton_iff.mp hu
        fin_cases i <;> first | exact hu0 | exact hx₁0 | exact hx₂0)
      (fun u hu j ↦ by
        have hu0 : u ≠ 0 := mem_compl_singleton_iff.mp hu
        fin_cases j
        · exact div_ne_zero hq0
            (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 hx₁0) hx₂0) hy₁0) hy₂0)
        · exact hy₁0
        · exact hy₂0)
      (fun _ _ ↦ hx₁1) (fun _ _ ↦ hx₂1) (fun _ _ ↦ hy₁1) (fun _ _ ↦ hy₂1) ?_ x₀ hx₀
    rintro u ⟨huD, huS⟩
    obtain ⟨hu0, hum₀, hu1⟩ := hann_mem hm₀_nn huD
    have hbal_u : ∏ i : Fin 3, ![u, x₁, x₂] i * ![q / (u * x₁ * x₂ * y₁ * y₂), y₁, y₂] i = q := by
      rw [Fin.prod_univ_three]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hu0, hx₁0, hx₂0, hy₁0, hy₂0]
    have hb0_lt : ‖![q / (u * x₁ * x₂ * y₁ * y₂), y₁, y₂] 0‖ < 1 := by
      dsimp only [Matrix.cons_val_zero]
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul]
      have hden_gt : ‖q‖ < ‖u‖ * ‖x₁‖ * ‖x₂‖ * ‖y₁‖ * ‖y₂‖ := by
        have hr12 : r₀ * r₀ < ‖x₁‖ * ‖x₂‖ := mul_lt_mul' hx₁r.le hx₂r hr₀.1.le (hr₀.1.trans hx₁r)
        have hy12 : r₀ * r₀ < ‖y₁‖ * ‖y₂‖ := mul_lt_mul' hy₁r.le hy₂r hr₀.1.le (hr₀.1.trans hy₁r)
        have h4 : r₀ ^ 4 < ‖x₁‖ * ‖x₂‖ * ‖y₁‖ * ‖y₂‖ := by
          have h1234 := mul_lt_mul' hr12.le hy12 (mul_nonneg hr₀.1.le hr₀.1.le)
            (mul_pos (hr₀.1.trans hx₁r) (hr₀.1.trans hx₂r))
          linarith [show r₀ ^ 4 = (r₀ * r₀) * (r₀ * r₀) by ring,
            show (‖x₁‖ * ‖x₂‖) * (‖y₁‖ * ‖y₂‖) = ‖x₁‖ * ‖x₂‖ * ‖y₁‖ * ‖y₂‖ by ring]
        have hprod5 : m₀ * r₀ ^ 4 < ‖u‖ * (‖x₁‖ * ‖x₂‖ * ‖y₁‖ * ‖y₂‖) :=
          mul_lt_mul' hum₀.le h4 (pow_nonneg hr₀.1.le 4) (hm₀_nn.trans_lt hum₀)
        have hm₀_eq : m₀ * r₀ ^ 4 = ‖q‖ := div_mul_cancel₀ _ (pow_pos hr₀.1 4).ne'
        linarith [hm₀_eq]
      exact (div_lt_one (by positivity)).mpr hden_gt
    have hsep_u : ∀ i j : Fin 3, ∀ k : ℤ,
        ![u, x₁, x₂] i * ![q / (u * x₁ * x₂ * y₁ * y₂), y₁, y₂] j ≠ q ^ k := by
      intro i j k hk
      fin_cases i <;> fin_cases j
      · have heq : x₁ * x₂ * y₁ * y₂ = q ^ (1 - k) := by
          rw [zpow_sub₀ hq0, zpow_one]
          have hk' : u * (q / (u * x₁ * x₂ * y₁ * y₂)) = q ^ k := hk
          rw [← hk']; field_simp [hu0, hx₁0, hx₂0, hy₁0, hy₂0, hq0]
        exact hprod (1 - k) heq
      · have hk' : u * y₁ = q ^ k := hk
        exact huS (Or.inl (Or.inl (Or.inl ⟨k, by dsimp only; rw [← hk']; field_simp [hy₁0]⟩)))
      · have hk' : u * y₂ = q ^ k := hk
        exact huS (Or.inl (Or.inl (Or.inr ⟨k, by dsimp only; rw [← hk']; field_simp [hy₂0]⟩)))
      · have hk' : x₁ * (q / (u * x₁ * x₂ * y₁ * y₂)) = q ^ k := hk
        refine huS (Or.inl (Or.inr ⟨k, ?_⟩))
        dsimp only; rw [zpow_sub₀ hq0, zpow_one, ← hk']
        field_simp [hu0, hx₁0, hx₂0, hy₁0, hy₂0, hq0]
      · exact h11 k hk
      · exact h12 k hk
      · have hk' : x₂ * (q / (u * x₁ * x₂ * y₁ * y₂)) = q ^ k := hk
        refine huS (Or.inr ⟨k, ?_⟩)
        dsimp only; rw [zpow_sub₀ hq0, zpow_one, ← hk']
        field_simp [hu0, hx₁0, hx₂0, hy₁0, hy₂0, hq0]
      · exact h21 k hk
      · exact h22 k hk
    exact gasperIntegral_circle_generic hq0 hq1
      (fun i ↦ by fin_cases i <;> first | exact hu0 | exact hx₁0 | exact hx₂0)
      (fun i ↦ by fin_cases i <;> first | exact hu1 | exact hx₁1 | exact hx₂1)
      (fun j ↦ by
        fin_cases j
        · exact div_ne_zero hq0
            (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 hx₁0) hx₂0) hy₁0) hy₂0)
        · exact hy₁0
        · exact hy₂0)
      (fun j ↦ by fin_cases j <;> first | exact hb0_lt | exact hy₁1 | exact hy₂1)
      hbal_u hsep_u
  -- Step 2: analytic continuation in a₁ from A₀ \ S₁ to D₁
  have hstep2 : ∀ x₀ ∈ U₀, ∀ x₂ ∈ A₀, ∀ y₁ ∈ A₀, ∀ y₂ ∈ A₀,
      (∀ k : ℤ, x₂ * y₁ ≠ q ^ k) → (∀ k : ℤ, x₂ * y₂ ≠ q ^ k) →
      ∀ x₁ ∈ D₁, P x₀ x₁ x₂ y₁ y₂ := by
    intro x₀ hx₀ x₂ hx₂ y₁ hy₁ y₂ hy₂ h21 h22 x₁ hx₁
    have hx₀0 : x₀ ≠ 0 := mem_compl_singleton_iff.mp hx₀
    obtain ⟨hx₂0, _, hx₂1⟩ := hann_mem hr₀.1.le hx₂
    obtain ⟨hy₁0, _, hy₁1⟩ := hann_mem hr₀.1.le hy₁
    obtain ⟨hy₂0, _, hy₂1⟩ := hann_mem hr₀.1.le hy₂
    let S₁ : Set ℂ :=
      Set.range (fun k : ℤ ↦ q ^ k / y₁) ∪ Set.range (fun k : ℤ ↦ q ^ k / y₂) ∪
        Set.range (fun k : ℤ ↦ q ^ k / (x₂ * y₁ * y₂))
    have hS₁ : S₁.Countable :=
      ((Set.countable_range _).union (Set.countable_range _)).union (Set.countable_range _)
    refine gasper_eq_on_of_frequently hq0 hq1 hD₁_open hD₁_pre hA₀_open hwA (hA₀_sub_D₁ hwA) hS₁
      (a := fun u ↦ ![x₀, u, x₂])
      (b := fun u ↦ ![q / (x₀ * u * x₂ * y₁ * y₂), y₁, y₂])
      (fun i ↦ by
        fin_cases i <;> first | exact differentiableOn_id | exact differentiableOn_const _)
      (fun j ↦ by
        fin_cases j
        · refine (differentiableOn_const q).div ?_ fun u hu ↦
            mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hx₀0 (hD₁_mem hu).1) hx₂0)
              hy₁0) hy₂0
          exact ((((differentiableOn_const x₀).mul differentiableOn_id).mul_const _).mul_const
            _).mul_const _
        · exact differentiableOn_const _
        · exact differentiableOn_const _)
      (fun u hu i ↦ by fin_cases i <;> first | exact hx₀0 | exact (hD₁_mem hu).1 | exact hx₂0)
      (fun u hu j ↦ by
        fin_cases j
        · exact div_ne_zero hq0
            (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hx₀0 (hD₁_mem hu).1) hx₂0)
              hy₁0) hy₂0)
        · exact hy₁0
        · exact hy₂0)
      (fun u hu ↦ (hD₁_mem hu).2) (fun _ _ ↦ hx₂1) (fun _ _ ↦ hy₁1) (fun _ _ ↦ hy₂1) ?_ x₁ hx₁
    rintro u ⟨huA, huS⟩
    exact hstep1 u huA x₂ hx₂ y₁ hy₁ y₂ hy₂
      (fun k hk ↦ huS (Or.inl (Or.inl ⟨k, by dsimp only; rw [← hk]; field_simp [hy₁0]⟩)))
      (fun k hk ↦ huS (Or.inl (Or.inr ⟨k, by dsimp only; rw [← hk]; field_simp [hy₂0]⟩)))
      h21 h22
      (fun k hk ↦ huS (Or.inr ⟨k, by dsimp only; rw [← hk]; field_simp [hx₂0, hy₁0, hy₂0]⟩))
      x₀ hx₀
  -- Step 3: analytic continuation in a₂ from A₀ \ S₂ to D₁
  have hstep3 : ∀ x₀ ∈ U₀, ∀ x₁ ∈ D₁, ∀ y₁ ∈ A₀, ∀ y₂ ∈ A₀,
      ∀ x₂ ∈ D₁, P x₀ x₁ x₂ y₁ y₂ := by
    intro x₀ hx₀ x₁ hx₁ y₁ hy₁ y₂ hy₂ x₂ hx₂
    have hx₀0 : x₀ ≠ 0 := mem_compl_singleton_iff.mp hx₀
    obtain ⟨hx₁0, hx₁1⟩ := hD₁_mem hx₁
    obtain ⟨hy₁0, _, hy₁1⟩ := hann_mem hr₀.1.le hy₁
    obtain ⟨hy₂0, _, hy₂1⟩ := hann_mem hr₀.1.le hy₂
    let S₂ : Set ℂ := Set.range (fun k : ℤ ↦ q ^ k / y₁) ∪ Set.range (fun k : ℤ ↦ q ^ k / y₂)
    have hS₂ : S₂.Countable := (Set.countable_range _).union (Set.countable_range _)
    refine gasper_eq_on_of_frequently hq0 hq1 hD₁_open hD₁_pre hA₀_open hwA (hA₀_sub_D₁ hwA) hS₂
      (a := fun u ↦ ![x₀, x₁, u])
      (b := fun u ↦ ![q / (x₀ * x₁ * u * y₁ * y₂), y₁, y₂])
      (fun i ↦ by
        fin_cases i <;> first | exact differentiableOn_id | exact differentiableOn_const _)
      (fun j ↦ by
        fin_cases j
        · refine (differentiableOn_const q).div ?_ fun u hu ↦
            mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hx₀0 hx₁0) (hD₁_mem hu).1)
              hy₁0) hy₂0
          exact (((differentiableOn_const (x₀ * x₁)).mul differentiableOn_id).mul_const
            y₁).mul_const y₂
        · exact differentiableOn_const _
        · exact differentiableOn_const _)
      (fun u hu i ↦ by fin_cases i <;> first | exact hx₀0 | exact hx₁0 | exact (hD₁_mem hu).1)
      (fun u hu j ↦ by
        fin_cases j
        · exact div_ne_zero hq0
            (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hx₀0 hx₁0) (hD₁_mem hu).1)
              hy₁0) hy₂0)
        · exact hy₁0
        · exact hy₂0)
      (fun _ _ ↦ hx₁1) (fun u hu ↦ (hD₁_mem hu).2) (fun _ _ ↦ hy₁1) (fun _ _ ↦ hy₂1) ?_ x₂ hx₂
    rintro u ⟨huA, huS⟩
    exact hstep2 x₀ hx₀ u huA y₁ hy₁ y₂ hy₂
      (fun k hk ↦ huS (Or.inl ⟨k, by dsimp only; rw [← hk]; field_simp [hy₁0]⟩))
      (fun k hk ↦ huS (Or.inr ⟨k, by dsimp only; rw [← hk]; field_simp [hy₂0]⟩))
      x₁ hx₁
  -- Step 4: analytic continuation in b₁ from A₀ to D₁
  have hstep4 : ∀ x₀ ∈ U₀, ∀ x₁ ∈ D₁, ∀ x₂ ∈ D₁, ∀ y₂ ∈ A₀,
      ∀ y₁ ∈ D₁, P x₀ x₁ x₂ y₁ y₂ := by
    intro x₀ hx₀ x₁ hx₁ x₂ hx₂ y₂ hy₂ y₁ hy₁
    have hx₀0 : x₀ ≠ 0 := mem_compl_singleton_iff.mp hx₀
    obtain ⟨hx₁0, hx₁1⟩ := hD₁_mem hx₁
    obtain ⟨hx₂0, hx₂1⟩ := hD₁_mem hx₂
    obtain ⟨hy₂0, _, hy₂1⟩ := hann_mem hr₀.1.le hy₂
    refine gasper_eq_on_of_frequently hq0 hq1 hD₁_open hD₁_pre hA₀_open hwA (hA₀_sub_D₁ hwA)
      countable_empty
      (a := fun _ ↦ ![x₀, x₁, x₂])
      (b := fun u ↦ ![q / (x₀ * x₁ * x₂ * u * y₂), u, y₂])
      (fun _ ↦ differentiableOn_const _)
      (fun j ↦ by
        fin_cases j
        · refine (differentiableOn_const q).div ?_ fun u hu ↦
            mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hx₀0 hx₁0) hx₂0)
              (hD₁_mem hu).1) hy₂0
          exact ((differentiableOn_const (x₀ * x₁ * x₂)).mul differentiableOn_id).mul_const y₂
        · exact differentiableOn_id
        · exact differentiableOn_const _)
      (fun _ _ i ↦ by fin_cases i <;> first | exact hx₀0 | exact hx₁0 | exact hx₂0)
      (fun u hu j ↦ by
        fin_cases j
        · exact div_ne_zero hq0
            (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hx₀0 hx₁0) hx₂0)
              (hD₁_mem hu).1) hy₂0)
        · exact (hD₁_mem hu).1
        · exact hy₂0)
      (fun _ _ ↦ hx₁1) (fun _ _ ↦ hx₂1) (fun u hu ↦ (hD₁_mem hu).2) (fun _ _ ↦ hy₂1)
      (fun u hu ↦ hstep3 x₀ hx₀ x₁ hx₁ u hu.1 y₂ hy₂ x₂ hx₂) y₁ hy₁
  -- Step 5: analytic continuation in b₂ from A₀ to D₁
  have hstep5 : ∀ x₀ ∈ U₀, ∀ x₁ ∈ D₁, ∀ x₂ ∈ D₁, ∀ y₁ ∈ D₁, ∀ y₂ ∈ D₁,
      P x₀ x₁ x₂ y₁ y₂ := by
    intro x₀ hx₀ x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂
    have hx₀0 : x₀ ≠ 0 := mem_compl_singleton_iff.mp hx₀
    obtain ⟨hx₁0, hx₁1⟩ := hD₁_mem hx₁
    obtain ⟨hx₂0, hx₂1⟩ := hD₁_mem hx₂
    obtain ⟨hy₁0, hy₁1⟩ := hD₁_mem hy₁
    refine gasper_eq_on_of_frequently hq0 hq1 hD₁_open hD₁_pre hA₀_open hwA (hA₀_sub_D₁ hwA)
      countable_empty
      (a := fun _ ↦ ![x₀, x₁, x₂])
      (b := fun u ↦ ![q / (x₀ * x₁ * x₂ * y₁ * u), y₁, u])
      (fun _ ↦ differentiableOn_const _)
      (fun j ↦ by
        fin_cases j
        · refine (differentiableOn_const q).div ?_ fun u hu ↦
            mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hx₀0 hx₁0) hx₂0) hy₁0)
              (hD₁_mem hu).1
          exact (differentiableOn_const (x₀ * x₁ * x₂ * y₁)).mul differentiableOn_id
        · exact differentiableOn_const _
        · exact differentiableOn_id)
      (fun _ _ i ↦ by fin_cases i <;> first | exact hx₀0 | exact hx₁0 | exact hx₂0)
      (fun u hu j ↦ by
        fin_cases j
        · exact div_ne_zero hq0
            (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hx₀0 hx₁0) hx₂0) hy₁0)
              (hD₁_mem hu).1)
        · exact hy₁0
        · exact (hD₁_mem hu).1)
      (fun _ _ ↦ hx₁1) (fun _ _ ↦ hx₂1) (fun _ _ ↦ hy₁1) (fun u hu ↦ (hD₁_mem hu).2)
      (fun u hu ↦ hstep4 x₀ hx₀ x₁ hx₁ x₂ hx₂ u hu.1 y₁ hy₁) y₂ hy₂
  have hmem_D₁ : ∀ {x : ℂ}, x ≠ 0 → ‖x‖ < 1 → x ∈ D₁ := fun hx0 hx1 ↦
    ⟨by simpa [mem_ball, dist_zero_right] using hx1,
      fun h ↦ hx0 (by simpa [mem_closedBall, dist_zero_right] using h)⟩
  have hmain := hstep5 (a 0) (mem_compl_singleton_iff.mpr (ha0 0)) (a 1) (hmem_D₁ (ha0 1) ha1)
    (a 2) (hmem_D₁ (ha0 2) ha2) (b 1) (hmem_D₁ (hb0 1) hb1) (b 2) (hmem_D₁ (hb0 2) hb2)
  have ha_eq : ![a 0, a 1, a 2] = a := by ext i; fin_cases i <;> rfl
  have hb_eq : ![q / (a 0 * a 1 * a 2 * b 1 * b 2), b 1, b 2] = b := by
    ext j; fin_cases j
    · change q / (a 0 * a 1 * a 2 * b 1 * b 2) = b 0
      rw [← hbal, Fin.prod_univ_three]; field_simp [ha0 0, ha0 1, ha0 2, hb0 1, hb0 2]
    · rfl
    · rfl
  simpa only [P, ha_eq, hb_eq] using hmain

/-! ### General circle-cycle Gasper integral -/

/-- Evaluation of the specialized Gasper contour integral on `circleCycle 0 R` (`R > 0`) under
`0 < ‖q‖ < 1`, the balancing condition `∏ i, a i * b i = q`, and `SeparatesPoles`. -/
theorem gasperIntegral_circle {q : ℂ} {a b : Fin 3 → ℂ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hbal : ∏ i : Fin 3, a i * b i = q)
    {R : ℝ} (hR : 0 < R)
    (hsep : SeparatesPoles q ![a 1, a 2] ![b 1, b 2] (circleCycle 0 R)) :
    contourIntegral (circleCycle 0 R) (gasperIntegrand q a b) = gasperRHS q a b := by
  have hprod_ne : ∏ i : Fin 3, a i * b i ≠ 0 := hbal.symm ▸ hq0
  have ha0 : ∀ i, a i ≠ 0 := fun i hi ↦
    hprod_ne <| Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_mul])
  have hb0 : ∀ j, b j ≠ 0 := fun j hj ↦
    hprod_ne <| Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, mul_zero])
  have hR0 : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  let a' : Fin 3 → ℂ := fun i ↦ a i * (R : ℂ)
  let b' : Fin 3 → ℂ := fun j ↦ b j * (R : ℂ)⁻¹
  have hbal' : ∏ i : Fin 3, a' i * b' i = q := by
    rw [← hbal]; refine Finset.prod_congr rfl fun i _ ↦ ?_; dsimp only [a', b']; field_simp [hR0]
  have hout_lt : ∀ i : Fin 2, ‖![a 1, a 2] i * (R : ℂ)‖ < 1 := fun i ↦ by
    have hnot := hsep.out_not_mem i 0
    have hwind := hsep.out_windingNumber i 0
    simp only [pow_zero, mul_one, Cycle.trace_circleCycle, abs_of_pos hR,
      mem_sphere_zero_iff_norm] at hnot hwind
    have hnot_lt : ¬ ‖(![a 1, a 2] i)⁻¹‖ < R := fun hlt ↦ by
      have h1 := Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (c := 0)
        (w := (![a 1, a 2] i)⁻¹) (by simpa [dist_zero_right] using hlt)
      rw [hwind] at h1; exact zero_ne_one h1
    have hgt : R < ‖(![a 1, a 2] i)⁻¹‖ := lt_of_le_of_ne (not_lt.mp hnot_lt) (Ne.symm hnot)
    have hnorm_pos : 0 < ‖![a 1, a 2] i‖ := norm_pos_iff.mpr (by fin_cases i <;> exact ha0 _)
    rw [norm_inv, ← one_div] at hgt
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, mul_comm]
    exact (lt_div_iff₀ hnorm_pos).mp hgt
  have hin_lt : ∀ j : Fin 2, ‖![b 1, b 2] j * (R : ℂ)⁻¹‖ < 1 := fun j ↦ by
    have hnot := hsep.in_not_mem j 0
    have hwind := hsep.in_windingNumber j 0
    simp only [pow_zero, mul_one, Cycle.trace_circleCycle, abs_of_pos hR,
      mem_sphere_zero_iff_norm] at hnot hwind
    have hnot_gt : ¬ R < ‖![b 1, b 2] j‖ := fun hgt ↦ by
      have h0 := Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (c := 0)
        (w := ![b 1, b 2] j) hR.le (by simpa [dist_zero_right] using hgt)
      rw [hwind] at h0; exact one_ne_zero h0
    have hlt : ‖![b 1, b 2] j‖ < R := lt_of_le_of_ne (not_lt.mp hnot_gt) hnot
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le, ← div_eq_mul_inv]
    exact (div_lt_one hR).mpr hlt
  have hint_scale : (fun w ↦ gasperIntegrand q a b ((R : ℂ) * w)) = gasperIntegrand q a' b' := by
    ext w; rw [gasperIntegrand_def, gasperIntegrand_def]; dsimp only [a', b']
    have h1 : (R : ℂ) * w * q * (b 0)⁻¹ = w * q * (b 0 * (R : ℂ)⁻¹)⁻¹ := by
      rw [mul_inv, inv_inv]; ring
    have h2 : q * ((R : ℂ) * w)⁻¹ * (a 0)⁻¹ = q * w⁻¹ * (a 0 * (R : ℂ))⁻¹ := by
      rw [mul_inv, mul_inv]; ring
    have h3 : (R : ℂ) * w * q * (a 0)⁻¹ * (b 1)⁻¹ * (b 2)⁻¹ =
        w * q * (a 0 * (R : ℂ))⁻¹ * (b 1 * (R : ℂ)⁻¹)⁻¹ * (b 2 * (R : ℂ)⁻¹)⁻¹ := by
      simp only [mul_inv, inv_inv]; field_simp [hR0]
    have ha_sc : ∀ x : ℂ, (R : ℂ) * w * x = w * (x * (R : ℂ)) := fun x ↦ by ring
    have hb_sc : ∀ y : ℂ, y * ((R : ℂ) * w)⁻¹ = y * (R : ℂ)⁻¹ * w⁻¹ := fun y ↦ by
      rw [mul_inv]; ring
    rw [h1, h2, h3, ha_sc (a 1), ha_sc (a 2), hb_sc (b 1), hb_sc (b 2)]
  have hrhs_scale : gasperRHS q a' b' = gasperRHS q a b := by
    rw [gasperRHS_def, gasperRHS_def]; dsimp only [a', b']
    have hinvs : ∀ x y : ℂ, q * (x * (R : ℂ))⁻¹ * (y * (R : ℂ)⁻¹)⁻¹ = q * x⁻¹ * y⁻¹ :=
      fun x y ↦ by simp only [mul_inv, inv_inv]; field_simp [hR0]
    have hmuls : ∀ x y : ℂ, (x * (R : ℂ)) * (y * (R : ℂ)⁻¹) = x * y := fun x y ↦ by
      field_simp [hR0]
    rw [hinvs (a 0) (b 0), hinvs (a 1) (b 0), hinvs (a 2) (b 0), hinvs (a 0) (b 1),
      hinvs (a 0) (b 2), hmuls (a 1) (b 1), hmuls (a 2) (b 1), hmuls (a 1) (b 2),
      hmuls (a 2) (b 2)]
  rw [contourIntegral_circleCycle_scale hR, hint_scale, gasperIntegral_circle_unit hq0 hq1
    (fun i ↦ mul_ne_zero (ha0 i) hR0) (fun j ↦ mul_ne_zero (hb0 j) (inv_ne_zero hR0))
    hbal' (hout_lt 0) (hout_lt 1) (hin_lt 0) (hin_lt 1), hrhs_scale]

end Papers.arxiv_2606_29409
