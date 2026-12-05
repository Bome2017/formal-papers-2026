module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengquan Xiang, Yu Xiao, Can Zhang,
   "Quantitative rapid boundary stabilization via modal decomposition and its application to the
   Allen-Cahn equation", arXiv:2607.03031, https://arxiv.org/abs/2607.03031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03031.Defs
public import Papers.arxiv_2607_03031.LinearHeat
public import Papers.arxiv_2607_03031.WellPosednessL2
public import Papers.arxiv_2607_03031.WellPosednessH1

import PaperLib.Analysis.ODE.LebesgueGronwall
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# $L^2$ Energy Identity, Cubic Dissipation Bound, and Uniform Energy Bounds

This module establishes the mild-solution $L^2$-energy identity for the homogeneous Dirichlet heat
equation on $(0, 1)$, the boundary-shifted Allen–Cahn energy inequality, uniform Grönwall bounds
under bounded boundary controls, and $L^2$-in-time integrability of the cubic nonlinearity on
bounded trajectories under standard Lean axioms:

1. **Mode-by-mode and full $L^2$ energy identity (`dirichletHeatMildSolOn_mode_energy_eq`,
   `dirichletHeatMildSolOn_energy_eq`)**: for any mild solution `y` of `y_t - y_{xx} = f` with
   `f ∈ L^1(t₁, t₂; L^2(0, 1))`,
   `‖y(s₂)‖^2 + 2 ∫_{s₁}^{s₂} ‖(yH1 τ)_x‖^2 dτ = ‖y(s₁)‖^2 + 2 ∫_{s₁}^{s₂} ⟪f τ, y τ⟫ dτ`.
2. **Shifted cubic dissipation and $L^2$ energy inequality (`inner_neg_cubicNemytskiiL2_shifted_le`,
   `shiftedMildSolOn_energy_le`, `shiftedMildSolOn_uniform_energy_bound_of_boundedControl`)**:
   pointwise coercivity `-⟪(D a + w)^3, w⟫ ≤ (1 / 4) a^4` and uniform `L^∞(L^2)` and
   `L^2(H^1_0)` bounds on finite horizons under bounded controls.
3. **Bounded-trajectory cubic $L^2$ membership (`memLp_cubicNemytskiiL2_shifted_of_bounded`,
   `integrableOn_cubicNemytskiiL2_shifted_of_bounded`, `integrableOn_shiftedForcing_of_bounded`)**:
   `L^2(t₁, t₂; L^2(0, 1))` regularity of `(D a + w)^3` on half-open bounded trajectories without
   assuming right-endpoint continuity.

## Source correspondence

Corresponds to `quantitative-rapid-stabilization-s.tex`:
- Appendix B (uniform $L^2(0, T; H^1_0)$ bound along dyadic intervals `[0, T_n]` for
  `Corollary 1.3`).
- Appendix C, Step 3, Substep 1.

## Formalization Notes

None.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2607_03031

public section

noncomputable section

/-! ### Section 1: Heat Mild-Solution Energy Identity -/

/-- Mode-by-mode energy identity on `[s₁, s₂] ⊆ [t₁, t₂]` for a mild solution of
`y_t - y_{xx} = f` with `f ∈ L^1(t₁, t₂; L^2(0, 1))`. -/
theorem dirichletHeatMildSolOn_mode_energy_eq {t₁ t₂ s₁ s₂ : ℝ} (hs₁ : t₁ ≤ s₁)
    (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ t₂) {y₀ : UnitIntervalL2} {f y : ℝ → UnitIntervalL2}
    (hf : IntegrableOn f (Ioo t₁ t₂)) (hsol : IsDirichletHeatMildSolOn t₁ t₂ y₀ f y) (k : ℕ) :
    (1 / 2 : ℝ) * ⟪y s₂, dirichletSineL2 k⟫_ℝ ^ 2 +
        ∫ t in s₁..s₂, dirichletEigenvalue k * ⟪y t, dirichletSineL2 k⟫_ℝ ^ 2 =
      (1 / 2 : ℝ) * ⟪y s₁, dirichletSineL2 k⟫_ℝ ^ 2 +
        ∫ t in s₁..s₂, ⟪f t, dirichletSineL2 k⟫_ℝ * ⟪y t, dirichletSineL2 k⟫_ℝ := by
  rcases eq_or_lt_of_le hs₁₂ with rfl | hs_lt
  · simp
  have ht₁₂ : t₁ ≤ t₂ := hs₁.trans (hs₁₂.trans hs₂)
  set φ := dirichletSineL2 k
  set lam := dirichletEigenvalue k
  let hk : ℝ → ℝ := fun t ↦ ⟪y t, φ⟫_ℝ
  let fk : ℝ → ℝ := fun t ↦ ⟪f t, φ⟫_ℝ
  have hfk_int : IntegrableOn fk (Ioo t₁ t₂) := by
    rw [show fk = fun τ ↦ (innerSL ℝ φ) (f τ) from
      funext fun τ ↦ by dsimp only [fk]; rw [innerSL_apply_apply, real_inner_comm]]
    exact (innerSL ℝ φ).integrable_comp hf
  have hfk_ii : IntervalIntegrable fk volume t₁ t₂ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht₁₂).mpr hfk_int
  have hw_ii : IntervalIntegrable (fun τ ↦ Real.exp (τ * lam) * fk τ) volume t₁ t₂ :=
    hfk_ii.continuousOn_mul (Continuous.continuousOn (by fun_prop))
  let E : ℝ → ℝ := fun t ↦ Real.exp (-t * lam)
  let g : ℝ → ℝ := fun t ↦ Real.exp (t₁ * lam) * ⟪y₀, φ⟫_ℝ +
    ∫ τ in t₁..t, Real.exp (τ * lam) * fk τ
  have h_eq : Set.EqOn hk (fun t ↦ E t * g t) (Icc t₁ t₂) := by
    intro t ht
    obtain ⟨_, hmild, _⟩ := (isDirichletHeatMildSolOn_def _ _ _ _ _).mp hsol
    have hy_eq : y t = mildHeatCurve t₁ y₀ f t := hmild t ht
    have hin := inner_mildHeatCurve_dirichletSineL2 y₀ hf ht k
    rw [← hy_eq] at hin
    have hmul : ∀ τ : ℝ, Real.exp (-(t - τ) * lam) * fk τ =
        E t * (Real.exp (τ * lam) * fk τ) := fun τ ↦ by
      dsimp only [E]
      rw [← mul_assoc, ← Real.exp_add]
      congr 1; ring_nf
    have hint_mul : ∫ τ in t₁..t, Real.exp (-(t - τ) * lam) * fk τ =
        E t * ∫ τ in t₁..t, Real.exp (τ * lam) * fk τ := by
      simp_rw [hmul]
      exact intervalIntegral.integral_const_mul (E t) (fun τ ↦ Real.exp (τ * lam) * fk τ)
    dsimp only [hk]
    rw [hin, hint_mul]
    dsimp only [g, E, φ, lam]
    rw [mul_add, ← mul_assoc, ← Real.exp_add]
    congr 1; congr 1; ring_nf
  have hsub_icc : uIcc s₁ s₂ ⊆ Icc t₁ t₂ := by
    rw [uIcc_of_le hs₁₂]
    exact Icc_subset_Icc hs₁ hs₂
  have hsub_uicc : uIcc s₁ s₂ ⊆ uIcc t₁ t₂ := by
    rwa [uIcc_of_le ht₁₂]
  have hE_ac : AbsolutelyContinuousOnInterval E s₁ s₂ :=
    ((by fun_prop : ContDiff ℝ 1 E).contDiffOn).absolutelyContinuousOnInterval
  have hg_ac : AbsolutelyContinuousOnInterval g s₁ s₂ := by
    have hc : AbsolutelyContinuousOnInterval
        (fun _ : ℝ ↦ Real.exp (t₁ * lam) * ⟪y₀, φ⟫_ℝ) t₁ t₂ :=
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    have hi : AbsolutelyContinuousOnInterval
        (fun t ↦ ∫ τ in t₁..t, Real.exp (τ * lam) * fk τ) t₁ t₂ :=
      hw_ii.absolutelyContinuousOnInterval_intervalIntegral
        (by rw [uIcc_of_le ht₁₂]; exact left_mem_Icc.mpr ht₁₂)
    exact (hc.add hi).mono hsub_uicc
  have hk_ac : AbsolutelyContinuousOnInterval hk s₁ s₂ :=
    (hE_ac.mul hg_ac).congr fun t ht ↦ (h_eq (hsub_icc ht)).symm
  have hhalf_ac : AbsolutelyContinuousOnInterval (fun t ↦ (1 / 2 : ℝ) * (hk t * hk t)) s₁ s₂ :=
    (hk_ac.mul hk_ac).const_mul (1 / 2 : ℝ)
  have hg_deriv : ∀ᵐ t : ℝ, t ∈ uIcc t₁ t₂ →
      HasDerivAt (fun x ↦ ∫ τ in t₁..x, Real.exp (τ * lam) * fk τ)
        (Real.exp (t * lam) * fk t) t := by
    filter_upwards [hw_ii.ae_hasDerivAt_integral] with t ht hmem
    exact ht hmem t₁ (by rw [uIcc_of_le ht₁₂]; exact left_mem_Icc.mpr ht₁₂)
  have h_ae_deriv : ∀ᵐ t : ℝ, t ∈ uIoc s₁ s₂ →
      HasDerivAt (fun x ↦ (1 / 2 : ℝ) * (hk x * hk x))
        (-(lam * hk t ^ 2) + fk t * hk t) t := by
    filter_upwards [hg_deriv, Measure.ae_ne volume s₂] with t hgt hne ht_ioc
    rw [uIoc_of_le hs₁₂] at ht_ioc
    have ht_ioo : t ∈ Ioo s₁ s₂ := ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 hne⟩
    have ht_ioo_big : t ∈ Ioo t₁ t₂ := Ioo_subset_Ioo hs₁ hs₂ ht_ioo
    have hgt' : HasDerivAt g (Real.exp (t * lam) * fk t) t := by
      have hsum := (hasDerivAt_const t (Real.exp (t₁ * lam) * ⟪y₀, φ⟫_ℝ)).add
        (hgt (by rw [uIcc_of_le ht₁₂]; exact Ioo_subset_Icc_self ht_ioo_big))
      exact hsum.congr_deriv (zero_add _)
    have hEt : HasDerivAt E (-lam * E t) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -x * lam) (-lam) t := by
        simpa using (hasDerivAt_id' t).neg.mul_const lam
      simpa only [E, mul_comm (-lam)] using h1.exp
    have hmul_deriv : HasDerivAt (fun x ↦ E x * g x)
        ((-lam * E t) * g t + E t * (Real.exp (t * lam) * fk t)) t := hEt.mul hgt'
    have hval_deriv : (-lam * E t) * g t + E t * (Real.exp (t * lam) * fk t) =
        -(lam * hk t) + fk t := by
      have h1 : E t * g t = hk t := (h_eq (Ioo_subset_Icc_self ht_ioo_big)).symm
      have h2 : E t * Real.exp (t * lam) = 1 := by
        dsimp only [E]; rw [← Real.exp_add]; simp
      calc (-lam * E t) * g t + E t * (Real.exp (t * lam) * fk t)
          = -(lam * (E t * g t)) + (E t * Real.exp (t * lam)) * fk t := by ring
        _ = -(lam * hk t) + fk t := by rw [h1, h2, one_mul]
    have hk_deriv : HasDerivAt hk (-(lam * hk t) + fk t) t := by
      rw [hval_deriv] at hmul_deriv
      refine hmul_deriv.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht_ioo_big] with x hx
      exact h_eq (Ioo_subset_Icc_self hx)
    have hsq_deriv := (hk_deriv.mul hk_deriv).const_mul (1 / 2 : ℝ)
    refine hsq_deriv.congr_deriv ?_
    ring
  have hFTC := hhalf_ac.integral_eq_sub_of_ae_hasDerivAt h_ae_deriv
  have hy_cont : ContinuousOn y (Icc t₁ t₂) :=
    ((isDirichletHeatMildSolOn_def _ _ _ _ _).mp hsol).1
  have hhk_cont : ContinuousOn hk (Icc s₁ s₂) := by
    have hc := (innerSL ℝ φ).continuous.comp_continuousOn (hy_cont.mono (Icc_subset_Icc hs₁ hs₂))
    refine hc.congr fun t _ ↦ ?_
    dsimp only [Function.comp_apply, hk]
    rw [innerSL_apply_apply, real_inner_comm]
  have hi1 : IntervalIntegrable (fun t ↦ -(lam * hk t ^ 2)) volume s₁ s₂ :=
    ((continuousOn_const.mul (hhk_cont.pow 2)).neg).intervalIntegrable_of_Icc hs₁₂
  have hfk_ii_sub : IntervalIntegrable fk volume s₁ s₂ :=
    hfk_ii.mono_set (by rw [uIcc_of_le hs₁₂, uIcc_of_le ht₁₂]; exact Icc_subset_Icc hs₁ hs₂)
  have hi2 : IntervalIntegrable (fun t ↦ fk t * hk t) volume s₁ s₂ :=
    hfk_ii_sub.mul_continuousOn (by rwa [uIcc_of_le hs₁₂])
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_neg] at hFTC
  change -(∫ t in s₁..s₂, lam * hk t ^ 2) + ∫ t in s₁..s₂, fk t * hk t =
    (1 / 2 : ℝ) * (hk s₂ * hk s₂) - (1 / 2 : ℝ) * (hk s₁ * hk s₁) at hFTC
  dsimp only [hk, fk, φ, lam] at hFTC ⊢
  linarith [show ⟪y s₂, dirichletSineL2 k⟫_ℝ * ⟪y s₂, dirichletSineL2 k⟫_ℝ =
      ⟪y s₂, dirichletSineL2 k⟫_ℝ ^ 2 from (sq _).symm,
    show ⟪y s₁, dirichletSineL2 k⟫_ℝ * ⟪y s₁, dirichletSineL2 k⟫_ℝ =
      ⟪y s₁, dirichletSineL2 k⟫_ℝ ^ 2 from (sq _).symm]

private lemma norm_sq_eq_tsum_dirichletSineL2 (u : UnitIntervalL2) :
    HasSum (fun k : ℕ ↦ ⟪u, dirichletSineL2 k⟫_ℝ ^ 2) (‖u‖ ^ 2) := by
  have h := dirichletSineBasis.hasSum_norm_sq_inner u
  refine h.congr_fun fun k ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, dirichletSineBasis_apply, real_inner_comm]

/-- Full $L^2$ energy identity on `[s₁, s₂] ⊆ [t₁, t₂]` for a mild solution of
`y_t - y_{xx} = f` with `f ∈ L^1(t₁, t₂; L^2(0, 1))`. -/
theorem dirichletHeatMildSolOn_energy_eq {t₁ t₂ s₁ s₂ : ℝ} (hs₁ : t₁ ≤ s₁)
    (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ t₂) {y₀ : UnitIntervalL2} {f y : ℝ → UnitIntervalL2}
    (hf : IntegrableOn f (Ioo t₁ t₂)) (hsol : IsDirichletHeatMildSolOn t₁ t₂ y₀ f y)
    {yH1 : ℝ → UnitIntervalH10} (hyH1_mem : MemLp yH1 2 (volume.restrict (Ioo t₁ t₂)))
    (hyH1_val : ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
      TauCeti.W1p.value (yH1 t : UnitIntervalH1) = y t) :
    ‖y s₂‖ ^ 2 + 2 * ∫ t in s₁..s₂, ‖TauCeti.W1p.gradient (yH1 t : UnitIntervalH1)‖ ^ 2 =
      ‖y s₁‖ ^ 2 + 2 * ∫ t in s₁..s₂, ⟪f t, y t⟫_ℝ := by
  rcases eq_or_lt_of_le hs₁₂ with rfl | hs_lt
  · simp
  have hy_cont : ContinuousOn y (Icc t₁ t₂) :=
    ((isDirichletHeatMildSolOn_def _ _ _ _ _).mp hsol).1
  let μ := volume.restrict (Ioc s₁ s₂)
  have hsum_eq : ∀ N : ℕ,
      (1 / 2 : ℝ) * (∑ k ∈ Finset.range N, ⟪y s₂, dirichletSineL2 k⟫_ℝ ^ 2) +
          ∫ t in s₁..s₂, ∑ k ∈ Finset.range N,
            dirichletEigenvalue k * ⟪y t, dirichletSineL2 k⟫_ℝ ^ 2 =
        (1 / 2 : ℝ) * (∑ k ∈ Finset.range N, ⟪y s₁, dirichletSineL2 k⟫_ℝ ^ 2) +
          ∫ t in s₁..s₂, ∑ k ∈ Finset.range N,
            ⟪f t, dirichletSineL2 k⟫_ℝ * ⟪y t, dirichletSineL2 k⟫_ℝ := by
    intro N
    have hyk_cont : ∀ k : ℕ, ContinuousOn (fun t ↦ ⟪y t, dirichletSineL2 k⟫_ℝ) (Icc s₁ s₂) :=
      fun k ↦ ((innerSL ℝ (dirichletSineL2 k)).continuous.comp_continuousOn
        (hy_cont.mono (Icc_subset_Icc hs₁ hs₂))).congr fun t _ ↦ by
          dsimp only [Function.comp_apply]; rw [innerSL_apply_apply, real_inner_comm]
    have hg1 : ∀ k ∈ Finset.range N, Integrable
        (fun t ↦ dirichletEigenvalue k * ⟪y t, dirichletSineL2 k⟫_ℝ ^ 2) μ := by
      intro k _
      exact (continuousOn_const.mul ((hyk_cont k).pow 2)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hf_sub : IntegrableOn f (Ioo s₁ s₂) := hf.mono_set (Ioo_subset_Ioo hs₁ hs₂)
    have hg2 : ∀ k ∈ Finset.range N, Integrable
        (fun t ↦ ⟪f t, dirichletSineL2 k⟫_ℝ * ⟪y t, dirichletSineL2 k⟫_ℝ) μ := by
      intro k _
      have hfk : IntervalIntegrable (fun t ↦ ⟪f t, dirichletSineL2 k⟫_ℝ) volume s₁ s₂ := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs₁₂]
        rw [show (fun t ↦ ⟪f t, dirichletSineL2 k⟫_ℝ) =
            fun t ↦ (innerSL ℝ (dirichletSineL2 k)) (f t) from
          funext fun t ↦ by rw [innerSL_apply_apply, real_inner_comm]]
        exact (innerSL ℝ (dirichletSineL2 k)).integrable_comp hf_sub
      have hprod := hfk.mul_continuousOn (by rw [uIcc_of_le hs₁₂]; exact hyk_cont k)
      exact hprod.1
    simp_rw [intervalIntegral.integral_of_le hs₁₂]
    rw [integral_finsetSum _ hg1, integral_finsetSum _ hg2,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [μ]
    simp_rw [← intervalIntegral.integral_of_le hs₁₂]
    exact dirichletHeatMildSolOn_mode_energy_eq hs₁ hs₁₂ hs₂ hf hsol k
  have hyH1_mem_sub : MemLp yH1 2 (volume.restrict (Ioo s₁ s₂)) :=
    memLp_subinterval_of_memLp hs₁ hs₂ hyH1_mem
  have hgrad_mem : MemLp (fun t ↦ TauCeti.W1p.gradient (yH1 t : UnitIntervalH1)) 2 μ := by
    dsimp only [μ]
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact memLp_gradient_of_memLp_H10 hyH1_mem_sub
  have hgrad_int : Integrable (fun t ↦ ‖TauCeti.W1p.gradient (yH1 t : UnitIntervalH1)‖ ^ 2) μ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      hgrad_mem.integrable_norm_rpow (by norm_num) (by norm_num)
  have hyH1_val_sub : ∀ᵐ t ∂μ, TauCeti.W1p.value (yH1 t : UnitIntervalH1) = y t := by
    dsimp only [μ]
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs₁ hs₂) hyH1_val
  have hlim_grad : Tendsto (fun N : ℕ ↦ ∫ t in s₁..s₂, ∑ k ∈ Finset.range N,
        dirichletEigenvalue k * ⟪y t, dirichletSineL2 k⟫_ℝ ^ 2)
      atTop (𝓝 (∫ t in s₁..s₂, ‖TauCeti.W1p.gradient (yH1 t : UnitIntervalH1)‖ ^ 2)) := by
    simp_rw [intervalIntegral.integral_of_le hs₁₂]
    refine tendsto_integral_of_dominated_convergence
      (fun t ↦ ‖TauCeti.W1p.gradient (yH1 t : UnitIntervalH1)‖ ^ 2) ?_ hgrad_int ?_ ?_
    · intro N
      have hcont : ContinuousOn (fun t ↦ ∑ k ∈ Finset.range N,
          dirichletEigenvalue k * ⟪y t, dirichletSineL2 k⟫_ℝ ^ 2) (Icc s₁ s₂) := by
        induction N with
        | zero => simp [continuousOn_const]
        | succ n ih =>
          simp_rw [Finset.sum_range_succ]
          refine ih.add (continuousOn_const.mul
            ((((innerSL ℝ (dirichletSineL2 n)).continuous.comp_continuousOn
              (hy_cont.mono (Icc_subset_Icc hs₁ hs₂))).congr fun t _ ↦ by
                dsimp only [Function.comp_apply]; rw [innerSL_apply_apply, real_inner_comm]).pow 2))
      exact (hcont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    · intro N
      filter_upwards [hyH1_val_sub] with t ht
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (dirichletEigenvalue_pos k).le (sq_nonneg _))]
      simp_rw [← ht]
      exact ((summable_eigenvalue_mul_inner_sq (yH1 t)).sum_le_tsum (Finset.range N)
        fun k _ ↦ mul_nonneg (dirichletEigenvalue_pos k).le (sq_nonneg _)).trans_eq
        (norm_gradient_sq_eq_tsum (yH1 t)).symm
    · filter_upwards [hyH1_val_sub] with t ht
      simp_rw [← ht]
      rw [norm_gradient_sq_eq_tsum (yH1 t)]
      exact (summable_eigenvalue_mul_inner_sq (yH1 t)).hasSum.tendsto_sum_nat
  obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont.norm
  have hf_ioc : Integrable (fun t ↦ ‖f t‖) μ := by
    dsimp only [μ]
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (hf.mono_set (Ioo_subset_Ioo hs₁ hs₂)).norm
  have hdom_int : Integrable (fun t ↦ max My 0 * ‖f t‖) μ := hf_ioc.const_mul (max My 0)
  have hlim_rhs : Tendsto (fun N : ℕ ↦ ∫ t in s₁..s₂, ∑ k ∈ Finset.range N,
        ⟪f t, dirichletSineL2 k⟫_ℝ * ⟪y t, dirichletSineL2 k⟫_ℝ)
      atTop (𝓝 (∫ t in s₁..s₂, ⟪f t, y t⟫_ℝ)) := by
    simp_rw [intervalIntegral.integral_of_le hs₁₂]
    refine tendsto_integral_of_dominated_convergence
      (fun t ↦ max My 0 * ‖f t‖) ?_ hdom_int ?_ ?_
    · intro N
      have hf_meas : AEStronglyMeasurable f μ := by
        dsimp only [μ]
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact (hf.mono_set (Ioo_subset_Ioo hs₁ hs₂)).aestronglyMeasurable
      refine Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_
      have hfk_meas : AEStronglyMeasurable (fun t ↦ ⟪f t, dirichletSineL2 k⟫_ℝ) μ := by
        rw [show (fun t ↦ ⟪f t, dirichletSineL2 k⟫_ℝ) =
            fun t ↦ (innerSL ℝ (dirichletSineL2 k)) (f t) from
          funext fun t ↦ by rw [innerSL_apply_apply, real_inner_comm]]
        exact (innerSL ℝ (dirichletSineL2 k)).continuous.comp_aestronglyMeasurable hf_meas
      have hyk_meas : AEStronglyMeasurable (fun t ↦ ⟪y t, dirichletSineL2 k⟫_ℝ) μ :=
        ((((innerSL ℝ (dirichletSineL2 k)).continuous.comp_continuousOn
          (hy_cont.mono (Icc_subset_Icc hs₁ hs₂))).congr fun t _ ↦ by
            dsimp only [Function.comp_apply]
            rw [innerSL_apply_apply, real_inner_comm]).aestronglyMeasurable
          measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      exact hfk_meas.mul hyk_meas
    · intro N
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
        (fun k ↦ ⟪f t, dirichletSineL2 k⟫_ℝ) (fun k ↦ ⟪y t, dirichletSineL2 k⟫_ℝ)
      have hf_sum : ∑ k ∈ Finset.range N, ⟪f t, dirichletSineL2 k⟫_ℝ ^ 2 ≤ ‖f t‖ ^ 2 :=
        ((norm_sq_eq_tsum_dirichletSineL2 (f t)).summable.sum_le_tsum (Finset.range N)
          fun _ _ ↦ sq_nonneg _).trans_eq (norm_sq_eq_tsum_dirichletSineL2 (f t)).tsum_eq
      have hy_sum : ∑ k ∈ Finset.range N, ⟪y t, dirichletSineL2 k⟫_ℝ ^ 2 ≤ ‖y t‖ ^ 2 :=
        ((norm_sq_eq_tsum_dirichletSineL2 (y t)).summable.sum_le_tsum (Finset.range N)
          fun _ _ ↦ sq_nonneg _).trans_eq (norm_sq_eq_tsum_dirichletSineL2 (y t)).tsum_eq
      have hy_bd : ‖y t‖ ≤ max My 0 := by
        have h := hMy t (Icc_subset_Icc hs₁ hs₂ (Ioc_subset_Icc_self ht))
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h
        exact h.trans (le_max_left _ _)
      have hprod_sq : (∑ k ∈ Finset.range N,
          ⟪f t, dirichletSineL2 k⟫_ℝ * ⟪y t, dirichletSineL2 k⟫_ℝ) ^ 2 ≤
          (max My 0 * ‖f t‖) ^ 2 := by
        calc (∑ k ∈ Finset.range N,
              ⟪f t, dirichletSineL2 k⟫_ℝ * ⟪y t, dirichletSineL2 k⟫_ℝ) ^ 2
            ≤ (∑ k ∈ Finset.range N, ⟪f t, dirichletSineL2 k⟫_ℝ ^ 2) *
                ∑ k ∈ Finset.range N, ⟪y t, dirichletSineL2 k⟫_ℝ ^ 2 := hcs
          _ ≤ ‖f t‖ ^ 2 * ‖y t‖ ^ 2 :=
              mul_le_mul hf_sum hy_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
          _ ≤ ‖f t‖ ^ 2 * (max My 0) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) hy_bd 2) (sq_nonneg _)
          _ = (max My 0 * ‖f t‖) ^ 2 := by ring
      rw [Real.norm_eq_abs, ← Real.sqrt_sq (mul_nonneg (le_max_right My 0) (norm_nonneg (f t)))]
      exact Real.abs_le_sqrt hprod_sq
    · filter_upwards with t
      exact ((dirichletSineBasis.hasSum_inner_mul_inner (f t) (y t)).congr_fun
        (g := fun k ↦ ⟪f t, dirichletSineL2 k⟫_ℝ * ⟪y t, dirichletSineL2 k⟫_ℝ)
        fun k ↦ by rw [dirichletSineBasis_apply, real_inner_comm (dirichletSineL2 k) (y t)]
        ).tendsto_sum_nat
  have hlim_s₂ : Tendsto (fun N : ℕ ↦
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range N, ⟪y s₂, dirichletSineL2 k⟫_ℝ ^ 2)
      atTop (𝓝 ((1 / 2 : ℝ) * ‖y s₂‖ ^ 2)) :=
    ((norm_sq_eq_tsum_dirichletSineL2 (y s₂)).tendsto_sum_nat).const_mul (1 / 2 : ℝ)
  have hlim_s₁ : Tendsto (fun N : ℕ ↦
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range N, ⟪y s₁, dirichletSineL2 k⟫_ℝ ^ 2)
      atTop (𝓝 ((1 / 2 : ℝ) * ‖y s₁‖ ^ 2)) :=
    ((norm_sq_eq_tsum_dirichletSineL2 (y s₁)).tendsto_sum_nat).const_mul (1 / 2 : ℝ)
  have heq_half := tendsto_nhds_unique ((hlim_s₂.add hlim_grad).congr fun N ↦ hsum_eq N)
    (hlim_s₁.add hlim_rhs)
  linarith

/-! ### Section 2: Cubic Coercivity, Shifted Energy Inequality, and Uniform Bounds -/

/-- Pointwise coercivity `-( (D a + w)^3 , w )_{L^2} ≤ (1 / 4) a^4` for `w ∈ H^1_0(0, 1)`. -/
theorem inner_neg_cubicNemytskiiL2_shifted_le (w : UnitIntervalH10) (a : ℝ) :
    ⟪-cubicNemytskiiL2 (boundaryLiftOp a + TauCeti.W1p.value (w : UnitIntervalH1)),
        TauCeti.W1p.value (w : UnitIntervalH1)⟫_ℝ ≤ (1 / 4 : ℝ) * a ^ 4 := by
  let wval := TauCeti.W1p.value (w : UnitIntervalH1)
  let y := boundaryLiftOp a + wval
  have hmem := memLp_cube_of_ae_abs_le (ae_abs_shifted_le w a)
  rw [inner_neg_left, L2.inner_def]
  have hint1 : Integrable (fun x ↦ -⟪cubicNemytskiiL2 y x, wval x⟫_ℝ)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (L2.integrable_inner (cubicNemytskiiL2 y) wval).neg
  have hint2 : Integrable (fun _ : ℝ ↦ (1 / 4 : ℝ) * a ^ 4)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioo]⟩
    exact integrable_const _
  have hrhs : ∫ _ : ℝ in Ioo (0 : ℝ) 1, (1 / 4 : ℝ) * a ^ 4 = (1 / 4 : ℝ) * a ^ 4 := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le zero_le_one]
    ring
  rw [← integral_neg]
  refine (integral_mono_ae hint1 hint2 ?_).trans_eq hrhs
  filter_upwards [coeFn_cubicNemytskiiL2 hmem, Lp.coeFn_add (boundaryLiftOp a) wval,
    ae_abs_boundaryLiftOp_le a] with x hcub hadd habs
  rw [hcub, hadd, Pi.add_apply, RCLike.inner_apply, conj_trivial]
  set b := (boundaryLiftOp a) x
  have h1 : -(wval x * (b + wval x) ^ 3) ≤ (1 / 4 : ℝ) * b ^ 4 := by
    set z := b + wval x
    have hw : wval x = z - b := by ring
    rw [hw]
    nlinarith [sq_nonneg (z ^ 2 - b * z), sq_nonneg (z ^ 2 - b ^ 2)]
  have h2 : b ^ 4 ≤ a ^ 4 := by
    rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, show a ^ 4 = (a ^ 2) ^ 2 by ring]
    have hsq : b ^ 2 ≤ a ^ 2 := by
      rw [← sq_abs b, ← sq_abs a]
      exact pow_le_pow_left₀ (abs_nonneg b) habs 2
    exact pow_le_pow_left₀ (sq_nonneg b) hsq 2
  linarith

/-- Shifted forcing inner-product bound
`⟪w - D u - (D a + w)^3, w⟫ ≤ (3 / 2) ‖w‖^2 + (1 / 4) u^2 + (1 / 4) a^4`. -/
theorem inner_shiftedForcing_le (w : UnitIntervalH10) (a u : ℝ) :
    let wval := TauCeti.W1p.value (w : UnitIntervalH1)
    ⟪wval - boundaryLiftOp u - cubicNemytskiiL2 (boundaryLiftOp a + wval), wval⟫_ℝ ≤
      (3 / 2 : ℝ) * ‖wval‖ ^ 2 + (1 / 4 : ℝ) * u ^ 2 + (1 / 4 : ℝ) * a ^ 4 := by
  intro wval
  have hsplit :
      ⟪wval - boundaryLiftOp u - cubicNemytskiiL2 (boundaryLiftOp a + wval), wval⟫_ℝ =
        ‖wval‖ ^ 2 + ⟪-boundaryLiftOp u, wval⟫_ℝ +
          ⟪-cubicNemytskiiL2 (boundaryLiftOp a + wval), wval⟫_ℝ := by
    rw [sub_eq_add_neg, sub_eq_add_neg, inner_add_left, inner_add_left, real_inner_self_eq_norm_sq]
  have hbu : ⟪-boundaryLiftOp u, wval⟫_ℝ ≤ (1 / 2 : ℝ) * ‖wval‖ ^ 2 + (1 / 4 : ℝ) * u ^ 2 := by
    have hcs : ⟪-boundaryLiftOp u, wval⟫_ℝ ≤ ‖-boundaryLiftOp u‖ * ‖wval‖ :=
      real_inner_le_norm _ _
    have hnorm : ‖-boundaryLiftOp u‖ = |u| / Real.sqrt 2 := by
      rw [norm_neg, norm_boundaryLiftOp_apply]
    rw [hnorm] at hcs
    have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hyoung : (|u| / Real.sqrt 2) * ‖wval‖ ≤
        (1 / 2 : ℝ) * ‖wval‖ ^ 2 + (1 / 4 : ℝ) * u ^ 2 := by
      nlinarith [sq_nonneg (‖wval‖ - |u| / Real.sqrt 2),
        show (|u| / Real.sqrt 2) ^ 2 = u ^ 2 / 2 by rw [div_pow, sq_abs, hsqrt2]]
    exact hcs.trans hyoung
  linarith [inner_neg_cubicNemytskiiL2_shifted_le w a]

/-- Energy inequality on `[s₁, s₂] ⊆ [t₁, t₂]` for a shifted Allen–Cahn mild solution
`IsShiftedMildSolOn t₁ t₂ wa₀ u wa` when `u ∈ L^2(t₁, t₂)`. -/
theorem shiftedMildSolOn_energy_le {t₁ t₂ s₁ s₂ : ℝ} (hs₁ : t₁ ≤ s₁)
    (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ t₂) {wa₀ : StateSpaceH} {u : ℝ → ℝ} {wa : ℝ → StateSpaceH}
    (hsol : IsShiftedMildSolOn t₁ t₂ wa₀ u wa)
    (hu_sq : IntervalIntegrable (fun t ↦ u t ^ 2) volume t₁ t₂)
    {wH1 : ℝ → UnitIntervalH10} (hw_mem : MemLp wH1 2 (volume.restrict (Ioo t₁ t₂)))
    (hw_val : ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
      TauCeti.W1p.value (wH1 t : UnitIntervalH1) = (wa t).fst) :
    ‖(wa s₂).fst‖ ^ 2 +
        2 * ∫ t in s₁..s₂, ‖TauCeti.W1p.gradient (wH1 t : UnitIntervalH1)‖ ^ 2 ≤
      ‖(wa s₁).fst‖ ^ 2 + ∫ t in s₁..s₂,
        (3 * ‖(wa t).fst‖ ^ 2 + (1 / 2 : ℝ) * u t ^ 2 + (1 / 2 : ℝ) * (wa t).snd ^ 4) := by
  have ht₁₂ : t₁ ≤ t₂ := hs₁.trans (hs₁₂.trans hs₂)
  obtain ⟨hc, hu_int, _, hheat⟩ := (isShiftedMildSolOn_def _ _ _ _ _).mp hsol
  have hsh_eq : (fun τ ↦ (wa τ).fst - boundaryLiftOp (u τ) -
      cubicNemytskiiL2 (boundaryLiftOp (wa τ).snd + (wa τ).fst)) = shiftedForcing wa u :=
    funext fun τ ↦ (shiftedForcing_def wa u τ).symm
  have hf_int : IntegrableOn (shiftedForcing wa u) (Ioo t₁ t₂) := by
    rw [← hsh_eq]
    exact integrableOn_shiftedForcing ht₁₂ hc hu_int hw_mem hw_val
  have hheat' : IsDirichletHeatMildSolOn t₁ t₂ wa₀.fst (shiftedForcing wa u)
      (fun t ↦ (wa t).fst) := by
    rwa [← hsh_eq]
  have heq := dirichletHeatMildSolOn_energy_eq hs₁ hs₁₂ hs₂ hf_int hheat' hw_mem hw_val
  rw [heq]
  have hw_cont : ContinuousOn (fun t ↦ (wa t).fst) (Icc t₁ t₂) :=
    continuous_fst.comp_continuousOn
      ((WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ).continuous.comp_continuousOn hc)
  have ha_cont : ContinuousOn (fun t ↦ (wa t).snd) (Icc t₁ t₂) :=
    continuous_snd.comp_continuousOn
      ((WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ).continuous.comp_continuousOn hc)
  have hlhs_ii : IntervalIntegrable (fun t ↦ 2 * ⟪shiftedForcing wa u t, (wa t).fst⟫_ℝ)
      volume s₁ s₂ := by
    have hf_sub : IntegrableOn (shiftedForcing wa u) (Ioo s₁ s₂) :=
      hf_int.mono_set (Ioo_subset_Ioo hs₁ hs₂)
    obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont.norm
    have hint_ip : IntegrableOn (fun t ↦ ⟪shiftedForcing wa u t, (wa t).fst⟫_ℝ) (Ioo s₁ s₂) := by
      refine (hf_sub.norm.const_mul (max My 0)).mono' ?_ ?_
      · have h_meas : AEStronglyMeasurable
            (fun t ↦ (shiftedForcing wa u t, (wa t).fst)) (volume.restrict (Ioo s₁ s₂)) :=
          hf_sub.aestronglyMeasurable.prodMk
            (((hw_cont.mono (Icc_subset_Icc hs₁ hs₂)).aestronglyMeasurable
              measurableSet_Icc).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
        exact (continuous_inner.comp_aestronglyMeasurable h_meas)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [mul_comm]
        have hbd := hMy t (Ioo_subset_Icc_self (Ioo_subset_Ioo hs₁ hs₂ ht))
        rw [Real.norm_of_nonneg (norm_nonneg _)] at hbd
        exact mul_le_mul_of_nonneg_right (hbd.trans (le_max_left _ _)) (norm_nonneg _)
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs₁₂).mpr hint_ip).const_mul 2
  have hu_sq_sub : IntervalIntegrable (fun t ↦ u t ^ 2) volume s₁ s₂ :=
    hu_sq.mono_set (by rw [uIcc_of_le hs₁₂, uIcc_of_le ht₁₂]; exact Icc_subset_Icc hs₁ hs₂)
  have hrhs_ii : IntervalIntegrable (fun t ↦
      3 * ‖(wa t).fst‖ ^ 2 + (1 / 2 : ℝ) * u t ^ 2 + (1 / 2 : ℝ) * (wa t).snd ^ 4)
      volume s₁ s₂ := by
    have h1 : IntervalIntegrable (fun t ↦ 3 * ‖(wa t).fst‖ ^ 2) volume s₁ s₂ :=
      (continuousOn_const.mul
        ((hw_cont.mono (Icc_subset_Icc hs₁ hs₂)).norm.pow 2)).intervalIntegrable_of_Icc hs₁₂
    have h2 : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * u t ^ 2) volume s₁ s₂ :=
      hu_sq_sub.const_mul (1 / 2 : ℝ)
    have h3 : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * (wa t).snd ^ 4) volume s₁ s₂ :=
      (continuousOn_const.mul
        ((ha_cont.mono (Icc_subset_Icc hs₁ hs₂)).pow 4)).intervalIntegrable_of_Icc hs₁₂
    exact (h1.add h2).add h3
  have hint_2 : 2 * ∫ t in s₁..s₂, ⟪shiftedForcing wa u t, (wa t).fst⟫_ℝ =
      ∫ t in s₁..s₂, 2 * ⟪shiftedForcing wa u t, (wa t).fst⟫_ℝ :=
    (intervalIntegral.integral_const_mul 2
      (fun t ↦ ⟪shiftedForcing wa u t, (wa t).fst⟫_ℝ)).symm
  rw [hint_2]
  refine add_le_add le_rfl ?_
  rw [intervalIntegral.integral_of_le hs₁₂, intervalIntegral.integral_of_le hs₁₂,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine integral_mono_ae
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs₁₂).mp hlhs_ii)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs₁₂).mp hrhs_ii) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs₁ hs₂) hw_val] with t ht
  have hin := inner_shiftedForcing_le (wH1 t) (wa t).snd (u t)
  dsimp only at hin
  rw [ht] at hin
  have hsh : shiftedForcing wa u t =
      (wa t).fst - boundaryLiftOp (u t) -
        cubicNemytskiiL2 (boundaryLiftOp (wa t).snd + (wa t).fst) := shiftedForcing_def wa u t
  rw [hsh]
  linarith [hin]

private lemma le_of_ae_le_on_Ioo {f : ℝ → ℝ} {t₁ t₂ C : ℝ} (ht : t₁ < t₂)
    (hf : ContinuousOn f (Icc t₁ t₂))
    (hae : ∀ᵐ τ ∂volume.restrict (Ioo t₁ t₂), f τ ≤ C) :
    ∀ t ∈ Icc t₁ t₂, f t ≤ C := by
  intro t ht_icc
  by_contra! hgt
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousWithinAt_iff.mp (hf t ht_icc) (f t - C) (sub_pos.mpr hgt)
  set a := max t₁ (t - δ / 2)
  set b := min t₂ (t + δ / 2)
  have hab : a < b := by
    refine lt_min (max_lt_iff.mpr ⟨ht, by linarith [ht_icc.2]⟩)
      (max_lt_iff.mpr ⟨by linarith [ht_icc.1], by linarith⟩)
  have hsub : Ioo a b ⊆ Ioo t₁ t₂ :=
    Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have hgt_on : ∀ τ ∈ Ioo a b, C < f τ := by
    intro τ hτ
    have hτ_icc : τ ∈ Icc t₁ t₂ := Ioo_subset_Icc_self (hsub hτ)
    have hdist : dist τ t < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith [(le_max_right t₁ (t - δ / 2)).trans_lt hτ.1]
      · linarith [hτ.2.trans_le (min_le_right t₂ (t + δ / 2))]
    have hfd := hball hτ_icc hdist
    rw [Real.dist_eq, abs_sub_lt_iff] at hfd
    linarith
  have hnull : volume (Ioo a b) = 0 := by
    have hae_sub : ∀ᵐ τ ∂volume.restrict (Ioo a b), f τ ≤ C :=
      ae_restrict_of_ae_restrict_of_subset hsub hae
    have hzero : volume.restrict (Ioo a b) {τ : ℝ | ¬f τ ≤ C} = 0 := ae_iff.mp hae_sub
    have hle : volume.restrict (Ioo a b) (Ioo a b) = 0 :=
      measure_mono_null (fun τ hτ ↦ show τ ∈ {τ : ℝ | ¬f τ ≤ C} from not_le.mpr (hgt_on τ hτ))
        hzero
    simpa using hle
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
  linarith

/-- Uniform Grönwall bound for the boundary component `(wa t).snd` under bounded control
`|u τ| ≤ L` a.e. on `(t₁, t₂)`. -/
theorem shiftedMildSolOn_snd_bound_of_boundedControl {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    {wa : ℝ → StateSpaceH} {u : ℝ → ℝ} (hwa_cont : ContinuousOn wa (Icc t₁ t₂))
    (ha_eq : ∀ t ∈ Icc t₁ t₂,
      (wa t).snd = (wa t₁).snd + ∫ τ in t₁..t, ((1 - Real.pi ^ 2 / 4) * (wa τ).snd + u τ))
    (hu_int : IntervalIntegrable u volume t₁ t₂) {L : ℝ} (hL : 0 ≤ L)
    (hu_bdd : ∀ᵐ τ ∂volume.restrict (Ioo t₁ t₂), |u τ| ≤ L) :
    ∀ t ∈ Icc t₁ t₂,
      |(wa t).snd| ≤ (|(wa t₁).snd| + L * (t₂ - t₁)) * Real.exp (2 * (t₂ - t₁)) := by
  intro t ht_icc
  rcases eq_or_lt_of_le ht with rfl | ht_lt
  · have hteq : t = t₁ := le_antisymm ht_icc.2 ht_icc.1
    rw [hteq, sub_self, mul_zero, mul_zero, add_zero, Real.exp_zero, mul_one]
  have ha_cont : ContinuousOn (fun τ ↦ (wa τ).snd) (Icc t₁ t₂) :=
    continuous_snd.comp_continuousOn
      ((WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ).continuous.comp_continuousOn
        hwa_cont)
  obtain ⟨Ma, hMa⟩ := isCompact_Icc.exists_bound_of_continuousOn ha_cont.abs
  have hpi_bd : |1 - Real.pi ^ 2 / 4| ≤ 2 := by
    have h1 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have h2 : Real.pi ^ 2 < 12 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
    rw [abs_le]; constructor <;> linarith
  let C₀ : ℝ := |(wa t₁).snd| + L * (t₂ - t₁)
  have hC₀_nn : 0 ≤ C₀ := add_nonneg (abs_nonneg _) (mul_nonneg hL (sub_nonneg.mpr ht_lt.le))
  have hgron : ∀ᵐ τ ∂volume.restrict (Ioo t₁ t₂),
      |(wa τ).snd| ≤ C₀ + ∫ s in Ioo t₁ τ, 2 * |(wa s).snd| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have haτ := ha_eq τ (Ioo_subset_Icc_self hτ)
    have hint_a : IntervalIntegrable (fun s ↦ (1 - Real.pi ^ 2 / 4) * (wa s).snd)
        volume t₁ τ :=
      (continuousOn_const.mul
        (ha_cont.mono (Icc_subset_Icc_right hτ.2.le))).intervalIntegrable_of_Icc hτ.1.le
    have hint_u : IntervalIntegrable u volume t₁ τ :=
      hu_int.mono_set
        (by rw [uIcc_of_le hτ.1.le, uIcc_of_le ht_lt.le]; exact Icc_subset_Icc_right hτ.2.le)
    have habs_int : |∫ s in t₁..τ, ((1 - Real.pi ^ 2 / 4) * (wa s).snd + u s)| ≤
        L * (t₂ - t₁) + ∫ s in Ioo t₁ τ, 2 * |(wa s).snd| := by
      rw [intervalIntegral.integral_add hint_a hint_u]
      refine (abs_add_le _ _).trans ?_
      have h1 : |∫ s in t₁..τ, (1 - Real.pi ^ 2 / 4) * (wa s).snd| ≤
          ∫ s in Ioo t₁ τ, 2 * |(wa s).snd| := by
        refine (intervalIntegral.abs_integral_le_integral_abs hτ.1.le).trans ?_
        rw [intervalIntegral.integral_of_le hτ.1.le, integral_Ioc_eq_integral_Ioo]
        refine integral_mono_ae
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.1.le).mp hint_a.abs)
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.1.le).mp
            ((continuousOn_const.mul
              (ha_cont.abs.mono (Icc_subset_Icc_right hτ.2.le))).intervalIntegrable_of_Icc
              hτ.1.le)) ?_
        filter_upwards with s
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hpi_bd (abs_nonneg _)
      have h2 : |∫ s in t₁..τ, u s| ≤ L * (t₂ - t₁) := by
        refine (intervalIntegral.abs_integral_le_integral_abs hτ.1.le).trans ?_
        rw [intervalIntegral.integral_of_le hτ.1.le, integral_Ioc_eq_integral_Ioo]
        have hu_sub : IntegrableOn (fun s ↦ |u s|) (Ioo t₁ τ) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hτ.1.le).mp hint_u.abs
        have hconst : IntegrableOn (fun _ : ℝ ↦ L) (Ioo t₁ τ) :=
          (integrableOn_const (C := L) (hs := by simp [Real.volume_Ioo]))
        refine (integral_mono_ae hu_sub hconst
          (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hτ.2.le) hu_bdd)).trans ?_
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hτ.1.le, mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hL
      linarith
    rw [haτ]
    exact (abs_add_le _ _).trans (by dsimp only [C₀]; linarith)
  have hgron_res := ae_le_mul_exp_of_ae_le_add_setIntegral hC₀_nn
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    ⟨Ma, by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      exact by simpa using hMa τ (Ioo_subset_Icc_self hτ)⟩
    (integrableOn_const (C := (2 : ℝ)) (hs := by simp [Real.volume_Ioo])) hgron
  have h_ae_exp : ∀ᵐ τ ∂volume.restrict (Ioo t₁ t₂),
      |(wa τ).snd| ≤ C₀ * Real.exp (2 * (t₂ - t₁)) := by
    filter_upwards [hgron_res, ae_restrict_mem measurableSet_Ioo] with τ hτ hmem
    refine hτ.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀_nn)
    simp_rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 2)]
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hmem.1.le, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [hmem.2]) (by norm_num)
  exact le_of_ae_le_on_Ioo ht_lt ha_cont.abs h_ae_exp t ht_icc

/-- Uniform `C([t₁, t₂]; L^2)` and `L^2(t₁, t₂; H^1_0)` bounds for a shifted Allen–Cahn mild
solution given bounds on `|u|` and `|(wa ·).snd|`. -/
theorem shiftedMildSolOn_uniform_energy_bound_of_boundedControl {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    {wa₀ : StateSpaceH} {u : ℝ → ℝ} {wa : ℝ → StateSpaceH}
    (hsol : IsShiftedMildSolOn t₁ t₂ wa₀ u wa) {L M_a : ℝ}
    (hu_bdd : ∀ᵐ τ ∂volume.restrict (Ioo t₁ t₂), |u τ| ≤ L)
    (ha_bdd : ∀ t ∈ Icc t₁ t₂, |(wa t).snd| ≤ M_a)
    {wH1 : ℝ → UnitIntervalH10} (hw_mem : MemLp wH1 2 (volume.restrict (Ioo t₁ t₂)))
    (hw_val : ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
      TauCeti.W1p.value (wH1 t : UnitIntervalH1) = (wa t).fst) :
    let K : ℝ := (1 / 2 : ℝ) * L ^ 2 + (1 / 2 : ℝ) * M_a ^ 4
    let C_w : ℝ := (‖wa₀.fst‖ ^ 2 + K * (t₂ - t₁)) * Real.exp (3 * (t₂ - t₁))
    (∀ t ∈ Icc t₁ t₂, ‖(wa t).fst‖ ^ 2 ≤ C_w) ∧
      ∫ t in t₁..t₂, ‖TauCeti.W1p.gradient (wH1 t : UnitIntervalH1)‖ ^ 2 ≤
        (1 / 2 : ℝ) * (‖wa₀.fst‖ ^ 2 + (3 * C_w + K) * (t₂ - t₁)) := by
  intro K C_w
  obtain ⟨hc, hu_int, _, _⟩ := (isShiftedMildSolOn_def _ _ _ _ _).mp hsol
  have hu_sq : IntervalIntegrable (fun t ↦ u t ^ 2) volume t₁ t₂ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
    refine (integrableOn_const (C := L ^ 2) (hs := by simp [Real.volume_Ioo])).mono'
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp hu_int).aestronglyMeasurable.pow 2) ?_
    filter_upwards [hu_bdd] with τ hτ
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (u τ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hτ 2
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hCw_bd : ∀ t ∈ Icc t₁ t₂, ‖(wa t).fst‖ ^ 2 ≤ C_w := by
    rcases eq_or_lt_of_le ht with rfl | ht_lt
    · intro t ht_icc
      have hteq : t = t₁ := le_antisymm ht_icc.2 ht_icc.1
      rw [hteq, hsol.init le_rfl]
      dsimp only [C_w]
      rw [sub_self, mul_zero, mul_zero, add_zero, Real.exp_zero, mul_one]
    have hw_cont : ContinuousOn (fun t ↦ (wa t).fst) (Icc t₁ t₂) :=
      continuous_fst.comp_continuousOn
        ((WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ).continuous.comp_continuousOn hc)
    have ha_cont : ContinuousOn (fun t ↦ (wa t).snd) (Icc t₁ t₂) :=
      continuous_snd.comp_continuousOn
        ((WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ).continuous.comp_continuousOn hc)
    obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw_cont.norm.pow 2)
    let C₀ : ℝ := ‖wa₀.fst‖ ^ 2 + K * (t₂ - t₁)
    have hC₀_nn : 0 ≤ C₀ := add_nonneg (sq_nonneg _) (mul_nonneg hK_nn (sub_nonneg.mpr ht_lt.le))
    have hgron : ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
        ‖(wa t).fst‖ ^ 2 ≤ C₀ + ∫ τ in Ioo t₁ t, 3 * ‖(wa τ).fst‖ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht_ioo
      have hen := shiftedMildSolOn_energy_le le_rfl ht_ioo.1.le ht_ioo.2.le hsol hu_sq hw_mem hw_val
      have hgrad_nn : 0 ≤ ∫ τ in t₁..t, ‖TauCeti.W1p.gradient (wH1 τ : UnitIntervalH1)‖ ^ 2 :=
        intervalIntegral.integral_nonneg ht_ioo.1.le fun _ _ ↦ sq_nonneg _
      have hi1 : IntervalIntegrable (fun τ ↦ 3 * ‖(wa τ).fst‖ ^ 2) volume t₁ t :=
        (continuousOn_const.mul
          ((hw_cont.mono (Icc_subset_Icc_right ht_ioo.2.le)).norm.pow 2)).intervalIntegrable_of_Icc
          ht_ioo.1.le
      have hi2 : IntervalIntegrable
          (fun τ ↦ (1 / 2 : ℝ) * u τ ^ 2 + (1 / 2 : ℝ) * (wa τ).snd ^ 4) volume t₁ t :=
        ((hu_sq.mono_set (by
          rw [uIcc_of_le ht_ioo.1.le, uIcc_of_le ht_lt.le]
          exact Icc_subset_Icc_right ht_ioo.2.le)).const_mul (1 / 2 : ℝ)).add
          ((continuousOn_const.mul
            ((ha_cont.mono (Icc_subset_Icc_right ht_ioo.2.le)).pow 4)).intervalIntegrable_of_Icc
            ht_ioo.1.le)
      have hsplit : ∫ τ in t₁..t,
          (3 * ‖(wa τ).fst‖ ^ 2 + (1 / 2 : ℝ) * u τ ^ 2 + (1 / 2 : ℝ) * (wa τ).snd ^ 4) =
          (∫ τ in Ioo t₁ t, 3 * ‖(wa τ).fst‖ ^ 2) +
            ∫ τ in t₁..t, ((1 / 2 : ℝ) * u τ ^ 2 + (1 / 2 : ℝ) * (wa τ).snd ^ 4) := by
        simp_rw [add_assoc]
        rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_of_le ht_ioo.1.le,
          integral_Ioc_eq_integral_Ioo]
      have hK_int : ∫ τ in t₁..t, ((1 / 2 : ℝ) * u τ ^ 2 + (1 / 2 : ℝ) * (wa τ).snd ^ 4) ≤
          K * (t₂ - t₁) := by
        rw [intervalIntegral.integral_of_le ht_ioo.1.le, integral_Ioc_eq_integral_Ioo]
        have hsub_u :=
          ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht_ioo.2.le) hu_bdd
        have hconst_i : IntegrableOn (fun _ : ℝ ↦ K) (Ioo t₁ t) :=
          integrableOn_const (C := K) (hs := by simp [Real.volume_Ioo])
        refine (integral_mono_ae
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht_ioo.1.le).mp hi2)
          hconst_i ?_).trans ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioo, hsub_u] with τ hτ hτu
          have hτ_icc : τ ∈ Icc t₁ t₂ := Ioo_subset_Icc_self (Ioo_subset_Ioo_right ht_ioo.2.le hτ)
          have h1 : u τ ^ 2 ≤ L ^ 2 := by
            rw [← sq_abs (u τ)]
            exact pow_le_pow_left₀ (abs_nonneg _) hτu 2
          have h2 : (wa τ).snd ^ 4 ≤ M_a ^ 4 := by
            rw [show (wa τ).snd ^ 4 = ((wa τ).snd ^ 2) ^ 2 by ring,
              show M_a ^ 4 = (M_a ^ 2) ^ 2 by ring]
            have hsq : (wa τ).snd ^ 2 ≤ M_a ^ 2 := by
              rw [← sq_abs (wa τ).snd]
              exact pow_le_pow_left₀ (abs_nonneg _) (ha_bdd τ hτ_icc) 2
            exact pow_le_pow_left₀ (sq_nonneg _) hsq 2
          dsimp only [K]
          linarith
        · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ht_ioo.1.le, mul_comm]
          exact mul_le_mul_of_nonneg_left (by linarith [ht_ioo.2]) hK_nn
      rw [hsol.init ht_lt.le] at hen
      linarith
    have hgron_res := ae_le_mul_exp_of_ae_le_add_setIntegral hC₀_nn
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      ⟨Mw, by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        exact by simpa using hMw τ (Ioo_subset_Icc_self hτ)⟩
      (integrableOn_const (C := (3 : ℝ)) (hs := by simp [Real.volume_Ioo])) hgron
    have h_ae_exp : ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂), ‖(wa t).fst‖ ^ 2 ≤ C_w := by
      filter_upwards [hgron_res, ae_restrict_mem measurableSet_Ioo] with t ht_res hmem
      refine ht_res.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀_nn)
      simp_rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 3)]
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hmem.1.le, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [hmem.2]) (by norm_num)
    exact le_of_ae_le_on_Ioo ht_lt (hw_cont.norm.pow 2) h_ae_exp
  refine ⟨hCw_bd, ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_lt
  · simp only [intervalIntegral.integral_same, sub_self, mul_zero, add_zero]
    positivity
  have hen := shiftedMildSolOn_energy_le le_rfl ht le_rfl hsol hu_sq hw_mem hw_val
  rw [hsol.init ht] at hen
  have hw_cont : ContinuousOn (fun t ↦ (wa t).fst) (Icc t₁ t₂) :=
    continuous_fst.comp_continuousOn
      ((WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ).continuous.comp_continuousOn hc)
  have ha_cont : ContinuousOn (fun t ↦ (wa t).snd) (Icc t₁ t₂) :=
    continuous_snd.comp_continuousOn
      ((WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ).continuous.comp_continuousOn hc)
  have hrhs_ii : IntervalIntegrable (fun t ↦
      3 * ‖(wa t).fst‖ ^ 2 + (1 / 2 : ℝ) * u t ^ 2 + (1 / 2 : ℝ) * (wa t).snd ^ 4)
      volume t₁ t₂ :=
    (((continuousOn_const.mul (hw_cont.norm.pow 2)).intervalIntegrable_of_Icc ht).add
      (hu_sq.const_mul (1 / 2 : ℝ))).add
      ((continuousOn_const.mul (ha_cont.pow 4)).intervalIntegrable_of_Icc ht)
  have h_int_bd : ∫ t in t₁..t₂,
      (3 * ‖(wa t).fst‖ ^ 2 + (1 / 2 : ℝ) * u t ^ 2 + (1 / 2 : ℝ) * (wa t).snd ^ 4) ≤
      (3 * C_w + K) * (t₂ - t₁) := by
    rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
    have hconst_i : IntegrableOn (fun _ : ℝ ↦ 3 * C_w + K) (Ioo t₁ t₂) :=
      integrableOn_const (C := 3 * C_w + K) (hs := by simp [Real.volume_Ioo])
    refine (integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp hrhs_ii)
      hconst_i ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, hu_bdd] with t ht_ioo htu
      have ht_icc : t ∈ Icc t₁ t₂ := Ioo_subset_Icc_self ht_ioo
      have h1 : ‖(wa t).fst‖ ^ 2 ≤ C_w := hCw_bd t ht_icc
      have h2 : u t ^ 2 ≤ L ^ 2 := by
        rw [← sq_abs (u t)]; exact pow_le_pow_left₀ (abs_nonneg _) htu 2
      have h3 : (wa t).snd ^ 4 ≤ M_a ^ 4 := by
        rw [show (wa t).snd ^ 4 = ((wa t).snd ^ 2) ^ 2 by ring,
          show M_a ^ 4 = (M_a ^ 2) ^ 2 by ring]
        have hsq : (wa t).snd ^ 2 ≤ M_a ^ 2 := by
          rw [← sq_abs (wa t).snd]; exact pow_le_pow_left₀ (abs_nonneg _) (ha_bdd t ht_icc) 2
        exact pow_le_pow_left₀ (sq_nonneg _) hsq 2
      dsimp only [K]
      linarith
    · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ht, mul_comm]
  linarith [sq_nonneg ‖(wa t₂).fst‖]

/-! ### Section 3: Cubic $L^2$ Regularity on Bounded Half-Open Trajectories -/

/-- `L^2((t₁, t₂); L^2(0, 1))` membership of `(D a + w)^3` for any `AEStronglyMeasurable`
bounded trajectory `wa` with `w ∈ L^2(t₁, t₂; H^1_0(0, 1))` (no right-endpoint continuity
required). -/
theorem memLp_cubicNemytskiiL2_shifted_of_bounded {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    {wa : ℝ → StateSpaceH}
    (hwa_meas : AEStronglyMeasurable wa (volume.restrict (Ioo t₁ t₂)))
    {M : ℝ} (hM : 0 ≤ M) (hwa_bdd : ∀ᵐ τ ∂volume.restrict (Ioo t₁ t₂), ‖wa τ‖ ≤ M)
    {wH1 : ℝ → UnitIntervalH10} (hw_mem : MemLp wH1 2 (volume.restrict (Ioo t₁ t₂)))
    (hw_val : ∀ᵐ τ ∂volume.restrict (Ioo t₁ t₂),
      TauCeti.W1p.value (wH1 τ : UnitIntervalH1) = (wa τ).fst) :
    MemLp (fun τ ↦ cubicNemytskiiL2 (boundaryLiftOp (wa τ).snd + (wa τ).fst)) 2
      (volume.restrict (Ioo t₁ t₂)) := by
  let μ := volume.restrict (Ioo t₁ t₂)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  let eqv := WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ
  have ha_meas : AEStronglyMeasurable (fun τ ↦ (wa τ).snd) μ :=
    continuous_snd.comp_aestronglyMeasurable (eqv.continuous.comp_aestronglyMeasurable hwa_meas)
  let yH1 : ℝ → UnitIntervalH1 := fun τ ↦ (wH1 τ : UnitIntervalH1) + (wa τ).snd • boundaryProfileH1
  have hyH1_meas : AEStronglyMeasurable yH1 μ :=
    (continuous_subtype_val.comp_aestronglyMeasurable hw_mem.aestronglyMeasurable).add
      (ha_meas.smul aestronglyMeasurable_const)
  have hyH1_val : ∀ᵐ τ ∂μ, TauCeti.W1p.value (yH1 τ) = boundaryLiftOp (wa τ).snd + (wa τ).fst := by
    filter_upwards [hw_val] with τ hτ
    dsimp only [yH1]
    rw [← TauCeti.W1p.valueL_apply, map_add, map_smul, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.valueL_apply, hτ, value_boundaryProfileH1, boundaryLiftOp_apply, add_comm]
  have hcub_meas : AEStronglyMeasurable
      (fun τ ↦ cubicNemytskiiL2 (boundaryLiftOp (wa τ).snd + (wa τ).fst)) μ :=
    (continuous_cubicNemytskiiL2_unitIntervalH1.comp_aestronglyMeasurable hyH1_meas).congr
      (hyH1_val.mono fun τ hτ ↦ by dsimp only; rw [hτ])
  have hgrad_mem := memLp_gradient_of_memLp_H10 hw_mem
  have hdom_mem : MemLp (fun τ ↦ 4 * M ^ 3 +
      8 * M ^ 2 * ‖TauCeti.W1p.gradient (wH1 τ : UnitIntervalH1)‖) 2 μ :=
    (memLp_const (4 * M ^ 3)).add (hgrad_mem.norm.const_mul (8 * M ^ 2))
  refine hdom_mem.mono' hcub_meas ?_
  filter_upwards [hw_val, hwa_bdd] with τ hτ hbd
  have hfst : ‖TauCeti.W1p.value (wH1 τ : UnitIntervalH1)‖ ≤ M := by
    rw [hτ]
    have hnorm : ‖wa τ‖ = ‖(wa τ).fst‖ + |(wa τ).snd| := norm_stateSpaceH (wa τ)
    linarith [abs_nonneg (wa τ).snd]
  have hsnd : |(wa τ).snd| ≤ M := by
    have hnorm : ‖wa τ‖ = ‖(wa τ).fst‖ + |(wa τ).snd| := norm_stateSpaceH (wa τ)
    linarith [norm_nonneg (wa τ).fst]
  have hcub := norm_cubicNemytskiiL2_shifted_le (wH1 τ) (wa τ).snd
  rw [hτ] at hcub
  have hgrad_nn : 0 ≤ ‖TauCeti.W1p.gradient (wH1 τ : UnitIntervalH1)‖ := norm_nonneg _
  have hsq_snd : (wa τ).snd ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (wa τ).snd]; exact pow_le_pow_left₀ (abs_nonneg _) hsnd 2
  have hfac1 : 2 * (wa τ).snd ^ 2 +
      4 * ‖TauCeti.W1p.value (wH1 τ : UnitIntervalH1)‖ *
        ‖TauCeti.W1p.gradient (wH1 τ : UnitIntervalH1)‖ ≤
      2 * M ^ 2 + 4 * M * ‖TauCeti.W1p.gradient (wH1 τ : UnitIntervalH1)‖ := by
    nlinarith
  have hfac2 : |(wa τ).snd| + ‖TauCeti.W1p.value (wH1 τ : UnitIntervalH1)‖ ≤ 2 * M := by linarith
  have hmul : (2 * (wa τ).snd ^ 2 +
      4 * ‖TauCeti.W1p.value (wH1 τ : UnitIntervalH1)‖ *
        ‖TauCeti.W1p.gradient (wH1 τ : UnitIntervalH1)‖) *
      (|(wa τ).snd| + ‖TauCeti.W1p.value (wH1 τ : UnitIntervalH1)‖) ≤
      (2 * M ^ 2 + 4 * M * ‖TauCeti.W1p.gradient (wH1 τ : UnitIntervalH1)‖) * (2 * M) :=
    mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
  have hrw : (2 * M ^ 2 + 4 * M * ‖TauCeti.W1p.gradient (wH1 τ : UnitIntervalH1)‖) * (2 * M) =
      4 * M ^ 3 + 8 * M ^ 2 * ‖TauCeti.W1p.gradient (wH1 τ : UnitIntervalH1)‖ := by ring
  rw [hrw] at hmul
  rw [hτ] at hmul
  have _ := ht
  exact hcub.trans hmul

/-- `L^1((t₁, t₂); L^2(0, 1))` integrability of `(D a + w)^3` for any `AEStronglyMeasurable`
bounded trajectory `wa` with `w ∈ L^2(t₁, t₂; H^1_0(0, 1))`. -/
theorem integrableOn_cubicNemytskiiL2_shifted_of_bounded {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    {wa : ℝ → StateSpaceH}
    (hwa_meas : AEStronglyMeasurable wa (volume.restrict (Ioo t₁ t₂)))
    {M : ℝ} (hM : 0 ≤ M) (hwa_bdd : ∀ᵐ τ ∂volume.restrict (Ioo t₁ t₂), ‖wa τ‖ ≤ M)
    {wH1 : ℝ → UnitIntervalH10} (hw_mem : MemLp wH1 2 (volume.restrict (Ioo t₁ t₂)))
    (hw_val : ∀ᵐ τ ∂volume.restrict (Ioo t₁ t₂),
      TauCeti.W1p.value (wH1 τ : UnitIntervalH1) = (wa τ).fst) :
    IntegrableOn (fun τ ↦ cubicNemytskiiL2 (boundaryLiftOp (wa τ).snd + (wa τ).fst))
      (Ioo t₁ t₂) := by
  have : IsFiniteMeasure (volume.restrict (Ioo t₁ t₂)) := ⟨by simp [Real.volume_Ioo]⟩
  exact (memLp_cubicNemytskiiL2_shifted_of_bounded ht hwa_meas hM hwa_bdd hw_mem hw_val).integrable
    one_le_two

/-- `L^1((t₁, t₂); L^2(0, 1))` integrability of `shiftedForcing wa u` for a bounded
`AEStronglyMeasurable` trajectory `wa` with `w ∈ L^2(t₁, t₂; H^1_0)` and `u ∈ L^1(t₁, t₂)`. -/
theorem integrableOn_shiftedForcing_of_bounded {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    {wa : ℝ → StateSpaceH} {u : ℝ → ℝ}
    (hwa_meas : AEStronglyMeasurable wa (volume.restrict (Ioo t₁ t₂)))
    {M : ℝ} (hM : 0 ≤ M) (hwa_bdd : ∀ᵐ τ ∂volume.restrict (Ioo t₁ t₂), ‖wa τ‖ ≤ M)
    (hu_int : IntervalIntegrable u volume t₁ t₂)
    {wH1 : ℝ → UnitIntervalH10} (hw_mem : MemLp wH1 2 (volume.restrict (Ioo t₁ t₂)))
    (hw_val : ∀ᵐ τ ∂volume.restrict (Ioo t₁ t₂),
      TauCeti.W1p.value (wH1 τ : UnitIntervalH1) = (wa τ).fst) :
    IntegrableOn (shiftedForcing wa u) (Ioo t₁ t₂) := by
  have : IsFiniteMeasure (volume.restrict (Ioo t₁ t₂)) := ⟨by simp [Real.volume_Ioo]⟩
  let eqv := WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ
  have hfst_int : IntegrableOn (fun τ ↦ (wa τ).fst) (Ioo t₁ t₂) := by
    refine (integrableOn_const (C := M) (hs := by simp [Real.volume_Ioo])).mono'
      (continuous_fst.comp_aestronglyMeasurable
        (eqv.continuous.comp_aestronglyMeasurable hwa_meas)) ?_
    filter_upwards [hwa_bdd] with τ hτ
    have hnorm : ‖wa τ‖ = ‖(wa τ).fst‖ + |(wa τ).snd| := norm_stateSpaceH (wa τ)
    linarith [abs_nonneg (wa τ).snd]
  have hu_op : IntegrableOn (fun τ ↦ boundaryLiftOp (u τ)) (Ioo t₁ t₂) :=
    boundaryLiftOp.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp hu_int)
  have hcub := integrableOn_cubicNemytskiiL2_shifted_of_bounded ht hwa_meas hM hwa_bdd hw_mem hw_val
  rw [show shiftedForcing wa u = fun τ ↦ (wa τ).fst - boundaryLiftOp (u τ) -
      cubicNemytskiiL2 (boundaryLiftOp (wa τ).snd + (wa τ).fst) from
    funext fun τ ↦ shiftedForcing_def wa u τ]
  exact (hfst_int.sub hu_op).sub hcub

end
end
end Papers.arxiv_2607_03031
