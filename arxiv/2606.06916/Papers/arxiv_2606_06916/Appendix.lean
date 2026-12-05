module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Gismondi, Kunyi, Ma, Mandon
   Pathak, Alexandru F. Radu, "Non-unique solutions to the periodic gKdV equation",
   arXiv:2606.06916, https://arxiv.org/abs/2606.06916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06916.Defs
public import Papers.arxiv_2606_06916.LittlewoodPaley
public import Papers.arxiv_2606_06916.WienerSpace

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Sobolev.Circle.Lp

/-!
# Appendix: Mean Conservation, Paraproduct and Christ Cutoffs, and Classical Weak Solutions

Formalizes all four results in Section `Appendix` (`\label{sec:appendix}`, L3987–4393) of
`arXiv:2606.06916`:

1. Conservation of the spatial mean for weak singular solutions (`\label{lem:mean-conservation}`,
   L3991–4069) and the zero-initial-data remark (L4071–4080).
2. Absolute Fourier summability implies absolute convergence of the dyadic paraproduct expansion
   in $\dot{\mathbb{A}}^\alpha(\mathbb{T}) \hookrightarrow \dot{H}^\alpha(\mathbb{T})$ and
   identification with the absolutely defined Fourier product
   (`\label{lem:absolute-implies-paraproduct}`, L4084–4251).
3. Absolute Fourier summability implies existence of the nonlinearity $\partial_x(u^k)$ in Christ's
   Fourier cutoff sense in $C_t^0 \dot{H}^{-s-1}_x$ (`\label{lem:absolute-implies-christ-cutoff}`,
   L4254–4324).
4. Weak singular solutions lying in $C_t^0 L_x^k$ (in particular under a Sobolev embedding
   $H^s(\mathbb{T}) \hookrightarrow L^k(\mathbb{T})$) are classical distributional weak solutions
   (`\label{prop:singular-implies-classical}`, L4328–4393).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_06916

open Complex MeasureTheory AddCircle Set Filter Topology TauCeti PeriodicGKdV
open scoped ContDiff ENNReal

/-! ### 1. Conservation of the Spatial Mean (`lem:mean-conservation`) -/

private theorem fourierPairing_single_real (a : ℤ → ℂ) (c : ℝ) :
    fourierPairing a (fun ξ : ℤ ↦ if ξ = 0 then (c : ℂ) else 0) = (a 0).re * c := by
  rw [fourierPairing_def, tsum_eq_single (0 : ℤ)]
  · simp
  · intro ξ hξ; simp [hξ]

private theorem dotFourierPairing_zero_right (a : ℤ → ℂ) :
    dotFourierPairing a (fun _ ↦ (0 : ℂ)) = 0 := by
  rw [dotFourierPairing_def, show (fun ξ : ℤ ↦ if ξ = 0 then (0 : ℂ) else a ξ * starRingEnd ℂ 0) =
    fun _ ↦ 0 from funext fun ξ ↦ by split_ifs <;> simp, tsum_zero, Complex.zero_re]

private def timeOnlyTestFun (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hvan : ∃ T' < (1 : ℝ), ∀ t : ℝ, T' ≤ t → χ t = 0) :
    SmoothPeriodicTimeTestFun 1 where
  liftFun t _ := χ t
  smooth := hχ.comp contDiff_fst
  periodic_x _ _ := rfl
  vanish_near_top := let ⟨T', hT', h0⟩ := hvan; ⟨T', hT', fun t _ ht ↦ h0 t ht⟩

private theorem timeOnlyTestFun_eval (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hvan : ∃ T' < (1 : ℝ), ∀ t : ℝ, T' ≤ t → χ t = 0) (t : ℝ) :
    (timeOnlyTestFun χ hχ hvan).eval t = fun _ ↦ χ t := by
  ext x; induction x using QuotientAddGroup.induction_on with
  | H r => exact (timeOnlyTestFun χ hχ hvan).eval_coe t r

private theorem timeOnlyTestFun_dt (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hvan : ∃ T' < (1 : ℝ), ∀ t : ℝ, T' ≤ t → χ t = 0) (t : ℝ) :
    (timeOnlyTestFun χ hχ hvan).dt t = fun _ ↦ deriv χ t := by
  ext x; induction x using QuotientAddGroup.induction_on with
  | H r => exact (timeOnlyTestFun χ hχ hvan).dt_coe t r

private theorem timeOnlyTestFun_dx_succ (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hvan : ∃ T' < (1 : ℝ), ∀ t : ℝ, T' ≤ t → χ t = 0) (n : ℕ) (t : ℝ) :
    (timeOnlyTestFun χ hχ hvan).dx (n + 1) t = fun _ ↦ 0 := by
  ext x; induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [(timeOnlyTestFun χ hχ hvan).dx_coe (n + 1) t r]
    change iteratedDeriv (n + 1) (fun _ : ℝ ↦ χ t) r = 0
    rw [iteratedDeriv_succ', show deriv (fun _ : ℝ ↦ χ t) = fun _ ↦ (0 : ℝ) from
      funext fun _ ↦ deriv_const _ _]
    exact iteratedDeriv_const_zero (n := n) (x := r)

private theorem eq_zero_of_integral_mul_deriv_eq_zero {g : ℝ → ℝ} (hg : Continuous g)
    (horth : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∃ T' < (1 : ℝ), ∀ t : ℝ, T' ≤ t → χ t = 0) →
      ∫ t in (0 : ℝ)..1, g t * deriv χ t = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = 0 := by
  have hIoo : ∀ t₀ ∈ Set.Ioo (0 : ℝ) 1, g t₀ = 0 := by
    intro t₀ ht₀; by_contra hne
    let sgn : ℝ := if 0 < g t₀ then 1 else -1
    let g₁ : ℝ → ℝ := fun t ↦ sgn * g t
    have hg₁_cont : Continuous g₁ := continuous_const.mul hg
    have hg₁_pos : 0 < g₁ t₀ := by
      dsimp [g₁, sgn]; split_ifs with hpos
      · linarith
      · linarith [lt_of_le_of_ne (le_of_not_gt hpos) hne]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg₁_cont.continuousAt
      (g₁ t₀ / 2) (half_pos hg₁_pos)
    let r : ℝ := min (min (t₀ / 2) ((1 - t₀) / 2)) δ
    have hr_pos : 0 < r := lt_min (lt_min (half_pos ht₀.1) (half_pos (sub_pos.mpr ht₀.2))) hδ_pos
    have hr_l : r ≤ t₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hr_r : r ≤ (1 - t₀) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hr_δ : r ≤ δ := min_le_right _ _
    let b : ContDiffBump t₀ := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
    let χ : ℝ → ℝ := fun t ↦ ∫ u in t..1, b u
    have hχ_deriv : ∀ t : ℝ, HasDerivAt χ (-b t) t := fun t ↦ by
      have h1 : χ = fun x ↦ (∫ u in (0 : ℝ)..1, b u) - ∫ u in (0 : ℝ)..x, b u := funext fun x ↦ by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (b.continuous.intervalIntegrable (μ := volume) 0 x)
          (b.continuous.intervalIntegrable (μ := volume) x 1)
        dsimp [χ]; linarith
      rw [h1]
      simpa using (hasDerivAt_const t (∫ u in (0 : ℝ)..1, b u)).fun_sub
        (intervalIntegral.integral_hasDerivAt_right
          (b.continuous.intervalIntegrable (μ := volume) 0 t)
          (b.continuous.stronglyMeasurableAtFilter volume (𝓝 t)) b.continuous.continuousAt)
    have hχ_d : deriv χ = fun t ↦ -b t := funext fun t ↦ (hχ_deriv t).deriv
    have hχ_sm : ContDiff ℝ ∞ χ :=
      contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hχ_deriv t).differentiableAt, hχ_d ▸ b.contDiff.neg⟩
    have hχ_van : ∃ T' < (1 : ℝ), ∀ t : ℝ, T' ≤ t → χ t = 0 := by
      refine ⟨t₀ + r, by linarith [ht₀.2], fun t ht ↦ ?_⟩
      dsimp [χ]; rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
      · simp
      · intro u hu
        have hu_ge : t₀ + r ≤ u := (le_min ht (by linarith [ht₀.2])).trans hu.1
        exact b.zero_of_le_dist (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
    have hint0 : ∫ t in (0 : ℝ)..1, g₁ t * b t = 0 := by
      have h0 : ∫ t in (0 : ℝ)..1, g₁ t * deriv χ t = 0 := by
        rw [show (fun t ↦ g₁ t * deriv χ t) = fun t ↦ sgn * (g t * deriv χ t) from
          funext fun _ ↦ by dsimp [g₁]; ring, intervalIntegral.integral_const_mul,
          horth χ hχ_sm hχ_van, mul_zero]
      rw [hχ_d, show (fun t ↦ g₁ t * -b t) = fun t ↦ -(g₁ t * b t) from
        funext fun _ ↦ by ring, intervalIntegral.integral_neg] at h0
      linarith
    have hgt_ball : ∀ t, dist t t₀ < δ → g₁ t₀ / 2 < g₁ t := fun t ht ↦ by
      have habs := hδ ht; rw [Real.dist_eq, abs_lt] at habs; linarith
    have hnn : ∀ t : ℝ, 0 ≤ g₁ t * b t := fun t ↦ by
      by_cases hlt : |t - t₀| < r
      · have hd : dist t t₀ < δ := (by rwa [Real.dist_eq] : dist t t₀ < r).trans_le hr_δ
        exact mul_nonneg (by linarith [hgt_ball t hd]) b.nonneg
      · rw [b.zero_of_le_dist (by simpa [Real.dist_eq] using not_lt.mp hlt), mul_zero]
    let a₁ : ℝ := t₀ - r / 2; let a₂ : ℝ := t₀ + r / 2
    have hgb : Continuous (fun t ↦ g₁ t * b t) := hg₁_cont.mul b.continuous
    have hsplit : ∫ t in (0 : ℝ)..1, g₁ t * b t =
        (∫ t in (0 : ℝ)..a₁, g₁ t * b t) + (∫ t in a₁..a₂, g₁ t * b t) +
        (∫ t in a₂..1, g₁ t * b t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
          (hgb.intervalIntegrable 0 a₁) (hgb.intervalIntegrable a₁ a₂),
        intervalIntegral.integral_add_adjacent_intervals
          (hgb.intervalIntegrable 0 a₂) (hgb.intervalIntegrable a₂ 1)]
    have hI1 : 0 ≤ ∫ t in (0 : ℝ)..a₁, g₁ t * b t :=
      intervalIntegral.integral_nonneg (by dsimp [a₁]; linarith [ht₀.1]) fun t _ ↦ hnn t
    have hI3 : 0 ≤ ∫ t in a₂..1, g₁ t * b t :=
      intervalIntegral.integral_nonneg (by dsimp [a₂]; linarith [ht₀.2]) fun t _ ↦ hnn t
    have hI2 : (g₁ t₀ / 2) * r ≤ ∫ t in a₁..a₂, g₁ t * b t := by
      rw [show (g₁ t₀ / 2) * r = ∫ _ in a₁..a₂, (g₁ t₀ / 2) by
        rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [a₁, a₂]; ring]
      refine intervalIntegral.integral_mono_on (by dsimp [a₁, a₂]; linarith)
        intervalIntegrable_const (hgb.intervalIntegrable a₁ a₂) fun t ht ↦ ?_
      have hball : t ∈ Metric.closedBall t₀ (r / 2) := by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by dsimp [a₁] at ht; linarith [ht.1], by dsimp [a₂] at ht; linarith [ht.2]⟩
      rw [b.one_of_mem_closedBall hball, mul_one]
      exact (hgt_ball t (lt_of_le_of_lt (Metric.mem_closedBall.mp hball) (by linarith))).le
    linarith [mul_pos (half_pos hg₁_pos) hr_pos]
  intro t ht
  exact (isClosed_eq hg continuous_const).closure_subset_iff.mpr hIoo
    (by rwa [closure_Ioo zero_ne_one])

/-- **Lemma:** Every weak singular solution of periodic $k$-gKdV
in $C([0, 1], H^s(\mathbb{T}))$ conserves its zero Fourier mode $\hat{u}(t, 0) = \hat{u}_0(0)$
for all $t \in [0, 1]$. -/
theorem weakSingularGKdVSol_coeff_zero_eq {k : ℕ} {σ s : ℝ} {u₀ : RealCircleSobolev s}
    {u : C(TimeIcc, RealCircleSobolev s)} (hu : IsWeakSingularGKdVSol k σ s u₀ u)
    (t : TimeIcc) :
    (u t).toCircleSobolev.coeff 0 = u₀.toCircleSobolev.coeff 0 := by
  obtain ⟨_, _, hweak⟩ := (isWeakSingularGKdVSol_def k σ s u₀ u).mp hu
  let m : TimeIcc → ℝ := fun τ ↦ ((u τ).toCircleSobolev.coeff 0).re
  let m₀ : ℝ := (u₀.toCircleSobolev.coeff 0).re
  let g : ℝ → ℝ := fun τ ↦ m (Set.projIcc (0 : ℝ) 1 zero_le_one τ) - m₀
  have hm_cont : Continuous m :=
    (Complex.continuous_re.comp (sobolevFourierCoeff u 0).continuous).congr fun τ ↦ by
      dsimp [m]; rw [sobolevFourierCoeff_apply]
  have hg_orth : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∃ T' < (1 : ℝ), ∀ τ : ℝ, T' ≤ τ → χ τ = 0) →
      ∫ τ in (0 : ℝ)..1, g τ * deriv χ τ = 0 := fun χ hχ hvan ↦ by
    let φ := timeOnlyTestFun χ hχ hvan
    have htest := hweak φ
    have hlhs : (∫ τ in (0 : ℝ)..1,
        if hτ : τ ∈ Set.Icc (0 : ℝ) 1 then
          fourierPairing (fun ξ ↦ (u ⟨τ, hτ⟩).toCircleSobolev.coeff ξ)
            (realFourierCoeff (φ.dt τ)) +
          dotFourierPairing (fun ξ ↦ (u ⟨τ, hτ⟩).toCircleSobolev.coeff ξ)
            (realFourierCoeff (φ.dx 3 τ)) +
          σ * dotFourierPairing
            (fun η ↦ nonZeroFourierProdCoeff k (fun _ ↦ sobolevFourierCoeff u) η ⟨τ, hτ⟩)
            (realFourierCoeff (φ.dx 1 τ))
        else 0) =
        ∫ τ in (0 : ℝ)..1, m (Set.projIcc (0 : ℝ) 1 zero_le_one τ) * deriv χ τ := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hτ; simp only [hτ, ↓reduceDIte]
      have hdt : realFourierCoeff (φ.dt τ) =
          fun ξ ↦ if ξ = 0 then ((deriv χ τ : ℝ) : ℂ) else 0 :=
        funext fun ξ ↦ by rw [timeOnlyTestFun_dt, realFourierCoeff_const]
      have hdx3 : realFourierCoeff (φ.dx 3 τ) = fun _ ↦ (0 : ℂ) :=
        funext fun ξ ↦ by rw [timeOnlyTestFun_dx_succ χ hχ hvan 2 τ, realFourierCoeff_const]; simp
      have hdx1 : realFourierCoeff (φ.dx 1 τ) = fun _ ↦ (0 : ℂ) :=
        funext fun ξ ↦ by rw [timeOnlyTestFun_dx_succ χ hχ hvan 0 τ, realFourierCoeff_const]; simp
      rw [hdt, hdx3, hdx1, fourierPairing_single_real, dotFourierPairing_zero_right,
        dotFourierPairing_zero_right, mul_zero, add_zero, add_zero,
        Set.projIcc_of_mem zero_le_one hτ]
    have hrhs : fourierPairing (fun ξ ↦ u₀.toCircleSobolev.coeff ξ)
        (realFourierCoeff (φ.eval 0)) = m₀ * χ 0 := by
      rw [show realFourierCoeff (φ.eval 0) = fun ξ ↦ if ξ = 0 then ((χ 0 : ℝ) : ℂ) else 0 from
        funext fun ξ ↦ by rw [timeOnlyTestFun_eval, realFourierCoeff_const],
        fourierPairing_single_real]
    rw [hlhs, hrhs] at htest
    have hcont_dχ : Continuous (deriv χ) := (contDiff_infty_iff_deriv.mp hχ).2.continuous
    have hftc : ∫ τ in (0 : ℝ)..1, deriv χ τ = -χ 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ ↦ (hχ.differentiable (by simp) τ).hasDerivAt) (hcont_dχ.intervalIntegrable 0 1)]
      obtain ⟨T', hT', h0⟩ := hvan; rw [h0 1 hT'.le, zero_sub]
    have hi1 : IntervalIntegrable
        (fun τ ↦ m (Set.projIcc (0 : ℝ) 1 zero_le_one τ) * deriv χ τ) volume 0 1 :=
      ((hm_cont.comp continuous_projIcc).mul hcont_dχ).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun τ ↦ m₀ * deriv χ τ) volume 0 1 :=
      (continuous_const.mul hcont_dχ).intervalIntegrable 0 1
    rw [show (fun τ ↦ g τ * deriv χ τ) =
          fun τ ↦ m (Set.projIcc (0 : ℝ) 1 zero_le_one τ) * deriv χ τ - m₀ * deriv χ τ from
        funext fun _ ↦ by dsimp [g]; ring,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, htest, hftc]
    ring
  have hre : m t = m₀ := by
    have hg0 := eq_zero_of_integral_mul_deriv_eq_zero
      ((hm_cont.comp continuous_projIcc).sub continuous_const) hg_orth t.1 t.2
    dsimp [g] at hg0; rw [Set.projIcc_of_mem zero_le_one t.2] at hg0; linarith
  have him : ∀ v : RealCircleSobolev s, (v.toCircleSobolev.coeff 0).im = 0 := fun v ↦
    Complex.conj_eq_iff_im.mp (by simpa using (v.hermitian 0).symm)
  exact Complex.ext hre ((him (u t)).trans (him u₀).symm)

/-- **Lemma (`\label{lem:mean-conservation}`, $L^1$ integral form):** Every weak singular solution
in $C([0, 1], L^1(\mathbb{T}))$ conserves its spatial integral
$\int_{\mathbb{T}} u(t, x)\,dx = \int_{\mathbb{T}} u_0(x)\,dx$. -/
theorem weakSingularGKdVSol_mean_conservation {k : ℕ} {σ : ℝ}
    {u₀ : Lp ℝ 1 circleMeasure} {u : C(TimeIcc, Lp ℝ 1 circleMeasure)}
    (hu : IsWeakSingularGKdVSol k σ (-1)
      (lpOneToRealCircleSobolev u₀) (lpOneCurveToSobolev u))
    (t : TimeIcc) :
    ∫ x : UnitCircle, (u t : UnitCircle → ℝ) x ∂circleMeasure =
      ∫ x : UnitCircle, (u₀ : UnitCircle → ℝ) x ∂circleMeasure := by
  have h := weakSingularGKdVSol_coeff_zero_eq hu t
  simp only [lpOneCurveToSobolev_coeff, lpOneFourierCoeff_apply, lpOneToRealCircleSobolev_coeff,
    realFourierCoeff_zero_freq] at h
  exact Complex.ofReal_injective h

/-- **Remark (L4071–4080, Fourier mode form):** Weak singular solutions with zero initial datum
have vanishing zero Fourier mode for all $t \in [0, 1]$. -/
theorem weakSingularGKdVSol_zero_init_coeff_zero {k : ℕ} {σ s : ℝ}
    {u : C(TimeIcc, RealCircleSobolev s)}
    (hu : IsWeakSingularGKdVSol k σ s (RealCircleSobolev.const s 0) u)
    (t : TimeIcc) :
    (u t).toCircleSobolev.coeff 0 = 0 := by
  rw [weakSingularGKdVSol_coeff_zero_eq hu t, RealCircleSobolev.const_toCircleSobolev,
    CircleSobolev.coeff_single]
  simp

/-- **Remark (L4071–4080, $L^1$ form):** Weak singular solutions in $C([0, 1], L^1(\mathbb{T}))$
with zero initial datum have zero spatial mean for all $t \in [0, 1]$. -/
theorem weakSingularGKdVSol_zero_init_mean_zero {k : ℕ} {σ : ℝ}
    {u : C(TimeIcc, Lp ℝ 1 circleMeasure)}
    (hu : IsWeakSingularGKdVSol k σ (-1)
      (lpOneToRealCircleSobolev 0) (lpOneCurveToSobolev u))
    (t : TimeIcc) :
    ∫ x : UnitCircle, (u t : UnitCircle → ℝ) x ∂circleMeasure = 0 := by
  rw [weakSingularGKdVSol_mean_conservation hu t,
    integral_congr_ae (Lp.coeFn_zero ℝ 1 circleMeasure)]
  simp

/-! ### 2. Paraproduct Summability (`lem:absolute-implies-paraproduct`) -/

/-- The $\eta$-th Fourier coefficient of the dyadic paraproduct block
$\mathbb{P}_{\neq 0}(\mathbb{P}_{2^{J_1}} f_1 \cdots \mathbb{P}_{2^{J_k}} f_k)$
for multi-index `J : Fin k → ℕ`. -/
def paraproductBlockCoeff {k : ℕ} (φ : ℕ → ℤ → ℝ) (f : Fin k → ℤ → ℂ)
    (J : Fin k → ℕ) (η : ℤ) : ℂ :=
  if η = 0 then 0
  else ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, ∏ i, (φ (J i) (ξ.1 i) : ℂ) * f i (ξ.1 i)

@[simp]
theorem paraproductBlockCoeff_zero {k : ℕ} (φ : ℕ → ℤ → ℝ) (f : Fin k → ℤ → ℂ)
    (J : Fin k → ℕ) :
    paraproductBlockCoeff φ f J 0 = 0 := by
  simp [paraproductBlockCoeff]

theorem paraproductBlockCoeff_of_ne_zero {k : ℕ} (φ : ℕ → ℤ → ℝ) (f : Fin k → ℤ → ℂ)
    (J : Fin k → ℕ) {η : ℤ} (hη : η ≠ 0) :
    paraproductBlockCoeff φ f J η =
      ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, ∏ i, (φ (J i) (ξ.1 i) : ℂ) * f i (ξ.1 i) := by
  simp [paraproductBlockCoeff, hη]

private theorem tendsto_finset_prod_one {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (1 : ℂ))) :
    Tendsto (fun N : ℕ ↦ ∏ i ∈ s, f i N) atTop (𝓝 (1 : ℂ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem hasSum_prod_pi {α : Type*} :
    ∀ (k : ℕ) (a : Fin k → α → ℝ) (s : Fin k → ℝ),
    (∀ i x, 0 ≤ a i x) → (∀ i, HasSum (a i) (s i)) →
    HasSum (fun J : Fin k → α ↦ ∏ i, a i (J i)) (∏ i, s i)
  | 0, a, s, _, _ => by
    simp [Finset.univ_eq_empty]
  | k + 1, a, s, hnonneg, hsum => by
    have ih := hasSum_prod_pi k (fun i ↦ a i.succ) (fun i ↦ s i.succ)
      (fun i x ↦ hnonneg i.succ x) (fun i ↦ hsum i.succ)
    have hprod_sum : Summable (fun p : α × (Fin k → α) ↦ a 0 p.1 * ∏ i : Fin k, a i.succ (p.2 i)) :=
      (hsum 0).summable.mul_of_nonneg ih.summable (hnonneg 0)
        (fun J ↦ Finset.prod_nonneg fun i _ ↦ hnonneg i.succ (J i))
    have hprod_has : HasSum (fun p : α × (Fin k → α) ↦ a 0 p.1 * ∏ i : Fin k, a i.succ (p.2 i))
        (s 0 * ∏ i : Fin k, s i.succ) := by
      rw [← (hsum 0).tsum_eq, ← ih.tsum_eq, (hsum 0).summable.tsum_mul_tsum ih.summable hprod_sum]
      exact hprod_sum.hasSum
    rw [Fin.prod_univ_succ]
    refine (Fin.consEquiv (fun _ : Fin (k + 1) ↦ α)).hasSum_iff.mp ?_
    refine hprod_has.congr_fun fun p ↦ ?_
    simp [Fin.consEquiv_apply, Fin.prod_univ_succ]

private theorem sigma_fiber_summable {k : ℕ} {g : (Fin k → ℤ) → ℝ} (hg : Summable g) :
    (∀ η : ℤ, Summable fun ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η} ↦ g ξ.1) ∧
    Summable (fun η : ℤ ↦ ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, g ξ.1) ∧
    (∑' η : ℤ, ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, g ξ.1) = ∑' ξ : Fin k → ℤ, g ξ := by
  let e : (Σ η : ℤ, {ξ : Fin k → ℤ // ∑ i, ξ i = η}) ≃ (Fin k → ℤ) :=
    Equiv.sigmaFiberEquiv (fun ξ : Fin k → ℤ ↦ ∑ i, ξ i)
  have hsig := e.summable_iff.mpr hg
  have hfib : ∀ η, Summable fun ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η} ↦ g ξ.1 := hsig.sigma_factor
  have houter := hsig.hasSum.sigma fun η ↦ (hfib η).hasSum
  exact ⟨hfib, houter.summable, houter.tsum_eq.trans (e.tsum_eq g)⟩

private theorem dot_fiber_summable_le {E : Type*} [NormedAddCommGroup E] {k : ℕ} {α : ℝ}
    {c : ℤ → E} {g : (Fin k → ℤ) → ℝ} (hg0 : ∀ ξ, 0 ≤ g ξ) (hg : Summable g)
    (hbound : ∀ η : ℤ, η ≠ 0 →
      |(η : ℝ)| ^ α * ‖c η‖ ≤ ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, g ξ.1) :
    Summable (fun η : ℤ ↦ if η = 0 then (0 : ℝ) else |(η : ℝ)| ^ α * ‖c η‖) ∧
    (∑' η : ℤ, if η = 0 then (0 : ℝ) else |(η : ℝ)| ^ α * ‖c η‖) ≤ ∑' ξ : Fin k → ℤ, g ξ := by
  obtain ⟨_, houter, htsum⟩ := sigma_fiber_summable hg
  have hle : ∀ η : ℤ, (if η = 0 then (0 : ℝ) else |(η : ℝ)| ^ α * ‖c η‖) ≤
      ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, g ξ.1 := fun η ↦ by
    by_cases hη : η = 0
    · simp only [hη, ↓reduceIte]; exact tsum_nonneg fun ξ ↦ hg0 ξ.1
    · simp only [hη, ↓reduceIte]; exact hbound η hη
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hle houter
  exact ⟨hsum, (Summable.tsum_le_tsum hle hsum houter).trans_eq htsum⟩

private theorem fiber_tsum_norm_le {ι : Type*} {α : ℝ} {η : ℤ} (hη : η ≠ 0)
    {a : ι → ℂ} {g : ι → ℝ} (hfib : Summable g)
    (hle : ∀ ξ : ι, |(η : ℝ)| ^ α * ‖a ξ‖ ≤ g ξ) :
    Summable a ∧ |(η : ℝ)| ^ α * ‖∑' ξ, a ξ‖ ≤ ∑' ξ, g ξ := by
  have hη_pos : (0 : ℝ) < |(η : ℝ)| ^ α :=
    Real.rpow_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hη)) α
  have hnorm_le : ∀ ξ : ι, ‖a ξ‖ ≤ (|(η : ℝ)| ^ α)⁻¹ * g ξ := fun ξ ↦ by
    rw [← mul_le_mul_iff_right₀ hη_pos, mul_inv_cancel_left₀ hη_pos.ne']; exact hle ξ
  have hns := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le (hfib.mul_left _)
  refine ⟨hns.of_norm, (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hns) hη_pos.le).trans ?_⟩
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum hle (hns.mul_left _) hfib

private theorem memDotWienerST_sub {α : ℝ} {u v : TimeCoeff}
    (hu : MemDotWienerST α u) (hv : MemDotWienerST α v) :
    MemDotWienerST α (fun η ↦ u η - v η) := by
  rw [memDotWienerST_def] at hu hv ⊢
  have hneg : MemDotWienerST α (-v) := by
    rw [memDotWienerST_def]; exact hv.congr fun η ↦ by split_ifs <;> simp
  have hadd := memDotWienerST_add ((memDotWienerST_def α u).mpr hu) hneg
  rw [memDotWienerST_def] at hadd
  exact hadd.congr fun η ↦ by simp [sub_eq_add_neg]

/-- **Lemma:** If $f_1, \dots, f_k$ satisfy the
stationary absolute Fourier summability condition with weight $|\xi_1 + \cdots + \xi_k|^\alpha$
and $(\varphi_j)_{j \in \mathbb{N}}$ is a uniformly $\ell^1$-bounded resolution of unity
reconstructing every contributing frequency, then the dyadic paraproduct expansion converges
absolutely in $\dot{\mathbb{A}}^\alpha(\mathbb{T})$ and $\dot{H}^\alpha(\mathbb{T})$ and its
partial sums converge in both norms to `nonZeroStationaryProdCoeff k f`. -/
theorem absolute_implies_paraproduct {k : ℕ} {α : ℝ} {f : Fin k → ℤ → ℂ}
    (hf : IsAbsSummableStationaryProduct k α f)
    {φ : ℕ → ℤ → ℝ} {C : ℝ}
    (hbound : ∀ ξ : ℤ, Summable (fun j : ℕ ↦ |φ j ξ|) ∧ (∑' j : ℕ, |φ j ξ|) ≤ C)
    (hrecon : ∀ i : Fin k, ∀ ξ : ℤ, f i ξ ≠ 0 → HasSum (fun j : ℕ ↦ φ j ξ) 1) :
    (∀ J : Fin k → ℕ, MemDotWiener α (paraproductBlockCoeff φ f J)) ∧
    Summable (fun J : Fin k → ℕ ↦ dotWienerNorm α (paraproductBlockCoeff φ f J)) ∧
    (∑' J : Fin k → ℕ, dotWienerNorm α (paraproductBlockCoeff φ f J)) ≤
      C ^ k * ∑' ξ : Fin k → ℤ,
        (if (∑ i, ξ i) = 0 then (0 : ℝ)
         else (∏ i, ‖f i (ξ i)‖) * |((∑ i, ξ i : ℤ) : ℝ)| ^ α) ∧
    (∀ J : Fin k → ℕ, MemDotSobolev α (paraproductBlockCoeff φ f J)) ∧
    Summable (fun J : Fin k → ℕ ↦ dotSobolevNorm α (paraproductBlockCoeff φ f J)) ∧
    Tendsto (fun N : ℕ ↦ dotWienerNorm α (fun η ↦
        (∑ J ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.range N),
          paraproductBlockCoeff φ f J η) -
        nonZeroStationaryProdCoeff k f η))
      atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ ↦ dotSobolevNorm α (fun η ↦
        (∑ J ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.range N),
          paraproductBlockCoeff φ f J η) -
        nonZeroStationaryProdCoeff k f η))
      atTop (𝓝 0) := by
  let W : (Fin k → ℤ) → ℝ := fun ξ ↦
    if (∑ i, ξ i) = 0 then 0 else (∏ i, ‖f i (ξ i)‖) * |((∑ i, ξ i : ℤ) : ℝ)| ^ α
  have hW0 : ∀ ξ, 0 ≤ W ξ := fun ξ ↦ by dsimp [W]; split_ifs <;> positivity
  have hW_sum : Summable W := (isAbsSummableStationaryProduct_def k α f).mp hf
  let F : (Fin k → ℕ) × (Fin k → ℤ) → ℝ := fun p ↦ (∏ i, |φ (p.1 i) (p.2 i)|) * W p.2
  have hF0 : ∀ p, 0 ≤ F p := fun p ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (hW0 p.2)
  have hF_inner : ∀ ξ : Fin k → ℤ,
      HasSum (fun J : Fin k → ℕ ↦ F (J, ξ)) ((∏ i, ∑' j : ℕ, |φ j (ξ i)|) * W ξ) := fun ξ ↦
    (hasSum_prod_pi k (fun i j ↦ |φ j (ξ i)|) (fun i ↦ ∑' j : ℕ, |φ j (ξ i)|)
      (fun _ _ ↦ abs_nonneg _) (fun i ↦ (hbound (ξ i)).1.hasSum)).mul_right (W ξ)
  have hF_outer_le : ∀ ξ : Fin k → ℤ, (∑' J : Fin k → ℕ, F (J, ξ)) ≤ C ^ k * W ξ := fun ξ ↦ by
    rw [(hF_inner ξ).tsum_eq]
    refine mul_le_mul_of_nonneg_right ?_ (hW0 ξ)
    exact (Finset.prod_le_prod₀ (fun i _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _)
      (fun i _ ↦ (hbound (ξ i)).2)).trans_eq (by simp)
  have hF_swap_sum : Summable (fun p : (Fin k → ℤ) × (Fin k → ℕ) ↦ F (p.2, p.1)) := by
    rw [summable_prod_of_nonneg (fun p ↦ hF0 (p.2, p.1))]
    exact ⟨fun ξ ↦ (hF_inner ξ).summable, Summable.of_nonneg_of_le
      (fun ξ ↦ tsum_nonneg fun J ↦ hF0 (J, ξ)) hF_outer_le (hW_sum.mul_left (C ^ k))⟩
  have hF_sum : Summable F :=
    (Equiv.prodComm (Fin k → ℤ) (Fin k → ℕ)).summable_iff.mp hF_swap_sum
  have hF_J_sum : ∀ J, Summable (fun ξ ↦ F (J, ξ)) := fun J ↦ hF_sum.prod_factor J
  have hF_outer_J : Summable (fun J ↦ ∑' ξ, F (J, ξ)) :=
    (summable_prod_of_nonneg hF0).mp hF_sum |>.2
  have hblock : ∀ J : Fin k → ℕ,
      MemDotWiener α (paraproductBlockCoeff φ f J) ∧
      dotWienerNorm α (paraproductBlockCoeff φ f J) ≤ ∑' ξ : Fin k → ℤ, F (J, ξ) := fun J ↦ by
    have hfib := (sigma_fiber_summable (hF_J_sum J)).1
    have h := dot_fiber_summable_le (α := α) (c := paraproductBlockCoeff φ f J)
      (fun ξ ↦ hF0 (J, ξ)) (hF_J_sum J) fun η hη ↦ by
      rw [paraproductBlockCoeff_of_ne_zero φ f J hη]
      exact (fiber_tsum_norm_le hη (hfib η) fun ξ ↦ le_of_eq <| by
        simp only [F, W, ξ.2, hη, ↓reduceIte, norm_prod, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, Finset.prod_mul_distrib]; ring).2
    exact ⟨(memDotWiener_def _ _).mpr h.1, (dotWienerNorm_def _ _).symm ▸ h.2⟩
  have hsum_wiener := Summable.of_nonneg_of_le (fun _ ↦ dotWienerNorm_nonneg _ _)
    (fun J ↦ (hblock J).2) hF_outer_J
  have htsum_wiener_le :
      (∑' J : Fin k → ℕ, dotWienerNorm α (paraproductBlockCoeff φ f J)) ≤ C ^ k * ∑' ξ, W ξ := by
    calc ∑' J, dotWienerNorm α (paraproductBlockCoeff φ f J)
        ≤ ∑' J, ∑' ξ, F (J, ξ) :=
          Summable.tsum_le_tsum (fun J ↦ (hblock J).2) hsum_wiener hF_outer_J
      _ = ∑' p : (Fin k → ℕ) × (Fin k → ℤ), F p := (hF_sum.tsum_prod' hF_J_sum).symm
      _ = ∑' p : (Fin k → ℤ) × (Fin k → ℕ), F (p.2, p.1) :=
          ((Equiv.prodComm (Fin k → ℤ) (Fin k → ℕ)).tsum_eq F).symm
      _ = ∑' ξ, ∑' J, F (J, ξ) := hF_swap_sum.tsum_prod' (fun ξ ↦ (hF_inner ξ).summable)
      _ ≤ ∑' ξ, C ^ k * W ξ := Summable.tsum_le_tsum hF_outer_le
            ((summable_prod_of_nonneg (fun p ↦ hF0 (p.2, p.1))).mp hF_swap_sum).2
            (hW_sum.mul_left _)
      _ = C ^ k * ∑' ξ, W ξ := tsum_mul_left
  have hsum_sobolev := Summable.of_nonneg_of_le (fun _ ↦ dotSobolevNorm_nonneg _ _)
    (fun J ↦ dotSobolevNorm_le_dotWienerNorm (hblock J).1) hsum_wiener
  let err : ℕ → (Fin k → ℤ) → ℝ := fun N ξ ↦
    ‖(∏ i : Fin k, ∑ j ∈ Finset.range N, (φ j (ξ i) : ℂ)) - 1‖ * W ξ
  have herr_bound : ∀ N ξ, ‖err N ξ‖ ≤ (C ^ k + 1) * W ξ := fun N ξ ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hW0 ξ))]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (hW0 ξ)
    rw [norm_prod, norm_one]
    have hprod_le : (∏ i : Fin k, ‖∑ j ∈ Finset.range N, (φ j (ξ i) : ℂ)‖) ≤ C ^ k :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ (norm_sum_le _ _).trans <| by
        simp only [Complex.norm_real, Real.norm_eq_abs]
        exact ((hbound (ξ i)).1.sum_le_tsum (Finset.range N) (fun _ _ ↦ abs_nonneg _)).trans
          (hbound (ξ i)).2).trans_eq (by simp)
    linarith
  have herr_lim : ∀ ξ, Tendsto (fun N ↦ err N ξ) atTop (𝓝 0) := fun ξ ↦ by
    by_cases hW : W ξ = 0
    · simp [err, hW]
    · have hne : ∀ i, f i (ξ i) ≠ 0 := fun i hi ↦ hW <| by
        dsimp [W]; split_ifs
        · rfl
        · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
      have hlim_i : ∀ i, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, (φ j (ξ i) : ℂ)) atTop (𝓝 1) :=
        fun i ↦ by
          simpa [Function.comp_def, Complex.ofReal_sum] using
            (Complex.continuous_ofReal.tendsto 1).comp (hrecon i (ξ i) (hne i)).tendsto_sum_nat
      have hlim_p := tendsto_finset_prod_one Finset.univ (fun i _ ↦ hlim_i i)
      simpa [err] using (hlim_p.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm.mul_const (W ξ)
  have herr_tend : Tendsto (fun N ↦ ∑' ξ, err N ξ) atTop (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence (hW_sum.mul_left (C ^ k + 1)) herr_lim
      (Eventually.of_forall herr_bound)
  have hW_fib := (sigma_fiber_summable hW_sum).1
  have hdiff_mem_le : ∀ N : ℕ,
      MemDotWiener α (fun η ↦
        (∑ J ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.range N),
          paraproductBlockCoeff φ f J η) - nonZeroStationaryProdCoeff k f η) ∧
      dotWienerNorm α (fun η ↦
        (∑ J ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.range N),
          paraproductBlockCoeff φ f J η) - nonZeroStationaryProdCoeff k f η) ≤
      ∑' ξ, err N ξ := fun N ↦ by
    have herrN : Summable (err N) :=
      Summable.of_norm_bounded (hW_sum.mul_left (C ^ k + 1)) (herr_bound N)
    have herr_fib := (sigma_fiber_summable herrN).1
    have h := dot_fiber_summable_le (α := α)
      (c := fun η ↦ (∑ J ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.range N),
        paraproductBlockCoeff φ f J η) - nonZeroStationaryProdCoeff k f η)
      (fun ξ ↦ mul_nonneg (norm_nonneg _) (hW0 ξ)) herrN fun η hη ↦ by
      have hf_fib : Summable fun ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η} ↦ ∏ i, f i (ξ.1 i) :=
        (fiber_tsum_norm_le hη (hW_fib η) fun ξ ↦ le_of_eq <| by
          simp only [W, ξ.2, hη, ↓reduceIte, norm_prod]; ring).1
      have hJ_fib : ∀ J : Fin k → ℕ, Summable fun ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η} ↦
          ∏ i, (φ (J i) (ξ.1 i) : ℂ) * f i (ξ.1 i) := fun J ↦
        (fiber_tsum_norm_le hη ((sigma_fiber_summable (hF_J_sum J)).1 η) fun ξ ↦ le_of_eq <| by
          simp only [F, W, ξ.2, hη, ↓reduceIte, norm_prod, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, Finset.prod_mul_distrib]; ring).1
      have hdist : ∀ ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η},
          (∑ J ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.range N),
            ∏ i, (φ (J i) (ξ.1 i) : ℂ) * f i (ξ.1 i)) =
          (∏ i, ∑ j ∈ Finset.range N, (φ j (ξ.1 i) : ℂ)) * ∏ i, f i (ξ.1 i) := fun ξ ↦ by
        rw [Finset.prod_univ_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib
      have hSN_fib : Summable fun ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η} ↦
          (∏ i, ∑ j ∈ Finset.range N, (φ j (ξ.1 i) : ℂ)) * ∏ i, f i (ξ.1 i) :=
        (summable_sum fun J _ ↦ hJ_fib J).congr hdist
      have hswap : (∑ J ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.range N),
          paraproductBlockCoeff φ f J η) - nonZeroStationaryProdCoeff k f η =
          ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η},
            ((∏ i, ∑ j ∈ Finset.range N, (φ j (ξ.1 i) : ℂ)) - 1) * ∏ i, f i (ξ.1 i) := by
        simp_rw [paraproductBlockCoeff_of_ne_zero φ f _ hη,
          nonZeroStationaryProdCoeff_of_ne_zero k f hη]
        rw [← Summable.tsum_finsetSum (fun J _ ↦ hJ_fib J), tsum_congr hdist,
          ← hSN_fib.tsum_sub hf_fib]
        exact tsum_congr fun _ ↦ by ring
      rw [hswap]
      exact (fiber_tsum_norm_le hη (herr_fib η) fun ξ ↦ le_of_eq <| by
        simp only [err, W, ξ.2, hη, ↓reduceIte, norm_mul, norm_prod]; ring).2
    exact ⟨(memDotWiener_def _ _).mpr h.1, (dotWienerNorm_def _ _).symm ▸ h.2⟩
  have htend_w := squeeze_zero (fun _ ↦ dotWienerNorm_nonneg _ _)
    (fun N ↦ (hdiff_mem_le N).2) herr_tend
  have htend_s := squeeze_zero (fun _ ↦ dotSobolevNorm_nonneg _ _)
    (fun N ↦ dotSobolevNorm_le_dotWienerNorm (hdiff_mem_le N).1) htend_w
  exact ⟨fun J ↦ (hblock J).1, hsum_wiener, htsum_wiener_le,
    fun J ↦ memDotSobolev_of_memDotWiener (hblock J).1, hsum_sobolev, htend_w, htend_s⟩

/-- Concrete instantiation of `absolute_implies_paraproduct` for the canonical dyadic shell
multipliers `lpShellMult` (`C = 1`) when every factor $f_i$ has vanishing zero mode. -/
theorem absolute_implies_paraproduct_lpShell {k : ℕ} {α : ℝ} {f : Fin k → ℤ → ℂ}
    (hf : IsAbsSummableStationaryProduct k α f) (hf0 : ∀ i : Fin k, f i 0 = 0) :
    (∀ J : Fin k → ℕ, MemDotWiener α (paraproductBlockCoeff lpShellMult f J)) ∧
    Summable (fun J : Fin k → ℕ ↦ dotWienerNorm α (paraproductBlockCoeff lpShellMult f J)) ∧
    (∑' J : Fin k → ℕ, dotWienerNorm α (paraproductBlockCoeff lpShellMult f J)) ≤
      ∑' ξ : Fin k → ℤ,
        (if (∑ i, ξ i) = 0 then (0 : ℝ)
         else (∏ i, ‖f i (ξ i)‖) * |((∑ i, ξ i : ℤ) : ℝ)| ^ α) ∧
    (∀ J : Fin k → ℕ, MemDotSobolev α (paraproductBlockCoeff lpShellMult f J)) ∧
    Summable (fun J : Fin k → ℕ ↦ dotSobolevNorm α (paraproductBlockCoeff lpShellMult f J)) ∧
    Tendsto (fun N : ℕ ↦ dotWienerNorm α (fun η ↦
        (∑ J ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.range N),
          paraproductBlockCoeff lpShellMult f J η) -
        nonZeroStationaryProdCoeff k f η))
      atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ ↦ dotSobolevNorm α (fun η ↦
        (∑ J ∈ Fintype.piFinset (fun _ : Fin k ↦ Finset.range N),
          paraproductBlockCoeff lpShellMult f J η) -
        nonZeroStationaryProdCoeff k f η))
      atTop (𝓝 0) := by
  have hbound : ∀ ξ : ℤ,
      Summable (fun j : ℕ ↦ |lpShellMult j ξ|) ∧ (∑' j : ℕ, |lpShellMult j ξ|) ≤ (1 : ℝ) := by
    intro ξ; by_cases hξ : ξ = 0
    · subst hξ
      have h0 : (fun j : ℕ ↦ |lpShellMult j 0|) = fun _ ↦ 0 := funext fun j ↦ by
        rw [lpShellMult_eq_div, Int.cast_zero, zero_div,
          lpShellBump_eq_zero_of_le (by norm_num), abs_zero]
      rw [h0]; exact ⟨summable_zero, by simp⟩
    · refine ⟨(hasSum_lpShellMult hξ).summable.congr fun j ↦
          (abs_of_nonneg (lpShellMult_nonneg j ξ)).symm, (tsum_abs_lpShellMult hξ).le⟩
  simpa using absolute_implies_paraproduct hf hbound fun i ξ hne ↦
    hasSum_lpShellMult fun h0 ↦ hne (h0 ▸ hf0 i)

/-! ### 3. Christ Fourier Cutoff Existence (`lem:absolute-implies-christ-cutoff`) -/

/-- Applying a Christ Fourier cutoff multiplier `m N` to a continuous-in-time Fourier coefficient
family `u : TimeCoeff`. -/
def christCutoffTimeCoeff (m : ℕ → ℤ → ℂ) (N : ℕ) (u : TimeCoeff) : TimeCoeff :=
  fun ξ ↦ ContinuousMap.const TimeIcc (m N ξ) * u ξ

@[simp]
theorem christCutoffTimeCoeff_apply (m : ℕ → ℤ → ℂ) (N : ℕ) (u : TimeCoeff)
    (ξ : ℤ) (t : TimeIcc) :
    christCutoffTimeCoeff m N u ξ t = m N ξ * u ξ t := by
  rfl

private theorem norm_const_mul_continuousMap_le (c : ℂ) (f : C(TimeIcc, ℂ)) :
    ‖ContinuousMap.const TimeIcc c * f‖ ≤ ‖c‖ * ‖f‖ :=
  (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg c) (norm_nonneg f))).mpr fun t ↦ by
    change ‖c * f t‖ ≤ ‖c‖ * ‖f‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f t) (norm_nonneg c)

private theorem nonZeroFourierProd_mem_and_norm_le {k : ℕ} {α : ℝ} {u : Fin k → TimeCoeff}
    (hu : IsAbsSummableProduct k α u) :
    MemDotWienerST α (nonZeroFourierProd hu) ∧
    dotWienerSTNorm α (nonZeroFourierProd hu) ≤ absSummableProductSum k α u := by
  have hu' := (isAbsSummableProduct_def k α u).mp hu
  have hfib := (sigma_fiber_summable hu').1
  have h := dot_fiber_summable_le (α := α) (c := nonZeroFourierProd hu)
    (fun _ ↦ by split_ifs <;> positivity) hu' fun η hη ↦ by
    have hη_pos : (0 : ℝ) < |(η : ℝ)| ^ α :=
      Real.rpow_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hη)) α
    have hsup : ‖nonZeroFourierProd hu η‖ ≤
        (|(η : ℝ)| ^ α)⁻¹ * ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η},
          (if ∑ i, ξ.1 i = 0 then (0 : ℝ)
           else ‖∏ i, u i (ξ.1 i)‖ * |((∑ i, ξ.1 i : ℤ) : ℝ)| ^ α) := by
      refine (ContinuousMap.norm_le _ (mul_nonneg (by positivity)
        (tsum_nonneg fun _ ↦ by split_ifs <;> positivity))).mpr fun t ↦ ?_
      rw [nonZeroFourierProd_apply, nonZeroFourierProdCoeff_of_ne_zero k u hη t,
        ← mul_le_mul_iff_right₀ hη_pos, mul_inv_cancel_left₀ hη_pos.ne']
      exact (fiber_tsum_norm_le hη (hfib η) fun ξ ↦ by
        simp only [ξ.2, hη, ↓reduceIte]
        have hval : (∏ i, u i (ξ.1 i)) t = ∏ i, u i (ξ.1 i) t := by simp [Finset.prod_apply]
        rw [← hval, mul_comm]
        exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm _ t) hη_pos.le).2
    rwa [← mul_le_mul_iff_right₀ hη_pos, mul_inv_cancel_left₀ hη_pos.ne'] at hsup
  refine ⟨(memDotWienerST_def _ _).mpr h.1, ?_⟩
  rw [dotWienerSTNorm_def, absSummableProductSum_def]
  exact h.2

/-- Under `IsAbsSummableProduct k α u`, the nonzero-mode Fourier product lies in
$\dot{\mathbb{A}}^\alpha_{x,t}$. -/
theorem memDotWienerST_nonZeroFourierProd {k : ℕ} {α : ℝ} {u : Fin k → TimeCoeff}
    (hu : IsAbsSummableProduct k α u) : MemDotWienerST α (nonZeroFourierProd hu) :=
  (nonZeroFourierProd_mem_and_norm_le hu).1

/-- The $\dot{\mathbb{A}}^\alpha_{x,t}$ norm of `nonZeroFourierProd hu` is bounded by the
absolute Fourier summability sum. -/
theorem dotWienerSTNorm_nonZeroFourierProd_le {k : ℕ} {α : ℝ} {u : Fin k → TimeCoeff}
    (hu : IsAbsSummableProduct k α u) :
    dotWienerSTNorm α (nonZeroFourierProd hu) ≤ absSummableProductSum k α u :=
  (nonZeroFourierProd_mem_and_norm_le hu).2

/-- At every time `t ∈ [0, 1]`, `nonZeroFourierProd hu` lies in $\dot{H}^\alpha(\mathbb{T})$. -/
theorem memDotSobolev_nonZeroFourierProd {k : ℕ} {α : ℝ} {u : Fin k → TimeCoeff}
    (hu : IsAbsSummableProduct k α u) (t : TimeIcc) :
    MemDotSobolev α (fun η ↦ nonZeroFourierProd hu η t) :=
  memDotSobolev_of_memDotWiener
    (memDotWiener_eval_of_memDotWienerST (memDotWienerST_nonZeroFourierProd hu) t)

/-- Applying a uniformly bounded Christ cutoff sequence preserves `IsAbsSummableProduct`. -/
theorem isAbsSummableProduct_christCutoff {k : ℕ} {α : ℝ} {u : TimeCoeff}
    (hu : IsAbsSummableProduct k α (fun _ ↦ u))
    {m : ℕ → ℤ → ℂ} (hm : IsChristCutoffSeq m) (N : ℕ) :
    IsAbsSummableProduct k α (fun _ ↦ christCutoffTimeCoeff m N u) := by
  obtain ⟨_, ⟨M, hM⟩, _⟩ := (isChristCutoffSeq_def m).mp hm
  let M' : ℝ := max M 0
  rw [isAbsSummableProduct_def] at hu ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun ξ ↦ ?_)
    (hu.mul_left (M' ^ k))
  split_ifs
  · simp
  · have hprod_eq : (∏ i : Fin k, christCutoffTimeCoeff m N u (ξ i)) =
        ContinuousMap.const TimeIcc (∏ i : Fin k, m N (ξ i)) * ∏ i : Fin k, u (ξ i) := by
      ext t; simp [Finset.prod_apply, Finset.prod_mul_distrib]
    have hnorm_m : ‖∏ i : Fin k, m N (ξ i)‖ ≤ M' ^ k := by
      rw [norm_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun i _ ↦ (hM N (ξ i)).trans (le_max_left M 0)).trans_eq (by simp [M'])
    have hnorm := (hprod_eq ▸ norm_const_mul_continuousMap_le _ _).trans
      (mul_le_mul_of_nonneg_right hnorm_m (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_right hnorm (by positivity)).trans_eq (by ring)

/-- Under `IsAbsSummableProduct k α (fun _ ↦ u)`, Christ cutoff approximations converge to
`nonZeroFourierProd hu` in $\dot{\mathbb{A}}^\alpha_{x,t}$. -/
theorem tendsto_dotWienerSTNorm_christCutoff {k : ℕ} {α : ℝ} {u : TimeCoeff}
    (hu : IsAbsSummableProduct k α (fun _ ↦ u))
    {m : ℕ → ℤ → ℂ} (hm : IsChristCutoffSeq m) :
    Tendsto (fun N : ℕ ↦ dotWienerSTNorm α (fun η ↦
        nonZeroFourierProd (isAbsSummableProduct_christCutoff hu hm N) η -
        nonZeroFourierProd hu η))
      atTop (𝓝 0) := by
  obtain ⟨_, ⟨M, hM⟩, hlim⟩ := (isChristCutoffSeq_def m).mp hm
  let M' : ℝ := max M 0
  have hu' := (isAbsSummableProduct_def k α (fun _ ↦ u)).mp hu
  let W : (Fin k → ℤ) → ℝ := fun ξ ↦
    if (∑ i, ξ i) = 0 then 0 else ‖∏ i, u (ξ i)‖ * |((∑ i, ξ i : ℤ) : ℝ)| ^ α
  have hW0 : ∀ ξ, 0 ≤ W ξ := fun ξ ↦ by dsimp [W]; split_ifs <;> positivity
  let err : ℕ → (Fin k → ℤ) → ℝ := fun N ξ ↦ ‖(∏ i : Fin k, m N (ξ i)) - 1‖ * W ξ
  have herr_bound : ∀ N ξ, ‖err N ξ‖ ≤ (M' ^ k + 1) * W ξ := fun N ξ ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hW0 ξ))]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (hW0 ξ)
    rw [norm_prod, norm_one]
    have hp : (∏ i : Fin k, ‖m N (ξ i)‖) ≤ M' ^ k :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun i _ ↦ (hM N (ξ i)).trans (le_max_left M 0)).trans_eq (by simp [M'])
    linarith
  have herr_lim : ∀ ξ, Tendsto (fun N ↦ err N ξ) atTop (𝓝 0) := fun ξ ↦ by
    have hp := tendsto_finset_prod_one Finset.univ (fun i _ ↦ hlim (ξ i))
    simpa [err] using (hp.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm.mul_const (W ξ)
  have herr_tend : Tendsto (fun N ↦ ∑' ξ, err N ξ) atTop (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence (hu'.mul_left (M' ^ k + 1)) herr_lim
      (Eventually.of_forall herr_bound)
  have hW_fib := (sigma_fiber_summable hu').1
  have hle : ∀ N : ℕ, dotWienerSTNorm α (fun η ↦
      nonZeroFourierProd (isAbsSummableProduct_christCutoff hu hm N) η -
      nonZeroFourierProd hu η) ≤ ∑' ξ, err N ξ := fun N ↦ by
    have hN := isAbsSummableProduct_christCutoff hu hm N
    have herrN := Summable.of_norm_bounded (hu'.mul_left (M' ^ k + 1)) (herr_bound N)
    have herr_fib := (sigma_fiber_summable herrN).1
    rw [dotWienerSTNorm_def]
    exact (dot_fiber_summable_le (α := α)
      (c := fun η ↦ nonZeroFourierProd hN η - nonZeroFourierProd hu η)
      (fun ξ ↦ mul_nonneg (norm_nonneg _) (hW0 ξ)) herrN fun η hη ↦ by
      have hη_pos : (0 : ℝ) < |(η : ℝ)| ^ α :=
        Real.rpow_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hη)) α
      have hsup : ‖nonZeroFourierProd hN η - nonZeroFourierProd hu η‖ ≤
          (|(η : ℝ)| ^ α)⁻¹ * ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η}, err N ξ.1 := by
        refine (ContinuousMap.norm_le _ (mul_nonneg (by positivity)
          (tsum_nonneg fun ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η} ↦
            mul_nonneg (norm_nonneg _) (hW0 ξ.1)))).mpr fun t ↦ ?_
        change ‖nonZeroFourierProd hN η t - nonZeroFourierProd hu η t‖ ≤ _
        rw [nonZeroFourierProd_apply, nonZeroFourierProd_apply,
          nonZeroFourierProdCoeff_of_ne_zero _ _ hη t, nonZeroFourierProdCoeff_of_ne_zero _ _ hη t,
          ← mul_le_mul_iff_right₀ hη_pos, mul_inv_cancel_left₀ hη_pos.ne']
        have hsu := (fiber_tsum_norm_le hη (hW_fib η) (a := fun ξ ↦ ∏ i, u (ξ.1 i) t) fun ξ ↦ by
          simp only [ξ.2, hη, ↓reduceIte]
          have hval : (∏ i, u (ξ.1 i)) t = ∏ i, u (ξ.1 i) t := by simp [Finset.prod_apply]
          rw [← hval, mul_comm]
          exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm _ t) hη_pos.le).1
        have hN_fib := (sigma_fiber_summable ((isAbsSummableProduct_def _ _ _).mp hN)).1 η
        have hsN := (fiber_tsum_norm_le hη hN_fib
          (a := fun ξ ↦ ∏ i, christCutoffTimeCoeff m N u (ξ.1 i) t) fun ξ ↦ by
          simp only [ξ.2, hη, ↓reduceIte]
          have hval : (∏ i, christCutoffTimeCoeff m N u (ξ.1 i)) t =
              ∏ i, christCutoffTimeCoeff m N u (ξ.1 i) t := by simp [Finset.prod_apply]
          rw [← hval, mul_comm]
          exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm _ t) hη_pos.le).1
        rw [← hsN.tsum_sub hsu, show (fun ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η} ↦
            (∏ i, christCutoffTimeCoeff m N u (ξ.1 i) t) - ∏ i, u (ξ.1 i) t) =
            fun ξ ↦ ((∏ i, m N (ξ.1 i)) - 1) * (∏ i, u (ξ.1 i)) t from funext fun ξ ↦ by
              simp only [christCutoffTimeCoeff_apply, Finset.prod_mul_distrib,
                ContinuousMap.coe_prod, Finset.prod_apply]
              ring]
        exact (fiber_tsum_norm_le hη (herr_fib η) fun ξ ↦ by
          simp only [err, W, ξ.2, hη, ↓reduceIte, norm_mul]
          have := mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (∏ i, u (ξ.1 i)) t)
            (mul_nonneg hη_pos.le (norm_nonneg ((∏ i, m N (ξ.1 i)) - 1)))
          linarith).2
      rwa [← mul_le_mul_iff_right₀ hη_pos, mul_inv_cancel_left₀ hη_pos.ne'] at hsup).2
  exact squeeze_zero (fun _ ↦ dotWienerSTNorm_nonneg _ _) hle herr_tend

private theorem dx_dotWienerST_bound {α : ℝ} {v : TimeCoeff} (hv : MemDotWienerST α v) :
    MemDotWienerST (α - 1)
        (fun η ↦ ContinuousMap.const TimeIcc (2 * Real.pi * I * (η : ℂ)) * v η) ∧
    dotWienerSTNorm (α - 1)
        (fun η ↦ ContinuousMap.const TimeIcc (2 * Real.pi * I * (η : ℂ)) * v η) ≤
      (2 * Real.pi) * dotWienerSTNorm α v := by
  have hv' := (memDotWienerST_def α v).mp hv
  have hle : ∀ η : ℤ,
      (if η = 0 then (0 : ℝ) else |(η : ℝ)| ^ (α - 1) *
        ‖ContinuousMap.const TimeIcc (2 * Real.pi * I * (η : ℂ)) * v η‖) ≤
      (2 * Real.pi) * (if η = 0 then (0 : ℝ) else |(η : ℝ)| ^ α * ‖v η‖) := fun η ↦ by
    by_cases hη : η = 0
    · simp [hη]
    · simp only [hη, ↓reduceIte]
      have hη0 : (0 : ℝ) < |(η : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hη)
      have hmul : ‖ContinuousMap.const TimeIcc (2 * Real.pi * I * (η : ℂ)) * v η‖ ≤
          2 * Real.pi * |(η : ℝ)| * ‖v η‖ :=
        (norm_const_mul_continuousMap_le _ _).trans_eq (by simp [abs_of_pos Real.pi_pos])
      calc |(η : ℝ)| ^ (α - 1) *
              ‖ContinuousMap.const TimeIcc (2 * Real.pi * I * (η : ℂ)) * v η‖
          ≤ |(η : ℝ)| ^ (α - 1) * (2 * Real.pi * |(η : ℝ)| * ‖v η‖) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = (2 * Real.pi) * ((|(η : ℝ)| ^ (α - 1) * |(η : ℝ)| ^ (1 : ℝ)) * ‖v η‖) := by
            rw [Real.rpow_one]; ring
        _ = (2 * Real.pi) * (|(η : ℝ)| ^ α * ‖v η‖) := by
            rw [← Real.rpow_add hη0, sub_add_cancel]
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hle (hv'.mul_left _)
  refine ⟨(memDotWienerST_def _ _).mpr hsum, ?_⟩
  rw [dotWienerSTNorm_def, dotWienerSTNorm_def, ← tsum_mul_left]
  exact Summable.tsum_le_tsum hle hsum (hv'.mul_left _)

/-- Under `IsAbsSummableProduct k α (fun _ ↦ u)`, the spatial derivative of Christ cutoff
approximations converges in $\dot{\mathbb{A}}^{\alpha - 1}_{x,t}$. -/
theorem tendsto_dx_dotWienerSTNorm_christCutoff {k : ℕ} {α : ℝ} {u : TimeCoeff}
    (hu : IsAbsSummableProduct k α (fun _ ↦ u))
    {m : ℕ → ℤ → ℂ} (hm : IsChristCutoffSeq m) :
    Tendsto (fun N : ℕ ↦ dotWienerSTNorm (α - 1) (fun η ↦
        ContinuousMap.const TimeIcc (2 * Real.pi * I * (η : ℂ)) *
          (nonZeroFourierProd (isAbsSummableProduct_christCutoff hu hm N) η -
           nonZeroFourierProd hu η)))
      atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ dotWienerSTNorm_nonneg _ _)
    (fun N ↦ (dx_dotWienerST_bound (memDotWienerST_sub
      (memDotWienerST_nonZeroFourierProd (isAbsSummableProduct_christCutoff hu hm N))
      (memDotWienerST_nonZeroFourierProd hu))).2)
    (by simpa using (tendsto_dotWienerSTNorm_christCutoff hu hm).const_mul (2 * Real.pi))

/-- Under `IsAbsSummableProduct k α (fun _ ↦ u)`, the spatial derivative of Christ cutoff
approximations converges in $C_t^0 \dot{H}^{\alpha - 1}_x$. -/
theorem tendsto_dx_dotSobolevSup_christCutoff {k : ℕ} {α : ℝ} {u : TimeCoeff}
    (hu : IsAbsSummableProduct k α (fun _ ↦ u))
    {m : ℕ → ℤ → ℂ} (hm : IsChristCutoffSeq m) :
    Tendsto (fun N : ℕ ↦ ⨆ t : TimeIcc, dotSobolevNorm (α - 1) (fun η ↦
        (2 * Real.pi * I * (η : ℂ)) *
          (nonZeroFourierProd (isAbsSummableProduct_christCutoff hu hm N) η t -
           nonZeroFourierProd hu η t)))
      atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ Real.iSup_nonneg fun _ ↦ dotSobolevNorm_nonneg _ _) (fun N ↦ by
    have hdx := (dx_dotWienerST_bound (memDotWienerST_sub
      (memDotWienerST_nonZeroFourierProd (isAbsSummableProduct_christCutoff hu hm N))
      (memDotWienerST_nonZeroFourierProd hu))).1
    exact ciSup_le fun t ↦ (dotSobolevNorm_le_dotWienerNorm
      (memDotWiener_eval_of_memDotWienerST hdx t)).trans
      (dotWienerNorm_eval_le_dotWienerSTNorm hdx t))
    (tendsto_dx_dotWienerSTNorm_christCutoff hu hm)

/-- **Lemma:** Absolute Fourier summability of
$u^k$ with weight $|\xi_1 + \cdots + \xi_k|^{-s}$ implies $\mathbb{P}_{\neq 0}(u^k) \in
\dot{\mathbb{A}}^{-s}_{x,t} \hookrightarrow C_t^0 \dot{H}^{-s}_x$, and for every Christ Fourier
cutoff sequence $m_N$, $\mathbb{P}_{\neq 0}((P_N u)^k) \to \mathbb{P}_{\neq 0}(u^k)$ in
$\dot{\mathbb{A}}^{-s}_{x,t}$ and $\partial_x((P_N u)^k) \to \partial_x \mathbb{P}_{\neq 0}(u^k)$
in $C_t^0 \dot{H}^{-s-1}_x$. -/
theorem absolute_implies_christ_cutoff {k : ℕ} {s : ℝ} {u : TimeCoeff}
    (hu : IsAbsSummableProduct k (-s) (fun _ ↦ u)) :
    MemDotWienerST (-s) (nonZeroFourierProd hu) ∧
    dotWienerSTNorm (-s) (nonZeroFourierProd hu) ≤ absSummableProductSum k (-s) (fun _ ↦ u) ∧
    (∀ t : TimeIcc, MemDotSobolev (-s) (fun η ↦ nonZeroFourierProd hu η t)) ∧
    ∀ {m : ℕ → ℤ → ℂ} (hm : IsChristCutoffSeq m),
      Tendsto (fun N : ℕ ↦ dotWienerSTNorm (-s) (fun η ↦
          nonZeroFourierProd (isAbsSummableProduct_christCutoff hu hm N) η -
          nonZeroFourierProd hu η))
        atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ ⨆ t : TimeIcc, dotSobolevNorm (-s - 1) (fun η ↦
          (2 * Real.pi * I * (η : ℂ)) *
            (nonZeroFourierProd (isAbsSummableProduct_christCutoff hu hm N) η t -
             nonZeroFourierProd hu η t)))
        atTop (𝓝 0) :=
  ⟨memDotWienerST_nonZeroFourierProd hu, dotWienerSTNorm_nonZeroFourierProd_le hu,
    memDotSobolev_nonZeroFourierProd hu,
    fun hm ↦ ⟨tendsto_dotWienerSTNorm_christCutoff hu hm,
      tendsto_dx_dotSobolevSup_christCutoff hu hm⟩⟩

/-! ### 4. Classical Weak Solutions (`prop:singular-implies-classical`) -/

/-- The Fourier coefficients of `v.toLpTwo hs` match `v.toCircleSobolev.coeff`. -/
theorem realFourierCoeff_toLpTwo {s : ℝ} (hs : 0 ≤ s) (v : RealCircleSobolev s) (ξ : ℤ) :
    realFourierCoeff (v.toLpTwo hs : UnitCircle → ℝ) ξ = v.toCircleSobolev.coeff ξ := by
  let F : Lp ℂ 2 circleMeasure :=
    CircleSobolev.toLpₗᵢ (1 : ℝ) (CircleSobolev.inclusion hs v.toCircleSobolev)
  have hF_int : Integrable (F : UnitCircle → ℂ) circleMeasure :=
    memLp_one_iff_integrable.mp ((Lp.memLp F).mono_exponent (by norm_num))
  have hF_c : ∀ n : ℤ, fourierCoeff (F : UnitCircle → ℂ) n = v.toCircleSobolev.coeff n := fun n ↦ by
    rw [CircleSobolev.fourierCoeff_toLpₗᵢ, CircleSobolev.coeff_inclusion]
  have hae : (v.toLpTwo hs : UnitCircle → ℝ) =ᵐ[circleMeasure] fun x ↦ (F x).re := by
    rw [RealCircleSobolev.toLpTwo_def]; exact Complex.reCLM.coeFn_compLp F
  rw [realFourierCoeff_congr_ae hae ξ, realFourierCoeff_apply]
  have hre : (fun x : UnitCircle ↦ ((F x).re : ℂ)) =
      (fun x ↦ (1 / 2 : ℂ) * F x) + (fun x ↦ (1 / 2 : ℂ) * starRingEnd ℂ (F x)) := funext fun x ↦ by
    simp only [Pi.add_apply]
    have h := Complex.add_conj (F x); rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at h
    linear_combination (1 / 2 : ℂ) * h.symm
  have hconj_int : Integrable (fun x : UnitCircle ↦ starRingEnd ℂ (F x)) circleMeasure :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hF_int
  have hconj_c : fourierCoeff (fun x : UnitCircle ↦ starRingEnd ℂ (F x)) ξ =
      v.toCircleSobolev.coeff ξ := by
    simp only [fourierCoeff]
    rw [show (fun x : UnitCircle ↦ fourier (-ξ) x • starRingEnd ℂ (F x)) =
        fun x ↦ starRingEnd ℂ (fourier ξ x • F x) from funext fun x ↦ by simp [smul_eq_mul],
      integral_conj, show ∫ x : UnitCircle, fourier ξ x • F x ∂circleMeasure =
        fourierCoeff (F : UnitCircle → ℂ) (-ξ) by simp [fourierCoeff],
      hF_c (-ξ), v.hermitian ξ, starRingEnd_self_apply]
  rw [hre, fourierCoeff.add (hF_int.const_mul _) (hconj_int.const_mul _), Pi.add_apply,
    fourierCoeff.const_mul, fourierCoeff.const_mul, hF_c ξ, hconj_c]
  ring

/-- The Fourier coefficients of `v.toLpOne hs` match `v.toCircleSobolev.coeff`. -/
theorem realFourierCoeff_toLpOne {s : ℝ} (hs : 0 ≤ s) (v : RealCircleSobolev s) (ξ : ℤ) :
    realFourierCoeff (v.toLpOne hs : UnitCircle → ℝ) ξ = v.toCircleSobolev.coeff ξ := by
  have hae : (v.toLpOne hs : UnitCircle → ℝ) =ᵐ[circleMeasure] (v.toLpTwo hs : UnitCircle → ℝ) := by
    rw [RealCircleSobolev.toLpOne_def]
    exact ((Lp.memLp (v.toLpTwo hs)).mono_exponent (by norm_num)).coeFn_toLp
  rw [realFourierCoeff_congr_ae hae ξ, realFourierCoeff_toLpTwo hs v ξ]

/-- Parseval pairing identity between an integrable function `f ∈ L¹(𝕋)` and a smooth periodic
function `g`: $\langle \hat{f}, \hat{g} \rangle = \int_{\mathbb{T}} f(x) g(x)\,dx$. -/
theorem fourierPairing_eq_integral_of_integrable {f : UnitCircle → ℝ}
    (hf : Integrable f circleMeasure) (g : SmoothPeriodicFun) :
    fourierPairing (realFourierCoeff f) (realFourierCoeff g.eval) =
      ∫ x : UnitCircle, f x * g.eval x ∂circleMeasure := by
  have hg_norm : Summable fun ξ : ℤ ↦ ‖realFourierCoeff g.eval ξ‖ := by
    have h := (memWiener_def 0 (realFourierCoeff g.eval)).mp (g.memWiener 0)
    simpa [Real.rpow_zero] using h
  let G : C(UnitCircle, ℂ) :=
    ⟨fun x ↦ (g.eval x : ℂ), Complex.continuous_ofReal.comp g.continuous_eval⟩
  have hGc : fourierCoeff G = realFourierCoeff g.eval :=
    funext fun ξ ↦ (realFourierCoeff_apply g.eval ξ).symm
  have hpt : ∀ x : UnitCircle, ((f x * g.eval x : ℝ) : ℂ) =
      ∑' ξ : ℤ, (fourier (-ξ) x • (f x : ℂ)) * starRingEnd ℂ (realFourierCoeff g.eval ξ) :=
    fun x ↦ by
    have hgx : (g.eval x : ℂ) = ∑' ξ : ℤ, realFourierCoeff g.eval ξ * fourier ξ x := by
      have h := (has_pointwise_sum_fourier_series_of_summable (hGc ▸ hg_norm.of_norm) x).tsum_eq
      rw [hGc] at h; simpa [G, smul_eq_mul] using h.symm
    have hhs : HasSum (fun ξ : ℤ ↦ realFourierCoeff g.eval ξ * fourier ξ x) (g.eval x : ℂ) := by
      rw [hgx]; exact (Summable.of_norm (by simpa [norm_mul, fourier_apply] using hg_norm)).hasSum
    have hc := (Complex.conjCLE.toContinuousLinearMap.hasSum hhs).tsum_eq
    rw [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.conj_ofReal] at hc
    have hgx_conj : (g.eval x : ℂ) =
        ∑' ξ : ℤ, starRingEnd ℂ (realFourierCoeff g.eval ξ) * fourier (-ξ) x :=
      hc.symm.trans (tsum_congr fun ξ ↦ by simp)
    have hs := Summable.of_norm (f := fun ξ ↦
      starRingEnd ℂ (realFourierCoeff g.eval ξ) * fourier (-ξ) x)
      (by simpa [norm_mul, fourier_apply] using hg_norm)
    rw [Complex.ofReal_mul, hgx_conj, ← hs.tsum_mul_left]
    exact tsum_congr fun ξ ↦ by rw [smul_eq_mul]; ring
  have hint : ∀ ξ : ℤ, Integrable (fun x : UnitCircle ↦
      (fourier (-ξ) x • (f x : ℂ)) * starRingEnd ℂ (realFourierCoeff g.eval ξ)) circleMeasure :=
    fun ξ ↦ ((Complex.ofRealCLM.integrable_comp hf).fourier_smul (-ξ)).mul_const _
  have hdom : Summable fun ξ : ℤ ↦ ∫ x : UnitCircle,
      ‖(fourier (-ξ) x • (f x : ℂ)) * starRingEnd ℂ (realFourierCoeff g.eval ξ)‖
      ∂circleMeasure := by
    rw [show (fun ξ : ℤ ↦ ∫ x : UnitCircle,
        ‖(fourier (-ξ) x • (f x : ℂ)) * starRingEnd ℂ (realFourierCoeff g.eval ξ)‖ ∂circleMeasure) =
        fun ξ ↦ (∫ x : UnitCircle, |f x| ∂circleMeasure) * ‖realFourierCoeff g.eval ξ‖ from
      funext fun ξ ↦ by
        rw [← integral_mul_const]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [smul_eq_mul, fourier_apply])]
    exact hg_norm.mul_left _
  have hcomplex : ((∫ x : UnitCircle, f x * g.eval x ∂circleMeasure : ℝ) : ℂ) =
      ∑' ξ : ℤ, realFourierCoeff f ξ * starRingEnd ℂ (realFourierCoeff g.eval ξ) := by
    calc ((∫ x : UnitCircle, f x * g.eval x ∂circleMeasure : ℝ) : ℂ)
        = ∫ x : UnitCircle, ((f x * g.eval x : ℝ) : ℂ) ∂circleMeasure := _root_.integral_ofReal.symm
      _ = ∑' ξ : ℤ, ∫ x : UnitCircle,
            (fourier (-ξ) x • (f x : ℂ)) * starRingEnd ℂ (realFourierCoeff g.eval ξ)
            ∂circleMeasure := by
          simp_rw [hpt]; exact (integral_tsum_of_summable_integral_norm hint hdom).symm
      _ = ∑' ξ : ℤ, realFourierCoeff f ξ * starRingEnd ℂ (realFourierCoeff g.eval ξ) :=
          tsum_congr fun ξ ↦ by rw [integral_mul_const, realFourierCoeff_apply f ξ, fourierCoeff]
  rw [fourierPairing_def, ← hcomplex, Complex.ofReal_re]

private theorem abs_pow_sub_pow_le {k : ℕ} (a b : ℝ) :
    |a ^ k - b ^ k| ≤ (k : ℝ) * (|a| ^ (k - 1) + |b| ^ (k - 1)) * |a - b| := by
  have hgeom : (a - b) * ∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i) = a ^ k - b ^ k := by
    rw [mul_comm]; exact geom_sum₂_mul a b k
  rw [← hgeom, abs_mul]
  have hsum_le : |∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i)| ≤
      (k : ℝ) * (|a| ^ (k - 1) + |b| ^ (k - 1)) := by
    calc |∑ i ∈ Finset.range k, a ^ i * b ^ (k - 1 - i)|
        ≤ ∑ i ∈ Finset.range k, |a ^ i * b ^ (k - 1 - i)| :=
          Finset.abs_sum_le_sum_abs (fun i ↦ a ^ i * b ^ (k - 1 - i)) (Finset.range k)
      _ = ∑ i ∈ Finset.range k, |a| ^ i * |b| ^ (k - 1 - i) := by simp_rw [abs_mul, abs_pow]
      _ ≤ ∑ _i ∈ Finset.range k, (|a| ^ (k - 1) + |b| ^ (k - 1)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          let m := max |a| |b|
          have hm : |a| ^ i * |b| ^ (k - 1 - i) ≤ m ^ (k - 1) := by
            calc |a| ^ i * |b| ^ (k - 1 - i)
                ≤ m ^ i * m ^ (k - 1 - i) := mul_le_mul
                  (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _)
                  (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _) (by positivity)
                  (by positivity)
              _ = m ^ (i + (k - 1 - i)) := (pow_add _ _ _).symm
              _ = m ^ (k - 1) := by rw [Nat.add_sub_of_le (by rw [Finset.mem_range] at hi; omega)]
          refine hm.trans ?_
          rcases le_total |a| |b| with h | h <;> simp only [m, max_eq_right, max_eq_left, h] <;>
            linarith [pow_nonneg (abs_nonneg a) (k - 1), pow_nonneg (abs_nonneg b) (k - 1)]
      _ = (k : ℝ) * (|a| ^ (k - 1) + |b| ^ (k - 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)).trans_eq (by ring)

private theorem integrable_pow_of_lp {k : ℕ} [Fact (1 ≤ (k : ℝ≥0∞))]
    (f : Lp ℝ (k : ℝ≥0∞) circleMeasure) :
    Integrable (fun x : UnitCircle ↦ (f : UnitCircle → ℝ) x ^ k) circleMeasure := by
  have hk_pos : 0 < k := by
    have h1 : (1 : ℝ≥0∞) ≤ (k : ℝ≥0∞) := Fact.out
    exact_mod_cast (lt_of_lt_of_le zero_lt_one h1)
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk_pos.ne'
  refine ⟨(Lp.aestronglyMeasurable f).pow k, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (∫⁻ x : UnitCircle, ‖(f : UnitCircle → ℝ) x ^ k‖ₑ ∂circleMeasure) =
      (eLpNorm (f : UnitCircle → ℝ) (k : ℝ≥0∞) circleMeasure) ^ k := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hk0 (ENNReal.natCast_ne_top k)
      (Lp.aestronglyMeasurable f), ENNReal.toReal_natCast, one_div, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, inv_mul_cancel₀ (by exact_mod_cast hk_pos.ne' : (k : ℝ) ≠ 0),
      ENNReal.rpow_one]
    exact lintegral_congr fun x ↦ by rw [eNorm_pow, ENNReal.rpow_natCast]
  rw [heq]
  exact ENNReal.pow_lt_top (Lp.eLpNorm_lt_top f)

private theorem lintegral_pow_pred_mul_le {k : ℕ} (hk : 2 ≤ k)
    (f h : Lp ℝ (k : ℝ≥0∞) circleMeasure) :
    Integrable (fun x : UnitCircle ↦
      |(f : UnitCircle → ℝ) x| ^ (k - 1) * |(h : UnitCircle → ℝ) x|) circleMeasure ∧
    ∫ x : UnitCircle, |(f : UnitCircle → ℝ) x| ^ (k - 1) * |(h : UnitCircle → ℝ) x|
      ∂circleMeasure ≤ ‖f‖ ^ (k - 1) * ‖h‖ := by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hktop : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  let p : ℝ := (k : ℝ); let q : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  have hpq : Real.HolderConjugate q p := (Real.holderConjugate_iff.mpr ⟨hk_gt1, by
    dsimp [p, q]; field_simp [show (k : ℝ) - 1 ≠ 0 by linarith, show (k : ℝ) ≠ 0 by linarith]
    ring⟩).symm
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq circleMeasure hpq
    ((Lp.aestronglyMeasurable f).eNorm.pow_const (k - 1)) (Lp.aestronglyMeasurable h).eNorm
  have hleft : (∫⁻ x : UnitCircle, (‖(f : UnitCircle → ℝ) x‖ₑ ^ (k - 1)) ^ q ∂circleMeasure) ^
      (1 / q) = (eLpNorm (f : UnitCircle → ℝ) (k : ℝ≥0∞) circleMeasure) ^ (k - 1) := by
    have hkq : ((k - 1 : ℕ) : ℝ) * q = p := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; dsimp [p, q]
      field_simp [show (k : ℝ) - 1 ≠ 0 by linarith]
    have h1q : 1 / q = (1 / p) * ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; dsimp [p, q]
      field_simp [show (k : ℝ) - 1 ≠ 0 by linarith, show (k : ℝ) ≠ 0 by linarith]
    simp_rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, hkq]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hk0 hktop (Lp.aestronglyMeasurable f),
      ENNReal.toReal_natCast, h1q, ENNReal.rpow_mul, ENNReal.rpow_natCast]
  have hright : (∫⁻ x : UnitCircle, ‖(h : UnitCircle → ℝ) x‖ₑ ^ p ∂circleMeasure) ^ (1 / p) =
      eLpNorm (h : UnitCircle → ℝ) (k : ℝ≥0∞) circleMeasure := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hk0 hktop (Lp.aestronglyMeasurable h),
      ENNReal.toReal_natCast]
  rw [hleft, hright] at hholder
  have hfin : (∫⁻ x : UnitCircle,
      ‖|(f : UnitCircle → ℝ) x| ^ (k - 1) * |(h : UnitCircle → ℝ) x|‖ₑ ∂circleMeasure) ≤
      (eLpNorm (f : UnitCircle → ℝ) (k : ℝ≥0∞) circleMeasure) ^ (k - 1) *
        eLpNorm (h : UnitCircle → ℝ) (k : ℝ≥0∞) circleMeasure :=
    (le_of_eq (lintegral_congr fun x ↦ by
      simp [Pi.mul_apply, eNorm_mul, eNorm_pow, Real.eNorm_eq_ofReal_abs])).trans hholder
  have hrhs_top : (eLpNorm (f : UnitCircle → ℝ) (k : ℝ≥0∞) circleMeasure) ^ (k - 1) *
      eLpNorm (h : UnitCircle → ℝ) (k : ℝ≥0∞) circleMeasure ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top f)) (Lp.eLpNorm_ne_top h)
  have hint : Integrable (fun x : UnitCircle ↦
      |(f : UnitCircle → ℝ) x| ^ (k - 1) * |(h : UnitCircle → ℝ) x|) circleMeasure :=
    ⟨(((Lp.aestronglyMeasurable f).norm.pow (k - 1)).mul (Lp.aestronglyMeasurable h).norm).congr
      (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs]),
      by
        rw [hasFiniteIntegral_iff_eNorm]
        exact lt_of_le_of_lt hfin (lt_top_iff_ne_top.mpr hrhs_top)⟩
  refine ⟨hint, ?_⟩
  have htoReal : (∫⁻ x : UnitCircle,
      ‖|(f : UnitCircle → ℝ) x| ^ (k - 1) * |(h : UnitCircle → ℝ) x|‖ₑ ∂circleMeasure).toReal =
      ∫ x : UnitCircle, |(f : UnitCircle → ℝ) x| ^ (k - 1) * |(h : UnitCircle → ℝ) x|
        ∂circleMeasure := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hint,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (abs_nonneg _))])
  rw [← htoReal]
  exact (ENNReal.toReal_mono hrhs_top hfin).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ← Lp.norm_def, ← Lp.norm_def])

private theorem integral_abs_pow_sub_pow_le {k : ℕ} (hk : 2 ≤ k) [Fact (1 ≤ (k : ℝ≥0∞))]
    (f g : Lp ℝ (k : ℝ≥0∞) circleMeasure) :
    ∫ x : UnitCircle, |(f : UnitCircle → ℝ) x ^ k - (g : UnitCircle → ℝ) x ^ k| ∂circleMeasure ≤
      (k : ℝ) * (‖f‖ ^ (k - 1) + ‖g‖ ^ (k - 1)) * ‖f - g‖ := by
  obtain ⟨hint_f, h1⟩ := lintegral_pow_pred_mul_le hk f (f - g)
  obtain ⟨hint_g, h2⟩ := lintegral_pow_pred_mul_le hk g (f - g)
  have hint_lhs : Integrable (fun x : UnitCircle ↦
      |(f : UnitCircle → ℝ) x ^ k - (g : UnitCircle → ℝ) x ^ k|) circleMeasure :=
    ((integrable_pow_of_lp f).sub (integrable_pow_of_lp g)).norm.congr
      (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
  have hae : (fun x : UnitCircle ↦ |(f : UnitCircle → ℝ) x ^ k - (g : UnitCircle → ℝ) x ^ k|)
      ≤ᵐ[circleMeasure] fun x ↦ (k : ℝ) * (|(f : UnitCircle → ℝ) x| ^ (k - 1) *
        |((f - g : Lp ℝ (k : ℝ≥0∞) circleMeasure) : UnitCircle → ℝ) x| +
      |(g : UnitCircle → ℝ) x| ^ (k - 1) *
        |((f - g : Lp ℝ (k : ℝ≥0∞) circleMeasure) : UnitCircle → ℝ) x|) := by
    filter_upwards [Lp.coeFn_sub f g] with x hx
    rw [hx, Pi.sub_apply]
    linarith [abs_pow_sub_pow_le (k := k) ((f : UnitCircle → ℝ) x) ((g : UnitCircle → ℝ) x)]
  calc ∫ x : UnitCircle, |(f : UnitCircle → ℝ) x ^ k - (g : UnitCircle → ℝ) x ^ k| ∂circleMeasure
      ≤ ∫ x : UnitCircle, (k : ℝ) * (|(f : UnitCircle → ℝ) x| ^ (k - 1) *
          |((f - g : Lp ℝ (k : ℝ≥0∞) circleMeasure) : UnitCircle → ℝ) x| +
        |(g : UnitCircle → ℝ) x| ^ (k - 1) *
          |((f - g : Lp ℝ (k : ℝ≥0∞) circleMeasure) : UnitCircle → ℝ) x|) ∂circleMeasure :=
        integral_mono_ae hint_lhs ((hint_f.add hint_g).const_mul (k : ℝ)) hae
    _ = (k : ℝ) * ((∫ x, |(f : UnitCircle → ℝ) x| ^ (k - 1) *
          |((f - g : Lp ℝ (k : ℝ≥0∞) circleMeasure) : UnitCircle → ℝ) x| ∂circleMeasure) +
        (∫ x, |(g : UnitCircle → ℝ) x| ^ (k - 1) *
          |((f - g : Lp ℝ (k : ℝ≥0∞) circleMeasure) : UnitCircle → ℝ) x| ∂circleMeasure)) := by
        rw [integral_const_mul, integral_add hint_f hint_g]
    _ ≤ (k : ℝ) * (‖f‖ ^ (k - 1) * ‖f - g‖ + ‖g‖ ^ (k - 1) * ‖f - g‖) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Nat.cast_nonneg k)
    _ = (k : ℝ) * (‖f‖ ^ (k - 1) + ‖g‖ ^ (k - 1)) * ‖f - g‖ := by ring

private theorem realFourierCoeff_lpProj_pow (k : ℕ) (Λ : ℝ) (f : UnitCircle → ℝ) (η : ℤ) :
    realFourierCoeff (fun x ↦ lpProj Λ f x ^ k) η =
      ∑' ξ : {ξ : Fin k → ℤ // ∑ i, ξ i = η},
        ∏ i : Fin k, (lpCutoffMult Λ (ξ.1 i) : ℂ) * realFourierCoeff f (ξ.1 i) := by
  let B : Finset (Fin k → ℤ) := Fintype.piFinset fun _ : Fin k ↦ lpCutoffSupport Λ
  have hpow : (fun x : UnitCircle ↦ ((lpProj Λ f x ^ k : ℝ) : ℂ)) =
      ∑ ξ ∈ B, fun x : UnitCircle ↦
        (∏ i : Fin k, (lpCutoffMult Λ (ξ i) : ℂ) * realFourierCoeff f (ξ i)) *
          fourier (∑ i : Fin k, ξ i) x := funext fun x ↦ by
    rw [Complex.ofReal_pow, ofReal_lpProj Λ f x, Finset.sum_pow', Finset.sum_apply]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [Finset.prod_mul_distrib]; congr 1
    have hchar : ∀ (s : Finset (Fin k)), ∏ i ∈ s, fourier (ξ i) x = fourier (∑ i ∈ s, ξ i) x := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, fourier_add]
    exact hchar Finset.univ
  rw [realFourierCoeff_apply, hpow, fourierCoeff.sum]
  · simp only [Finset.sum_apply, fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply,
      mul_ite, mul_one, mul_zero]
    rw [tsum_eq_sum (s := B.subtype (fun ξ : Fin k → ℤ ↦ ∑ i, ξ i = η))]
    · simp_rw [eq_comm (a := η)]
      rw [← Finset.sum_filter (s := B) (p := fun ξ : Fin k → ℤ ↦ ∑ i, ξ i = η)
        (f := fun ξ ↦ ∏ i : Fin k, (lpCutoffMult Λ (ξ i) : ℂ) * realFourierCoeff f (ξ i))]
      symm
      refine Finset.sum_bij (fun ξ _ ↦ ξ.1)
        (fun ξ hξ ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hξ, ξ.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun ξ hξ ↦ ⟨⟨ξ, (Finset.mem_filter.mp hξ).2⟩,
          Finset.mem_subtype.mpr (Finset.mem_filter.mp hξ).1, rfl⟩)
        (fun _ _ ↦ rfl)
    · intro ξ hξ
      rw [Finset.mem_subtype, Fintype.mem_piFinset] at hξ; push Not at hξ
      obtain ⟨i, hi⟩ := hξ
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp [lpCutoffMult_eq_zero_of_notMem_support hi])
  · exact fun ξ _ ↦ (continuous_const.mul
      (fourier (∑ i, ξ i)).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- **Key identification in `prop:singular-implies-classical`:** Under `IsAbsSummableProduct` and
a continuous $L^k$ representative `uLk` of `u`, the nonzero-mode Fourier product coincides with
the Fourier coefficients of `(uLk t)^k` for every nonzero frequency $\eta \neq 0$ and every
$t \in [0, 1]$. -/
theorem nonZeroFourierProdCoeff_eq_realFourierCoeff_pow
    {k : ℕ} (hk : 2 ≤ k) [Fact (1 ≤ (k : ℝ≥0∞))]
    {s s' : ℝ} (hs : 0 ≤ s)
    {u : C(TimeIcc, RealCircleSobolev s)}
    (uLk : C(TimeIcc, Lp ℝ (k : ℝ≥0∞) circleMeasure))
    (huLk : ∀ t : TimeIcc,
      (uLk t : UnitCircle → ℝ) =ᵐ[circleMeasure] (u t).toLpTwo hs)
    (hsum : IsAbsSummableProduct k s' (fun _ ↦ sobolevFourierCoeff u))
    {η : ℤ} (hη : η ≠ 0) (t : TimeIcc) :
    nonZeroFourierProdCoeff k (fun _ ↦ sobolevFourierCoeff u) η t =
      realFourierCoeff (fun x ↦ ((uLk t : UnitCircle → ℝ) x) ^ k) η := by
  let m : ℕ → ℤ → ℂ := fun N ξ ↦ (lpCutoffMult (N : ℝ) ξ : ℂ)
  have hm : IsChristCutoffSeq m := isChristCutoffSeq_lpCutoffMult
  have hseq_eq : ∀ N : ℕ,
      realFourierCoeff (fun x ↦ lpProj (N : ℝ) (uLk t : UnitCircle → ℝ) x ^ k) η =
      nonZeroFourierProd (isAbsSummableProduct_christCutoff hsum hm N) η t := fun N ↦ by
    rw [realFourierCoeff_lpProj_pow, nonZeroFourierProd_apply,
      nonZeroFourierProdCoeff_of_ne_zero _ _ hη t]
    exact tsum_congr fun ξ ↦ Finset.prod_congr rfl fun i _ ↦ by
      rw [christCutoffTimeCoeff_apply, realFourierCoeff_congr_ae (huLk t),
        realFourierCoeff_toLpTwo hs (u t), sobolevFourierCoeff_apply]
  have htend_f : Tendsto (fun N : ℕ ↦
      realFourierCoeff (fun x ↦ lpProj (N : ℝ) (uLk t : UnitCircle → ℝ) x ^ k) η)
      atTop (𝓝 (nonZeroFourierProdCoeff k (fun _ ↦ sobolevFourierCoeff u) η t)) := by
    simp_rw [hseq_eq]; rw [tendsto_iff_norm_sub_tendsto_zero]
    have hη_pos : (0 : ℝ) < |(η : ℝ)| ^ s' :=
      Real.rpow_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hη)) s'
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by simpa using (tendsto_dotWienerSTNorm_christCutoff hsum hm).const_mul (|(η : ℝ)| ^ s')⁻¹)
    have hN := isAbsSummableProduct_christCutoff hsum hm N
    have hdiff := (memDotWienerST_def s' _).mp
      (memDotWienerST_sub (memDotWienerST_nonZeroFourierProd hN)
        (memDotWienerST_nonZeroFourierProd hsum))
    have hterm := hdiff.le_tsum η fun _ _ ↦ by split_ifs <;> positivity
    simp only [hη, ↓reduceIte] at hterm
    have hpt : ‖nonZeroFourierProd hN η t -
        nonZeroFourierProdCoeff k (fun _ ↦ sobolevFourierCoeff u) η t‖ ≤
        ‖nonZeroFourierProd hN η - nonZeroFourierProd hsum η‖ := by
      rw [← nonZeroFourierProd_apply hsum η t]
      exact ContinuousMap.norm_coe_le_norm (nonZeroFourierProd hN η - nonZeroFourierProd hsum η) t
    rw [← mul_le_mul_iff_right₀ hη_pos, mul_inv_cancel_left₀ hη_pos.ne', dotWienerSTNorm_def]
    exact (mul_le_mul_of_nonneg_left hpt hη_pos.le).trans hterm
  have htend_lp : Tendsto (fun N : ℕ ↦
      realFourierCoeff (fun x ↦ lpProj (N : ℝ) (uLk t : UnitCircle → ℝ) x ^ k) η)
      atTop (𝓝 (realFourierCoeff (fun x ↦ ((uLk t : UnitCircle → ℝ) x) ^ k) η)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdiff_tend : Tendsto (fun N : ℕ ↦ ‖lpProjLp (N : ℝ) (k : ℝ≥0∞) (uLk t) - uLk t‖)
        atTop (𝓝 0) := by
      simpa [tendsto_iff_norm_sub_tendsto_zero] using
        lpProj_lp_tendsto (ENNReal.natCast_ne_top k) (uLk t)
    let C : ℝ := (k : ℝ) * ((lpKernelBound * ‖uLk t‖) ^ (k - 1) + ‖uLk t‖ ^ (k - 1))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hdiff_tend.const_mul C)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hpow_ae : (fun x : UnitCircle ↦ lpProj (N : ℝ) (uLk t : UnitCircle → ℝ) x ^ k)
        =ᵐ[circleMeasure]
        fun x ↦ (lpProjLp (N : ℝ) (k : ℝ≥0∞) (uLk t) : UnitCircle → ℝ) x ^ k := by
      filter_upwards [lpProjLp_coeFn (N : ℝ) (k : ℝ≥0∞) (uLk t)] with x hx; rw [hx]
    have hsub : realFourierCoeff (fun x ↦ lpProj (N : ℝ) (uLk t : UnitCircle → ℝ) x ^ k) η -
        realFourierCoeff (fun x ↦ ((uLk t : UnitCircle → ℝ) x) ^ k) η =
        realFourierCoeff (fun x ↦
          (lpProjLp (N : ℝ) (k : ℝ≥0∞) (uLk t) : UnitCircle → ℝ) x ^ k -
            ((uLk t : UnitCircle → ℝ) x) ^ k) η := by
      rw [realFourierCoeff_congr_ae hpow_ae η,
        show (fun x : UnitCircle ↦
          (lpProjLp (N : ℝ) (k : ℝ≥0∞) (uLk t) : UnitCircle → ℝ) x ^ k -
            ((uLk t : UnitCircle → ℝ) x) ^ k) =
          fun x ↦ (lpProjLp (N : ℝ) (k : ℝ≥0∞) (uLk t) : UnitCircle → ℝ) x ^ k +
            (-1 : ℝ) * ((uLk t : UnitCircle → ℝ) x) ^ k from funext fun _ ↦ by ring,
        realFourierCoeff_add (integrable_pow_of_lp _) ((integrable_pow_of_lp _).const_mul (-1)) η,
        realFourierCoeff_smul]
      simp [sub_eq_add_neg]
    rw [hsub]
    calc ‖realFourierCoeff _ η‖
        ≤ ∫ x, |(lpProjLp (N : ℝ) (k : ℝ≥0∞) (uLk t) : UnitCircle → ℝ) x ^ k -
            ((uLk t : UnitCircle → ℝ) x) ^ k| ∂circleMeasure := norm_realFourierCoeff_le _ η
      _ ≤ (k : ℝ) * (‖lpProjLp (N : ℝ) (k : ℝ≥0∞) (uLk t)‖ ^ (k - 1) + ‖uLk t‖ ^ (k - 1)) *
            ‖lpProjLp (N : ℝ) (k : ℝ≥0∞) (uLk t) - uLk t‖ := integral_abs_pow_sub_pow_le hk _ _
      _ ≤ C * ‖lpProjLp (N : ℝ) (k : ℝ≥0∞) (uLk t) - uLk t‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by gcongr; exact lpProjLp_norm_le hNpos (uLk t))
              (Nat.cast_nonneg k)) (norm_nonneg _)
  exact tendsto_nhds_unique htend_f htend_lp

private def testFunDtSlice (φ : SmoothPeriodicTimeTestFun 1) (t : ℝ) : SmoothPeriodicFun where
  liftFun x := deriv (fun s ↦ φ.liftFun s x) t
  smooth := by
    rw [show (fun x : ℝ ↦ deriv (fun s ↦ φ.liftFun s x) t) =
        fun x ↦ fderiv ℝ (Function.uncurry φ.liftFun) (t, x) (1, 0) from funext fun x ↦ by
      have hp : HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : ℝ)) t := by
        simpa using
          ((hasDerivAt_id t).hasFDerivAt.prodMk (hasDerivAt_const t x).hasFDerivAt).hasDerivAt
      simpa [Function.comp_def] using
        ((φ.smooth.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t hp).deriv]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      ((φ.smooth.fderiv_right (by simp)).comp (contDiff_const.prodMk contDiff_id))
  periodic x := by
    dsimp only; rw [show (fun s ↦ φ.liftFun s (x + 1)) = fun s ↦ φ.liftFun s x from
      funext fun s ↦ φ.periodic_x s x]

private theorem testFunDtSlice_eval (φ : SmoothPeriodicTimeTestFun 1) (t : ℝ) :
    (testFunDtSlice φ t).eval = φ.dt t := by
  ext x; induction x using QuotientAddGroup.induction_on with
  | H r => rw [(testFunDtSlice φ t).eval_coe r, φ.dt_coe t r]; rfl

private theorem testFun_dx_eq_slice_derivN (φ : SmoothPeriodicTimeTestFun 1) (n : ℕ) (t : ℝ) :
    φ.dx n t = (((testFunToSmoothSpacetime φ).slice t).derivN n).eval := by
  ext x; induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [φ.dx_coe n t r, SmoothPeriodicFun.derivN_eval_coe]
    have hlift : ((testFunToSmoothSpacetime φ).slice t).liftFun = φ.liftFun t := funext fun y ↦ by
      rw [← SmoothPeriodicFun.eval_coe, SmoothSpacetimeFun.slice_eval,
        testFunToSmoothSpacetime_eval, φ.eval_coe]
    rw [hlift]

/-- **Proposition (`\label{prop:singular-implies-classical}`, general $L^k$ representative form):**
If a weak singular solution `u ∈ C([0, 1], RealCircleSobolev s)` (`s ≥ 0`) admits a continuous
representative `uLk ∈ C([0, 1], L^k(𝕋))` (`k ≥ 2`) matching `u.toLpTwo` almost everywhere, then
`uLk` is a classical distributional weak solution of periodic $k$-gKdV with initial datum
`u₀.toLpOne hs`. -/
theorem weakSingularGKdVSol_implies_classical_of_mem_Lp
    {k : ℕ} (hk : 2 ≤ k) [Fact (1 ≤ (k : ℝ≥0∞))]
    {σ s : ℝ} (hs : 0 ≤ s)
    {u₀ : RealCircleSobolev s} {u : C(TimeIcc, RealCircleSobolev s)}
    (uLk : C(TimeIcc, Lp ℝ (k : ℝ≥0∞) circleMeasure))
    (huLk : ∀ t : TimeIcc,
      (uLk t : UnitCircle → ℝ) =ᵐ[circleMeasure] (u t).toLpTwo hs)
    (hu : IsWeakSingularGKdVSol k σ s u₀ u) :
    IsClassicalGKdVWeakSol k σ 1 (u₀.toLpOne hs) uLk := by
  obtain ⟨s', hsum, hweak⟩ := (isWeakSingularGKdVSol_def k σ s u₀ u).mp hu
  rw [isClassicalGKdVWeakSol_def]
  intro φ
  have hrhs : fourierPairing (fun ξ ↦ u₀.toCircleSobolev.coeff ξ)
      (realFourierCoeff (φ.eval 0)) =
      ∫ x : UnitCircle, (u₀.toLpOne hs : UnitCircle → ℝ) x * φ.eval 0 x ∂circleMeasure := by
    rw [show (fun ξ ↦ u₀.toCircleSobolev.coeff ξ) =
            realFourierCoeff (u₀.toLpOne hs : UnitCircle → ℝ)
        from funext fun ξ ↦ (realFourierCoeff_toLpOne hs u₀ ξ).symm,
      ← testFunToSmoothSpacetime_eval φ 0, ← SmoothSpacetimeFun.slice_eval,
      fourierPairing_eq_integral_of_integrable (L1.integrable_coeFn (u₀.toLpOne hs))]
  have hlhs : (∫ t in (0 : ℝ)..1,
      if ht : t ∈ Set.Icc (0 : ℝ) 1 then
        fourierPairing (fun ξ ↦ (u ⟨t, ht⟩).toCircleSobolev.coeff ξ)
          (realFourierCoeff (φ.dt t)) +
        dotFourierPairing (fun ξ ↦ (u ⟨t, ht⟩).toCircleSobolev.coeff ξ)
          (realFourierCoeff (φ.dx 3 t)) +
        σ * dotFourierPairing
          (fun η ↦ nonZeroFourierProdCoeff k (fun _ ↦ sobolevFourierCoeff u) η ⟨t, ht⟩)
          (realFourierCoeff (φ.dx 1 t))
      else 0) =
      ∫ t in (0 : ℝ)..1, ∫ x : UnitCircle,
        (if ht : t ∈ Set.Icc (0 : ℝ) 1 then (uLk ⟨t, ht⟩ : UnitCircle → ℝ) x else 0) * φ.dt t x +
        (if ht : t ∈ Set.Icc (0 : ℝ) 1 then (uLk ⟨t, ht⟩ : UnitCircle → ℝ) x else 0) *
          φ.dx 3 t x +
        σ * ((if ht : t ∈ Set.Icc (0 : ℝ) 1 then (uLk ⟨t, ht⟩ : UnitCircle → ℝ) x else 0) ^ k) *
          φ.dx 1 t x ∂circleMeasure := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht; simp only [ht, ↓reduceDIte]
    let τ : TimeIcc := ⟨t, ht⟩
    have huLk_int : Integrable (uLk τ : UnitCircle → ℝ) circleMeasure :=
      memLp_one_iff_integrable.mp ((Lp.memLp (uLk τ)).mono_exponent (Fact.out : 1 ≤ (k : ℝ≥0∞)))
    have hpow_int := integrable_pow_of_lp (uLk τ)
    have hcu : (fun ξ ↦ (u τ).toCircleSobolev.coeff ξ) =
        realFourierCoeff (uLk τ : UnitCircle → ℝ) := funext fun ξ ↦ by
      rw [realFourierCoeff_congr_ae (huLk τ) ξ, realFourierCoeff_toLpTwo hs (u τ) ξ]
    have hdot_eq : ∀ (a : ℤ → ℂ) (n : ℕ),
        dotFourierPairing a (realFourierCoeff (φ.dx (n + 1) t)) =
        fourierPairing a (realFourierCoeff (φ.dx (n + 1) t)) := fun a n ↦ by
      rw [dotFourierPairing_def, fourierPairing_def]; congr 1
      exact tsum_congr fun ξ ↦ by
        split_ifs with hξ
        · subst hξ; simp [realFourierCoeff_zero_freq, φ.integral_dx_succ_eq_zero n t]
        · rfl
    have ht1 : fourierPairing (fun ξ ↦ (u τ).toCircleSobolev.coeff ξ) (realFourierCoeff (φ.dt t)) =
        ∫ x, (uLk τ : UnitCircle → ℝ) x * φ.dt t x ∂circleMeasure := by
      rw [hcu, ← testFunDtSlice_eval φ t,
        fourierPairing_eq_integral_of_integrable huLk_int (testFunDtSlice φ t)]
    have ht2 : dotFourierPairing (fun ξ ↦ (u τ).toCircleSobolev.coeff ξ)
        (realFourierCoeff (φ.dx 3 t)) =
        ∫ x, (uLk τ : UnitCircle → ℝ) x * φ.dx 3 t x ∂circleMeasure := by
      rw [hdot_eq _ 2, hcu, testFun_dx_eq_slice_derivN φ 3 t,
        fourierPairing_eq_integral_of_integrable huLk_int]
    have ht3 : dotFourierPairing
        (fun η ↦ nonZeroFourierProdCoeff k (fun _ ↦ sobolevFourierCoeff u) η τ)
        (realFourierCoeff (φ.dx 1 t)) =
        ∫ x, (uLk τ : UnitCircle → ℝ) x ^ k * φ.dx 1 t x ∂circleMeasure := by
      have hcongr : dotFourierPairing
          (fun η ↦ nonZeroFourierProdCoeff k (fun _ ↦ sobolevFourierCoeff u) η τ)
          (realFourierCoeff (φ.dx 1 t)) =
          dotFourierPairing (realFourierCoeff (fun x ↦ (uLk τ : UnitCircle → ℝ) x ^ k))
            (realFourierCoeff (φ.dx 1 t)) := by
        rw [dotFourierPairing_def, dotFourierPairing_def]; congr 1
        exact tsum_congr fun η ↦ by
          split_ifs with hη
          · rfl
          · rw [nonZeroFourierProdCoeff_eq_realFourierCoeff_pow hk hs uLk huLk hsum hη τ]
      rw [hcongr, hdot_eq _ 0, testFun_dx_eq_slice_derivN φ 1 t,
        fourierPairing_eq_integral_of_integrable hpow_int]
    have hmul_int : ∀ (F h : UnitCircle → ℝ), Integrable F circleMeasure → Continuous h →
        Integrable (fun x ↦ F x * h x) circleMeasure := fun F h hF hh ↦ by
      obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hh.norm.continuousOn
      exact (hF.norm.mul_const (max B 0)).mono'
        (hF.aestronglyMeasurable.mul hh.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left ((hB ⟨x, Set.mem_univ x, rfl⟩).trans (le_max_left _ _))
            (norm_nonneg _))
    have hi1 := hmul_int _ _ huLk_int (φ.continuous_dt t)
    have hi2 := hmul_int _ _ huLk_int (φ.continuous_dx 3 t)
    have hi12 : Integrable
        (fun x ↦ (uLk τ : UnitCircle → ℝ) x * φ.dt t x + (uLk τ : UnitCircle → ℝ) x * φ.dx 3 t x)
        circleMeasure := hi1.add hi2
    have hi3 : Integrable (fun x ↦ σ * ((uLk τ : UnitCircle → ℝ) x ^ k) * φ.dx 1 t x)
        circleMeasure := ((hmul_int _ _ hpow_int (φ.continuous_dx 1 t)).const_mul σ).congr
      (Eventually.of_forall fun _ ↦ by ring)
    rw [ht1, ht2, ht3, ← integral_const_mul σ,
      integral_congr_ae (Eventually.of_forall fun _ ↦ by ring :
        (fun x ↦ σ * ((uLk τ : UnitCircle → ℝ) x ^ k * φ.dx 1 t x)) =ᵐ[circleMeasure]
        fun x ↦ σ * ((uLk τ : UnitCircle → ℝ) x ^ k) * φ.dx 1 t x),
      ← integral_add hi1 hi2, ← integral_add hi12 hi3]
  rw [← hlhs, hweak φ, hrhs]

/-- Bundled $H^s$ classical weak solution version of
`weakSingularGKdVSol_implies_classical_of_mem_Lp`. -/
theorem weakSingularGKdVSol_implies_classicalInHs_of_mem_Lp
    {k : ℕ} (hk : 2 ≤ k) [Fact (1 ≤ (k : ℝ≥0∞))]
    {σ s : ℝ} (hs : 0 ≤ s)
    {u₀ : RealCircleSobolev s} {u : C(TimeIcc, RealCircleSobolev s)}
    (uLk : C(TimeIcc, Lp ℝ (k : ℝ≥0∞) circleMeasure))
    (huLk : ∀ t : TimeIcc,
      (uLk t : UnitCircle → ℝ) =ᵐ[circleMeasure] (u t).toLpTwo hs)
    (hu : IsWeakSingularGKdVSol k σ s u₀ u) :
    IsClassicalGKdVWeakSolInHs k σ 1 hs u₀ u :=
  (isClassicalGKdVWeakSolInHs_iff k σ 1 hs u₀ u).mpr
    ⟨uLk, huLk, weakSingularGKdVSol_implies_classical_of_mem_Lp hk hs uLk huLk hu⟩

/-- **Proposition (`\label{prop:singular-implies-classical}`, embedding form):** Whenever
$H^s(\mathbb{T}) \hookrightarrow L^k(\mathbb{T})$ continuously compatibly with the $L^2$ inclusion,
every weak singular solution in $C([0, 1], H^s(\mathbb{T}))$ is a classical $H^s$-weak solution. -/
theorem weakSingularGKdVSol_implies_classical_of_embedding
    {k : ℕ} (hk : 2 ≤ k) [Fact (1 ≤ (k : ℝ≥0∞))]
    {σ s : ℝ} (hs : 0 ≤ s)
    (emb : RealCircleSobolev s → Lp ℝ (k : ℝ≥0∞) circleMeasure)
    (hemb_cont : Continuous emb)
    (hemb_ae : ∀ v : RealCircleSobolev s,
      (emb v : UnitCircle → ℝ) =ᵐ[circleMeasure] v.toLpTwo hs)
    {u₀ : RealCircleSobolev s} {u : C(TimeIcc, RealCircleSobolev s)}
    (hu : IsWeakSingularGKdVSol k σ s u₀ u) :
    IsClassicalGKdVWeakSolInHs k σ 1 hs u₀ u :=
  weakSingularGKdVSol_implies_classicalInHs_of_mem_Lp hk hs
    ⟨fun t ↦ emb (u t), hemb_cont.comp u.continuous⟩ (fun t ↦ hemb_ae (u t)) hu

/-- Concrete instance of `prop:singular-implies-classical` for `k = 2` (KdV) and any `s ≥ 0`. -/
theorem weakSingularGKdVSol_implies_classical_k_two
    {σ s : ℝ} (hs : 0 ≤ s)
    {u₀ : RealCircleSobolev s} {u : C(TimeIcc, RealCircleSobolev s)}
    (hu : IsWeakSingularGKdVSol 2 σ s u₀ u) :
    let _ : Fact (1 ≤ ((2 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩
    IsClassicalGKdVWeakSolInHs 2 σ 1 hs u₀ u := by
  intro _
  have hcont : Continuous (RealCircleSobolev.toLpTwo hs :
      RealCircleSobolev s → Lp ℝ ((2 : ℕ) : ℝ≥0∞) circleMeasure) := by
    have hcomp : (RealCircleSobolev.toLpTwo hs : RealCircleSobolev s → Lp ℝ 2 circleMeasure) =
        fun v ↦ Complex.reCLM.compLpL 2 circleMeasure
          (CircleSobolev.toLpₗᵢ (1 : ℝ) (CircleSobolev.inclusion hs v.toCircleSobolev)) :=
      funext fun v ↦ by rw [RealCircleSobolev.toLpTwo_def]; rfl
    rw [hcomp]
    exact (Complex.reCLM.compLpL 2 circleMeasure).continuous.comp
      ((CircleSobolev.toLpₗᵢ (1 : ℝ)).continuous.comp
        ((CircleSobolev.inclusion hs (E := ℂ)).continuous.comp continuous_induced_dom))
  exact weakSingularGKdVSol_implies_classical_of_embedding (k := 2) le_rfl hs
    (RealCircleSobolev.toLpTwo hs) hcont (fun _ ↦ EventuallyEq.rfl) hu

/-- Concrete instance of `prop:singular-implies-classical` for any `k ≥ 2` and `s > 1 / 2`, using
the Sobolev embedding $H^s(\mathbb{T}) \hookrightarrow C(\mathbb{T}) \hookrightarrow
L^k(\mathbb{T})$. -/
theorem weakSingularGKdVSol_implies_classical_gt_half
    {k : ℕ} (hk : 2 ≤ k) [Fact (1 ≤ (k : ℝ≥0∞))]
    {σ s : ℝ} (hs : 1 / 2 < s)
    {u₀ : RealCircleSobolev s} {u : C(TimeIcc, RealCircleSobolev s)}
    (hu : IsWeakSingularGKdVSol k σ s u₀ u) :
    IsClassicalGKdVWeakSolInHs k σ 1 (by linarith) u₀ u := by
  let reMap : C(UnitCircle, ℂ) → C(UnitCircle, ℝ) :=
    fun f ↦ ⟨fun x ↦ (f x).re, Complex.continuous_re.comp f.continuous⟩
  have hreMap_cont : Continuous reMap := Metric.continuous_iff.mpr fun f ε hε ↦
    ⟨ε, hε, fun g hfg ↦ by
      rw [dist_eq_norm] at hfg ⊢
      exact ((ContinuousMap.norm_le _ (norm_nonneg (g - f))).mpr fun x ↦ by
        change |(g x).re - (f x).re| ≤ ‖g - f‖
        rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans (ContinuousMap.norm_coe_le_norm (g - f) x)).trans_lt
        hfg⟩
  let emb : RealCircleSobolev s → Lp ℝ (k : ℝ≥0∞) circleMeasure := fun v ↦
    ContinuousMap.toLp (k : ℝ≥0∞) circleMeasure ℝ
      (reMap (CircleSobolev.toContinuousMap (1 : ℝ) hs v.toCircleSobolev))
  have hemb_cont : Continuous emb :=
    (ContinuousMap.toLp (k : ℝ≥0∞) circleMeasure ℝ).continuous.comp
      (hreMap_cont.comp ((CircleSobolev.toContinuousMap (1 : ℝ) hs).continuous.comp
        continuous_induced_dom))
  have hemb_ae : ∀ v : RealCircleSobolev s,
      (emb v : UnitCircle → ℝ) =ᵐ[circleMeasure] v.toLpTwo (by linarith) := fun v ↦ by
    let F : C(UnitCircle, ℂ) := CircleSobolev.toContinuousMap (1 : ℝ) hs v.toCircleSobolev
    have hF_lp := CircleSobolev.toLpₗᵢ_inclusion_eq_toLp_toContinuousMap (1 : ℝ) hs
      v.toCircleSobolev
    have h1 : (emb v : UnitCircle → ℝ) =ᵐ[circleMeasure] fun x ↦ (F x).re :=
      ContinuousMap.coeFn_toLp circleMeasure (reMap F)
    have h2 : (v.toLpTwo (by linarith) : UnitCircle → ℝ) =ᵐ[circleMeasure] fun x ↦ (F x).re := by
      rw [RealCircleSobolev.toLpTwo_def, hF_lp]
      filter_upwards [Complex.reCLM.coeFn_compLp (ContinuousMap.toLp 2 circleMeasure ℂ F),
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) circleMeasure F] with x hx1 hx2
      rw [hx1, hx2]; rfl
    exact h1.trans h2.symm
  exact weakSingularGKdVSol_implies_classical_of_embedding hk (by linarith) emb hemb_cont hemb_ae hu

end Papers.arxiv_2606_06916
