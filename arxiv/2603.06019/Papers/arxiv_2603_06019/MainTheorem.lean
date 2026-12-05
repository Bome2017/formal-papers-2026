module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Meng, Yuzhou Tian, Bing Xie, Meirong
   Zhang, "Characterization of Maximizers for Sums of the First Two Eigenvalues of
   Sturm-Liouville Operators", arXiv:2603.06019, https://arxiv.org/abs/2603.06019v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_06019/README.md.
-/

public import Papers.arxiv_2603_06019.LimitingAnalysis
public import Papers.arxiv_2603_06019.PendulumPhase
public import Papers.arxiv_2603_06019.ReflectionSymmetry
public import Papers.arxiv_2603_06019.SpanRigidity

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pendulum Characterization, Minimization Unattainability, and Main Theorem (`Theorem 1.1`)

Completes the formalization of `arXiv:2603.06019`, building on `SpanRigidity` and
`ReflectionSymmetry`:
1. **Pendulum Equation Characterization** (`\label{chqr}`–`\label{pen}`, lines 338–350, 977–1024):
   on every active subinterval `(\alpha, \beta) \subseteq I_1`, the unit-circle phase
   `\theta(t) = 2 \arctan(z(t)/y(t)) \in (-\pi, \pi)` is `C^\infty`, extends to a global solution
   `\Theta \in C^\infty(\mathbb{R})` of `\Theta'' + \ell \sin \Theta = 0` with
   `\ell = \lambda_2(\check{q}_r) - \lambda_1(\check{q}_r) > 0`, and reconstructs
   `\check{q}_r(t) = \check{c} + \ell \cos \theta(t)`.
2. **Limiting Measure Uniqueness & Unattainability of `minEigSumL1 r`** (Section 1 remark,
   line 353): every extracted `LimitingEigenpair r` converges weak* to `radonMeasureOfLp q_r`, and
   for every `r > 0`, `\inf\{\lambda_1(q) + \lambda_2(q) : q \in S_1[r]\}` is bounded below
   (`BddBelow`) and strictly unattained on `S_1[r]`.
3. **Theorem 1.1**: unique attainment of `\check{\mathbf{M}}(r)` by
   `\check{q}_r \in S_1[r]`, pointwise non-positivity, piecewise `C^\infty` partition structure,
   symmetry about `t = 1 / 2`, non-empty active set, and pendulum cosine reconstruction.

## Main declarations

* `Papers.arxiv_2603_06019.limitingMaximizer_pendulum_on_active_Ioo`
* `Papers.arxiv_2603_06019.exists_active_subinterval_of_limitingMaximizer`
* `Papers.arxiv_2603_06019.limitingEigenpair_measure_eq_maximizer`
* `Papers.arxiv_2603_06019.not_exists_isMinOn_potEigSum_lpSphere_one`
* `Papers.arxiv_2603_06019.not_exists_minimizer_eigSumL1`
* `Papers.arxiv_2603_06019.existsUnique_maximizer_eigSumL1`
* `Papers.arxiv_2603_06019.existsUnique_maximizer_eigSumL1_one`

## Source correspondence

* `sum-max-v1.tex`: Theorem 1.1 (`\label{M21}`, lines 331–351), minimization unattainability remark
  (line 353), and Proof of Theorem 1.1 (`\label{lam}`–`\label{P}`, lines 960–1024).

## Formalization notes

None.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal

namespace Papers.arxiv_2603_06019

public section

noncomputable section

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private instance instIsProbabilityMeasureIccMain :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩

/-! ### 1. Pendulum Characterization on Active Subintervals (`\label{chqr}`–`\label{pen}`) -/

/-- **Pendulum ODE and Cosine Potential Reconstruction on Active Subintervals**
(`\label{chqr}`–`\label{pen}`, `\label{po}`–`\label{P}`, lines 338–350, 977–1024): on any nonempty
open interval `(\alpha, \beta) \subseteq \{t \in [0, 1] : M.y(t)^2 + M.z(t)^2 = 1\}`, the phase
`\theta = unitCirclePhase M.y M.z` is `C^\infty`, takes values in `(-\pi, \pi)`, solves the
pendulum equation `\theta'' + (M.\eta - M.\xi) \sin \theta = 0`, extends to a global
`C^\infty(\mathbb{R})` solution `\Theta` of `\Theta'' + (M.\eta - M.\xi) \sin \Theta = 0`, and
reconstructs `M.qCont(t) = (M.a^2 + M.b^2 - M.\xi - M.\eta) + (M.\eta - M.\xi) \cos \theta(t)`. -/
theorem limitingMaximizer_pendulum_on_active_Ioo {r : ℝ} (M : LimitingMaximizer r)
    {α β : ℝ} (hαβ : α < β)
    (hsub : Ioo α β ⊆ {t ∈ Icc (0 : ℝ) 1 | M.y t ^ 2 + M.z t ^ 2 = 1}) :
    let θ : ℝ → ℝ := unitCirclePhase M.y M.z
    let ℓ : ℝ := M.η - M.ξ
    let c_check : ℝ := M.a ^ 2 + M.b ^ 2 - M.ξ - M.η
    0 < ℓ ∧ ContDiffOn ℝ ∞ θ (Ioo α β) ∧
      (∀ t ∈ Ioo α β, θ t ∈ Ioo (-Real.pi) Real.pi) ∧
      (∀ t ∈ Ioo α β, M.y t = Real.cos (θ t / 2) ∧ M.z t = Real.sin (θ t / 2)) ∧
      (∀ t ∈ Ioo α β, deriv (deriv θ) t + ℓ * Real.sin (θ t) = 0) ∧
      (∀ t ∈ Ioo α β, M.qCont t = c_check + ℓ * Real.cos (θ t)) ∧
      ∃ Θ : ℝ → ℝ, ContDiff ℝ ∞ Θ ∧
        (∀ s : ℝ, deriv (deriv Θ) s + ℓ * Real.sin (Θ s) = 0) ∧
        (∀ s ∈ Ioo α β, Θ s = θ s) := by
  intro θ ℓ c_check
  have hsub_01 : Ioo α β ⊆ Ioo (0 : ℝ) 1 := fun s hs ↦ by
    obtain ⟨hsIcc, hu1⟩ := hsub hs
    refine ⟨lt_of_le_of_ne hsIcc.1 ?_, lt_of_le_of_ne hsIcc.2 ?_⟩
    · intro h0; rw [← h0, M.hy_bc0, M.hz_bc0] at hu1; norm_num at hu1
    · intro h1; rw [h1, M.hy_bc1, M.hz_bc1] at hu1; norm_num at hu1
  obtain ⟨_, hy_inf, hz_inf, hy_nls, _⟩ := M.hI1_nls hαβ hsub
  have hq_eq : ∀ t ∈ Ioo α β,
      M.qCont t = M.a ^ 2 + M.b ^ 2 - 2 * M.η + 2 * (M.η - M.ξ) * M.y t ^ 2 := fun t ht ↦ by
    have hu1 := (hsub ht).2
    rw [M.hq_formula t (hsub ht).1, ite_eq_right_iff.mpr fun hlt ↦ by linarith]
  have hy_ode : ∀ t ∈ Ioo α β, deriv (deriv M.y) t + (M.ξ + M.qCont t) * M.y t = 0 := fun t ht ↦ by
    have h1 := hy_nls t ht
    rw [hq_eq t ht]; linear_combination h1
  have hqCont_int : IntegrableOn M.qCont (Icc (0 : ℝ) 1) volume :=
    (integrableOn_of_lp M.q).congr_fun_ae M.hq_ae
  let g : ℝ → ℝ := fun s ↦ (M.qCont s + M.η) * M.z s
  have hg_int : IntegrableOn g (Icc (0 : ℝ) 1) volume :=
    (hqCont_int.add (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
      (C := M.η))).mul_continuousOn M.hz_mde.continuousOn_y isCompact_Icc
  have hg_ii : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (hg_int.mono_set Ioo_subset_Icc_self)
  have hdz_rep : ∀ s ∈ Ioo (0 : ℝ) 1, M.dz s = M.b - ∫ τ in (0 : ℝ)..s, g τ := fun s hs ↦ by
    have h1 := M.hz_mde.dy_eq ⟨hs.1, hs.2.le⟩
    have hm : ODE.mdeIntegral (M.μ + M.η • ODE.lebesgueIcc 0 1) M.z (Icc 0 s) =
        ∫ τ in (0 : ℝ)..s, g τ := by
      rw [M.hμ_eq, ODE.mdeIntegral_add _ _ M.hz_mde.continuousOn_y measurableSet_Icc,
        ODE.mdeIntegral_smul, radonMeasureOfLp_def,
        ODE.mdeIntegral_radonSignedMeasureOfIntegrable (integrableOn_of_lp M.q)
          M.hz_mde.continuousOn_y measurableSet_Icc,
        ODE.lebesgueIcc_def,
        ODE.mdeIntegral_radonSignedMeasureOfIntegrable _ M.hz_mde.continuousOn_y measurableSet_Icc,
        inter_eq_right.mpr (Icc_subset_Icc_right hs.2.le),
        integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hs.1.le,
        ← intervalIntegral.integral_of_le hs.1.le]
      simp only [one_mul]
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add
          (((integrableOn_of_lp M.q).mul_continuousOn M.hz_mde.continuousOn_y
            isCompact_Icc).mono_set
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2.le)) |>
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le).mpr)
          (((M.hz_mde.continuousOn_y.const_mul M.η).mono
            (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc (μ := volume) hs.1.le)]
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hs.1.le]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp M.hq_ae] with τ hτ hmτ
      rw [hτ ⟨hmτ.1.le, hmτ.2.trans hs.2.le⟩]; dsimp [g]; ring
    change M.dz s = M.b - _ + ∫ τ in (0 : ℝ)..s, (0 : ℝ) at h1
    rw [hm, intervalIntegral.integral_zero, add_zero] at h1
    exact h1
  have hz_ode : ∀ t ∈ Ioo α β, deriv (deriv M.z) t + (M.η + M.qCont t) * M.z t = 0 := fun t ht ↦ by
    let g_sm : ℝ → ℝ := fun s ↦
      (M.a ^ 2 + M.b ^ 2 - 2 * M.η + 2 * (M.η - M.ξ) * M.y s ^ 2 + M.η) * M.z s
    have hg_sm_c : ContinuousOn g_sm (Icc (0 : ℝ) 1) :=
      ((continuousOn_const.add
        (continuousOn_const.mul (M.hy_mde.continuousOn_y.pow 2))).add
        continuousOn_const).mul M.hz_mde.continuousOn_y
    have hg_contAt : ContinuousAt g t := by
      refine (hg_sm_c.continuousAt (Icc_mem_nhds (hsub_01 ht).1 (hsub_01 ht).2)).congr ?_
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      dsimp [g, g_sm]; rw [hq_eq s hs]
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hg_ii.mono_set (by
        rw [uIcc_of_le (hsub_01 ht).1.le, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_right (hsub_01 ht).2.le))
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        (hg_int.mono_set Ioo_subset_Icc_self).aestronglyMeasurable
        (isOpen_Ioo.mem_nhds (hsub_01 ht)))
      hg_contAt
    have hdz_deriv : HasDerivAt M.dz (-g t) t := by
      refine ((hasDerivAt_const t M.b).sub hftc).congr_of_eventuallyEq ?_ |>.congr_deriv (by ring)
      filter_upwards [isOpen_Ioo.mem_nhds (hsub_01 ht)] with s hs
      exact hdz_rep s hs
    have hderiv_eq : deriv M.z =ᶠ[𝓝 t] M.dz := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact ((M.hz_deriv s (hsub hs).1).hasDerivAt
        (Icc_mem_nhds (hsub_01 hs).1 (hsub_01 hs).2)).deriv
    rw [(hdz_deriv.congr_of_eventuallyEq hderiv_eq).deriv]
    dsimp [g]; ring
  have hred := unitCirclePhase_reduction (ξ := M.ξ) (η := M.η) (c₀ := M.a ^ 2 + M.b ^ 2)
    (n := ∞) (by simp) hy_inf hz_inf (fun t ht ↦ M.hy_pos t (hsub_01 ht))
    (fun t ht ↦ (hsub ht).2) hy_ode hz_ode hq_eq
  obtain ⟨Θ, hΘ_inf, _, hΘ_ode, hΘ_ext⟩ := exists_global_pendulum_sol_extending (ℓ := ℓ) hαβ
    (contDiffOn_infty.mp hred.1 2) hred.2.2.2.1
  refine ⟨sub_pos.mpr M.hξη, hred.1, hred.2.1, hred.2.2.1, hred.2.2.2.1, fun t ht ↦ ?_,
    Θ, hΘ_inf, hΘ_ode, hΘ_ext⟩
  have hq_cos := hred.2.2.2.2 t ht
  dsimp [c_check, ℓ] at hq_cos ⊢
  linarith

/-- Every `M : LimitingMaximizer r` admits at least one active (`I_1`) partition subinterval
`(t_j, t_{j+1})` (`sum-max-v1.tex`, line 950). -/
theorem exists_active_subinterval_of_limitingMaximizer {r : ℝ} (M : LimitingMaximizer r) :
    ∃ j : Fin M.m,
      Ioo (M.t j.castSucc) (M.t j.succ) ⊆
        interior {s ∈ Icc (0 : ℝ) 1 | M.y s ^ 2 + M.z s ^ 2 = 1} ∧
      ∀ s ∈ Ioo (M.t j.castSucc) (M.t j.succ),
        M.qCont s = M.a ^ 2 + M.b ^ 2 - 2 * M.η + 2 * (M.η - M.ξ) * M.y s ^ 2 ∧
          M.qCont s ≤ 0 := by
  by_contra hall
  have hI0_all : ∀ j : Fin M.m,
      ∀ s ∈ Ioo (M.t j.castSucc) (M.t j.succ), M.qCont s = 0 := fun j s hs ↦ by
    rcases (M.hpart j).2 with hI0 | ⟨h1, h2⟩
    · exact (hI0 s hs).2
    · exact absurd ⟨j, h1, h2⟩ hall
  have hex_cell : ∀ s, M.t 0 < s → s < M.t (Fin.last M.m) → (∀ k : Fin (M.m + 1), M.t k ≠ s) →
      ∃ j : Fin M.m, M.t j.castSucc < s ∧ s < M.t j.succ := by
    intro s hs0 hsm hne
    have hrec : ∀ n : ℕ, (hn : n ≤ M.m) → s < M.t ⟨n, Nat.lt_succ_of_le hn⟩ →
        ∃ j : Fin M.m, M.t j.castSucc < s ∧ s < M.t j.succ := by
      intro n
      induction n with
      | zero => intro _ hlt; exfalso; exact not_lt.mpr hs0.le hlt
      | succ n ih =>
        intro hn hlt
        by_cases hgt : M.t ⟨n, Nat.lt_succ_of_le (Nat.le_of_succ_le hn)⟩ < s
        · exact ⟨⟨n, hn⟩, hgt, hlt⟩
        · exact ih (Nat.le_of_succ_le hn) (lt_of_le_of_ne (not_lt.mp hgt) (hne _).symm)
    exact hrec M.m le_rfl hsm
  have hq_zero : M.q = 0 := by
    refine Lp.ext ?_
    have hnull_pts : volume.restrict (Icc (0 : ℝ) 1)
        (Set.range (fun k : Fin (M.m + 1) ↦ M.t k)) = 0 := by
      rw [Measure.restrict_apply ((Set.finite_range _).measurableSet)]
      exact measure_mono_null inter_subset_left
        ((Set.finite_range (fun k : Fin (M.m + 1) ↦ M.t k)).measure_zero volume)
    filter_upwards [M.hq_ae, Lp.coeFn_zero ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)),
      ae_restrict_mem measurableSet_Icc,
      compl_mem_ae_iff.mpr hnull_pts] with s hq_s hz0 hsIcc hs_not_pt
    rw [hq_s, hz0, Pi.zero_apply]
    have hnot_eq : ∀ k : Fin (M.m + 1), M.t k ≠ s := fun k hk ↦ hs_not_pt ⟨k, hk⟩
    obtain ⟨j, hj1, hj2⟩ := hex_cell s
      (lt_of_le_of_ne (by linarith [M.ht0, hsIcc.1]) (hnot_eq 0))
      (lt_of_le_of_ne (by linarith [M.htm, hsIcc.2]) (hnot_eq (Fin.last M.m)).symm) hnot_eq
    exact hI0_all j s ⟨hj1, hj2⟩
  have hr0 : r = 0 := by
    have h := mem_lpSphere_iff.mp M.hq_sph
    rw [hq_zero, norm_zero] at h
    exact h.symm
  linarith [M.hr]

/-! ### 2. Limiting Measure Uniqueness and Unattainability of `minEigSumL1 r` -/

/-- By uniqueness of `\check{q}_r`, every extracted `p → 1+` `LimitingEigenpair r` has limiting
measure `d.μ = radonMeasureOfLp (limitingMaximizerOf hr).q` and converges weak* to it. -/
theorem limitingEigenpair_measure_eq_maximizer {r : ℝ} (hr : 0 < r) (d : LimitingEigenpair r) :
    let q_r := (limitingMaximizerOf hr).q
    d.μ = radonMeasureOfLp q_r ∧
      d.ξ = ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q_r) 0 ∧
      d.η = ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q_r) 1 ∧
      Tendsto (fun k ↦
        ODE.toWeakDualIcc
          (have _ : Fact (1 ≤ ENNReal.ofReal (seqExp (d.φ k))) :=
             ⟨ENNReal.one_le_ofReal.mpr (one_lt_seqExp (d.φ k)).le⟩
           radonMeasureOfLp (d.cSeq k).q))
        atTop (𝓝 (ODE.toWeakDualIcc (radonMeasureOfLp q_r))) := by
  intro q_r
  obtain ⟨M, hμ, _, _, _, _⟩ := exists_limitingMaximizer_of_limitingEigenpair d
  have hq_eq : M.q = q_r :=
    eq_of_maximizer_eigSumL1 hr M.hq_sph M.hq_max
      (limitingMaximizerOf hr).hq_sph (limitingMaximizerOf hr).hq_max
  have hμ_qr : d.μ = radonMeasureOfLp q_r := hμ.symm.trans (M.hμ_eq.trans (congrArg _ hq_eq))
  exact ⟨hμ_qr, d.hξ_eq.trans (by rw [hμ_qr]), d.hη_eq.trans (by rw [hμ_qr]),
    hμ_qr ▸ d.hweak_μ⟩

/-- **Unattainability of the `L^1` minimization problem on `S_1[r]`** (`sum-max-v1.tex`, Section 1
remark, line 353): for every `r > 0`, no potential `q ∈ S_1[r]` minimizes `potEigSum` on
`S_1[r]`. -/
theorem not_exists_isMinOn_potEigSum_lpSphere_one {r : ℝ} (hr : 0 < r) :
    ¬ ∃ q ∈ lpSphere 1 r, IsMinOn potEigSum (lpSphere 1 r) q := by
  rintro ⟨q₀, hq₀_sph, hq₀_min⟩
  let q₁ : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)) := |q₀|
  have hq₁_norm : ‖q₁‖ = r := by
    rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_abs q₀)]
    simp_rw [← Real.norm_eq_abs]
    rw [eLpNorm_norm (q₀ : ℝ → ℝ) (Lp.aestronglyMeasurable q₀), ← Lp.norm_def]
    exact mem_lpSphere_iff.mp hq₀_sph
  have hq₁_sph : q₁ ∈ lpSphere 1 r := mem_lpSphere_iff.mpr hq₁_norm
  have hq₁_min : ∀ q ∈ lpSphere 1 r, potEigSum q₁ ≤ potEigSum q := fun q hq ↦
    (potEigSum_le_of_le (le_abs_self q₀)).trans (hq₀_min hq)
  have hq₁_nn : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ (q₁ : ℝ → ℝ) t := by
    filter_upwards [(Lp.coeFn_le 0 q₁).mpr (abs_nonneg q₀),
      Lp.coeFn_zero ℝ 1 (volume.restrict (Icc (0 : ℝ) 1))] with t hle hz0
    rwa [hz0, Pi.zero_apply] at hle
  have hq₁_int : IntegrableOn (q₁ : ℝ → ℝ) (Icc (0 : ℝ) 1) volume := integrableOn_of_lp q₁
  have hq₁_ii : IntervalIntegrable (q₁ : ℝ → ℝ) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (hq₁_int.mono_set Ioo_subset_Icc_self)
  have hq₁_total : ∫ t in (0 : ℝ)..1, (q₁ : ℝ → ℝ) t = r := by
    have hn := norm_radonMeasureOfLp_one q₁
    rw [hq₁_norm, radonMeasureOfLp_def, ODE.norm_radonSignedMeasureOfIntegrable] at hn
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    refine (integral_congr_ae ?_).trans hn
    filter_upwards [hq₁_nn] with t ht
    exact (abs_of_nonneg ht).symm
  let F : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, (q₁ : ℝ → ℝ) t
  have hF_c : ContinuousOn F (Icc (0 : ℝ) 1) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hq₁_ii
      (by rw [uIcc_of_le zero_le_one]; exact left_mem_Icc.mpr zero_le_one)
    rwa [uIcc_of_le zero_le_one] at hc
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = r := hq₁_total
  obtain ⟨c, hc_icc, hFc⟩ := intermediate_value_Icc zero_le_one hF_c
    (show r / 2 ∈ Icc (F 0) (F 1) by rw [hF0, hF1]; exact ⟨by linarith, by linarith⟩)
  have hc : c ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hc_icc.1 ?_, lt_of_le_of_ne hc_icc.2 ?_⟩
    · intro h0; rw [← h0, hF0] at hFc; linarith
    · intro h1; rw [h1, hF1] at hFc; linarith
  have hint_L : ∫ t in Icc (0 : ℝ) c, (q₁ : ℝ → ℝ) t = r / 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc.1.le]
    exact hFc
  have hint_R : ∫ t in Ioc c 1, (q₁ : ℝ → ℝ) t = r / 2 := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := c) (c := 1)
      (hq₁_ii.mono_set (by
        rw [uIcc_of_le hc.1.le, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_right hc.2.le))
      (hq₁_ii.mono_set (by
        rw [uIcc_of_le hc.2.le, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_left hc.1.le))
    rw [← intervalIntegral.integral_of_le hc.2.le]
    linarith [hFc, hq₁_total, hadj]
  let g_L : ℝ → ℝ := (Icc (0 : ℝ) c).indicator (fun t ↦ 2 * (q₁ : ℝ → ℝ) t)
  let g_R : ℝ → ℝ := (Ioc c 1).indicator (fun t ↦ 2 * (q₁ : ℝ → ℝ) t)
  have hg_L : MemLp g_L 1 (volume.restrict (Icc (0 : ℝ) 1)) :=
    ((Lp.memLp q₁).const_mul 2).indicator measurableSet_Icc.nullMeasurableSet
  have hg_R : MemLp g_R 1 (volume.restrict (Icc (0 : ℝ) 1)) :=
    ((Lp.memLp q₁).const_mul 2).indicator measurableSet_Ioc.nullMeasurableSet
  let q_L : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)) := hg_L.toLp g_L
  let q_R : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)) := hg_R.toLp g_R
  have hsub_L : Icc (0 : ℝ) c ⊆ Icc 0 1 := Icc_subset_Icc_right hc.2.le
  have hsub_R : Ioc c 1 ⊆ Icc (0 : ℝ) 1 := fun s hs ↦ ⟨hc.1.le.trans hs.1.le, hs.2⟩
  have hq_L_sph : q_L ∈ lpSphere 1 r := by
    rw [mem_lpSphere_iff, ← norm_radonMeasureOfLp_one q_L, radonMeasureOfLp_def,
      ODE.norm_radonSignedMeasureOfIntegrable]
    have hae : (fun t ↦ |(q_L : ℝ → ℝ) t|) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] g_L := by
      filter_upwards [hg_L.coeFn_toLp, hq₁_nn] with t ht hnn
      rw [ht]; dsimp [g_L]
      by_cases hm : t ∈ Icc (0 : ℝ) c
      · rw [indicator_of_mem hm, abs_of_nonneg (by linarith)]
      · rw [indicator_of_notMem hm, abs_zero]
    rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr hsub_L, integral_const_mul, hint_L]
    ring
  have hq_R_sph : q_R ∈ lpSphere 1 r := by
    rw [mem_lpSphere_iff, ← norm_radonMeasureOfLp_one q_R, radonMeasureOfLp_def,
      ODE.norm_radonSignedMeasureOfIntegrable]
    have hae : (fun t ↦ |(q_R : ℝ → ℝ) t|) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] g_R := by
      filter_upwards [hg_R.coeFn_toLp, hq₁_nn] with t ht hnn
      rw [ht]; dsimp [g_R]
      by_cases hm : t ∈ Ioc c 1
      · rw [indicator_of_mem hm, abs_of_nonneg (by linarith)]
      · rw [indicator_of_notMem hm, abs_zero]
    rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr hsub_R, integral_const_mul, hint_R]
    ring
  have hmid : (1 / 2 : ℝ) • q_L + (1 / 2 : ℝ) • q_R = q₁ := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add ((1 / 2 : ℝ) • q_L) ((1 / 2 : ℝ) • q_R),
      Lp.coeFn_smul (1 / 2 : ℝ) q_L, Lp.coeFn_smul (1 / 2 : ℝ) q_R,
      hg_L.coeFn_toLp, hg_R.coeFn_toLp,
      ae_restrict_mem measurableSet_Icc] with t hadd hsL hsR hL hR htIcc
    rw [hadd, Pi.add_apply, hsL, hsR, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hL, hR]
    dsimp [g_L, g_R]
    by_cases htc : t ≤ c
    · have hmL : t ∈ Icc (0 : ℝ) c := ⟨htIcc.1, htc⟩
      have hnR : t ∉ Ioc c 1 := fun h ↦ not_lt.mpr htc h.1
      rw [indicator_of_mem hmL, indicator_of_notMem hnR]; ring
    · have hnL : t ∉ Icc (0 : ℝ) c := fun h ↦ htc h.2
      have hmR : t ∈ Ioc c 1 := ⟨not_le.mp htc, htIcc.2⟩
      rw [indicator_of_notMem hnL, indicator_of_mem hmR]; ring
  obtain ⟨u₁, v₁, hu₁_norm, hv₁_norm, horth₁, hu₁_eig, hv₁_eig⟩ :=
    exists_orthoEigenpair_mde (radonMeasureOfLp q₁)
  obtain ⟨u_L, v_L, huL_norm, hvL_norm, horthL, huL_eig, hvL_eig⟩ :=
    exists_orthoEigenpair_mde (radonMeasureOfLp q_L)
  obtain ⟨u_R, v_R, huR_norm, hvR_norm, horthR, huR_eig, hvR_eig⟩ :=
    exists_orthoEigenpair_mde (radonMeasureOfLp q_R)
  have hb₁₀ := hu₁_eig u₁; rw [real_inner_self_eq_norm_sq, hu₁_norm, one_pow, mul_one] at hb₁₀
  have hb₁₁ := hv₁_eig v₁; rw [real_inner_self_eq_norm_sq, hv₁_norm, one_pow, mul_one] at hb₁₁
  have hsum_q₁ : ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q₁) 0 +
      ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q₁) 1 =
      ODE.sturmForm zero_lt_one (radonMeasureOfLp q₁) u₁ u₁ +
        ODE.sturmForm zero_lt_one (radonMeasureOfLp q₁) v₁ v₁ := by
    rw [hb₁₀, hb₁₁]
  have hconv_u := sturmForm_radonMeasureOfLp_convex_half q_L q_R u₁
  have hconv_v := sturmForm_radonMeasureOfLp_convex_half q_L q_R v₁
  rw [hmid] at hconv_u hconv_v
  have hky_L := ODE.mdeEigenvalue_zero_add_one_le zero_lt_one (radonMeasureOfLp q_L)
    hu₁_norm hv₁_norm horth₁
  have hky_R := ODE.mdeEigenvalue_zero_add_one_le zero_lt_one (radonMeasureOfLp q_R)
    hu₁_norm hv₁_norm horth₁
  have hmin_L := hq₁_min q_L hq_L_sph
  have hmin_R := hq₁_min q_R hq_R_sph
  rw [potEigSum_of_one_le, potEigSum_of_one_le, mdeEigSum_def, mdeEigSum_def] at hmin_L hmin_R
  have heq_L : ODE.sturmForm zero_lt_one (radonMeasureOfLp q_L) u₁ u₁ +
      ODE.sturmForm zero_lt_one (radonMeasureOfLp q_L) v₁ v₁ =
      ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q_L) 0 +
        ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q_L) 1 := by
    linarith [hsum_q₁, hconv_u, hconv_v, hky_L, hky_R, hmin_L, hmin_R]
  have heq_R : ODE.sturmForm zero_lt_one (radonMeasureOfLp q_R) u₁ u₁ +
      ODE.sturmForm zero_lt_one (radonMeasureOfLp q_R) v₁ v₁ =
      ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q_R) 0 +
        ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp q_R) 1 := by
    linarith [hsum_q₁, hconv_u, hconv_v, hky_L, hky_R, hmin_L, hmin_R]
  have hspan_L := (ODE.mdeEigenvalue_zero_add_one_eq_iff_span_eq zero_lt_one (radonMeasureOfLp q_L)
    huL_norm hvL_norm huL_eig hvL_eig hu₁_norm hv₁_norm horth₁).mp heq_L
  have hspan_R := (ODE.mdeEigenvalue_zero_add_one_eq_iff_span_eq zero_lt_one (radonMeasureOfLp q_R)
    huR_norm hvR_norm huR_eig hvR_eig hu₁_norm hv₁_norm horth₁).mp heq_R
  obtain ⟨C, hq_ae, _⟩ := ae_eq_sub_const_of_span_eigenpair_eq q_L q_R
    huL_norm hvL_norm horthL huL_eig hvL_eig
    huR_norm hvR_norm horthR huR_eig hvR_eig
    (hspan_L.symm.trans hspan_R)
  have hC_neg : C < 0 := by
    have hL1 : ∫ t in Icc (0 : ℝ) c, (q_L : ℝ → ℝ) t = r := by
      have hae : (q_L : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) c)]
          fun t ↦ 2 * (q₁ : ℝ → ℝ) t := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_L hg_L.coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with t ht hm
        rw [ht]; exact indicator_of_mem hm _
      rw [integral_congr_ae hae, integral_const_mul, hint_L]; ring
    have hL2 : ∫ t in Icc (0 : ℝ) c, (q_L : ℝ → ℝ) t = c * (-C) := by
      have hae : (q_L : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) c)] fun _ ↦ -C := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_L hq_ae,
          ae_restrict_of_ae_restrict_of_subset hsub_L hg_R.coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with t hq hR hm
        have hnR : t ∉ Ioc c 1 := fun h ↦ not_lt.mpr hm.2 h.1
        rw [hq, hR]; dsimp [g_R]; rw [indicator_of_notMem hnR, zero_sub]
      rw [integral_congr_ae hae, setIntegral_const, Real.volume_real_Icc_of_le hc.1.le,
        sub_zero, smul_eq_mul]
    nlinarith [hc.1, hr, hL1, hL2]
  have hC_pos : 0 < C := by
    have hR1 : ∫ t in Ioc c 1, (q_L : ℝ → ℝ) t = 0 := by
      have hae : (q_L : ℝ → ℝ) =ᵐ[volume.restrict (Ioc c 1)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_R hg_L.coeFn_toLp,
          ae_restrict_mem measurableSet_Ioc] with t ht hm
        have hnL : t ∉ Icc (0 : ℝ) c := fun h ↦ not_lt.mpr h.2 hm.1
        rw [ht]; exact indicator_of_notMem hnL _
      rw [integral_congr_ae hae, setIntegral_const, smul_zero]
    have hR2 : ∫ t in Ioc c 1, (q_L : ℝ → ℝ) t = r - (1 - c) * C := by
      have hae : (q_L : ℝ → ℝ) =ᵐ[volume.restrict (Ioc c 1)]
          fun t ↦ 2 * (q₁ : ℝ → ℝ) t - C := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_R hq_ae,
          ae_restrict_of_ae_restrict_of_subset hsub_R hg_R.coeFn_toLp,
          ae_restrict_mem measurableSet_Ioc] with t hq hR hm
        rw [hq, hR]; dsimp [g_R]; rw [indicator_of_mem hm]
      rw [integral_congr_ae hae, integral_sub ((hq₁_int.mono_set hsub_R).const_mul 2)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)), integral_const_mul, hint_R,
        setIntegral_const, Real.volume_real_Ioc_of_le hc.2.le, smul_eq_mul]; ring
    nlinarith [hr, hR1, hR2, sub_pos.mpr hc.2]
  linarith

/-- **Unattainability of `minEigSumL1 r`** (`sum-max-v1.tex`, Section 1, line 353): for every
`r > 0`, `minEigSumL1 r = \inf\{\lambda_1(q) + \lambda_2(q) : q \in S_1[r]\}` is unattained. -/
theorem not_exists_minimizer_eigSumL1 {r : ℝ} (hr : 0 < r) :
    ¬ ∃ q ∈ lpSphere 1 r, potEigSum q = minEigSumL1 r := fun ⟨q, hq_sph, hq_eq⟩ ↦
  not_exists_isMinOn_potEigSum_lpSphere_one hr ⟨q, hq_sph, fun q' hq' ↦ by
    rw [hq_eq, minEigSumL1_def]; exact csInf_le (bddBelow_potEigSum_lpSphere 1 hr) ⟨q', hq', rfl⟩⟩

/-! ### 3. Main Theorem (`Theorem 1.1`) -/

/-- **Theorem 1.1** (`sum-max-v1.tex`, lines 331–351):
For every `r > 0`, there exists a unique potential `q_r ∈ S_1[r]` attaining
`\check{\mathbf{M}}(r) = \lambda_1(q_r) + \lambda_2(q_r)`. Moreover, `q_r` is realized by a
`LimitingMaximizer r` carrier `M` (`M.q = q_r`) with piecewise `C^\infty` representative `M.qCont`
(`M.q = M.qCont` a.e. on `[0, 1]`) such that `M.qCont t ≤ 0` for all `t ∈ [0, 1]`, `M.qCont` is
`C^\infty` on each subinterval `(t_j, t_{j+1})` of the finite partition
`0 = t_0 < t_1 < \dots < t_m = 1` (either vanishing identically on `(t_j, t_{j+1})` or taking
values on `y^2 + z^2 = 1`), `q_r` and `M.qCont` are symmetric about `1 / 2` (`reflectLp1 q_r = q_r`,
`M.τ = 1 / 2`, and `M.qCont (1 - t) = M.qCont t` on `[0, 1]`), at least one active (`I_1`)
subinterval exists, and on every active subinterval `(α, β)` the nonzero part is given by
`M.qCont t = c_check + ℓ * cos(θ t)` where `ℓ = \lambda_2(q_r) - \lambda_1(q_r) > 0` and
`θ(t) ∈ (-π, π)` is a segment of a global `C^\infty(\mathbb{R})` solution to the pendulum ODE
`Θ'' + ℓ sin Θ = 0`. -/
theorem existsUnique_maximizer_eigSumL1 {r : ℝ} (hr : 0 < r) :
    (∃! q_r : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)),
      q_r ∈ lpSphere 1 r ∧ potEigSum q_r = maxEigSumL1 r) ∧
    ∃ M : LimitingMaximizer r,
      M.q ∈ lpSphere 1 r ∧ potEigSum M.q = maxEigSumL1 r ∧ potEigSum M.q = maxEigSumBallL1 r ∧
      (M.q : ℝ → ℝ) ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, M.qCont t ≤ 0) ∧
      (M.q : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] M.qCont ∧
      (∀ j : Fin M.m, ContDiffOn ℝ ∞ M.qCont (Ioo (M.t j.castSucc) (M.t j.succ))) ∧
      (∀ j : Fin M.m,
        (∀ s ∈ Ioo (M.t j.castSucc) (M.t j.succ), M.qCont s = 0) ∨
          Ioo (M.t j.castSucc) (M.t j.succ) ⊆ {t ∈ Icc (0 : ℝ) 1 | M.y t ^ 2 + M.z t ^ 2 = 1}) ∧
      reflectLp1 M.q = M.q ∧ M.τ = 1 / 2 ∧ (∀ t ∈ Icc (0 : ℝ) 1, M.qCont (1 - t) = M.qCont t) ∧
      (∃ j : Fin M.m, Ioo (M.t j.castSucc) (M.t j.succ) ⊆
        interior {s ∈ Icc (0 : ℝ) 1 | M.y s ^ 2 + M.z s ^ 2 = 1}) ∧
      ∃ c_check : ℝ,
        let ℓ : ℝ := ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp M.q) 1 -
          ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp M.q) 0
        0 < ℓ ∧
        ∀ {α β : ℝ}, α < β →
          Ioo α β ⊆ {t ∈ Icc (0 : ℝ) 1 | M.y t ^ 2 + M.z t ^ 2 = 1} →
          ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (Ioo α β) ∧
            (∀ t ∈ Ioo α β, θ t ∈ Ioo (-Real.pi) Real.pi) ∧
            (∀ t ∈ Ioo α β, deriv (deriv θ) t + ℓ * Real.sin (θ t) = 0) ∧
            (∀ t ∈ Ioo α β, M.qCont t = c_check + ℓ * Real.cos (θ t)) ∧
            ∃ Θ : ℝ → ℝ, ContDiff ℝ ∞ Θ ∧
              (∀ s : ℝ, deriv (deriv Θ) s + ℓ * Real.sin (Θ s) = 0) ∧
              (∀ s ∈ Ioo α β, Θ s = θ s) := by
  let M := limitingMaximizerOf hr
  have huniq : ∃! q_r : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)),
      q_r ∈ lpSphere 1 r ∧ potEigSum q_r = maxEigSumL1 r :=
    ⟨M.q, ⟨M.hq_sph, M.hq_max⟩,
      fun q' ⟨h1, h2⟩ ↦ eq_of_maximizer_eigSumL1 hr h1 h2 M.hq_sph M.hq_max⟩
  obtain ⟨hτ, hsymm⟩ := limitingMaximizer_qCont_symmetric M
  obtain ⟨j_act, hj_act, _⟩ := exists_active_subinterval_of_limitingMaximizer M
  have hℓ_eq : ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp M.q) 1 -
      ODE.mdeEigenvalue zero_lt_one (radonMeasureOfLp M.q) 0 = M.η - M.ξ := by
    rw [← M.hμ_eq, ← M.hη_eq, ← M.hξ_eq]
  refine ⟨huniq, M, M.hq_sph, M.hq_max,
    M.hq_max.trans (maxEigSumBallL1_eq_maxEigSumL1 hr).symm,
    M.hq_nonpos, limitingMaximizer_qCont_nonpos M, M.hq_ae,
    fun j ↦ (M.hpart j).1,
    fun j ↦ Or.elim (M.hpart j).2 (fun h0 ↦ Or.inl fun s hs ↦ (h0 s hs).2)
      (fun h1 ↦ Or.inr (h1.1.trans interior_subset)),
    maximizer_symmetric hr M.hq_sph M.hq_max,
    hτ, fun t ht ↦ (hsymm t ht).2.2, ⟨j_act, hj_act⟩,
    M.a ^ 2 + M.b ^ 2 - M.ξ - M.η, ?_⟩
  dsimp only
  rw [hℓ_eq]
  refine ⟨sub_pos.mpr M.hξη, fun {α β} hαβ hsub ↦ ?_⟩
  obtain ⟨_, hθ_inf, hθ_mem, _, hθ_ode, hq_cos, Θ, hΘ_inf, hΘ_ode, hΘ_ext⟩ :=
    limitingMaximizer_pendulum_on_active_Ioo M hαβ hsub
  exact ⟨unitCirclePhase M.y M.z, hθ_inf, hθ_mem, hθ_ode, hq_cos, Θ, hΘ_inf, hΘ_ode, hΘ_ext⟩

/-- Concrete uniqueness instantiation of `existsUnique_maximizer_eigSumL1` at `r = 1`. -/
theorem existsUnique_maximizer_eigSumL1_one :
    ∃! q₁ : Lp ℝ 1 (volume.restrict (Icc (0 : ℝ) 1)),
      q₁ ∈ lpSphere 1 1 ∧ potEigSum q₁ = maxEigSumL1 1 :=
  (existsUnique_maximizer_eigSumL1 zero_lt_one).1

end
end
end Papers.arxiv_2603_06019
