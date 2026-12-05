module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunyi (Mark) Ma, "A Short Proof of Optimal
   Regularity for minimizers of the Alt-Phillips Problem", arXiv:2607.08685,
   https://arxiv.org/abs/2607.08685. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FreeBoundary.Rescaling
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2607_08685.Defs
public import TauCeti.Analysis.PDE.EnergyForm.Restriction
public import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Basic
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Diffeomorph

import PaperLib.Analysis.FreeBoundary.PoissonGradientHolder
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2607_08685.HolderRegularity
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Positivity-Set Euler–Lagrange Equation and Interior Gradient Regularity

Formalizes the interior positivity-set PDE and $C^{1,\beta-1}$ gradient regularity estimates used
in the proof of Theorem `thm:optimal_regularity` in `main.tex`
(`arXiv:2607.08685`) under standard Lean axioms.

## Main declarations

All public declarations are in `Papers.arxiv_2607_08685`:

* `weakPoisson_of_isPerturbedDirichletMinimizer_pos`: on any open subdomain $B \subseteq B_1$
  where a minimizer $u$ of $\mathcal{J}^\gamma_\lambda$ is uniformly positive, its continuous
  representative $u^*$ solves $-\Delta u = -\frac{\lambda \gamma}{2} (u^*)^{\gamma - 1}$ weakly
  against test functions $\varphi \in \mathcal{D}(B)$.
* `halfBall_le_unitBall`: inclusion of the concentric half-ball $B_{1/2}(0)$ in $B_1(0)$.
* `norm_gradient_restrict_halfBall_le`: uniform $L^2(B_{1/2})$ gradient estimate for bounded
  minimizers of $\mathcal{J}^\gamma_\lambda$ ($\lambda \in [0, 1]$) via harmonic replacement.
* `gradient_holder_and_norm_on_pos_ball`: interior $C^1$, $C^{0,\beta-1}$ gradient Hölder
  regularity, and $\rho^{\beta - 1}$ gradient bound on concentric positivity balls
  $B_{\rho/2}(x_0)$ where $\rho = \eta_2 u^*(x_0)^{1/\beta}$.

## Source correspondence

Corresponds to the interior positivity-set elliptic regularity step in the proof of
Theorem `thm:optimal_regularity` (`main.tex`, Section 3).

-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.MeasureTheory TauCeti.PDE PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace Papers.arxiv_2607_08685

/-! ### Interior positivity-set Euler–Lagrange equation -/

section WeakPoisson

private lemma integrableOn_altPhillipsPotential_unitBall {d : ℕ}
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (v : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2) :
    IntegrableOn (fun x => altPhillipsPotential γ x (W1p.value v x))
      (unitBallOpens (EuclideanSpace ℝ (Fin d))) volume := by
  have hfin : volume (unitBallOpens (EuclideanSpace ℝ (Fin d)) :
      Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
    rw [coe_unitBallOpens]
    exact measure_ball_lt_top.ne
  refine integrableOn_comp_value_of_nonneg_of_le_mul_one_add_sq hfin
    (measurable_altPhillipsPotential γ) (fun x z => ⟨altPhillipsPotential_nonneg γ x z,
      (altPhillipsPotential_le_one_add_sq hγ0 hγ1 x z).trans_eq (one_mul _).symm⟩) v

private lemma energyFormH1_restrictL_ofTestFunction {d : ℕ}
    {B : Opens (EuclideanSpace ℝ (Fin d))}
    (hB : B ≤ unitBallOpens (EuclideanSpace ℝ (Fin d)))
    (u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2) (φ : 𝓓(B, ℝ)) :
    energyFormH1 (fun _ => 1) 0 0 (W1p.restrictL hB u)
        (W1p.ofTestFunctionₗ volume B 2 φ) =
      energyFormH1 (fun _ => 1) 0 0 u
        (W1p.ofTestFunctionₗ volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2
          (TestFunction.monoCLM ℝ φ)) := by
  let U := unitBallOpens (EuclideanSpace ℝ (Fin d))
  let φ₀ : W1p0 volume B 2 :=
    ⟨W1p.ofTestFunctionₗ volume B 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have heq : (W1p0.extendByZeroL hB φ₀ : W1p volume U 2) =
      W1p.ofTestFunctionₗ volume U 2 (TestFunction.monoCLM ℝ φ) := by
    apply Subtype.ext
    rw [W1p0.coe_extendByZeroL]
    exact Sobolev1JetLp.extendByZeroₗᵢ_ofTestFunctionₗ hB φ
  simpa only [φ₀, heq] using energyFormH1_restrictL (fun _ => 1) 0 0 hB u φ₀

private lemma energyFormH1_one_zero_zero_eq_inner {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))} (u v : W1p volume Omega 2) :
    energyFormH1 (fun _ => 1) 0 0 u v = ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
  rw [energyFormH1_zero_zero_eq_setIntegral, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [matrixBilinearForm_one_apply, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct_comm]

private lemma norm_gradient_add_smul_sq_sub {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))} (u ψ : W1p volume Omega 2) (t : ℝ) :
    ‖W1p.gradient (u + t • ψ)‖ ^ 2 - ‖W1p.gradient u‖ ^ 2 =
      2 * t * energyFormH1 (fun _ => 1) 0 0 u ψ + t ^ 2 * ‖W1p.gradient ψ‖ ^ 2 := by
  have hgrad : W1p.gradient (u + t • ψ) = W1p.gradient u + t • W1p.gradient ψ := by
    simp only [← W1p.gradientL_apply, map_add, map_smul]
  rw [hgrad, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    energyFormH1_one_zero_zero_eq_inner]
  ring

private lemma le_of_continuousOn_of_ae_le {d : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : IsOpen s)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ContinuousOn f s)
    {m : ℝ} (hf_ae : ∀ᵐ y ∂volume.restrict s, m ≤ f y) :
    ∀ y ∈ s, m ≤ f y := by
  intro y hy
  by_contra! hlt
  set U : Set (EuclideanSpace ℝ (Fin d)) := s ∩ f ⁻¹' Set.Iio m
  have hU_open : IsOpen U := hf_cont.isOpen_inter_preimage hs isOpen_Iio
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨y, hy, hlt⟩
  have hU_empty : ∀ᵐ z ∂volume.restrict U, False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hf_ae,
      ae_restrict_mem hU_open.measurableSet] with z hz1 hz2
    exact not_le_of_gt hz2.2 hz1
  have hU_zero : volume U = 0 := by simpa using ae_iff.1 hU_empty
  exact hU_pos.ne' hU_zero

private lemma potential_diff_integral_eq {d : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (u ψ : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2)
    {B : Opens (EuclideanSpace ℝ (Fin d))}
    (hB : B ≤ unitBallOpens (EuclideanSpace ℝ (Fin d)))
    (φ : 𝓓(B, ℝ))
    (hψ_eq : ψ = W1p.ofTestFunctionₗ volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2
      (TestFunction.monoCLM ℝ φ))
    {uStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (huStar_ae : (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict B] uStar)
    (t : ℝ) :
    (∫ x in unitBallOpens (EuclideanSpace ℝ (Fin d)),
        altPhillipsPotential γ x (W1p.value (u + t • ψ) x)) -
        (∫ x in unitBallOpens (EuclideanSpace ℝ (Fin d)),
          altPhillipsPotential γ x (W1p.value u x)) =
      ∫ y in B, ((max (uStar y + t * φ y) 0) ^ γ - (max (uStar y) 0) ^ γ) := by
  let U := unitBallOpens (EuclideanSpace ℝ (Fin d))
  have hint1 := integrableOn_altPhillipsPotential_unitBall hγ0 hγ1 (u + t • ψ)
  have hint2 := integrableOn_altPhillipsPotential_unitBall hγ0 hγ1 u
  set D : Set (EuclideanSpace ℝ (Fin d)) := (U : Set _) \ (B : Set _)
  have hD_meas : MeasurableSet D := U.isOpen.measurableSet.diff B.isOpen.measurableSet
  have hsub_int : IntegrableOn (fun x => altPhillipsPotential γ x (W1p.value (u + t • ψ) x) -
      altPhillipsPotential γ x (W1p.value u x)) U volume := hint1.sub hint2
  have hunion := setIntegral_union disjoint_sdiff_self_right hD_meas
    (hsub_int.mono_set hB) (hsub_int.mono_set sdiff_subset)
  rw [Set.union_sdiff_cancel hB] at hunion
  have hval_add : W1p.value (u + t • ψ) =ᵐ[volume.restrict U]
      fun x => W1p.value u x + t * φ x := by
    have h1 : W1p.value (u + t • ψ) =ᵐ[volume.restrict U]
        fun x => W1p.value u x + t * W1p.value ψ x := by
      rw [← W1p.valueL_apply, map_add, map_smul, W1p.valueL_apply, W1p.valueL_apply]
      filter_upwards [Lp.coeFn_add (W1p.value u) (t • W1p.value ψ),
        Lp.coeFn_smul t (W1p.value ψ)] with x ha hs
      rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul]
    let φ_unit : 𝓓(U, ℝ) := TestFunction.monoCLM ℝ φ
    have h2 : (W1p.value ψ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict U]
        (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
      rw [hψ_eq]
      refine (W1p.value_ofTestFunctionₗ_ae (p := 2) φ_unit).mono fun x hx => ?_
      change W1p.value (W1p.ofTestFunctionₗ volume U 2 φ_unit) x = φ_unit x at hx
      rw [hx]
      simp only [φ_unit, TestFunction.monoCLM_apply]
      split_ifs with hnot
      · rfl
      · exact False.elim (hnot ⟨le_rfl, hB⟩)
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2]
  have hD_zero : ∫ x in D, (altPhillipsPotential γ x (W1p.value (u + t • ψ) x) -
      altPhillipsPotential γ x (W1p.value u x)) = 0 := by
    have hval_u := (ae_restrict_iff' U.isOpen.measurableSet).1 hval_add
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hval_u] with x hx hxD
    have hφ0 : (φ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hxD.2 (φ.tsupport_subset h)
    rw [hx hxD.1, hφ0, mul_zero, add_zero, sub_self]
  rw [← integral_sub hint1 hint2, hunion, hD_zero, add_zero]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hB hval_add, huStar_ae] with y hy1 hy2
  simp only [altPhillipsPotential_apply, hy1, hy2]

private lemma potential_diff_div_norm_le {γ mMin Mφ t : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hmMin : 0 < mMin) (hMφ : 0 < Mφ)
    (ht_ne : t ≠ 0) (ht_bd : |t| ≤ mMin / (2 * Mφ))
    {uVal φVal : ℝ} (hu : mMin ≤ uVal) (hφ : |φVal| ≤ Mφ) :
    ‖((max (uVal + t * φVal) 0) ^ γ - (max uVal 0) ^ γ) / t‖ ≤
      γ * (mMin / 2) ^ (γ - 1) * |φVal| := by
  have hpos_seg : ∀ s ∈ Set.uIcc 0 t, mMin / 2 ≤ uVal + s * φVal := by
    intro s hs
    have hs_abs : |s| ≤ |t| := by
      rcases hs with ⟨hmin, hmax⟩
      rw [abs_le]
      rcases le_total 0 t with ht0 | ht0
      · rw [min_eq_left ht0] at hmin; rw [max_eq_right ht0] at hmax; rw [abs_of_nonneg ht0]
        exact ⟨by linarith, hmax⟩
      · rw [min_eq_right ht0] at hmin; rw [max_eq_left ht0] at hmax; rw [abs_of_nonpos ht0]
        exact ⟨by linarith, by linarith⟩
    have hmul_le : |s * φVal| ≤ mMin / 2 := by
      rw [abs_mul]
      calc |s| * |φVal| ≤ (mMin / (2 * Mφ)) * Mφ :=
            mul_le_mul (hs_abs.trans ht_bd) hφ (abs_nonneg _) (by positivity)
        _ = mMin / 2 := by field_simp [hMφ.ne']
    linarith [(abs_le.1 hmul_le).1]
  have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivWithinAt
      (fun r : ℝ => (uVal + r * φVal) ^ γ)
      (γ * (uVal + s * φVal) ^ (γ - 1) * φVal) (Set.uIcc 0 t) s := fun s hs => by
    have hpos_s : 0 < uVal + s * φVal := by linarith [hpos_seg s hs]
    have hlin : HasDerivAt (fun r : ℝ => uVal + r * φVal) φVal s := by
      simpa using ((hasDerivAt_id s).mul_const φVal).const_add uVal
    exact ((Real.hasDerivAt_rpow_const (Or.inl hpos_s.ne')).comp s hlin).hasDerivWithinAt
  have hderiv_bd : ∀ s ∈ Set.uIcc 0 t,
      ‖γ * (uVal + s * φVal) ^ (γ - 1) * φVal‖ ≤ γ * (mMin / 2) ^ (γ - 1) * |φVal| := by
    intro s hs
    have hrpow_le : (uVal + s * φVal) ^ (γ - 1) ≤ (mMin / 2) ^ (γ - 1) :=
      Real.rpow_le_rpow_of_nonpos (half_pos hmMin) (hpos_seg s hs) (by linarith)
    have hrpow_nn : 0 ≤ (uVal + s * φVal) ^ (γ - 1) :=
      Real.rpow_nonneg (by linarith [hpos_seg s hs]) _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hγ0, abs_of_nonneg hrpow_nn]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrpow_le hγ0.le) (abs_nonneg _)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hderiv_bd (convex_uIcc 0 t) left_mem_uIcc right_mem_uIcc
  have hmax_t : max (uVal + t * φVal) 0 = uVal + t * φVal :=
    max_eq_left (by linarith [hpos_seg t right_mem_uIcc])
  have hmax_0 : max uVal 0 = uVal := max_eq_left (by linarith)
  rw [zero_mul, add_zero, Real.norm_eq_abs, sub_zero] at hmvt
  rw [hmax_t, hmax_0, Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.2 ht_ne)]
  exact hmvt

private lemma tendsto_potential_diff_div {d : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {B : Opens (EuclideanSpace ℝ (Fin d))} {mMin : ℝ} (hmMin : 0 < mMin)
    {uStar : EuclideanSpace ℝ (Fin d) → ℝ} (huStar_cont : ContinuousOn uStar B)
    (huStar_pos : ∀ y ∈ B, mMin ≤ uStar y) (φ : 𝓓(B, ℝ)) :
    Tendsto
      (fun t : ℝ => ∫ y in B, ((max (uStar y + t * φ y) 0) ^ γ - (max (uStar y) 0) ^ γ) / t)
      (𝓝[≠] 0) (𝓝 (∫ y in B, (γ * (uStar y) ^ (γ - 1)) * φ y)) := by
  set K : Set (EuclideanSpace ℝ (Fin d)) := tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ)
  obtain ⟨Mφ', hMφ'⟩ : ∃ Mφ' : ℝ, ∀ y ∈ K, ‖(φ : EuclideanSpace ℝ (Fin d) → ℝ) y‖ ≤ Mφ' := by
    rcases K.eq_empty_or_nonempty with hKe | _
    · exact ⟨0, fun y hy => by rw [hKe] at hy; exact absurd hy (Set.notMem_empty y)⟩
    · exact φ.hasCompactSupport.exists_bound_of_continuousOn φ.continuous.continuousOn
  set Mφ : ℝ := max Mφ' 1
  have hMφ_pos : 0 < Mφ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_bd : ∀ y, |φ y| ≤ Mφ := fun y => by
    by_cases hyK : y ∈ K
    · exact (Real.norm_eq_abs _ ▸ hMφ' y hyK).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hyK, abs_zero]; exact hMφ_pos.le
  set t₀ : ℝ := mMin / (2 * Mφ)
  have ht₀ : 0 < t₀ := by positivity
  set bound : EuclideanSpace ℝ (Fin d) → ℝ := fun y => γ * (mMin / 2) ^ (γ - 1) * |φ y|
  have hbound_int : Integrable bound (volume.restrict B) := by
    have hcont : Continuous bound := continuous_const.mul (continuous_abs.comp φ.continuous)
    have hsupp : HasCompactSupport bound :=
      HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun y hy =>
        by_contra fun hyK => hy (by simp [bound, image_eq_zero_of_notMem_tsupport hyK])
    exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn
  have hmeas : ∀ᶠ t : ℝ in 𝓝[≠] 0, AEStronglyMeasurable
      (fun y => ((max (uStar y + t * φ y) 0) ^ γ - (max (uStar y) 0) ^ γ) / t)
      (volume.restrict B) := by
    refine Eventually.of_forall fun t =>
      ContinuousOn.aestronglyMeasurable ?_ B.isOpen.measurableSet
    have h1 : ContinuousOn (fun y => (max (uStar y + t * φ y) 0) ^ γ) B :=
      (continuous_max.comp_continuousOn
        ((huStar_cont.add (continuous_const.mul φ.continuous).continuousOn).prodMk
          continuousOn_const)).rpow_const fun _ _ => Or.inr hγ0.le
    have h2 : ContinuousOn (fun y => (max (uStar y) 0) ^ γ) B :=
      (continuous_max.comp_continuousOn (huStar_cont.prodMk continuousOn_const)).rpow_const
        fun _ _ => Or.inr hγ0.le
    exact (h1.sub h2).div_const t
  have hball_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ∈ Metric.ball (0 : ℝ) t₀ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 ht₀)
  have hdom : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ᵐ y ∂volume.restrict B,
      ‖((max (uStar y + t * φ y) 0) ^ γ - (max (uStar y) 0) ^ γ) / t‖ ≤ bound y := by
    refine (hball_ev.and self_mem_nhdsWithin).mono fun t ⟨ht_ball, ht_ne⟩ => ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht_ball
    refine (ae_restrict_mem B.isOpen.measurableSet).mono fun y hyB =>
      potential_diff_div_norm_le hγ0 hγ1 hmMin hMφ_pos ht_ne ht_ball.le
        (huStar_pos y hyB) (hφ_bd y)
  have hlim : ∀ᵐ y ∂volume.restrict B, Tendsto
      (fun t : ℝ => ((max (uStar y + t * φ y) 0) ^ γ - (max (uStar y) 0) ^ γ) / t)
      (𝓝[≠] 0) (𝓝 ((γ * (uStar y) ^ (γ - 1)) * φ y)) := by
    refine (ae_restrict_mem B.isOpen.measurableSet).mono fun y hyB => ?_
    have hy_pos : 0 < uStar y := hmMin.trans_le (huStar_pos y hyB)
    have hlin : HasDerivAt (fun r : ℝ => uStar y + r * φ y) (φ y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (φ y)).const_add (uStar y)
    have hpow : HasDerivAt (fun x : ℝ => x ^ γ) (γ * (uStar y) ^ (γ - 1)) (uStar y) :=
      Real.hasDerivAt_rpow_const (Or.inl hy_pos.ne')
    have hder0 := HasDerivAt.comp_of_eq (h₂ := fun x : ℝ => x ^ γ)
      (h := fun r : ℝ => uStar y + r * φ y) 0 hpow hlin (by ring)
    have hder : HasDerivAt (fun r : ℝ => (uStar y + r * φ y) ^ γ)
        (γ * (uStar y) ^ (γ - 1) * φ y) 0 := hder0
    have hslope : Tendsto
        (fun t : ℝ => ((uStar y + t * φ y) ^ γ - (uStar y) ^ γ) / t)
        (𝓝[≠] 0) (𝓝 (γ * (uStar y) ^ (γ - 1) * φ y)) := by
      simpa [sub_zero, div_eq_inv_mul] using hder.tendsto_slope_zero
    refine hslope.congr' (hball_ev.mono fun t ht_ball => ?_)
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht_ball
    have hmul_le : |t * φ y| ≤ mMin / 2 := by
      rw [abs_mul]
      calc |t| * |φ y| ≤ t₀ * Mφ := mul_le_mul ht_ball.le (hφ_bd y) (abs_nonneg _) ht₀.le
        _ = mMin / 2 := by dsimp [t₀]; field_simp [hMφ_pos.ne']
    have hmax_t : max (uStar y + t * φ y) 0 = uStar y + t * φ y :=
      max_eq_left (by linarith [huStar_pos y hyB, (abs_le.1 hmul_le).1])
    have hmax_0 : max (uStar y) 0 = uStar y := max_eq_left hy_pos.le
    dsimp only
    rw [hmax_t, hmax_0]
  exact tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hbound_int hlim

/-- **Interior positivity-set Euler–Lagrange equation.** On any open subdomain
`B ≤ unitBallOpens (EuclideanSpace ℝ (Fin d))` where a minimizer `u` of
`perturbedDirichletEnergy (fun _ z => (max z 0) ^ γ) lam (unitBallOpens ...)` satisfies
`mMin ≤ W1p.value u` almost everywhere (`0 < mMin`), any continuous representative `uStar` of `u`
on `B` is a weak solution of `-Δu = -(lam * γ / 2) * (u*) ^ (γ - 1)` against test functions
`φ ∈ 𝓓(B, ℝ)`. -/
theorem weakPoisson_of_isPerturbedDirichletMinimizer_pos {d : ℕ}
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {lam : ℝ}
    {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2}
    (hmin : IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam
      (unitBallOpens (EuclideanSpace ℝ (Fin d))) u)
    {B : Opens (EuclideanSpace ℝ (Fin d))}
    (hB : B ≤ unitBallOpens (EuclideanSpace ℝ (Fin d)))
    {mMin : ℝ} (hmMin : 0 < mMin)
    (hu_pos : ∀ᵐ y ∂volume.restrict B, mMin ≤ W1p.value u y)
    {uStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (huStar_cont : ContinuousOn uStar B)
    (huStar_ae : (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict B] uStar) :
    ∀ φ : 𝓓(B, ℝ),
      energyFormH1 (fun _ => 1) 0 0 (W1p.restrictL hB u)
        (W1p.ofTestFunctionₗ volume B 2 φ) =
        ∫ y in B, (-(lam * γ / 2) * (uStar y) ^ (γ - 1)) * φ y := by
  let U := unitBallOpens (EuclideanSpace ℝ (Fin d))
  intro φ
  set ψ : W1p volume U 2 :=
    W1p.ofTestFunctionₗ volume U 2 (TestFunction.monoCLM ℝ φ)
  set E : ℝ := energyFormH1 (fun _ => 1) 0 0 (W1p.restrictL hB u)
    (W1p.ofTestFunctionₗ volume B 2 φ)
  set G : ℝ := ‖W1p.gradient ψ‖ ^ 2
  set I : ℝ → ℝ := fun t => ∫ y in B, ((max (uStar y + t * φ y) 0) ^ γ - (max (uStar y) 0) ^ γ)
  have huStar_pos : ∀ y ∈ B, mMin ≤ uStar y :=
    le_of_continuousOn_of_ae_le B.isOpen huStar_cont
      (hu_pos.mp (huStar_ae.mono fun y h1 h2 => h1 ▸ h2))
  have hineq : ∀ t : ℝ, 0 ≤ 2 * t * E + t ^ 2 * G + lam * I t := by
    intro t
    have hmem : t • ψ ∈ w1p0Submodule volume U 2 :=
      (w1p0Submodule volume U 2).smul_mem t (W1p.ofTestFunctionₗ_mem_w1p0Submodule _)
    have hcomp : perturbedDirichletEnergy (altPhillipsPotential γ) lam U u ≤
        perturbedDirichletEnergy (altPhillipsPotential γ) lam U (u + t • ψ) :=
      hmin.le_of_add_mem hmem
    rw [perturbedDirichletEnergy_eq_norm_gradient_sq_add (altPhillipsPotential γ) lam
        U u (integrableOn_altPhillipsPotential_unitBall hγ0 hγ1 u),
      perturbedDirichletEnergy_eq_norm_gradient_sq_add (altPhillipsPotential γ) lam
        U (u + t • ψ)
        (integrableOn_altPhillipsPotential_unitBall hγ0 hγ1 (u + t • ψ))] at hcomp
    have hgrad_sub := norm_gradient_add_smul_sq_sub u ψ t
    rw [← energyFormH1_restrictL_ofTestFunction hB u φ] at hgrad_sub
    have hpot_eq : ∫ x in U, altPhillipsPotential γ x (W1p.value (u + t • ψ) x) =
        (∫ x in U, altPhillipsPotential γ x (W1p.value u x)) + I t :=
      eq_add_of_sub_eq' (potential_diff_integral_eq hγ0 hγ1 u ψ hB φ rfl huStar_ae t)
    rw [hpot_eq, mul_add] at hcomp
    linarith
  have htend : Tendsto (fun t : ℝ => I t / t) (𝓝[≠] 0)
      (𝓝 (∫ y in B, (γ * (uStar y) ^ (γ - 1)) * φ y)) := by
    simpa [I, integral_div] using
      tendsto_potential_diff_div hγ0 hγ1 hmMin huStar_cont huStar_pos φ
  set L : ℝ := ∫ y in B, (γ * (uStar y) ^ (γ - 1)) * φ y
  have htend_full : Tendsto (fun t : ℝ => E + (t / 2) * G + (lam / 2) * (I t / t)) (𝓝[≠] 0)
      (𝓝 (E + 0 * G + (lam / 2) * L)) := by
    have ht0 : Tendsto (fun t : ℝ => t / 2) (𝓝[≠] 0) (𝓝 (0 / 2)) :=
      (continuous_id.div_const 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [zero_div] at ht0
    exact (tendsto_const_nhds.add (ht0.mul_const G)).add (htend.const_mul (lam / 2))
  have hge_zero : 0 ≤ E + (lam / 2) * L := by
    have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ E + (t / 2) * G + (lam / 2) * (I t / t) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ Set.Ioi (0 : ℝ))
      have ht_pos : 0 < t := ht
      have h1 := mul_nonneg (inv_nonneg.2 (mul_nonneg zero_le_two ht_pos.le)) (hineq t)
      have heq : (2 * t)⁻¹ * (2 * t * E + t ^ 2 * G + lam * I t) =
          E + (t / 2) * G + (lam / 2) * (I t / t) := by
        field_simp [ht_pos.ne']
      rwa [heq] at h1
    have htend_pos := htend_full.mono_left
      (nhdsWithin_mono _ fun _ (ht : _ ∈ Set.Ioi (0 : ℝ)) => ne_of_gt ht)
    simpa only [zero_mul, add_zero] using ge_of_tendsto htend_pos hpos_ev
  have hle_zero : E + (lam / 2) * L ≤ 0 := by
    have hneg_ev : ∀ᶠ t : ℝ in 𝓝[<] 0, E + (t / 2) * G + (lam / 2) * (I t / t) ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ Set.Iio (0 : ℝ))
      have ht_neg : t < 0 := ht
      have h1 := mul_nonpos_of_nonpos_of_nonneg
        (inv_nonpos.2 (mul_nonpos_of_nonneg_of_nonpos zero_le_two ht_neg.le)) (hineq t)
      have heq : (2 * t)⁻¹ * (2 * t * E + t ^ 2 * G + lam * I t) =
          E + (t / 2) * G + (lam / 2) * (I t / t) := by
        field_simp [ht_neg.ne]
      rwa [heq] at h1
    have htend_neg := htend_full.mono_left
      (nhdsWithin_mono _ fun _ (ht : _ ∈ Set.Iio (0 : ℝ)) => ne_of_lt ht)
    simpa only [zero_mul, add_zero] using le_of_tendsto htend_neg hneg_ev
  have hE_eq : E = -(lam / 2) * L := by linarith
  rw [hE_eq]
  dsimp only [L]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards with y
  ring

end WeakPoisson

/-! ### Uniform interior `W^{1,2}` gradient bound via harmonic replacement -/

section HalfBallGradientBound

/-- Inclusion of the concentric open half-ball
`⟨Metric.ball 0 (1 / 2), Metric.isOpen_ball⟩` in `unitBallOpens (EuclideanSpace ℝ (Fin d))`. -/
theorem halfBall_le_unitBall {d : ℕ} :
    (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), Metric.isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin d))) ≤
      unitBallOpens (EuclideanSpace ℝ (Fin d)) := by
  rw [← SetLike.coe_subset_coe, coe_unitBallOpens]
  exact Metric.ball_subset_ball (by norm_num)

private lemma harmonicReplacement_abs_le_ae {n : ℕ}
    {w h : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2} {M : ℝ}
    (hw : ∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))),
      |W1p.value w x| ≤ M)
    (hwh : w - h ∈ w1p0Submodule volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2)
    (hh : ∀ v : W1p0 volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2,
      energyFormH1 (fun _ => 1) 0 0 h
        (v : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))) 2) = 0) :
    ∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))),
      |W1p.value h x| ≤ M := by
  let B := unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))
  have : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 (by rw [coe_unitBallOpens]; exact measure_ball_lt_top.ne)
  let w' : W1p volume B 2 := w + W1p.const M
  let h' : W1p volume B 2 := h + W1p.const M
  have hw' : ∀ᵐ x ∂volume.restrict B,
      0 ≤ W1p.value w' x ∧ W1p.value w' x ≤ 2 * M := by
    filter_upwards [hw, W1p.value_add_const_ae w M] with x hwx hadd
    rw [hadd]
    obtain ⟨h1, h2⟩ := abs_le.1 hwx
    exact ⟨by linarith, by linarith⟩
  have hwh' : w' - h' ∈ w1p0Submodule volume B 2 := by
    have heq : w' - h' = w - h := by dsimp only [w', h']; abel
    rwa [heq]
  have hh' : ∀ v : W1p0 volume B 2,
      energyFormH1 (fun _ => 1) 0 0 h' (v : W1p volume B 2) = 0 := by
    intro v
    dsimp only [h']
    rw [energyFormH1_one_zero_zero_eq_inner, W1p.gradient_add_const,
      ← energyFormH1_one_zero_zero_eq_inner]
    exact hh v
  have hbds := harmonicReplacement_bounds_ae_of_bounds_ae le_rfl hw' hwh' hh'
  filter_upwards [hbds, W1p.value_add_const_ae h M] with x hbx hadd
  rw [hadd] at hbx
  exact abs_le.2 ⟨by linarith [hbx.1], by linarith [hbx.2]⟩

private lemma norm_gradient_sub_harmonicReplacement_le {d : ℕ}
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {w h : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2} {M : ℝ} (hM : 0 ≤ M)
    (hmin : IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam
      (unitBallOpens (EuclideanSpace ℝ (Fin d))) w)
    (hwh : w - h ∈ w1p0Submodule volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2)
    (hh : ∀ v : W1p0 volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2,
      energyFormH1 (fun _ => 1) 0 0 h
        (v : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2) = 0)
    (hh_bd : ∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d))),
      |W1p.value h x| ≤ M) :
    ‖W1p.gradient (w - h)‖ ≤
      √((M + 1) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  let U := unitBallOpens (EuclideanSpace ℝ (Fin d))
  have horth : ⟪W1p.gradient h, W1p.gradient (w - h)⟫_ℝ = 0 := by
    rw [← energyFormH1_one_zero_zero_eq_inner]
    exact hh ⟨w - h, hwh⟩
  have hsum : W1p.gradient w = W1p.gradient h + W1p.gradient (w - h) := by
    rw [← W1p.gradient_add, add_sub_cancel]
  have hpyth : ‖W1p.gradient w‖ ^ 2 = ‖W1p.gradient h‖ ^ 2 + ‖W1p.gradient (w - h)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hsum, real_inner_add_add_self, horth, mul_zero, add_zero,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hfin : volume (U : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
    rw [coe_unitBallOpens]
    exact measure_ball_lt_top.ne
  have hint_w := integrableOn_altPhillipsPotential_unitBall (d := d) hγ0 hγ1 w
  have hint_h := integrableOn_altPhillipsPotential_unitBall (d := d) hγ0 hγ1 h
  have hsub_mem : h - w ∈ w1p0Submodule volume U 2 := by
    rw [← neg_sub]
    exact (w1p0Submodule volume U 2).neg_mem hwh
  have henergy : perturbedDirichletEnergy (altPhillipsPotential γ) lam U w ≤
      perturbedDirichletEnergy (altPhillipsPotential γ) lam U h :=
    hmin.le_of_sub_mem hsub_mem
  rw [perturbedDirichletEnergy_eq_norm_gradient_sq_add (altPhillipsPotential γ) lam
      U w hint_w,
    perturbedDirichletEnergy_eq_norm_gradient_sq_add (altPhillipsPotential γ) lam
      U h hint_h] at henergy
  have hw_pot_nn : 0 ≤ lam * ∫ x in U, altPhillipsPotential γ x (W1p.value w x) :=
    mul_nonneg hlam.1 (setIntegral_nonneg U.isOpen.measurableSet
      fun x _ => altPhillipsPotential_nonneg γ x _)
  have hh_pot_le : ∫ x in U, altPhillipsPotential γ x (W1p.value h x) ≤
      (M + 1) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    have hmono : ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
          altPhillipsPotential γ x (W1p.value h x) ≤
        ∫ _ in (U : Set (EuclideanSpace ℝ (Fin d))), M + 1 := by
      refine integral_mono_of_nonneg
        (ae_of_all _ fun x => altPhillipsPotential_nonneg γ x _)
        (integrableOn_const (C := M + 1) hfin) ?_
      filter_upwards [hh_bd] with x hx
      rw [altPhillipsPotential_apply]
      have hmax_le : max (W1p.value h x) 0 ≤ M + 1 :=
        max_le ((abs_le.1 hx).2.trans (by linarith)) (by linarith)
      calc (max (W1p.value h x) 0) ^ γ ≤ (M + 1) ^ γ :=
            Real.rpow_le_rpow (le_max_right _ _) hmax_le hγ0.le
        _ ≤ (M + 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hγ1.le
        _ = M + 1 := Real.rpow_one _
    rw [setIntegral_const (M + 1), smul_eq_mul] at hmono
    exact hmono.trans_eq (by rw [coe_unitBallOpens, mul_comm])
  have hh_pot_nn : 0 ≤ ∫ x in U, altPhillipsPotential γ x (W1p.value h x) :=
    setIntegral_nonneg U.isOpen.measurableSet
      fun x _ => altPhillipsPotential_nonneg γ x _
  have hsq_le : ‖W1p.gradient (w - h)‖ ^ 2 ≤
      (M + 1) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    nlinarith [hlam.2]
  exact Real.le_sqrt_of_sq_le hsq_le

private lemma norm_gradient_harmonicReplacement_halfBall_le {d : ℕ}
    {h : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2}
    {H : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hM : 0 ≤ M)
    (hH_harm : HarmonicOnNhd H (unitBallOpens (EuclideanSpace ℝ (Fin d))))
    (hH_ae : (W1p.value h : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d)))] H)
    (hh_bd : ∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d))),
      |W1p.value h x| ≤ M) :
    ‖W1p.gradient (W1p.restrictL halfBall_le_unitBall h)‖ ≤
      (4 * (2 : ℝ) ^ d * (d : ℝ) * M) *
        √(volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))) := by
  have hH_harm_ball : HarmonicOnNhd H (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    simpa only [coe_unitBallOpens] using hH_harm
  have hH_ae_bd : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1),
      |H x| ≤ M := by
    simpa only [coe_unitBallOpens] using hh_bd.mp (hH_ae.mono fun x h1 h2 => h1 ▸ h2)
  have hH_low : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, -M ≤ H x :=
    le_of_continuousOn_of_ae_le Metric.isOpen_ball hH_harm_ball.continuousOn
      (hH_ae_bd.mono fun _ hx => (abs_le.1 hx).1)
  have hH_high : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, -M ≤ -H x :=
    le_of_continuousOn_of_ae_le Metric.isOpen_ball hH_harm_ball.continuousOn.neg
      (hH_ae_bd.mono fun _ hx => neg_le_neg (abs_le.1 hx).2)
  have hH_pt_bd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖H x‖ ≤ M :=
    fun x hx => Real.norm_eq_abs (H x) ▸ abs_le.2 ⟨hH_low x hx, by linarith [hH_high x hx]⟩
  let B_half : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), Metric.isOpen_ball⟩
  have hgradH_bd : ∀ y ∈ B_half, ‖gradient H y‖ ≤ 4 * (2 : ℝ) ^ d * (d : ℝ) * M := by
    intro y hy
    have hy' : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) := hy
    have hsub : Metric.ball y (2 * (1 / 4 : ℝ)) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      intro z hz
      rw [Metric.mem_ball] at hz hy' ⊢
      linarith [dist_triangle z y 0]
    have hfderiv := (hH_harm_ball.mono hsub).norm_fderiv_le_of_norm_le
      (fun z hz => hH_pt_bd z (hsub hz)) (by norm_num : (0 : ℝ) < 1 / 4)
    rw [norm_gradient_eq_norm_fderiv]
    refine hfderiv.trans_eq ?_
    rw [finrank_euclideanSpace_fin]
    ring
  have hH_cd : ContDiffOn ℝ 1 H B_half :=
    (hH_harm.contDiffOn.of_le one_le_two).mono halfBall_le_unitBall
  have hweak_H : HasWeakFDerivOn volume B_half H (fun x => innerSL ℝ (gradient H x)) :=
    hasWeakFDerivOn_gradient_of_contDiffOn hH_cd
  have hval_ae : (W1p.value (W1p.restrictL halfBall_le_unitBall h) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict B_half] H :=
    (W1p.value_restrictL_ae halfBall_le_unitBall h).trans
      (ae_restrict_of_ae_restrict_of_subset halfBall_le_unitBall hH_ae)
  have hgrad_ae : (W1p.gradient (W1p.restrictL halfBall_le_unitBall h) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict B_half]
      gradient H := by
    filter_upwards [((W1p.hasWeakFDerivOn (W1p.restrictL halfBall_le_unitBall h)).congr_ae
      hval_ae).ae_eq hweak_H] with x hx
    exact innerSL_inj.mp hx
  set K : ℝ := 4 * (2 : ℝ) ^ d * (d : ℝ) * M
  have hK : 0 ≤ K := by positivity
  have hfin_half : volume (B_half : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hsq : ‖W1p.gradient (W1p.restrictL halfBall_le_unitBall h)‖ ^ 2 ≤
      K ^ 2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    calc ∫ x in B_half, ‖W1p.gradient (W1p.restrictL halfBall_le_unitBall h) x‖ ^ 2
        = ∫ x in B_half, ‖gradient H x‖ ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [hgrad_ae] with x hx
          rw [hx]
      _ ≤ ∫ _ in B_half, K ^ 2 := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
            (integrableOn_const (C := K ^ 2) hfin_half) ?_
          filter_upwards [ae_restrict_mem B_half.isOpen.measurableSet] with x hx
          exact pow_le_pow_left₀ (norm_nonneg _) (hgradH_bd x hx) 2
      _ = K ^ 2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
          rw [setIntegral_const (K ^ 2), smul_eq_mul, mul_comm]
          rfl
  calc ‖W1p.gradient (W1p.restrictL halfBall_le_unitBall h)‖
      ≤ √(K ^ 2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))) :=
        Real.le_sqrt_of_sq_le hsq
    _ = K * √(volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))) := by
        rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK]

/-- **Uniform interior `W^{1,2}` gradient estimate for bounded Alt–Phillips minimizers.**
For `0 < d`, `γ ∈ (0, 1)`, and `0 ≤ M`, there exists `C > 0` depending only on `d` and `M` such
that for any `lam ∈ Set.Icc (0 : ℝ) 1` and any minimizer
`w ∈ W^{1,2}(unitBallOpens (EuclideanSpace ℝ (Fin d)))` of
`perturbedDirichletEnergy (fun _ z => (max z 0) ^ γ) lam (unitBallOpens ...)` with `|w| ≤ M`
almost everywhere, the restriction of `w` to the concentric half-ball satisfies
`‖W1p.gradient (W1p.restrictL halfBall_le_unitBall w)‖ ≤ C`. -/
theorem norm_gradient_restrict_halfBall_le {d : ℕ} (hd : 0 < d)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {lam : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 →
        ∀ {w : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2},
          IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam
            (unitBallOpens (EuclideanSpace ℝ (Fin d))) w →
          (∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d))),
            |W1p.value w x| ≤ M) →
          ‖W1p.gradient (W1p.restrictL halfBall_le_unitBall w)‖ ≤ C := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  set C₁ : ℝ := √((M + 1) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
  set C₂ : ℝ := (4 * (2 : ℝ) ^ (n + 1) * ((n + 1 : ℕ) : ℝ) * M) *
    √(volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2)))
  refine ⟨C₁ + C₂ + 1, by positivity, fun {lam} hlam {w} hmin hw_bd => ?_⟩
  let U := unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))
  obtain ⟨h, hwh, hh_weak, ⟨H, hH_harm, hH_ae⟩, _⟩ :=
    exists_sub_mem_w1p0Submodule_harmonicOnNhd_ae_eq_of_subset_ball
      (Omega := U) (z := 0) (R := 1)
      ((coe_unitBallOpens (EuclideanSpace ℝ (Fin (n + 1)))).subset) w
  have hh_bd := harmonicReplacement_abs_le_ae hw_bd hwh hh_weak
  have h1 := norm_gradient_sub_harmonicReplacement_le hγ0 hγ1 hlam hM hmin hwh hh_weak hh_bd
  have h2 := norm_gradient_harmonicReplacement_halfBall_le hM hH_harm hH_ae hh_bd
  have hgrad_split : W1p.gradient (W1p.restrictL halfBall_le_unitBall w) =
      W1p.gradient (W1p.restrictL halfBall_le_unitBall (w - h)) +
        W1p.gradient (W1p.restrictL halfBall_le_unitBall h) := by
    rw [← W1p.gradient_add, ← map_add, sub_add_cancel]
  have hres_le : ‖W1p.gradient (W1p.restrictL halfBall_le_unitBall (w - h))‖ ≤
      ‖W1p.gradient (w - h)‖ := by
    have hle : volume.restrict
        ((⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2), Metric.isOpen_ball⟩ :
          Opens (EuclideanSpace ℝ (Fin (n + 1)))) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))) ≤
        (1 : ℝ≥0∞) • volume.restrict (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      simpa only [one_smul] using Measure.restrict_mono_set volume halfBall_le_unitBall
    have hop : ‖Lp.LpToLpOfMeasureLeSMul (E := EuclideanSpace ℝ (Fin (n + 1))) (p := 2)
        (c := 1) (by simp) hle‖ ≤ 1 := by
      simpa only [ENNReal.toReal_one, Real.one_rpow] using
        Lp.norm_LpToLpOfMeasureLeSMul_le (E := EuclideanSpace ℝ (Fin (n + 1))) (p := 2)
          (c := 1) (by simp) hle
    simpa only [W1p.gradient_restrictL, one_mul] using
      (Lp.LpToLpOfMeasureLeSMul (E := EuclideanSpace ℝ (Fin (n + 1))) (p := 2)
        (c := 1) (by simp) hle).le_of_opNorm_le hop (W1p.gradient (w - h))
  calc ‖W1p.gradient (W1p.restrictL halfBall_le_unitBall w)‖
      ≤ ‖W1p.gradient (W1p.restrictL halfBall_le_unitBall (w - h))‖ +
          ‖W1p.gradient (W1p.restrictL halfBall_le_unitBall h)‖ := by
        rw [hgrad_split]
        exact norm_add_le _ _
    _ ≤ C₁ + C₂ := add_le_add (hres_le.trans h1) h2
    _ ≤ C₁ + C₂ + 1 := by linarith

end HalfBallGradientBound

/-! ### Interior `C^{1,β-1}` gradient regularity and bound on positivity balls -/

section PositivityBallGradientHolder

private lemma rpow_sub_one_sub_abs_le {γ : ℝ} (hγ1 : γ < 1) {m a b : ℝ}
    (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |a ^ (γ - 1) - b ^ (γ - 1)| ≤ (1 - γ) * m ^ (γ - 2) * |a - b| := by
  have hpos_seg : ∀ s ∈ Set.uIcc a b, m ≤ s := fun s hs => (le_min ha hb).trans hs.1
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivWithinAt (fun x : ℝ => x ^ (γ - 1)) ((γ - 1) * s ^ (γ - 2)) (Set.uIcc a b) s := by
    intro s hs
    have hder := Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl (hm.trans_le (hpos_seg s hs)).ne')
    have hexp : γ - 1 - 1 = γ - 2 := by ring
    rw [hexp] at hder
    exact hder.hasDerivWithinAt
  have hderiv_bd : ∀ s ∈ Set.uIcc a b, ‖(γ - 1) * s ^ (γ - 2)‖ ≤ (1 - γ) * m ^ (γ - 2) := by
    intro s hs
    have hrpow_le : s ^ (γ - 2) ≤ m ^ (γ - 2) :=
      Real.rpow_le_rpow_of_nonpos hm (hpos_seg s hs) (by linarith)
    have hrpow_nn : 0 ≤ s ^ (γ - 2) := Real.rpow_nonneg (hm.le.trans (hpos_seg s hs)) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_neg (by linarith), neg_sub, abs_of_nonneg hrpow_nn]
    exact mul_le_mul_of_nonneg_left hrpow_le (by linarith)
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hderiv_bd (convex_uIcc a b) right_mem_uIcc left_mem_uIcc

private lemma setIntegral_ball_add_smul {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {r s : ℝ} (hr : 0 < r) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in Metric.ball x₀ (r * s), g x ∂volume =
      r ^ d * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s, g (x₀ + r • y) ∂volume := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft x₀)).toMeasurableEquiv
  have hmp : MeasurePreserving e (ENNReal.ofReal (r ^ d) • volume) volume := by
    refine ⟨e.measurable, ?_⟩
    have hmap : Measure.map (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) volume =
        ENNReal.ofReal (r ^ d)⁻¹ • volume := by
      have hcomp : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
          (fun y => x₀ + y) ∘ (fun y => r • y) := rfl
      rw [hcomp, ← Measure.map_map (measurable_const_add x₀) (measurable_const_smul r),
        Measure.map_addHaar_smul volume hr.ne', finrank_euclideanSpace_fin,
        abs_of_pos (inv_pos.2 (pow_pos hr d)),
        Measure.map_smul _ (measurable_const_add x₀).aemeasurable, map_add_left_eq_self]
    rw [Measure.map_smul _ e.measurable.aemeasurable, hmap, smul_smul,
      ← ENNReal.ofReal_mul (pow_pos hr d).le, mul_inv_cancel₀ (pow_pos hr d).ne',
      ENNReal.ofReal_one, one_smul]
  have himg : e '' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s = Metric.ball x₀ (r * s) := by
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      rw [Metric.mem_ball, dist_zero_right] at hy
      change x₀ + r • y ∈ Metric.ball x₀ (r * s)
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_lt_mul_of_pos_left hy hr
    · intro hz
      refine ⟨r⁻¹ • (z - x₀), ?_, ?_⟩
      · rw [Metric.mem_ball] at hz
        rw [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hr.le), ← dist_eq_norm, inv_mul_lt_iff₀ hr]
        linarith
      · change x₀ + r • (r⁻¹ • (z - x₀)) = z
        rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  rw [← himg, ← hmp.setIntegral_preimage_emb e.measurableEmbedding g (e '' Metric.ball 0 s),
    Set.preimage_image_eq _ e.injective, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_pos hr d).le, smul_eq_mul]
  rfl

private lemma openBall_le_unitBall_of_dist_add_le {d : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hball : dist x₀ 0 + r ≤ 1) :
    (⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin d))) ≤
      unitBallOpens (EuclideanSpace ℝ (Fin d)) := by
  rw [← SetLike.coe_subset_coe, coe_unitBallOpens]
  intro z hz
  change z ∈ Metric.ball x₀ r at hz
  rw [Metric.mem_ball] at hz ⊢
  linarith [dist_triangle z x₀ 0]

private lemma norm_gradient_restrict_ball_rescaled {d : ℕ}
    (w : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2) (x₀ : EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 < ρ) (hball : dist x₀ 0 + 2 * ρ ≤ 1)
    {σ : ℝ} (hσ : 0 < σ)
    {Bρ : Opens (EuclideanSpace ℝ (Fin d))}
    (hBρ_coe : (Bρ : Set (EuclideanSpace ℝ (Fin d))) = Metric.ball x₀ ρ)
    (hBρ : Bρ ≤ unitBallOpens (EuclideanSpace ℝ (Fin d))) :
    ‖W1p.gradient (W1p.restrictL hBρ w)‖ =
      (2 * ρ) ^ ((d : ℝ) / 2) * (σ * (2 * ρ))⁻¹ *
        ‖W1p.gradient (W1p.restrictL halfBall_le_unitBall
          (rescaledUnitBallW1p w x₀ (2 * ρ) (by positivity) hball σ 0))‖ := by
  set r : ℝ := 2 * ρ
  have hr : 0 < r := by positivity
  set wTil : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2 :=
    rescaledUnitBallW1p w x₀ r hr hball σ 0
  have hsq_lhs : ‖W1p.gradient (W1p.restrictL hBρ w)‖ ^ 2 =
      ∫ x in Metric.ball x₀ (r * (1 / 2)), ‖W1p.gradient w x‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hmul : r * (1 / 2) = ρ := by dsimp [r]; ring
    rw [hmul, ← hBρ_coe]
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_restrictL_ae hBρ w] with x hx
    rw [hx]
  have hgrad_wTil : W1p.gradient (W1p.restrictL halfBall_le_unitBall wTil) =ᵐ[
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))]
      fun y => (σ * r) • W1p.gradient w (x₀ + r • y) := by
    have hg : (W1p.gradient wTil :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
        volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
        fun y => (σ * r) • W1p.gradient w (x₀ + r • y) := by
      dsimp only [wTil]
      simpa only [coe_unitBallOpens] using
        gradient_rescaledUnitBallW1p_ae w x₀ hr hball σ 0
    exact (W1p.gradient_restrictL_ae halfBall_le_unitBall wTil).trans
      (ae_restrict_of_ae_restrict_of_subset
        (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)) hg)
  have hsq_rhs : ‖W1p.gradient (W1p.restrictL halfBall_le_unitBall wTil)‖ ^ 2 =
      (σ * r) ^ 2 * ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
        ‖W1p.gradient w (x₀ + r • y)‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_wTil] with y hy
    rw [hy, norm_smul, Real.norm_of_nonneg (mul_pos hσ hr).le, mul_pow]
  rw [setIntegral_ball_add_smul x₀ hr (fun x => ‖W1p.gradient w x‖ ^ 2)] at hsq_lhs
  have hsr : σ * r ≠ 0 := (mul_pos hσ hr).ne'
  have hrpow : (r ^ ((d : ℝ) / 2)) ^ 2 = r ^ d := by
    rw [← Real.rpow_two (r ^ ((d : ℝ) / 2)), ← Real.rpow_mul hr.le,
      div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  have hsq_eq : ‖W1p.gradient (W1p.restrictL hBρ w)‖ ^ 2 =
      (r ^ ((d : ℝ) / 2) * (σ * r)⁻¹ *
        ‖W1p.gradient (W1p.restrictL halfBall_le_unitBall wTil)‖) ^ 2 := by
    rw [mul_pow, mul_pow, inv_pow, hrpow, hsq_lhs, hsq_rhs]
    field_simp [hsr]
  have hnonneg : 0 ≤ r ^ ((d : ℝ) / 2) * (σ * r)⁻¹ *
      ‖W1p.gradient (W1p.restrictL halfBall_le_unitBall wTil)‖ := by positivity
  exact le_antisymm
    (le_of_pow_le_pow_left₀ two_ne_zero hnonneg hsq_eq.le)
    (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq_eq.symm.le)

private lemma holderOnWith_forcing_pos_ball {d : ℕ} {γ lam : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {uStar : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {ρ mMin L_u : ℝ} (hmMin : 0 < mMin) (hL_u : 0 ≤ L_u)
    (hu_low : ∀ y ∈ Metric.ball x₀ ρ, mMin ≤ uStar y)
    (hu_cont : ContinuousOn uStar (Metric.ball x₀ ρ))
    (hu_holder : HolderOnWith L_u.toNNReal
      ⟨altPhillipsExponent γ - 1, (altPhillipsExponent_sub_one_pos hγ0 hγ1).le⟩
      uStar (Metric.ball x₀ ρ)) :
    ContinuousOn (fun y => -(lam * γ / 2) * (uStar y) ^ (γ - 1)) (Metric.ball x₀ ρ) ∧
      (∀ y ∈ Metric.ball x₀ ρ, |-(lam * γ / 2) * (uStar y) ^ (γ - 1)| ≤ mMin ^ (γ - 1)) ∧
      HolderOnWith (Real.toNNReal ((1 - γ) * mMin ^ (γ - 2) * L_u))
        ⟨altPhillipsExponent γ - 1, (altPhillipsExponent_sub_one_pos hγ0 hγ1).le⟩
        (fun y => -(lam * γ / 2) * (uStar y) ^ (γ - 1)) (Metric.ball x₀ ρ) := by
  have hcoeff_abs : |-(lam * γ / 2)| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (by positivity [hlam.1, hγ0.le])]
    nlinarith [hlam.1, hlam.2]
  refine ⟨?_, ?_, ?_⟩
  · exact continuousOn_const.mul
      (hu_cont.rpow_const fun y hy => Or.inl (hmMin.trans_le (hu_low y hy)).ne')
  · intro y hy
    have hrpow_le : (uStar y) ^ (γ - 1) ≤ mMin ^ (γ - 1) :=
      Real.rpow_le_rpow_of_nonpos hmMin (hu_low y hy) (by linarith)
    have hrpow_nn : 0 ≤ (uStar y) ^ (γ - 1) :=
      Real.rpow_nonneg (hmMin.le.trans (hu_low y hy)) _
    rw [abs_mul, abs_of_nonneg hrpow_nn]
    calc |-(lam * γ / 2)| * (uStar y) ^ (γ - 1)
        ≤ 1 * mMin ^ (γ - 1) := mul_le_mul hcoeff_abs hrpow_le hrpow_nn zero_le_one
      _ = mMin ^ (γ - 1) := one_mul _
  · refine HolderOnWith.of_dist_le fun y hy z hz => ?_
    have hmvt := rpow_sub_one_sub_abs_le hγ1 hmMin (hu_low y hy) (hu_low z hz)
    have hdist_u : |uStar y - uStar z| ≤
        L_u * dist y z ^ (altPhillipsExponent γ - 1) := by
      have h := hu_holder.dist_le hy hz
      rwa [Real.dist_eq, Real.coe_toNNReal _ hL_u] at h
    have hK_nn : 0 ≤ (1 - γ) * mMin ^ (γ - 2) * L_u := by positivity
    rw [Real.dist_eq, ← mul_sub, abs_mul, Real.coe_toNNReal _ hK_nn]
    calc |-(lam * γ / 2)| * |(uStar y) ^ (γ - 1) - (uStar z) ^ (γ - 1)|
        ≤ 1 * ((1 - γ) * mMin ^ (γ - 2) * |uStar y - uStar z|) :=
          mul_le_mul hcoeff_abs hmvt (abs_nonneg _) zero_le_one
      _ ≤ (1 - γ) * mMin ^ (γ - 2) * (L_u * dist y z ^ (altPhillipsExponent γ - 1)) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left hdist_u (by positivity)
      _ = (1 - γ) * mMin ^ (γ - 2) * L_u * dist y z ^ (altPhillipsExponent γ - 1) := by ring

private lemma norm_gradient_at_center_le_of_holderOnWith {d : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hρ : 0 < ρ)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C_grad : ℝ} (hC_grad : 0 ≤ C_grad) {α : ℝ≥0} (hα : 0 < α)
    (hg_holder : HolderOnWith C_grad.toNNReal α g (Metric.ball x₀ (ρ / 2)))
    {G_L2 : ℝ} (hG_L2 : 0 ≤ G_L2)
    (hg_L2 : ∫ y in Metric.ball x₀ (ρ / 2), ‖g y‖ ^ 2 ≤
      G_L2 ^ 2 * ρ ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))) :
    ‖g x₀‖ ≤ G_L2 + C_grad * ρ ^ (α : ℝ) := by
  have hα_pos : (0 : ℝ) < α := NNReal.coe_pos.2 hα
  set V_half : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))
  have hV_half_pos : 0 < V_half := measureReal_ball_pos volume 0 (by norm_num)
  have hvol_eq : volume.real (Metric.ball x₀ (ρ / 2)) = ρ ^ d * V_half := by
    have h1 : volume.real (Metric.ball x₀ (ρ / 2)) =
        (ρ / 2) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [volume.addHaar_real_ball_of_pos x₀ (half_pos hρ), finrank_euclideanSpace_fin]
    have h2 : V_half =
        (1 / 2 : ℝ) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      dsimp [V_half]
      rw [volume.addHaar_real_ball_of_pos (0 : EuclideanSpace ℝ (Fin d)) (by norm_num),
        finrank_euclideanSpace_fin]
    rw [h1, h2]
    simp only [div_pow, one_pow]
    ring
  have hvol_pos : 0 < volume.real (Metric.ball x₀ (ρ / 2)) := by rw [hvol_eq]; positivity
  have hx₀_mem : x₀ ∈ Metric.ball x₀ (ρ / 2) := Metric.mem_ball_self (half_pos hρ)
  have hpt_bd : ∀ y ∈ Metric.ball x₀ (ρ / 2),
      ‖g y‖ ≤ ‖g x₀‖ + C_grad * (ρ / 2) ^ (α : ℝ) := by
    intro y hy
    have hdist := hg_holder.dist_le hy hx₀_mem
    rw [Real.coe_toNNReal _ hC_grad] at hdist
    have hdy : dist y x₀ ^ (α : ℝ) ≤ (ρ / 2) ^ (α : ℝ) :=
      Real.rpow_le_rpow dist_nonneg (Metric.mem_ball.1 hy).le hα_pos.le
    calc ‖g y‖ = ‖g x₀ + (g y - g x₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖g x₀‖ + ‖g y - g x₀‖ := norm_add_le _ _
      _ ≤ ‖g x₀‖ + C_grad * dist y x₀ ^ (α : ℝ) := by rw [← dist_eq_norm]; linarith
      _ ≤ ‖g x₀‖ + C_grad * (ρ / 2) ^ (α : ℝ) := by gcongr
  have hg_cont : ContinuousOn g (Metric.ball x₀ (ρ / 2)) := hg_holder.continuousOn hα_pos
  have hint_norm : IntegrableOn (fun y => ‖g y‖) (Metric.ball x₀ (ρ / 2)) volume := by
    refine IntegrableOn.of_bound measure_ball_lt_top
      (hg_cont.norm.aestronglyMeasurable Metric.isOpen_ball.measurableSet)
      (‖g x₀‖ + C_grad * (ρ / 2) ^ (α : ℝ)) ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hpt_bd y hy
  have hint_sq : IntegrableOn (fun y => ‖g y‖ ^ 2) (Metric.ball x₀ (ρ / 2)) volume := by
    refine IntegrableOn.of_bound measure_ball_lt_top
      ((hg_cont.norm.pow 2).aestronglyMeasurable Metric.isOpen_ball.measurableSet)
      ((‖g x₀‖ + C_grad * (ρ / 2) ^ (α : ℝ)) ^ 2) ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hpt_bd y hy) 2
  have hCS := TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq
    (fun y => ‖g y‖) (Metric.ball x₀ (ρ / 2)) measure_ball_lt_top.ne hint_sq
  have hint_le : ∫ y in Metric.ball x₀ (ρ / 2), ‖g y‖ ≤
      G_L2 * volume.real (Metric.ball x₀ (ρ / 2)) := by
    have hsq_le : (∫ y in Metric.ball x₀ (ρ / 2), ‖g y‖) ^ 2 ≤
        (G_L2 * volume.real (Metric.ball x₀ (ρ / 2))) ^ 2 := by
      calc (∫ y in Metric.ball x₀ (ρ / 2), ‖g y‖) ^ 2
          ≤ volume.real (Metric.ball x₀ (ρ / 2)) *
              ∫ y in Metric.ball x₀ (ρ / 2), ‖g y‖ ^ 2 := hCS
        _ ≤ (ρ ^ d * V_half) * (G_L2 ^ 2 * ρ ^ d * V_half) := by
            rw [hvol_eq]
            exact mul_le_mul_of_nonneg_left hg_L2 (by positivity)
        _ = (G_L2 * volume.real (Metric.ball x₀ (ρ / 2))) ^ 2 := by rw [hvol_eq]; ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hG_L2 hvol_pos.le) hsq_le
  have hosc_le : ∀ y ∈ Metric.ball x₀ (ρ / 2), ‖g x₀‖ ≤ ‖g y‖ + C_grad * ρ ^ (α : ℝ) := by
    intro y hy
    have hdist := hg_holder.dist_le hx₀_mem hy
    rw [Real.coe_toNNReal _ hC_grad] at hdist
    have hdy : dist x₀ y ^ (α : ℝ) ≤ ρ ^ (α : ℝ) := by
      rw [dist_comm]
      exact Real.rpow_le_rpow dist_nonneg (by linarith [Metric.mem_ball.1 hy]) hα_pos.le
    calc ‖g x₀‖ = ‖g y + (g x₀ - g y)‖ := by rw [add_sub_cancel]
      _ ≤ ‖g y‖ + ‖g x₀ - g y‖ := norm_add_le _ _
      _ ≤ ‖g y‖ + C_grad * dist x₀ y ^ (α : ℝ) := by rw [← dist_eq_norm]; linarith
      _ ≤ ‖g y‖ + C_grad * ρ ^ (α : ℝ) := by gcongr
  have hint_mono : volume.real (Metric.ball x₀ (ρ / 2)) * ‖g x₀‖ ≤
      volume.real (Metric.ball x₀ (ρ / 2)) * (G_L2 + C_grad * ρ ^ (α : ℝ)) := by
    have h1 : ∫ _ in Metric.ball x₀ (ρ / 2), ‖g x₀‖ ≤
        ∫ y in Metric.ball x₀ (ρ / 2), (‖g y‖ + C_grad * ρ ^ (α : ℝ)) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (hint_norm.add (integrableOn_const (C := C_grad * ρ ^ (α : ℝ)) measure_ball_lt_top.ne)) ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
      exact hosc_le y hy
    rw [setIntegral_const ‖g x₀‖, smul_eq_mul,
      integral_add hint_norm (integrableOn_const (C := C_grad * ρ ^ (α : ℝ))
        measure_ball_lt_top.ne),
      setIntegral_const (C_grad * ρ ^ (α : ℝ)), smul_eq_mul] at h1
    nlinarith
  exact le_of_mul_le_mul_left hint_mono hvol_pos

private lemma pullback_holderOnWith_of_rescaled {d : ℕ}
    (w : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2) (x₀ : EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 < ρ) (hball : dist x₀ 0 + 2 * ρ ≤ 1)
    {β : ℝ} {α : ℝ≥0} (hα_eq : (α : ℝ) = β - 1)
    {L_hol : ℝ} (hL_hol : 0 ≤ L_hol)
    (hwTil_cont : ContinuousOn
      (preciseRepresentative volume
        (W1p.value (rescaledUnitBallW1p w x₀ (2 * ρ) (by positivity) hball
          ((2 * ρ) ^ (-β)) 0)))
      (Metric.ball 0 1))
    (hwTil_holder : HolderOnWith L_hol.toNNReal α
      (preciseRepresentative volume
        (W1p.value (rescaledUnitBallW1p w x₀ (2 * ρ) (by positivity) hball
          ((2 * ρ) ^ (-β)) 0)))
      (Metric.closedBall 0 (1 / 2))) :
    ContinuousOn (preciseRepresentative volume (W1p.value w)) (Metric.ball x₀ ρ) ∧
      HolderOnWith (Real.toNNReal (2 * L_hol * ρ)) α
        (preciseRepresentative volume (W1p.value w)) (Metric.ball x₀ ρ) := by
  set r : ℝ := 2 * ρ
  have hr : 0 < r := by positivity
  set σ : ℝ := r ^ (-β)
  have hσ : 0 < σ := Real.rpow_pos_of_pos hr _
  set wTil := rescaledUnitBallW1p w x₀ r hr hball σ 0
  set uStar := preciseRepresentative volume (W1p.value w)
  set wTilStar := preciseRepresentative volume (W1p.value wTil)
  have hu_eq : ∀ z ∈ Metric.ball x₀ ρ, uStar z = r ^ β * wTilStar (r⁻¹ • (z - x₀)) := by
    intro z hz
    have hy_mem : r⁻¹ • (z - x₀) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_ball] at hz
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
        ← dist_eq_norm, inv_mul_lt_iff₀ hr]
      linarith
    have hpr := (preciseRepresentative_rescaledUnitBallW1p_eq_of_continuousOn
      (u := w) (x₀ := x₀) (r := r) (hr := hr) (hball := hball) (σ := σ) (p := 0) (R := 1)
      hσ.ne' le_rfl hwTil_cont hy_mem).2
    have hback : x₀ + r • (r⁻¹ • (z - x₀)) = z := by
      rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
    have hσ_inv : σ⁻¹ = r ^ β := by
      dsimp [σ]
      rw [Real.rpow_neg hr.le, inv_inv]
    rw [hback, hσ_inv, add_zero] at hpr
    exact hpr
  have hmaps_half : MapsTo (fun z : EuclideanSpace ℝ (Fin d) => r⁻¹ • (z - x₀))
      (Metric.ball x₀ ρ) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
    intro z hz
    rw [Metric.mem_ball] at hz
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
      ← dist_eq_norm, inv_mul_lt_iff₀ hr]
    linarith
  have hcont : ContinuousOn uStar (Metric.ball x₀ ρ) := by
    have hcont_aff : ContinuousOn (fun z : EuclideanSpace ℝ (Fin d) => r⁻¹ • (z - x₀))
        (Metric.ball x₀ ρ) :=
      ((continuous_id.sub continuous_const).const_smul r⁻¹).continuousOn
    exact (continuousOn_const.mul (hwTil_cont.comp hcont_aff
      (hmaps_half.mono_right (Metric.ball_subset_ball (by norm_num))))).congr
      fun z hz => hu_eq z hz
  refine ⟨hcont, HolderOnWith.of_dist_le fun z₁ hz₁ z₂ hz₂ => ?_⟩
  rw [hu_eq z₁ hz₁, hu_eq z₂ hz₂, Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hr.le _)]
  have hdist_w := hwTil_holder.dist_le (Metric.ball_subset_closedBall (hmaps_half hz₁))
    (Metric.ball_subset_closedBall (hmaps_half hz₂))
  rw [Real.dist_eq, Real.coe_toNNReal _ hL_hol] at hdist_w
  have hdist_y : dist (r⁻¹ • (z₁ - x₀)) (r⁻¹ • (z₂ - x₀)) = r⁻¹ * dist z₁ z₂ := by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    congr 1
    abel_nf
  rw [hdist_y, Real.mul_rpow (inv_nonneg.2 hr.le) dist_nonneg] at hdist_w
  have hexp : r ^ β * (r⁻¹) ^ (α : ℝ) = 2 * ρ := by
    rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, ← Real.rpow_add hr, hα_eq]
    have h1 : β + -(β - 1) = (1 : ℝ) := by ring
    rw [h1, Real.rpow_one]
  rw [Real.coe_toNNReal _ (by positivity)]
  calc r ^ β * |wTilStar (r⁻¹ • (z₁ - x₀)) - wTilStar (r⁻¹ • (z₂ - x₀))|
      ≤ r ^ β * (L_hol * ((r⁻¹) ^ (α : ℝ) * dist z₁ z₂ ^ (α : ℝ))) :=
        mul_le_mul_of_nonneg_left hdist_w (Real.rpow_nonneg hr.le _)
    _ = (r ^ β * (r⁻¹) ^ (α : ℝ)) * L_hol * dist z₁ z₂ ^ (α : ℝ) := by ring
    _ = 2 * L_hol * ρ * dist z₁ z₂ ^ (α : ℝ) := by rw [hexp]; ring

private lemma rescaledUnitBallW1p_abs_le_and_L2_le {d : ℕ}
    (w : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2) (x₀ : EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 < ρ) (hball : dist x₀ 0 + 2 * ρ ≤ 1)
    {β cH C_H M_w : ℝ} (hcH : 0 < cH) (hM_w : 0 ≤ M_w)
    (hu₀ : 0 < preciseRepresentative volume (W1p.value w) x₀)
    (hw_ae : (W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d)))]
      preciseRepresentative volume (W1p.value w))
    (hσu₀ : (2 * ρ) ^ (-β) * preciseRepresentative volume (W1p.value w) x₀ * C_H = M_w)
    (hu_harnack : ∀ y ∈ Metric.ball x₀ (2 * ρ),
      cH * preciseRepresentative volume (W1p.value w) x₀ ≤
        preciseRepresentative volume (W1p.value w) y ∧
      preciseRepresentative volume (W1p.value w) y ≤
        C_H * preciseRepresentative volume (W1p.value w) x₀) :
    (∀ᵐ y ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d))),
      |W1p.value (rescaledUnitBallW1p w x₀ (2 * ρ) (by positivity) hball
        ((2 * ρ) ^ (-β)) 0) y| ≤ M_w) ∧
      ‖W1p.value (rescaledUnitBallW1p w x₀ (2 * ρ) (by positivity) hball
        ((2 * ρ) ^ (-β)) 0)‖ ≤
        M_w * √(volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  let U := unitBallOpens (EuclideanSpace ℝ (Fin d))
  set r : ℝ := 2 * ρ
  have hr : 0 < r := by positivity
  set σ : ℝ := r ^ (-β)
  have hσ : 0 < σ := Real.rpow_pos_of_pos hr _
  set uStar := preciseRepresentative volume (W1p.value w)
  set wTil := rescaledUnitBallW1p w x₀ r hr hball σ 0
  have hbd : ∀ᵐ y ∂volume.restrict U, |W1p.value wTil y| ≤ M_w := by
    have hw_sub : (W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Metric.ball (x₀ + r • 0) (r * 1))] uStar := by
      rw [smul_zero, add_zero, mul_one]
      exact ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.2 (openBall_le_unitBall_of_dist_add_le hball)) hw_ae
    have hw_pull : (fun y => W1p.value w (x₀ + r • y)) =ᵐ[volume.restrict U]
        fun y => uStar (x₀ + r • y) := by
      simpa only [U, coe_unitBallOpens] using PDE.ae_restrict_ball_add_smul x₀ 0 hr 1 hw_sub
    have hval_res : (W1p.value wTil : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict U]
        fun y => σ * (W1p.value w (x₀ + r • y) - 0) := by
      simpa only [U, coe_unitBallOpens] using value_rescaledUnitBallW1p_ae w x₀ hr hball σ 0
    filter_upwards [hval_res, hw_pull, ae_restrict_mem U.isOpen.measurableSet] with y hy1 hy2 hyU
    have hy_ball : x₀ + r • y ∈ Metric.ball x₀ r := by
      rw [coe_unitBallOpens] at hyU
      rw [Metric.mem_ball, dist_zero_right] at hyU
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr hyU
    obtain ⟨hlow, hhigh⟩ := hu_harnack (x₀ + r • y) hy_ball
    rw [hy1, sub_zero, hy2]
    have hpos_val : 0 ≤ σ * uStar (x₀ + r • y) :=
      mul_nonneg hσ.le ((mul_pos hcH hu₀).le.trans hlow)
    rw [abs_of_nonneg hpos_val]
    calc σ * uStar (x₀ + r • y) ≤ σ * (C_H * uStar x₀) := mul_le_mul_of_nonneg_left hhigh hσ.le
      _ = σ * uStar x₀ * C_H := by ring
      _ = M_w := hσu₀
  refine ⟨hbd, ?_⟩
  have hfin : volume (U : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
    rw [coe_unitBallOpens]
    exact measure_ball_lt_top.ne
  have hsq : ‖W1p.value wTil‖ ^ 2 ≤
      M_w ^ 2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    calc ∫ y in U, ‖W1p.value wTil y‖ ^ 2
        ≤ ∫ _ in U, M_w ^ 2 := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
            (integrableOn_const (C := M_w ^ 2) hfin) ?_
          filter_upwards [hbd] with y hy
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hy 2
      _ = M_w ^ 2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
          rw [setIntegral_const (M_w ^ 2), smul_eq_mul, coe_unitBallOpens, mul_comm]
  calc ‖W1p.value wTil‖
      ≤ √(M_w ^ 2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
        Real.le_sqrt_of_sq_le hsq
    _ = M_w * √(volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
        rw [Real.sqrt_mul (sq_nonneg M_w), Real.sqrt_sq hM_w]

private lemma poisson_rhs_terms_le {d : ℕ}
    (w : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2) (x₀ : EuclideanSpace ℝ (Fin d))
    {γ ρ u₀ cH η₂ L_hol C_b T₁ T₂ T₃ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ : 0 < ρ) (hu₀ : 0 < u₀)
    (hcH : 0 < cH) (hη₂ : 0 < η₂) (hL_hol : 0 ≤ L_hol)
    (hball : dist x₀ 0 + 2 * ρ ≤ 1)
    {Bρ : Opens (EuclideanSpace ℝ (Fin d))}
    (hBρ_coe : (Bρ : Set (EuclideanSpace ℝ (Fin d))) = Metric.ball x₀ ρ)
    (hBρ : Bρ ≤ unitBallOpens (EuclideanSpace ℝ (Fin d)))
    (hu₀_eq : u₀ = η₂ ^ (-altPhillipsExponent γ) * ρ ^ altPhillipsExponent γ)
    (hT₁ : T₁ = cH ^ (γ - 1) * η₂ ^ (-altPhillipsExponent γ * (γ - 1)))
    (hT₂ : T₂ = (1 - γ) * cH ^ (γ - 2) * (2 * L_hol) * η₂ ^ 2)
    (hT₃ : T₃ = (2 : ℝ) ^ ((d : ℝ) / 2 + (altPhillipsExponent γ - 1)) * C_b)
    (hwTil_grad : ‖W1p.gradient (W1p.restrictL halfBall_le_unitBall
      (rescaledUnitBallW1p w x₀ (2 * ρ) (by positivity) hball
        ((2 * ρ) ^ (-altPhillipsExponent γ)) 0))‖ ≤ C_b) :
    ρ ^ (1 - (altPhillipsExponent γ - 1)) * (cH * u₀) ^ (γ - 1) = T₁ ∧
      ρ * ((Real.toNNReal ((1 - γ) * (cH * u₀) ^ (γ - 2) * (2 * L_hol * ρ)) : ℝ≥0) : ℝ) = T₂ ∧
      ρ ^ (-(d : ℝ) / 2 - (altPhillipsExponent γ - 1)) *
        ‖W1p.gradient (W1p.restrictL hBρ w)‖ ≤ T₃ := by
  set β : ℝ := altPhillipsExponent γ
  have h1a : 1 - (β - 1) = 2 - β := by ring
  have hT1_eq : ρ ^ (1 - (β - 1)) * (cH * u₀) ^ (γ - 1) = T₁ := by
    rw [h1a, hu₀_eq, Real.mul_rpow hcH.le (by positivity),
      Real.mul_rpow (Real.rpow_nonneg hη₂.le _) (Real.rpow_nonneg hρ.le _),
      ← Real.rpow_mul hη₂.le, ← Real.rpow_mul hρ.le]
    have hexp : 2 - β + β * (γ - 1) = 0 := altPhillipsExponent_pos_scaling_eq (by linarith)
    calc ρ ^ (2 - β) * (cH ^ (γ - 1) * (η₂ ^ (-β * (γ - 1)) * ρ ^ (β * (γ - 1))))
        = cH ^ (γ - 1) * η₂ ^ (-β * (γ - 1)) * (ρ ^ (2 - β) * ρ ^ (β * (γ - 1))) := by ring
      _ = T₁ * ρ ^ (2 - β + β * (γ - 1)) := by rw [hT₁, ← Real.rpow_add hρ]
      _ = T₁ := by rw [hexp, Real.rpow_zero, mul_one]
  have hT2_eq : ρ * ((Real.toNNReal ((1 - γ) * (cH * u₀) ^ (γ - 2) * (2 * L_hol * ρ)) :
      ℝ≥0) : ℝ) = T₂ := by
    have h1γ : 0 ≤ 1 - γ := sub_nonneg.2 hγ1.le
    rw [Real.coe_toNNReal _ (by positivity), hu₀_eq,
      Real.mul_rpow hcH.le (by positivity),
      Real.mul_rpow (Real.rpow_nonneg hη₂.le _) (Real.rpow_nonneg hρ.le _),
      ← Real.rpow_mul hη₂.le, ← Real.rpow_mul hρ.le]
    have hβ_eq : β = 2 / (2 - γ) := altPhillipsExponent_def γ
    have h2γ : 2 - γ ≠ 0 := by linarith
    have hexp1 : -β * (γ - 2) = 2 := by rw [hβ_eq]; field_simp [h2γ]; ring
    have hexp2 : β * (γ - 2) + 2 = 0 := by rw [hβ_eq]; field_simp [h2γ]; ring
    calc ρ * ((1 - γ) * (cH ^ (γ - 2) * (η₂ ^ (-β * (γ - 2)) * ρ ^ (β * (γ - 2)))) *
            (2 * L_hol * ρ))
        = (1 - γ) * cH ^ (γ - 2) * (2 * L_hol) * η₂ ^ (-β * (γ - 2)) *
            (ρ ^ (β * (γ - 2)) * ρ ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
      _ = (1 - γ) * cH ^ (γ - 2) * (2 * L_hol) * η₂ ^ (2 : ℝ) *
            ρ ^ (β * (γ - 2) + 2) := by rw [hexp1, ← Real.rpow_add hρ]
      _ = T₂ := by rw [hexp2, Real.rpow_zero, mul_one, hT₂]; norm_num
  refine ⟨hT1_eq, hT2_eq, ?_⟩
  have hr : 0 < 2 * ρ := by positivity
  have hσ : 0 < (2 * ρ) ^ (-β) := Real.rpow_pos_of_pos hr _
  have hgrad_scale := norm_gradient_restrict_ball_rescaled w x₀ hρ hball hσ hBρ_coe hBρ
  have hsr : ((2 * ρ) ^ (-β) * (2 * ρ))⁻¹ = (2 * ρ) ^ (β - 1) := by
    have h1 : (2 * ρ) ^ (-β) * (2 * ρ) = (2 * ρ) ^ (1 - β) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (2 * ρ)]
      rw [← Real.rpow_add hr]
      ring_nf
    rw [h1, ← Real.rpow_neg hr.le, neg_sub]
  have hpow_comb : (2 * ρ) ^ ((d : ℝ) / 2) * (2 * ρ) ^ (β - 1) =
      (2 : ℝ) ^ ((d : ℝ) / 2 + (β - 1)) * ρ ^ ((d : ℝ) / 2 + (β - 1)) := by
    rw [← Real.rpow_add hr, Real.mul_rpow zero_le_two hρ.le]
  have hρ_cancel : ρ ^ (-(d : ℝ) / 2 - (β - 1)) * ρ ^ ((d : ℝ) / 2 + (β - 1)) = 1 := by
    rw [← Real.rpow_add hρ]
    have hexp : -(d : ℝ) / 2 - (β - 1) + ((d : ℝ) / 2 + (β - 1)) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  rw [hgrad_scale, hsr, hpow_comb]
  calc ρ ^ (-(d : ℝ) / 2 - (β - 1)) *
        ((2 : ℝ) ^ ((d : ℝ) / 2 + (β - 1)) * ρ ^ ((d : ℝ) / 2 + (β - 1)) *
          ‖W1p.gradient (W1p.restrictL halfBall_le_unitBall
            (rescaledUnitBallW1p w x₀ (2 * ρ) (by positivity) hball ((2 * ρ) ^ (-β)) 0))‖)
      = (2 : ℝ) ^ ((d : ℝ) / 2 + (β - 1)) *
          (ρ ^ (-(d : ℝ) / 2 - (β - 1)) * ρ ^ ((d : ℝ) / 2 + (β - 1))) *
          ‖W1p.gradient (W1p.restrictL halfBall_le_unitBall
            (rescaledUnitBallW1p w x₀ (2 * ρ) (by positivity) hball ((2 * ρ) ^ (-β)) 0))‖ := by ring
    _ = (2 : ℝ) ^ ((d : ℝ) / 2 + (β - 1)) *
          ‖W1p.gradient (W1p.restrictL halfBall_le_unitBall
            (rescaledUnitBallW1p w x₀ (2 * ρ) (by positivity) hball ((2 * ρ) ^ (-β)) 0))‖ := by
        rw [hρ_cancel, mul_one]
    _ ≤ T₃ := by rw [hT₃]; exact mul_le_mul_of_nonneg_left hwTil_grad (by positivity)

private lemma gradient_norm_at_center_of_scale {d : ℕ}
    {Bρ : Opens (EuclideanSpace ℝ (Fin d))} {wB : W1p volume Bρ 2}
    {uStar : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hρ : 0 < ρ)
    (hB_half : Metric.ball x₀ (ρ / 2) ⊆ (Bρ : Set (EuclideanSpace ℝ (Fin d))))
    {gStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg_ae : (W1p.gradient wB : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict Bρ] gStar)
    (hg_eq : ∀ y ∈ Metric.ball x₀ (ρ / 2), gradient uStar y = gStar y)
    {C_grad : ℝ} (hC_grad : 0 ≤ C_grad) {α : ℝ≥0} (hα : 0 < α)
    (hg_hol : HolderOnWith C_grad.toNNReal α gStar (Metric.ball x₀ (ρ / 2)))
    {T₃ V_half : ℝ} (hT₃ : 0 ≤ T₃) (hV_half : V_half =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
    (hgrad_le : ρ ^ (-(d : ℝ) / 2 - (α : ℝ)) * ‖W1p.gradient wB‖ ≤ T₃) :
    ‖gradient uStar x₀‖ ≤ (T₃ / √V_half + C_grad) * ρ ^ (α : ℝ) := by
  have hV_pos : 0 < V_half := hV_half ▸ measureReal_ball_pos volume 0 (by norm_num)
  have hgrad_hol : HolderOnWith C_grad.toNNReal α
      (gradient uStar) (Metric.ball x₀ (ρ / 2)) :=
    fun x hx y hy => by rw [hg_eq x hx, hg_eq y hy]; exact hg_hol x hx y hy
  set G_L2 : ℝ := (T₃ / √V_half) * ρ ^ (α : ℝ)
  have hG_L2 : 0 ≤ G_L2 := by positivity
  have hg_L2 : ∫ y in Metric.ball x₀ (ρ / 2), ‖gradient uStar y‖ ^ 2 ≤
      G_L2 ^ 2 * ρ ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
    have hgrad_norm_le : ‖W1p.gradient wB‖ ≤ T₃ * ρ ^ ((d : ℝ) / 2 + (α : ℝ)) := by
      have hrpow_eq : ρ ^ ((d : ℝ) / 2 + (α : ℝ)) = (ρ ^ (-(d : ℝ) / 2 - (α : ℝ)))⁻¹ := by
        rw [← Real.rpow_neg hρ.le]
        ring_nf
      rw [hrpow_eq, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hρ _), mul_comm]
      exact hgrad_le
    have hint_grad : IntegrableOn (fun y => ‖W1p.gradient wB y‖ ^ 2) Bρ volume :=
      (Lp.memLp (W1p.gradient wB)).integrable_norm_pow two_ne_zero
    have hsub_int : ∫ y in Metric.ball x₀ (ρ / 2), ‖gradient uStar y‖ ^ 2 ≤
        ‖W1p.gradient wB‖ ^ 2 := by
      have h1 : ∫ y in Metric.ball x₀ (ρ / 2), ‖gradient uStar y‖ ^ 2 =
          ∫ y in Metric.ball x₀ (ρ / 2), ‖W1p.gradient wB y‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hB_half hg_ae.symm,
          ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy1 hy2
        rw [hg_eq y hy2, hy1]
      rw [h1, ← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_mono_measure (Measure.restrict_mono_set volume hB_half)
        (ae_of_all _ fun _ => sq_nonneg _) hint_grad
    have hrpow_sq : (ρ ^ ((d : ℝ) / 2 + (α : ℝ))) ^ 2 = ρ ^ d * (ρ ^ (α : ℝ)) ^ 2 := by
      rw [← Real.rpow_two (ρ ^ ((d : ℝ) / 2 + (α : ℝ))), ← Real.rpow_two (ρ ^ (α : ℝ)),
        ← Real.rpow_mul hρ.le, ← Real.rpow_mul hρ.le, ← Real.rpow_natCast ρ d,
        ← Real.rpow_add hρ]
      ring_nf
    calc ∫ y in Metric.ball x₀ (ρ / 2), ‖gradient uStar y‖ ^ 2
        ≤ ‖W1p.gradient wB‖ ^ 2 := hsub_int
      _ ≤ (T₃ * ρ ^ ((d : ℝ) / 2 + (α : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hgrad_norm_le 2
      _ = G_L2 ^ 2 * ρ ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
          dsimp [G_L2]
          rw [← hV_half, mul_pow, hrpow_sq, mul_pow, div_pow, Real.sq_sqrt hV_pos.le]
          field_simp
  exact (norm_gradient_at_center_le_of_holderOnWith hρ hC_grad hα hgrad_hol hG_L2 hg_L2).trans_eq
    (by dsimp [G_L2]; ring)

private lemma pos_ball_c1_and_center_bound {d : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hρ : 0 < ρ)
    {Bρ : Opens (EuclideanSpace ℝ (Fin d))}
    (hBρ_coe : (Bρ : Set (EuclideanSpace ℝ (Fin d))) = Metric.ball x₀ ρ)
    (wB : W1p volume Bρ 2) {uStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (huStar_cont : ContinuousOn uStar (Metric.ball x₀ ρ))
    (huB_ae : (W1p.value wB : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Bρ] uStar)
    {α : ℝ≥0} (hα : 0 < α) {C_grad T₃ V_half : ℝ}
    (hC_grad : 0 ≤ C_grad) (hT₃ : 0 ≤ T₃)
    (hV_half : V_half = volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)))
    (hg_hol : HolderOnWith C_grad.toNNReal α
      (preciseRepresentative volume (W1p.gradient wB)) (Metric.ball x₀ (ρ / 2)))
    (hgrad_le : ρ ^ (-(d : ℝ) / 2 - (α : ℝ)) * ‖W1p.gradient wB‖ ≤ T₃) :
    ContDiffOn ℝ 1 uStar (Metric.ball x₀ (ρ / 2)) ∧
      HolderOnWith C_grad.toNNReal α (gradient uStar) (Metric.ball x₀ (ρ / 2)) ∧
      ‖gradient uStar x₀‖ ≤ (T₃ / √V_half + C_grad) * ρ ^ (α : ℝ) := by
  let B_half : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨Metric.ball x₀ (ρ / 2), Metric.isOpen_ball⟩
  have hB_half : B_half ≤ Bρ := by
    rw [← SetLike.coe_subset_coe, hBρ_coe]
    exact Metric.ball_subset_ball (half_le_self hρ.le)
  have hgB_ae : (W1p.gradient wB : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict Bρ] preciseRepresentative volume (W1p.gradient wB) :=
    ae_eq_restrict_preciseRepresentative Bρ.isOpen
      (MeasureTheory.Lp.locallyIntegrableOn (W1p.gradient wB) one_le_two)
  have hu_half_ae : (W1p.value (W1p.restrictL hB_half wB) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict B_half] uStar :=
    (W1p.value_restrictL_ae hB_half wB).trans
      (ae_restrict_of_ae_restrict_of_subset hB_half huB_ae)
  have hg_half_ae : (W1p.gradient (W1p.restrictL hB_half wB) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict B_half]
      preciseRepresentative volume (W1p.gradient wB) :=
    (W1p.gradient_restrictL_ae hB_half wB).trans
      (ae_restrict_of_ae_restrict_of_subset hB_half hgB_ae)
  have hu_cont_half : ContinuousOn uStar B_half :=
    huStar_cont.mono (Metric.ball_subset_ball (half_le_self hρ.le))
  obtain ⟨hcd, hgrad_eq⟩ := contDiffOn_one_of_continuousOn_gradient
    hu_cont_half hu_half_ae (hg_hol.continuousOn (NNReal.coe_pos.2 hα)) hg_half_ae
  refine ⟨hcd, ?_, ?_⟩
  · exact fun x hx y hy => by rw [hgrad_eq x hx, hgrad_eq y hy]; exact hg_hol x hx y hy
  · exact gradient_norm_at_center_of_scale hρ (Metric.ball_subset_ball (half_le_self hρ.le) |>.trans
      hBρ_coe.symm.subset) hgB_ae hgrad_eq hC_grad hα hg_hol hT₃ hV_half hgrad_le

/-- **Interior `C^{1,β-1}` gradient regularity and bound on positivity balls.**
For `0 < d`, `γ ∈ (0, 1)`, `0 < cH ≤ C_H`, and `0 < η₂`, there exist constants `C_grad > 0`
and `C_pt > 0` depending only on `d, γ, cH, C_H, η₂` such that for any `lam ∈ Set.Icc (0 : ℝ) 1`,
any minimizer `w ∈ W^{1,2}(unitBallOpens (EuclideanSpace ℝ (Fin d)))` of
`perturbedDirichletEnergy (fun _ z => (max z 0) ^ γ) lam (unitBallOpens ...)`, and any `x₀` with
`0 < u*(x₀)` and `dist x₀ 0 + 2 * ρ ≤ 1` where `ρ = η₂ * u*(x₀) ^ (1 / altPhillipsExponent γ)`:
if `cH * u*(x₀) ≤ u*(y) ≤ C_H * u*(x₀)` on `Metric.ball x₀ (2 * ρ)`, then `u*` is `C¹` on
`Metric.ball x₀ (ρ / 2)`, `gradient u*` is `(altPhillipsExponent γ - 1)`-Hölder on
`Metric.ball x₀ (ρ / 2)` with constant `C_grad`, and
`‖gradient u* x₀‖ ≤ C_pt * ρ ^ (altPhillipsExponent γ - 1)`. -/
theorem gradient_holder_and_norm_on_pos_ball {d : ℕ} (hd : 0 < d)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {cH C_H : ℝ} (hcH : 0 < cH) (hcCH : cH ≤ C_H) {η₂ : ℝ} (hη₂ : 0 < η₂) :
    ∃ C_grad : ℝ, 0 < C_grad ∧ ∃ C_pt : ℝ, 0 < C_pt ∧
      ∀ {lam : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 →
        ∀ {w : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2},
          IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam
            (unitBallOpens (EuclideanSpace ℝ (Fin d))) w →
          ∀ {x₀ : EuclideanSpace ℝ (Fin d)},
            0 < preciseRepresentative volume (W1p.value w) x₀ →
            dist x₀ 0 +
              2 * (η₂ * (preciseRepresentative volume (W1p.value w) x₀) ^
                (1 / altPhillipsExponent γ)) ≤ 1 →
            (W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ)
              =ᵐ[volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d)))]
              preciseRepresentative volume (W1p.value w) →
            (∀ y ∈ Metric.ball x₀
                (2 * (η₂ * (preciseRepresentative volume (W1p.value w) x₀) ^
                  (1 / altPhillipsExponent γ))),
              cH * preciseRepresentative volume (W1p.value w) x₀ ≤
                preciseRepresentative volume (W1p.value w) y ∧
              preciseRepresentative volume (W1p.value w) y ≤
                C_H * preciseRepresentative volume (W1p.value w) x₀) →
            ContDiffOn ℝ 1 (preciseRepresentative volume (W1p.value w))
              (Metric.ball x₀
                ((η₂ * (preciseRepresentative volume (W1p.value w) x₀) ^
                  (1 / altPhillipsExponent γ)) / 2)) ∧
            HolderOnWith C_grad.toNNReal
              ⟨altPhillipsExponent γ - 1, (altPhillipsExponent_sub_one_pos hγ0 hγ1).le⟩
              (gradient (preciseRepresentative volume (W1p.value w)))
              (Metric.ball x₀
                ((η₂ * (preciseRepresentative volume (W1p.value w) x₀) ^
                  (1 / altPhillipsExponent γ)) / 2)) ∧
            ‖gradient (preciseRepresentative volume (W1p.value w)) x₀‖ ≤
              C_pt * (η₂ * (preciseRepresentative volume (W1p.value w) x₀) ^
                (1 / altPhillipsExponent γ)) ^ (altPhillipsExponent γ - 1) := by
  set β : ℝ := altPhillipsExponent γ
  have hβ_pos : 0 < β := altPhillipsExponent_pos hγ1
  have hα0 : 0 < β - 1 := altPhillipsExponent_sub_one_pos hγ0 hγ1
  have hα1 : β - 1 < 1 := altPhillipsExponent_sub_one_lt_one hγ1
  set α : ℝ≥0 := ⟨β - 1, hα0.le⟩
  have hα_pos : 0 < α := NNReal.coe_pos.1 hα0
  have hα_lt : α < 1 := NNReal.coe_lt_coe.1 hα1
  have hC_H : 0 < C_H := hcH.trans_le hcCH
  obtain ⟨M_w, hM_w_eq⟩ : ∃ M_w : ℝ, M_w = C_H * (2 * η₂) ^ (-β) := ⟨_, rfl⟩
  have hM_w : 0 < M_w := by rw [hM_w_eq]; positivity
  obtain ⟨C_hol, hC_hol, hholder_cor⟩ := holder_cor_lambda hd hγ0 hγ1 hα0 hα1
  obtain ⟨L_hol, hL_hol_eq⟩ : ∃ L_hol : ℝ, L_hol =
      (C_hol / 2) * (1 + M_w * √(volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))) :=
    ⟨_, rfl⟩
  have hL_hol : 0 < L_hol := by rw [hL_hol_eq]; positivity
  obtain ⟨C_b, hC_b, hgrad_half⟩ := norm_gradient_restrict_halfBall_le hd hγ0 hγ1 hM_w.le
  obtain ⟨C_poiss, hC_poiss, hpoiss⟩ :=
    exists_holderOnWith_gradient_ball_of_poisson hd hα_pos hα_lt
  obtain ⟨T₁, hT₁_eq⟩ : ∃ T₁ : ℝ, T₁ = cH ^ (γ - 1) * η₂ ^ (-β * (γ - 1)) := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂_eq⟩ : ∃ T₂ : ℝ,
      T₂ = (1 - γ) * cH ^ (γ - 2) * (2 * L_hol) * η₂ ^ 2 := ⟨_, rfl⟩
  obtain ⟨T₃, hT₃_eq⟩ : ∃ T₃ : ℝ, T₃ = (2 : ℝ) ^ ((d : ℝ) / 2 + (β - 1)) * C_b := ⟨_, rfl⟩
  have hT₁_pos : 0 < T₁ := by rw [hT₁_eq]; positivity
  have hT₂_pos : 0 < T₂ := by rw [hT₂_eq]; have h1γ : 0 < 1 - γ := sub_pos.2 hγ1; positivity
  have hT₃_pos : 0 < T₃ := by rw [hT₃_eq]; positivity
  obtain ⟨C_grad, hC_grad_eq⟩ : ∃ C_grad : ℝ, C_grad = C_poiss * (T₁ + T₂ + T₃) := ⟨_, rfl⟩
  have hC_grad : 0 < C_grad := by rw [hC_grad_eq]; positivity
  obtain ⟨V_half, hV_half_eq⟩ : ∃ V_half : ℝ,
      V_half = volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := ⟨_, rfl⟩
  have hV_half : 0 < V_half := by
    rw [hV_half_eq]
    exact measureReal_ball_pos volume 0 (by norm_num)
  obtain ⟨C_pt, hC_pt_eq⟩ : ∃ C_pt : ℝ, C_pt = T₃ / √V_half + C_grad := ⟨_, rfl⟩
  have hC_pt : 0 < C_pt := by rw [hC_pt_eq]; positivity
  refine ⟨C_grad, hC_grad, C_pt, hC_pt, ?_⟩
  intro lam hlam w hmin x₀ hu₀ hball hw_ae hu_harnack
  set uStar := preciseRepresentative volume (W1p.value w)
  set ρ : ℝ := η₂ * (uStar x₀) ^ (1 / β)
  have hρ : 0 < ρ := by positivity
  have hu₀_eq : uStar x₀ = η₂ ^ (-β) * ρ ^ β := by
    have hrpow : (uStar x₀) ^ (1 / β) = ρ / η₂ := by dsimp [ρ]; field_simp [hη₂.ne']
    calc uStar x₀ = ((uStar x₀) ^ (1 / β)) ^ β := by
          rw [← Real.rpow_mul hu₀.le, one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
      _ = (ρ / η₂) ^ β := by rw [hrpow]
      _ = η₂ ^ (-β) * ρ ^ β := by
          rw [div_eq_mul_inv, Real.mul_rpow hρ.le (inv_nonneg.2 hη₂.le),
            Real.inv_rpow hη₂.le, ← Real.rpow_neg hη₂.le, mul_comm]
  have hσu₀ : (2 * ρ) ^ (-β) * uStar x₀ * C_H = M_w := by
    calc (2 * ρ) ^ (-β) * uStar x₀ * C_H
        = (2 * ρ) ^ (-β) * (η₂ ^ (-β) * ρ ^ β) * C_H := by rw [hu₀_eq]
      _ = C_H * ((2 ^ (-β) * η₂ ^ (-β)) * (ρ ^ (-β) * ρ ^ β)) := by
          rw [Real.mul_rpow zero_le_two hρ.le]; ring
      _ = C_H * ((2 * η₂) ^ (-β) * ρ ^ (-β + β)) := by
          rw [← Real.mul_rpow zero_le_two hη₂.le, ← Real.rpow_add hρ]
      _ = M_w := by rw [neg_add_cancel, Real.rpow_zero, mul_one, hM_w_eq]
  set wTil : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2 :=
    rescaledUnitBallW1p w x₀ (2 * ρ) (by positivity) hball ((2 * ρ) ^ (-β)) 0
  have hwTil_min : IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam
      (unitBallOpens (EuclideanSpace ℝ (Fin d))) wTil :=
    isPerturbedDirichletMinimizer_altPhillips_rescaledUnitBallW1p hγ0 hγ1 hmin (by positivity) hball
  obtain ⟨hwTil_bd, _⟩ := rescaledUnitBallW1p_abs_le_and_L2_le w x₀ hρ hball
    hcH hM_w.le hu₀ hw_ae hσu₀ hu_harnack
  obtain ⟨_, hwTil_holder, hwTil_cont, _, _⟩ := hholder_cor hlam hwTil_min
  have hwTil_holder' : HolderOnWith L_hol.toNNReal α
      (preciseRepresentative volume (W1p.value wTil))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
    refine hwTil_holder.mono_const (Real.toNNReal_le_toNNReal ?_)
    rw [hL_hol_eq]
    gcongr
  obtain ⟨huStar_cont, huStar_holder⟩ :=
    pullback_holderOnWith_of_rescaled w x₀ hρ hball rfl hL_hol.le hwTil_cont hwTil_holder'
  let Bρ : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball x₀ ρ, Metric.isOpen_ball⟩
  have hBρ : Bρ ≤ unitBallOpens (EuclideanSpace ℝ (Fin d)) :=
    openBall_le_unitBall_of_dist_add_le (by linarith)
  have huStar_low : ∀ y ∈ Metric.ball x₀ ρ, cH * uStar x₀ ≤ uStar y := fun y hy =>
    (hu_harnack y (Metric.ball_subset_ball (by linarith) hy)).1
  have hu_pos_ae : ∀ᵐ y ∂volume.restrict Bρ, cH * uStar x₀ ≤ W1p.value w y := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBρ hw_ae,
      ae_restrict_mem Bρ.isOpen.measurableSet] with y hy1 hy2
    rw [hy1]
    exact huStar_low y hy2
  have hu_weak : ∀ φ : 𝓓(Bρ, ℝ),
      energyFormH1 (fun _ => 1) 0 0 (W1p.restrictL hBρ w) (W1p.ofTestFunctionₗ volume Bρ 2 φ) =
        ∫ y in Bρ, (-(lam * γ / 2) * (uStar y) ^ (γ - 1)) * φ y :=
    weakPoisson_of_isPerturbedDirichletMinimizer_pos hγ0 hγ1 hmin hBρ
      (mul_pos hcH hu₀) hu_pos_ae huStar_cont (ae_restrict_of_ae_restrict_of_subset hBρ hw_ae)
  obtain ⟨hf_cont, hf_bd, hf_hol⟩ := holderOnWith_forcing_pos_ball hγ0 hγ1 hlam
    (mul_pos hcH hu₀) (by positivity) huStar_low huStar_cont huStar_holder
  have hpoiss_res := hpoiss (u := W1p.restrictL hBρ w) hρ
    (Real.rpow_nonneg (mul_pos hcH hu₀).le _) hf_cont hf_bd hf_hol hu_weak
  obtain ⟨hT1, hT2, hT3⟩ := poisson_rhs_terms_le w x₀ hγ0 hγ1 hρ hu₀ hcH hη₂ hL_hol.le
    hball rfl hBρ hu₀_eq hT₁_eq hT₂_eq hT₃_eq (hgrad_half hlam hwTil_min hwTil_bd)
  have hα_coe : (α : ℝ) = altPhillipsExponent γ - 1 := rfl
  have hgStar_hol : HolderOnWith C_grad.toNNReal α
      (preciseRepresentative volume (W1p.gradient (W1p.restrictL hBρ w)))
      (Metric.ball x₀ (ρ / 2)) := by
    refine hpoiss_res.mono_const (Real.toNNReal_le_toNNReal ?_)
    have hsum_le : ρ ^ (1 - (α : ℝ)) * (cH * uStar x₀) ^ (γ - 1) +
        ρ * ((Real.toNNReal ((1 - γ) * (cH * uStar x₀) ^ (γ - 2) * (2 * L_hol * ρ)) :
          ℝ≥0) : ℝ) +
        ρ ^ (-(d : ℝ) / 2 - (α : ℝ)) * ‖W1p.gradient (W1p.restrictL hBρ w)‖ ≤ T₁ + T₂ + T₃ := by
      rw [hα_coe, hT1, hT2]
      exact add_le_add le_rfl hT3
    rw [hC_grad_eq]
    exact mul_le_mul_of_nonneg_left hsum_le hC_poiss.le
  have huB_ae : (W1p.value (W1p.restrictL hBρ w) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Bρ] uStar :=
    (W1p.value_restrictL_ae hBρ w).trans (ae_restrict_of_ae_restrict_of_subset hBρ hw_ae)
  have hgrad_le' : ρ ^ (-(d : ℝ) / 2 - (α : ℝ)) * ‖W1p.gradient (W1p.restrictL hBρ w)‖ ≤ T₃ := by
    rw [hα_coe]
    exact hT3
  obtain ⟨hcd, hgh, hpt⟩ := pos_ball_c1_and_center_bound hρ rfl (W1p.restrictL hBρ w)
    huStar_cont huB_ae hα_pos hC_grad.le hT₃_pos.le hV_half_eq hgStar_hol hgrad_le'
  rw [hα_coe, ← hC_pt_eq] at hpt
  exact ⟨hcd, hgh, hpt⟩

end PositivityBallGradientHolder

end Papers.arxiv_2607_08685
