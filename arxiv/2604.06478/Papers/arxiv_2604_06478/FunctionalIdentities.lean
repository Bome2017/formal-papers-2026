module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Hamza, "On the blow-up of
   solutions to scale-invariant wave equations with damping and mass: Beyond the positive
   discriminant restriction", arXiv:2604.06478, https://arxiv.org/abs/2604.06478. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_06478/README.md.
-/

public import Papers.arxiv_2604_06478.Defs
public import Papers.arxiv_2604_06478.TestFunctions

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Weak Formulation Equivalence, Cone Localization, and Functional Identities

This module develops the weak-solution integration-by-parts identities, finite-speed-of-propagation
localization to separable test functions, differential-integral functional relations, and
localized Hölder lower bounds for scale-invariant damped wave equations in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2604_06478.integral_inner_w1pGradient_gradient_eq_neg_integral_value_laplacian`:
  spatial integration by parts pairing the weak gradient of an $H^1(\mathbb{R}^n)$ function
  against the gradient of a $C_0^\infty(\mathbb{R}^n)$ test function.
* `Papers.arxiv_2604_06478.EnergySolution.weak_eq_bis_iff`,
  `Papers.arxiv_2604_06478.EnergySolution.weak_eq_bis`: equivalence between the energy-solution
  weak formulation and its integrated-by-parts adjoint formulation.
* `Papers.arxiv_2604_06478.EnergySolution.weak_eq_bis_testPsi_of_hasConeSupport`: localization
  of the adjoint weak formulation to the non-compactly-supported separable test function
  $\psi_d^\eta$ under forward light-cone support.
* `Papers.arxiv_2604_06478.functionalF`, `Papers.arxiv_2604_06478.functionalG`,
  `Papers.arxiv_2604_06478.nonlinearSlice`: weighted spatial integrals $\mathcal{F}_d^\eta(t)$,
  $\mathcal{G}_d^\eta(t)$, and $\int_{\mathbb{R}^n} |\partial_t u(x, t)|^p \psi_d^\eta(x, t)\,dx$.
* `Papers.arxiv_2604_06478.hasDerivWithinAt_functionalF`,
  `Papers.arxiv_2604_06478.functional_integral_eq09`,
  `Papers.arxiv_2604_06478.functional_diff_integral_eq6`,
  `Papers.arxiv_2604_06478.functional_volterra_eq5bis`,
  `Papers.arxiv_2604_06478.exists_nonlinearSlice_ge_rpow_functionalG`: time derivative of
  $\mathcal{F}_d^\eta$, Volterra differential-integral identities, and localized Hölder bound.

## Source correspondence

* Section 2 (`\eqref{energysol2}`, `\eqref{energysol2-bis}`, lines 174–228):
  `integral_inner_w1pGradient_gradient_eq_neg_integral_value_laplacian`,
  `EnergySolution.weak_eq_bis_iff`, `EnergySolution.weak_eq_bis`.
* Section 3 (`\eqref{wF1def}`, `\eqref{e0}`, `\eqref{eq09}`, `\eqref{deriv}`, `\eqref{eq6}`,
  `\eqref{wF2def}`, `\eqref{eq5bis}`, lines 342–538):
  `EnergySolution.weak_eq_bis_testPsi_of_hasConeSupport`, `functionalF`, `functionalG`,
  `nonlinearSlice`, `hasDerivWithinAt_functionalF`, `functional_integral_eq09`,
  `functional_diff_integral_eq6`, `functional_volterra_eq5bis`.
* Section 4 (`\eqref{vt09}`, lines 696–702): `exists_nonlinearSlice_ge_rpow_functionalG`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_06478

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff InnerProductSpace Laplacian Topology

/-! ### Private cutoff, integrability, and `L^2` calculus helpers -/

private theorem ae_eq_restrict_top {n : ℕ} {α : Type*} {f₁ f₂ : Space n → α} :
    (f₁ =ᵐ[(volume : Measure (Space n)).restrict ((⊤ : Opens (Space n)) : Set (Space n))] f₂) ↔
      f₁ =ᵐ[(volume : Measure (Space n))] f₂ := by
  rw [restrict_top_volume]

private theorem integrable_mul_of_locallyIntegrable_of_hasCompactSupport {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space n → E} {g : Space n → ℝ}
    (hf : LocallyIntegrable f (volume : Measure (Space n)))
    (hg_cont : Continuous g) (hg_cs : HasCompactSupport g) :
    Integrable (fun x ↦ g x • f x) (volume : Measure (Space n)) := by
  set K : Set (Space n) := tsupport g
  have hK_meas : MeasurableSet K := hg_cs.isClosed.measurableSet
  obtain ⟨C, hC⟩ := hg_cs.exists_bound_of_continuousOn hg_cont.continuousOn
  have hon : IntegrableOn (fun x ↦ g x • f x) K volume := by
    refine Integrable.mono' ((hf.integrableOn_isCompact hg_cs).norm.const_mul C)
      (hg_cont.aestronglyMeasurable.restrict.smul
        (hf.integrableOn_isCompact hg_cs).aestronglyMeasurable) ?_
    rw [ae_restrict_iff' hK_meas]
    exact ae_of_all _ fun x hxK ↦ by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hC x hxK) (norm_nonneg _)
  refine ((integrable_indicator_iff hK_meas).mpr hon).congr (ae_of_all _ fun x ↦ ?_)
  by_cases hxK : x ∈ K
  · simp [hxK]
  · simp [hxK, image_eq_zero_of_notMem_tsupport hxK]

private theorem integrable_of_ae_closedBall_zero_of_continuous {n : ℕ} {R : ℝ} (v : L2Space n)
    (hv : ∀ᵐ x ∂(volume : Measure (Space n)), R < ‖x‖ → v x = 0)
    {ψ : Space n → ℝ} (hψ : Continuous ψ) :
    Integrable (fun x ↦ v x * ψ x) (volume : Measure (Space n)) := by
  refine integrable_mul_of_ae_ball_zero_of_continuous (R := R + 1) v ?_ hψ
  filter_upwards [hv] with x hx hx_not
  have hle : R + 1 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx_not
  exact hx (by linarith)

private theorem integrable_slice_prod_cs {n : ℕ} {u : Space n → ℝ}
    (hu : LocallyIntegrable u (volume : Measure (Space n))) {Ψ : Space n × ℝ → ℝ}
    (hΨ_cd : ContDiff ℝ ∞ Ψ) (hΨ_cs : HasCompactSupport Ψ) (s : ℝ) :
    Integrable (fun x ↦ u x * Ψ (x, s)) (volume : Measure (Space n)) := by
  simpa [smul_eq_mul, mul_comm] using integrable_mul_of_locallyIntegrable_of_hasCompactSupport
    hu (hΨ_cd.comp (contDiff_id.prodMk contDiff_const)).continuous
    (HasCompactSupport.of_support_subset_isCompact (hΨ_cs.image continuous_fst)
      fun x hx ↦ ⟨(x, s), subset_tsupport _ hx, rfl⟩)

private theorem exists_radius_of_hasCompactSupport_prod {n : ℕ} {Ψ : Space n × ℝ → ℝ}
    (hΨ_cs : HasCompactSupport Ψ) : ∃ M > 0, ∀ x s, M < ‖x‖ → Ψ (x, s) = 0 := by
  obtain ⟨M₀, hM₀⟩ := (hΨ_cs.image continuous_fst).isBounded.exists_norm_le
  refine ⟨max M₀ 1, by positivity, fun x s hgt ↦ ?_⟩
  by_contra hne
  have hle : ‖x‖ ≤ max M₀ 1 :=
    (hM₀ x ⟨(x, s), subset_tsupport Ψ hne, rfl⟩).trans (le_max_left M₀ 1)
  linarith

private theorem fderiv_comp_prod_left {n : ℕ} {g : Space n × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (x v : Space n) (s : ℝ) :
    fderiv ℝ (fun y ↦ g (y, s)) x v = fderiv ℝ g (x, s) (v, 0) := by
  have hlin : HasFDerivAt (fun y : Space n ↦ (y, s))
      ((ContinuousLinearMap.id ℝ (Space n)).prod (0 : Space n →L[ℝ] ℝ)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)
  have hcomp := ((hg.differentiable (by decide) (x, s)).hasFDerivAt.comp x hlin).fderiv
  exact DFunLike.congr_fun hcomp v

private theorem contDiff_timeDeriv_prod {n : ℕ} {Ψ : Space n × ℝ → ℝ} (hΨ_cd : ContDiff ℝ ∞ Ψ) :
    ContDiff ℝ ∞ (fun q : Space n × ℝ ↦ deriv (fun τ ↦ Ψ (q.1, τ)) q.2) := by
  have heq : (fun q : Space n × ℝ ↦ deriv (fun τ ↦ Ψ (q.1, τ)) q.2) =
      fun q ↦ fderiv ℝ Ψ q (0, 1) := by
    ext ⟨x, s⟩
    have hf : HasFDerivAt (fun τ : ℝ ↦ (x, τ))
        ((0 : ℝ →L[ℝ] Space n).prod (ContinuousLinearMap.id ℝ ℝ)) s :=
      (hasFDerivAt_const x s).prodMk (hasFDerivAt_id s)
    have hcomp := ((hΨ_cd.differentiable (by decide) (x, s)).hasFDerivAt.comp s hf).fderiv
    have h1 := DFunLike.congr_fun hcomp (1 : ℝ)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.id_apply, fderiv_eq_smul_deriv, one_smul] at h1
    exact h1
  rw [heq]; exact (hΨ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem hasCompactSupport_timeDeriv_prod {n : ℕ} {Ψ : Space n × ℝ → ℝ}
    (hΨ_cs : HasCompactSupport Ψ) :
    HasCompactSupport (fun q : Space n × ℝ ↦ deriv (fun τ ↦ Ψ (q.1, τ)) q.2) := by
  refine HasCompactSupport.of_support_subset_isCompact hΨ_cs fun ⟨x, s⟩ hx ↦ ?_
  by_contra hnot
  have hev : (fun τ ↦ Ψ (x, τ)) =ᶠ[𝓝 s] 0 := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      ((isOpen_compl_iff.mpr (isClosed_tsupport Ψ)).mem_nhds hnot)] with τ hτ
    exact image_eq_zero_of_notMem_tsupport hτ
  exact hx (by
    change deriv (fun τ ↦ Ψ (x, τ)) s = 0
    rw [hev.deriv_eq]; exact deriv_const s 0)

private theorem contDiff_spatialLaplacian_prod {n : ℕ} {Φ : Space n × ℝ → ℝ}
    (hΦ_cd : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (fun q : Space n × ℝ ↦ Δ (fun y ↦ Φ (y, q.2)) q.1) := by
  let b := stdOrthonormalBasis ℝ (Space n)
  have hD : ∀ i, ContDiff ℝ ∞ (fun p : Space n × ℝ ↦ fderiv ℝ Φ p (b i, 0)) := fun i ↦
    (hΦ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have heq : (fun q : Space n × ℝ ↦ Δ (fun y ↦ Φ (y, q.2)) q.1) =
      fun q ↦ ∑ i, fderiv ℝ (fun p : Space n × ℝ ↦ fderiv ℝ Φ p (b i, 0)) q (b i, 0) := by
    ext ⟨x, s⟩; dsimp only
    have hslice : ContDiff ℝ ∞ (fun y ↦ Φ (y, s)) :=
      hΦ_cd.comp (contDiff_id.prodMk contDiff_const)
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hslice.fderiv_right (m := 1) (by decide)).differentiable (by decide) x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : (fun y ↦ fderiv ℝ (fun z ↦ Φ (z, s)) y (b i)) =
        fun y ↦ fderiv ℝ Φ (y, s) (b i, 0) := funext fun y ↦ fderiv_comp_prod_left hΦ_cd y (b i) s
    rw [h1, fderiv_comp_prod_left (hD i) x (b i) s]
  rw [heq]
  exact ContDiff.sum fun i _ ↦ ((hD i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem hasCompactSupport_spatialLaplacian_prod {n : ℕ} {Φ : Space n × ℝ → ℝ}
    (hΦ_cs : HasCompactSupport Φ) :
    HasCompactSupport (fun q : Space n × ℝ ↦ Δ (fun y ↦ Φ (y, q.2)) q.1) := by
  refine HasCompactSupport.of_support_subset_isCompact hΦ_cs fun ⟨x, s⟩ hx ↦ ?_
  by_contra hnot
  have hev : (fun y ↦ Φ (y, s)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      ((isOpen_compl_iff.mpr (isClosed_tsupport Φ)).mem_nhds hnot)] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hx (by
    change Δ (fun y ↦ Φ (y, s)) x = 0
    have hfd : fderiv ℝ (fun y ↦ Φ (y, s)) =ᶠ[𝓝 x] fderiv ℝ (0 : Space n → ℝ) := hev.fderiv
    rw [TauCeti.laplacian_eq_traceL, hfd.fderiv_eq]; simp)

private theorem memLp_slice_prod {n : ℕ} (Ψ : Space n × ℝ → ℝ) (hΨ_cd : ContDiff ℝ ∞ Ψ)
    (hΨ_cs : HasCompactSupport Ψ) (s : ℝ) :
    MemLp (fun x ↦ Ψ (x, s)) 2
      ((volume : Measure (Space n)).restrict ((⊤ : Opens (Space n)) : Set (Space n))) := by
  rw [restrict_top_volume]
  exact (hΨ_cd.comp (contDiff_id.prodMk contDiff_const)).continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (hΨ_cs.image continuous_fst)
      fun x hx ↦ ⟨(x, s), subset_tsupport Ψ hx, rfl⟩)

private def toLpSlice {n : ℕ} (Ψ : Space n × ℝ → ℝ) (hΨ_cd : ContDiff ℝ ∞ Ψ)
    (hΨ_cs : HasCompactSupport Ψ) (s : ℝ) : L2Space n :=
  (memLp_slice_prod Ψ hΨ_cd hΨ_cs s).toLp (fun x ↦ Ψ (x, s))

private theorem toLpSlice_ae {n : ℕ} (Ψ : Space n × ℝ → ℝ) (hΨ_cd : ContDiff ℝ ∞ Ψ)
    (hΨ_cs : HasCompactSupport Ψ) (s : ℝ) :
    (toLpSlice Ψ hΨ_cd hΨ_cs s : Space n → ℝ) =ᵐ[volume] fun x ↦ Ψ (x, s) :=
  ae_eq_restrict_top.mp (MemLp.coeFn_toLp (memLp_slice_prod Ψ hΨ_cd hΨ_cs s))

private theorem inner_toLpSlice {n : ℕ} (v : L2Space n) (Ψ : Space n × ℝ → ℝ)
    (hΨ_cd : ContDiff ℝ ∞ Ψ) (hΨ_cs : HasCompactSupport Ψ) (s : ℝ) :
    ⟪v, toLpSlice Ψ hΨ_cd hΨ_cs s⟫_ℝ = ∫ x, v x * Ψ (x, s) := by
  simp only [L2.inner_def, restrict_top_volume]
  exact integral_congr_ae
    ((toLpSlice_ae Ψ hΨ_cd hΨ_cs s).mono fun x hx ↦ by simp [hx, mul_comm])

private theorem hasDerivAt_toLpSlice {n : ℕ} (Ψ : Space n × ℝ → ℝ) (hΨ_cd : ContDiff ℝ ∞ Ψ)
    (hΨ_cs : HasCompactSupport Ψ) (s : ℝ) :
    HasDerivAt (toLpSlice Ψ hΨ_cd hΨ_cs)
      (toLpSlice (fun q : Space n × ℝ ↦ deriv (fun τ ↦ Ψ (q.1, τ)) q.2)
        (contDiff_timeDeriv_prod hΨ_cd) (hasCompactSupport_timeDeriv_prod hΨ_cs) s) s := by
  set hdΨ_cd := contDiff_timeDeriv_prod hΨ_cd
  set hdΨ_cs := hasCompactSupport_timeDeriv_prod hΨ_cs
  set g := toLpSlice Ψ hΨ_cd hΨ_cs
  set g' := toLpSlice (fun q : Space n × ℝ ↦ deriv (fun τ ↦ Ψ (q.1, τ)) q.2) hdΨ_cd hdΨ_cs
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  obtain ⟨M, _, hM⟩ := exists_radius_of_hasCompactSupport_prod hΨ_cs
  set K : Set (Space n) := Metric.closedBall (0 : Space n) M
  have hK_cpct : IsCompact K := isCompact_closedBall 0 M
  have hK_meas : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  obtain ⟨C₀, hC₀⟩ := (hK_cpct.prod (isCompact_closedBall s 1)).exists_bound_of_continuousOn
    (contDiff_timeDeriv_prod hdΨ_cd).continuous.continuousOn
  set C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right C₀ 0
  have hbound : ∀ h : ℝ, ‖h‖ ≤ 1 →
      ‖g (s + h) - g s - h • g' s‖ ≤ C * (volume.real K) ^ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    intro h hh
    have hsh_ball : s + h ∈ Metric.closedBall s 1 := by
      simpa [Metric.mem_closedBall, dist_self_add_left] using hh
    have hdiff_ae : ((g (s + h) - g s - h • g' s : L2Space n) : Space n → ℝ) =ᵐ[volume]
        fun x ↦ Ψ (x, s + h) - Ψ (x, s) - h * deriv (fun τ ↦ Ψ (x, τ)) s := by
      filter_upwards [ae_eq_restrict_top.mp (Lp.coeFn_sub (g (s + h) - g s) (h • g' s)),
        ae_eq_restrict_top.mp (Lp.coeFn_sub (g (s + h)) (g s)),
        ae_eq_restrict_top.mp (Lp.coeFn_smul h (g' s)),
        toLpSlice_ae Ψ hΨ_cd hΨ_cs (s + h), toLpSlice_ae Ψ hΨ_cd hΨ_cs s,
        toLpSlice_ae _ hdΨ_cd hdΨ_cs s] with x h1 h2 h3 h4 h5 h6
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3; rw [h1, h2, h3, h4, h5, h6]
    have hptwise : ∀ x : Space n,
        ‖Ψ (x, s + h) - Ψ (x, s) - h * deriv (fun τ ↦ Ψ (x, τ)) s‖ ≤
          K.indicator (fun _ ↦ C * ‖h‖ ^ 2) x := by
      intro x
      by_cases hxK : x ∈ K
      · rw [Set.indicator_of_mem hxK, Real.norm_eq_abs]
        set F : ℝ → ℝ := fun τ ↦ Ψ (x, τ) - Ψ (x, s) - (τ - s) * deriv (fun r ↦ Ψ (x, r)) s
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun τ _ ↦ by
            have hd1 : HasDerivAt (fun r ↦ Ψ (x, r)) (deriv (fun r ↦ Ψ (x, r)) τ) τ :=
              ((hΨ_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable
                (by decide) τ).hasDerivAt
            have hd2 : HasDerivAt (fun r : ℝ ↦ (r - s) * deriv (fun u ↦ Ψ (x, u)) s)
                (1 * deriv (fun u ↦ Ψ (x, u)) s) τ := ((hasDerivAt_id' τ).sub_const s).mul_const _
            simpa [F] using ((hd1.sub_const (Ψ (x, s))).sub hd2).hasDerivWithinAt)
          (fun τ hτ ↦ by
            have hτ_ball : τ ∈ Metric.closedBall s 1 :=
              (convex_closedBall s 1).segment_subset
                (Metric.mem_closedBall_self zero_le_one) hsh_ball hτ
            have hseg : ∀ r ∈ segment ℝ s τ,
                ‖deriv (fun u ↦ deriv (fun v ↦ Ψ (x, v)) u) r‖ ≤ C := fun r hr ↦
              (hC₀ (x, r) ⟨hxK, (convex_closedBall s 1).segment_subset
                (Metric.mem_closedBall_self zero_le_one) hτ_ball hr⟩).trans (le_max_left C₀ 0)
            have hm2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (fun r _ ↦ ((hdΨ_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable
                (by decide) r).hasDerivAt.hasDerivWithinAt)
              hseg (convex_segment s τ) (left_mem_segment ℝ s τ) (right_mem_segment ℝ s τ)
            have hτs : ‖τ - s‖ ≤ ‖h‖ := by
              obtain ⟨a, b, ha, hb, hab, rfl⟩ := hτ
              have hsub : a • s + b • (s + h) - s = b * h := by
                simp only [smul_eq_mul]; linear_combination s * hab
              rw [hsub, norm_mul, Real.norm_of_nonneg hb]
              nlinarith [norm_nonneg h]
            exact hm2.trans (mul_le_mul_of_nonneg_left hτs hC_nn))
          (convex_segment s (s + h)) (left_mem_segment ℝ s (s + h))
          (right_mem_segment ℝ s (s + h))
        simp only [Pi.sub_apply, sub_self, zero_mul, sub_zero, add_sub_cancel_left,
          Real.norm_eq_abs] at hmvt
        linarith [show C * |h| * |h| = C * ‖h‖ ^ 2 by rw [← Real.norm_eq_abs]; ring]
      · rw [Set.indicator_of_notMem hxK]
        have hx_gt : M < ‖x‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hxK
        have hev : (fun τ ↦ Ψ (x, τ)) =ᶠ[𝓝 s] 0 := Filter.Eventually.of_forall fun τ ↦ hM x τ hx_gt
        have h0_3 : deriv (fun τ ↦ Ψ (x, τ)) s = 0 := by rw [hev.deriv_eq]; exact deriv_const s 0
        simp [hM x (s + h) hx_gt, hM x s hx_gt, h0_3]
    have hnorm_sq : ‖g (s + h) - g s - h • g' s‖ ^ 2 ≤
        (C * (volume.real K) ^ (1 / 2 : ℝ) * ‖h‖ ^ 2) ^ 2 := by
      have htop : ‖g (s + h) - g s - h • g' s‖ ^ 2 =
          ∫ x, ⟪((g (s + h) - g s - h • g' s : L2Space n) : Space n → ℝ) x,
            ((g (s + h) - g s - h • g' s : L2Space n) : Space n → ℝ) x⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp
      rw [htop]
      have hint_sq : Integrable (fun x : Space n ↦
          ⟪((g (s + h) - g s - h • g' s : L2Space n) : Space n → ℝ) x,
            ((g (s + h) - g s - h • g' s : L2Space n) : Space n → ℝ) x⟫_ℝ) volume := by
        have h2 := (memLp_l2 (g (s + h) - g s - h • g' s)).integrable_norm_rpow
          (by norm_num) (by norm_num)
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, ← real_inner_self_eq_norm_sq] using h2
      have hint_rhs_sq : Integrable
          (fun x ↦ ‖Ψ (x, s + h) - Ψ (x, s) - h * deriv (fun τ ↦ Ψ (x, τ)) s‖ ^ 2) volume :=
        hint_sq.congr (hdiff_ae.mono fun x hx ↦ by
          dsimp only at hx ⊢; rw [hx, real_inner_self_eq_norm_sq])
      calc ∫ x, ⟪((g (s + h) - g s - h • g' s : L2Space n) : Space n → ℝ) x,
            ((g (s + h) - g s - h • g' s : L2Space n) : Space n → ℝ) x⟫_ℝ
          = ∫ x, ‖Ψ (x, s + h) - Ψ (x, s) - h * deriv (fun τ ↦ Ψ (x, τ)) s‖ ^ 2 :=
            integral_congr_ae (hdiff_ae.mono fun x hx ↦ by
              dsimp only at hx ⊢; rw [hx, real_inner_self_eq_norm_sq])
        _ ≤ ∫ x, K.indicator (fun _ ↦ (C * ‖h‖ ^ 2) ^ 2) x := by
            refine integral_mono_ae hint_rhs_sq
              ((integrableOn_const (hs := hK_cpct.measure_lt_top.ne)).integrable_indicator hK_meas)
              (ae_of_all _ fun x ↦ ?_)
            by_cases hxK : x ∈ K
            · rw [Set.indicator_of_mem hxK]
              have hpx := hptwise x; rw [Set.indicator_of_mem hxK] at hpx
              exact pow_le_pow_left₀ (norm_nonneg _) hpx 2
            · rw [Set.indicator_of_notMem hxK]
              have hpx := hptwise x; rw [Set.indicator_of_notMem hxK] at hpx
              simp [le_antisymm hpx (norm_nonneg _)]
        _ = (C * (volume.real K) ^ (1 / 2 : ℝ) * ‖h‖ ^ 2) ^ 2 := by
            rw [integral_indicator hK_meas, setIntegral_const, smul_eq_mul]
            have hrpow : ((volume.real K) ^ (1 / 2 : ℝ)) ^ 2 = volume.real K := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul MeasureTheory.measureReal_nonneg]; norm_num
            calc volume.real K * (C * ‖h‖ ^ 2) ^ 2
                = C ^ 2 * ((volume.real K) ^ (1 / 2 : ℝ)) ^ 2 * (‖h‖ ^ 2) ^ 2 := by rw [hrpow]; ring
              _ = (C * (volume.real K) ^ (1 / 2 : ℝ) * ‖h‖ ^ 2) ^ 2 := by ring
    nlinarith [norm_nonneg (g (s + h) - g s - h • g' s),
      show 0 ≤ C * (volume.real K) ^ (1 / 2 : ℝ) * ‖h‖ ^ 2 by positivity]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set B : ℝ := C * (volume.real K) ^ (1 / 2 : ℝ) + 1
  have hB : 0 < B := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one (div_pos hc hB))] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ 1 := (lt_of_lt_of_le hh (min_le_left _ _)).le
  have hhc : ‖h‖ < c / B := lt_of_lt_of_le hh (min_le_right _ _)
  calc ‖g (s + h) - g s - h • g' s‖
      ≤ C * (volume.real K) ^ (1 / 2 : ℝ) * ‖h‖ ^ 2 := hbound h hh1
    _ ≤ B * ‖h‖ * ‖h‖ := by
        have : C * (volume.real K) ^ (1 / 2 : ℝ) ≤ B := by dsimp [B]; linarith
        nlinarith [norm_nonneg h, sq_nonneg ‖h‖]
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right ((lt_div_iff₀' hB).mp hhc).le (norm_nonneg h)

private theorem continuous_toLpSlice {n : ℕ} (Ψ : Space n × ℝ → ℝ) (hΨ_cd : ContDiff ℝ ∞ Ψ)
    (hΨ_cs : HasCompactSupport Ψ) : Continuous (toLpSlice Ψ hΨ_cd hΨ_cs) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_toLpSlice Ψ hΨ_cd hΨ_cs s).continuousAt

private theorem exists_temporal_cutoff {t T : ℝ} (ht0 : 0 ≤ t) (htT : t < T) :
    ∃ bt : ℝ → ℝ, ContDiff ℝ ∞ bt ∧ HasCompactSupport bt ∧
      tsupport bt ⊆ Ioo (-1) T ∧ ∀ s ∈ Icc 0 t, bt =ᶠ[𝓝 s] 1 := by
  set δ : ℝ := min (1 / 4) ((T - t) / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ2 : δ ≤ (T - t) / 4 := min_le_right _ _
  let b : ContDiffBump (t / 2 : ℝ) := ⟨t / 2 + δ, t / 2 + 2 * δ, by linarith, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_, ?_⟩
  · rw [b.tsupport_eq]; intro s hs
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hs; dsimp only [b] at hs
    exact ⟨by linarith, by linarith⟩
  · intro s hs
    have hs_ball : s ∈ Metric.ball (t / 2 : ℝ) (t / 2 + δ) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds hs_ball] with r hr
    exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hr)

private theorem exists_cutoff_mul_test {n : ℕ} {T t : ℝ} (ht : t ∈ Ico 0 T)
    {Φ : Space n × ℝ → ℝ} (hΦ : IsAdmissibleTestFunction n T Φ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ ∞ w (Ioi (-1))) :
    ∃ Ψ : Space n × ℝ → ℝ, ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧
      ∀ s ∈ Icc 0 t, ∀ x : Space n, Ψ =ᶠ[𝓝 (x, s)] fun q : Space n × ℝ ↦ w q.2 * Φ q := by
  obtain ⟨bt, hbt_cd, _, hbt_supp, hbt_one⟩ := exists_temporal_cutoff ht.1 ht.2
  let Ψ : Space n × ℝ → ℝ := fun q ↦ bt q.2 * w q.2 * Φ q
  refine ⟨Ψ, ?_, hΦ.hasCompactSupport.mul_left, fun s hs x ↦ ?_⟩
  · rw [contDiff_iff_contDiffAt]; intro ⟨x, s⟩
    by_cases hs : -1 < s
    · exact ((hbt_cd.contDiffAt.comp (x, s) contDiff_snd.contDiffAt).mul
        ((hw.contDiffAt (Ioi_mem_nhds hs)).comp (x, s) contDiff_snd.contDiffAt)).mul
        hΦ.contDiff.contDiffAt
    · push Not at hs
      have hnot_supp : s ∉ tsupport bt := fun hmem ↦ by linarith [(hbt_supp hmem).1]
      have hev : Ψ =ᶠ[𝓝 (x, s)] 0 := by
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          ((isOpen_compl_iff.mpr (isClosed_tsupport bt)).mem_nhds hnot_supp)] with q hq
        simp [Ψ, image_eq_zero_of_notMem_tsupport hq]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hbt_one s hs)] with q hq
    have hbtq : bt q.2 = 1 := hq
    simp [Ψ, hbtq]

private theorem exists_cone_localization_test {n : ℕ} {T R t : ℝ} (ht : t ∈ Ico 0 T) (d η : ℝ) :
    ∃ Φ : Space n × ℝ → ℝ,
      IsAdmissibleTestFunction n T Φ ∧
      ∀ s ∈ Icc 0 t, ∀ x : Space n, ‖x‖ ≤ s + R →
        Φ =ᶠ[𝓝 (x, s)] fun q : Space n × ℝ ↦ testPsi n d η q.1 q.2 := by
  set Rx : ℝ := max (t + R + 1) 1
  let bx : ContDiffBump (0 : Space n) := ⟨Rx, Rx + 1, by positivity, by linarith⟩
  obtain ⟨bt, hbt_cd, hbt_cs, hbt_supp, hbt_one⟩ := exists_temporal_cutoff ht.1 ht.2
  let Φ : Space n × ℝ → ℝ := fun q ↦ testPsi n d η q.1 q.2 * bx q.1 * bt q.2
  have hΦ_cd : ContDiff ℝ ∞ Φ := by
    rw [contDiff_iff_contDiffAt]; intro ⟨x, s⟩
    by_cases hs : -1 < s
    · exact (((contDiffOn_testPsi_uncurry n d η (k := ∞)).contDiffAt
        ((isOpen_lt continuous_const continuous_snd).mem_nhds hs)).mul
        ((bx.contDiff : ContDiff ℝ ∞ bx).contDiffAt.comp (x, s) contDiff_fst.contDiffAt)).mul
        (hbt_cd.contDiffAt.comp (x, s) contDiff_snd.contDiffAt)
    · push Not at hs
      have hnot_supp : s ∉ tsupport bt := fun hmem ↦ by linarith [(hbt_supp hmem).1]
      have hev : Φ =ᶠ[𝓝 (x, s)] 0 := by
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          ((isOpen_compl_iff.mpr (isClosed_tsupport bt)).mem_nhds hnot_supp)] with q hq
        simp [Φ, image_eq_zero_of_notMem_tsupport hq]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hΦ_cs : HasCompactSupport Φ := by
    have hprod_cs : HasCompactSupport (fun q : Space n × ℝ ↦ bx q.1 * bt q.2) :=
      HasCompactSupport.of_support_subset_isCompact (bx.hasCompactSupport.prod hbt_cs)
        fun ⟨x, s⟩ h ↦
          ⟨subset_tsupport bx (left_ne_zero_of_mul h), subset_tsupport bt (right_ne_zero_of_mul h)⟩
    have heq : Φ = fun q ↦ (bx q.1 * bt q.2) * testPsi n d η q.1 q.2 := by ext q; dsimp [Φ]; ring
    rw [heq]; exact hprod_cs.mul_right
  have hΦ_supp : tsupport Φ ⊆ Set.univ ×ˢ Iio T := by
    intro q hq; refine ⟨trivial, (hbt_supp ?_).2⟩
    by_contra hnot
    have hev : Φ =ᶠ[𝓝 q] 0 := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        ((isOpen_compl_iff.mpr (isClosed_tsupport bt)).mem_nhds hnot)] with p hp
      simp [Φ, image_eq_zero_of_notMem_tsupport hp]
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hq
  refine ⟨Φ, (isAdmissibleTestFunction_iff n T Φ).mpr ⟨hΦ_cd, hΦ_cs, hΦ_supp⟩, fun s hs x hx ↦ ?_⟩
  have hx_ball : x ∈ Metric.ball (0 : Space n) Rx := by
    rw [Metric.mem_ball, dist_zero_right]; have : t + R + 1 ≤ Rx := le_max_left _ _; linarith [hs.2]
  filter_upwards [prod_mem_nhds (Metric.isOpen_ball.mem_nhds hx_ball) (hbt_one s hs)] with q hq
  have hq1 : q.1 ∈ Metric.ball (0 : Space n) Rx := hq.1
  have hq2 : bt q.2 = 1 := hq.2
  simp [Φ, bx.one_of_mem_closedBall (Metric.ball_subset_closedBall hq1), hq2]

/-! ### Spatial integration by parts in `H^1(ℝ^n)` -/

/-- Spatial integration by parts pairing the weak gradient of an $H^1(\mathbb{R}^n)$ function
against the gradient of a $C_0^\infty(\mathbb{R}^n)$ test function:
$$\int_{\mathbb{R}^n} \langle \nabla u(x), \nabla \psi(x) \rangle \, dx
  = -\int_{\mathbb{R}^n} u(x) \Delta \psi(x) \, dx.$$ -/
theorem integral_inner_w1pGradient_gradient_eq_neg_integral_value_laplacian {n : ℕ}
    (u : H1Space n) {ψ : Space n → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ)
    (hψ_cs : HasCompactSupport ψ) :
    ∫ x, ⟪TauCeti.W1p.gradient u x, gradient ψ x⟫_ℝ =
      -∫ x, TauCeti.W1p.value u x * Δ ψ x := by
  let b := stdOrthonormalBasis ℝ (Space n)
  let φ : _ → Space n → ℝ := fun i x ↦ lineDeriv ℝ ψ x (b i)
  have hφ_eq : ∀ i x, φ i x = fderiv ℝ ψ x (b i) := fun i x ↦
    (hψ_cd.differentiable (by decide) x).lineDeriv_eq_fderiv
  have hφ_cd : ∀ i, ContDiff ℝ ∞ (φ i) := fun i ↦ by
    have : φ i = fun x ↦ fderiv ℝ ψ x (b i) := funext (hφ_eq i)
    rw [this]; exact (hψ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hφ_cs : ∀ i, HasCompactSupport (φ i) := fun i ↦ by
    refine HasCompactSupport.of_support_subset_isCompact hψ_cs fun x hx ↦ ?_
    by_contra hnot
    have hev : ψ =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem ((isOpen_compl_iff.mpr (isClosed_tsupport ψ)).mem_nhds hnot)
        fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
    exact hx (by rw [hφ_eq, hev.fderiv_eq]; simp)
  have hdφ_cd : ∀ i, ContDiff ℝ ∞ (fun x ↦ lineDeriv ℝ (φ i) x (b i)) := fun i ↦ by
    have : (fun x ↦ lineDeriv ℝ (φ i) x (b i)) = fun x ↦ fderiv ℝ (φ i) x (b i) :=
      funext fun x ↦ ((hφ_cd i).differentiable (by decide) x).lineDeriv_eq_fderiv
    rw [this]; exact ((hφ_cd i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdφ_cs : ∀ i, HasCompactSupport (fun x ↦ lineDeriv ℝ (φ i) x (b i)) := fun i ↦ by
    refine HasCompactSupport.of_support_subset_isCompact (hφ_cs i) fun x hx ↦ ?_
    by_contra hnot
    have hev : φ i =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem ((isOpen_compl_iff.mpr (isClosed_tsupport (φ i))).mem_nhds hnot)
        fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
    exact hx (by
      change lineDeriv ℝ (φ i) x (b i) = 0
      rw [((hφ_cd i).differentiable (by decide) x).lineDeriv_eq_fderiv, hev.fderiv_eq]; simp)
  have hibp_i : ∀ i,
      ∫ x, φ i x * ⟪TauCeti.W1p.gradient u x, b i⟫_ℝ =
        -∫ x, lineDeriv ℝ (φ i) x (b i) * TauCeti.W1p.value u x := fun i ↦ by
    have hw := (TauCeti.W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (b i)
    have hweak := (TauCeti.hasWeakLineDerivOn_iff hw.locallyIntegrableOn
      hw.locallyIntegrableOn_deriv).mp hw (φ i) (hφ_cd i) (hφ_cs i) (subset_univ _)
    have hweak' : ∫ x, lineDeriv ℝ (φ i) x (b i) * TauCeti.W1p.value u x =
        -∫ x, φ i x * ⟪TauCeti.W1p.gradient u x, b i⟫_ℝ := by
      simpa [smul_eq_mul, innerSL_apply_apply] using hweak
    linarith
  have hint_lhs : ∀ i,
      Integrable (fun x ↦ φ i x * ⟪TauCeti.W1p.gradient u x, b i⟫_ℝ) volume := fun i ↦ by
    have hloc : LocallyIntegrable (fun x ↦ ⟪TauCeti.W1p.gradient u x, b i⟫_ℝ) volume :=
      ((memLp_h1_gradient u).inner_const (b i)).locallyIntegrable one_le_two
    simpa [smul_eq_mul] using
      integrable_mul_of_locallyIntegrable_of_hasCompactSupport hloc (hφ_cd i).continuous (hφ_cs i)
  have hint_rhs : ∀ i,
      Integrable (fun x ↦ lineDeriv ℝ (φ i) x (b i) * TauCeti.W1p.value u x) volume := fun i ↦ by
    simpa [smul_eq_mul] using integrable_mul_of_locallyIntegrable_of_hasCompactSupport
      ((memLp_h1_value u).locallyIntegrable one_le_two) (hdφ_cd i).continuous (hdφ_cs i)
  have hsum_lhs : (fun x ↦ ⟪TauCeti.W1p.gradient u x, gradient ψ x⟫_ℝ) =
      fun x ↦ ∑ i, φ i x * ⟪TauCeti.W1p.gradient u x, b i⟫_ℝ := by
    ext x; rw [← b.sum_inner_mul_inner (TauCeti.W1p.gradient u x) (gradient ψ x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [inner_gradient_right, ← hφ_eq, mul_comm]
  have hsum_rhs : (fun x ↦ TauCeti.W1p.value u x * Δ ψ x) =
      fun x ↦ ∑ i, lineDeriv ℝ (φ i) x (b i) * TauCeti.W1p.value u x := by
    ext x
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hψ_cd.fderiv_right (m := 1) (by decide)).differentiable (by decide) x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hφi : φ i = fun y ↦ fderiv ℝ ψ y (b i) := funext (hφ_eq i)
    have hd_eq : lineDeriv ℝ (φ i) x (b i) = fderiv ℝ (φ i) x (b i) :=
      ((hφ_cd i).differentiable (by decide) x).lineDeriv_eq_fderiv
    rw [hd_eq, hφi, mul_comm]
  rw [hsum_lhs, hsum_rhs, integral_finsetSum _ fun i _ ↦ hint_lhs i,
    integral_finsetSum _ fun i _ ↦ hint_rhs i, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hibp_i i

/-! ### Equivalence of weak formulations `\eqref{energysol2}` and `\eqref{energysol2-bis}` -/

private theorem EnergySolution.continuousOn_uVal {n : ℕ} {μ ν p ε T : ℝ}
    {f : H1Space n} {g : L2Space n} (sol : EnergySolution n μ ν p ε T f g) :
    ContinuousOn (fun s ↦ (TauCeti.W1p.value (sol.u s) : L2Space n)) (Ico 0 T) := by
  have hcomp : (fun s ↦ (TauCeti.W1p.value (sol.u s) : L2Space n)) = ⇑TauCeti.W1p.valueL ∘ sol.u :=
    funext fun s ↦ (TauCeti.W1p.valueL_apply _).symm
  rw [hcomp]; exact TauCeti.W1p.valueL.continuous.comp_continuousOn sol.continuousOn_u

private theorem EnergySolution.u_zero_ae {n : ℕ} {μ ν p ε T : ℝ}
    {f : H1Space n} {g : L2Space n} (sol : EnergySolution n μ ν p ε T f g) :
    (TauCeti.W1p.value (sol.u 0) : Space n → ℝ) =ᵐ[volume] fun x ↦ ε * TauCeti.W1p.value f x := by
  rw [sol.u_zero, ← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
  exact ae_eq_restrict_top.mp (Lp.coeFn_smul ε _)

private theorem EnergySolution.ut_zero_ae {n : ℕ} {μ ν p ε T : ℝ}
    {f : H1Space n} {g : L2Space n} (sol : EnergySolution n μ ν p ε T f g) :
    (sol.ut 0 : Space n → ℝ) =ᵐ[volume] fun x ↦ ε * g x := by
  rw [sol.ut_zero]; exact ae_eq_restrict_top.mp (Lp.coeFn_smul ε g)

private theorem intervalIntegrable_inner_l2 {n : ℕ}
    {v : ℝ → L2Space n} {T : ℝ} (hv : ContinuousOn v (Ico 0 T))
    {Ψ : Space n × ℝ → ℝ} (hΨ_cd : ContDiff ℝ ∞ Ψ) (hΨ_cs : HasCompactSupport Ψ)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    IntervalIntegrable (fun s ↦ ∫ x, (v s : Space n → ℝ) x * Ψ (x, s)) volume 0 t := by
  have heq : (fun s ↦ ∫ x, (v s : Space n → ℝ) x * Ψ (x, s)) =
      fun s ↦ ⟪v s, toLpSlice Ψ hΨ_cd hΨ_cs s⟫_ℝ :=
    funext fun s ↦ (inner_toLpSlice (v s) Ψ hΨ_cd hΨ_cs s).symm
  rw [heq]
  refine ((hv.inner (continuous_toLpSlice Ψ hΨ_cd hΨ_cs).continuousOn).mono ?_).intervalIntegrable
  rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Ico_right ht.2

private theorem EnergySolution.intervalIntegral_time_ibp {n : ℕ} {μ ν p ε T : ℝ}
    {f : H1Space n} {g : L2Space n} (sol : EnergySolution n μ ν p ε T f g)
    {Ψ : Space n × ℝ → ℝ} (hΨ_cd : ContDiff ℝ ∞ Ψ) (hΨ_cs : HasCompactSupport Ψ)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    (∫ s in (0 : ℝ)..t, ∫ x, sol.ut s x * Ψ (x, s)) +
      (∫ s in (0 : ℝ)..t, ∫ x, TauCeti.W1p.value (sol.u s) x * deriv (fun τ ↦ Ψ (x, τ)) s) =
      (∫ x, TauCeti.W1p.value (sol.u t) x * Ψ (x, t)) -
        (∫ x, TauCeti.W1p.value (sol.u 0) x * Ψ (x, 0)) := by
  set hdΨ_cd := contDiff_timeDeriv_prod hΨ_cd
  set hdΨ_cs := hasCompactSupport_timeDeriv_prod hΨ_cs
  set g₁ := toLpSlice Ψ hΨ_cd hΨ_cs
  set g₁' := toLpSlice (fun q : Space n × ℝ ↦ deriv (fun τ ↦ Ψ (q.1, τ)) q.2) hdΨ_cd hdΨ_cs
  have hpair_deriv : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt (fun r ↦ ⟪(TauCeti.W1p.value (sol.u r) : L2Space n), g₁ r⟫_ℝ)
        (⟪sol.ut s, g₁ s⟫_ℝ + ⟪(TauCeti.W1p.value (sol.u s) : L2Space n), g₁' s⟫_ℝ)
        (Icc 0 t) s := fun s hs ↦
    (HasDerivWithinAt.inner ℝ
      ((sol.hasDerivWithinAt_u s (Set.Icc_subset_Ico_right ht.2 hs)).mono
        (Set.Icc_subset_Ico_right ht.2))
      (hasDerivAt_toLpSlice Ψ hΨ_cd hΨ_cs s).hasDerivWithinAt).congr_deriv (add_comm _ _)
  have hpair_cont : ContinuousOn
      (fun s ↦ ⟪sol.ut s, g₁ s⟫_ℝ + ⟪(TauCeti.W1p.value (sol.u s) : L2Space n), g₁' s⟫_ℝ)
      (Icc 0 t) :=
    ((sol.continuousOn_ut.inner (continuous_toLpSlice Ψ hΨ_cd hΨ_cs).continuousOn).add
      (sol.continuousOn_uVal.inner (continuous_toLpSlice _ hdΨ_cd hdΨ_cs).continuousOn)).mono
      (Set.Icc_subset_Ico_right ht.2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    (fun s hs ↦ (hpair_deriv s hs).continuousWithinAt)
    (fun s hs ↦ (hpair_deriv s (Set.Ioo_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (nhdsWithin_le_nhds
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) Set.Ioo_subset_Icc_self)))
    (hpair_cont.mono (by rw [Set.uIcc_of_le ht.1])).intervalIntegrable
  rw [← intervalIntegral.integral_add
    (intervalIntegrable_inner_l2 sol.continuousOn_ut hΨ_cd hΨ_cs ht)
    (intervalIntegrable_inner_l2 sol.continuousOn_uVal hdΨ_cd hdΨ_cs ht)]
  have hsum_eq : (fun s ↦ (∫ x, sol.ut s x * Ψ (x, s)) +
      ∫ x, TauCeti.W1p.value (sol.u s) x * deriv (fun τ ↦ Ψ (x, τ)) s) =
      fun s ↦ ⟪sol.ut s, g₁ s⟫_ℝ + ⟪(TauCeti.W1p.value (sol.u s) : L2Space n), g₁' s⟫_ℝ := by
    ext s; rw [inner_toLpSlice, inner_toLpSlice]
  rw [hsum_eq, hftc, inner_toLpSlice, inner_toLpSlice]

/-- Equivalence between the weak energy-solution identity and its integrated-by-parts adjoint
formulation on $[0, t]$ for any admissible test function
$\Phi \in C_0^\infty(\mathbb{R}^n \times [0, T))$ and $t \in [0, T)$. -/
theorem EnergySolution.weak_eq_bis_iff {n : ℕ} {μ ν p ε T : ℝ}
    {f : H1Space n} {g : L2Space n} (sol : EnergySolution n μ ν p ε T f g)
    {Φ : Space n × ℝ → ℝ} (hΦ : IsAdmissibleTestFunction n T Φ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ((∫ x, sol.ut t x * Φ (x, t)) - (∫ x, sol.ut 0 x * Φ (x, 0)) -
      (∫ s in Ioo 0 t, ∫ x, sol.ut s x * deriv (fun τ ↦ Φ (x, τ)) s) +
      (∫ s in Ioo 0 t,
        ∫ x, ⟪TauCeti.W1p.gradient (sol.u s) x, gradient (fun y ↦ Φ (y, s)) x⟫_ℝ) +
      (∫ s in Ioo 0 t, ∫ x, (μ / (1 + s)) * sol.ut s x * Φ (x, s)) +
      (∫ s in Ioo 0 t,
        ∫ x, (ν ^ 2 / (1 + s) ^ 2) * TauCeti.W1p.value (sol.u s) x * Φ (x, s)) =
      ∫ s in Ioo 0 t, ∫ x, |sol.utSpacetime (x, s)| ^ p * Φ (x, s)) ↔
      (∫ x, (sol.ut t x * Φ (x, t) -
          TauCeti.W1p.value (sol.u t) x * deriv (fun τ ↦ Φ (x, τ)) t +
          (μ / (1 + t)) * TauCeti.W1p.value (sol.u t) x * Φ (x, t))) +
        (∫ s in (0 : ℝ)..t, ∫ x,
          TauCeti.W1p.value (sol.u s) x * adjointWaveOp μ ν (fun y τ ↦ Φ (y, τ)) x s) =
        (∫ s in (0 : ℝ)..t, ∫ x, |sol.utSpacetime (x, s)| ^ p * Φ (x, s)) +
          ε * ∫ x, ((μ * TauCeti.W1p.value f x + g x) * Φ (x, 0) -
            TauCeti.W1p.value f x * deriv (fun τ ↦ Φ (x, τ)) 0) := by
  set hdΦ_cd := contDiff_timeDeriv_prod hΦ.contDiff
  set hdΦ_cs := hasCompactSupport_timeDeriv_prod hΦ.hasCompactSupport
  have hibp1 := sol.intervalIntegral_time_ibp hdΦ_cd hdΦ_cs ht
  obtain ⟨Ψ₂, hΨ₂_cd, hΨ₂_cs, hΨ₂_hev⟩ := exists_cutoff_mul_test ht hΦ fun r hr ↦
    ((contDiffAt_const (c := μ)).div ((contDiffAt_const (c := (1 : ℝ))).add contDiffAt_id)
      (by dsimp only [id]; linarith [mem_Ioi.mp hr])).contDiffWithinAt
  obtain ⟨Ψ₃, hΨ₃_cd, hΨ₃_cs, hΨ₃_hev⟩ := exists_cutoff_mul_test ht hΦ fun r hr ↦
    ((contDiffAt_const (c := ν ^ 2)).div
      (((contDiffAt_const (c := (1 : ℝ))).add contDiffAt_id).pow 2)
      (by
        have hpos : 0 < 1 + id r := by dsimp only [id]; linarith [mem_Ioi.mp hr]
        exact pow_ne_zero 2 hpos.ne')).contDiffWithinAt
  have hibp2 := sol.intervalIntegral_time_ibp hΨ₂_cd hΨ₂_cs ht
  have hdΨ₂_eq : ∀ s ∈ Icc 0 t, ∀ x,
      deriv (fun τ ↦ Ψ₂ (x, τ)) s = deriv (fun τ ↦ (μ / (1 + τ)) * Φ (x, τ)) s :=
    fun s hs x ↦ ((hΨ₂_hev s hs x).comp_tendsto
      (continuous_const.prodMk continuous_id).continuousAt).deriv_eq
  have hibp2_clean :
      (∫ s in (0 : ℝ)..t, ∫ x, (μ / (1 + s)) * sol.ut s x * Φ (x, s)) +
        (∫ s in (0 : ℝ)..t, ∫ x,
          TauCeti.W1p.value (sol.u s) x * deriv (fun τ ↦ (μ / (1 + τ)) * Φ (x, τ)) s) =
        (∫ x, (μ / (1 + t)) * TauCeti.W1p.value (sol.u t) x * Φ (x, t)) -
          (∫ x, (μ / (1 + 0)) * TauCeti.W1p.value (sol.u 0) x * Φ (x, 0)) := by
    have h1 : (∫ s in (0 : ℝ)..t, ∫ x, sol.ut s x * Ψ₂ (x, s)) =
        ∫ s in (0 : ℝ)..t, ∫ x, (μ / (1 + s)) * sol.ut s x * Φ (x, s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [Set.uIcc_of_le ht.1] at hs
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [(hΨ₂_hev s hs x).self_of_nhds]
      simp only [Pi.div_apply, id_eq]; ring
    have h2 : (∫ s in (0 : ℝ)..t, ∫ x,
        TauCeti.W1p.value (sol.u s) x * deriv (fun τ ↦ Ψ₂ (x, τ)) s) =
        ∫ s in (0 : ℝ)..t, ∫ x,
          TauCeti.W1p.value (sol.u s) x * deriv (fun τ ↦ (μ / (1 + τ)) * Φ (x, τ)) s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [Set.uIcc_of_le ht.1] at hs
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [hdΨ₂_eq s hs x]
    rw [h1, h2] at hibp2
    convert hibp2 using 2 <;> refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    · dsimp only; rw [(hΨ₂_hev t ⟨ht.1, le_rfl⟩ x).self_of_nhds]
      simp only [Pi.div_apply, id_eq]; ring
    · dsimp only; rw [(hΨ₂_hev 0 ⟨le_rfl, ht.1⟩ x).self_of_nhds]
      simp only [Pi.div_apply, id_eq]; ring
  have hgrad_ibp :
      (∫ s in (0 : ℝ)..t,
        ∫ x, ⟪TauCeti.W1p.gradient (sol.u s) x, gradient (fun y ↦ Φ (y, s)) x⟫_ℝ) =
      -(∫ s in (0 : ℝ)..t, ∫ x, TauCeti.W1p.value (sol.u s) x * Δ (fun y ↦ Φ (y, s)) x) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦
      integral_inner_w1pGradient_gradient_eq_neg_integral_value_laplacian (sol.u s)
        (hΦ.contDiff_space_slice s) (hΦ.hasCompactSupport_space_slice s)
  have hi_d2 : IntervalIntegrable (fun s ↦
      ∫ x, TauCeti.W1p.value (sol.u s) x * deriv (fun r ↦ deriv (fun τ ↦ Φ (x, τ)) r) s)
      volume 0 t :=
    intervalIntegrable_inner_l2 sol.continuousOn_uVal (contDiff_timeDeriv_prod hdΦ_cd)
      (hasCompactSupport_timeDeriv_prod hdΦ_cs) ht
  have hi_lap : IntervalIntegrable (fun s ↦
      ∫ x, TauCeti.W1p.value (sol.u s) x * Δ (fun y ↦ Φ (y, s)) x) volume 0 t :=
    intervalIntegrable_inner_l2 sol.continuousOn_uVal
      (contDiff_spatialLaplacian_prod hΦ.contDiff)
      (hasCompactSupport_spatialLaplacian_prod hΦ.hasCompactSupport) ht
  have hi_damp : IntervalIntegrable (fun s ↦
      ∫ x, TauCeti.W1p.value (sol.u s) x * deriv (fun τ ↦ (μ / (1 + τ)) * Φ (x, τ)) s)
      volume 0 t := by
    refine (intervalIntegrable_inner_l2 sol.continuousOn_uVal (contDiff_timeDeriv_prod hΨ₂_cd)
      (hasCompactSupport_timeDeriv_prod hΨ₂_cs) ht).congr ?_
    rw [Set.uIoc_of_le ht.1]; intro s hs; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [hdΨ₂_eq s (Set.Ioc_subset_Icc_self hs) x]
  have hi_mass : IntervalIntegrable (fun s ↦
      ∫ x, (ν ^ 2 / (1 + s) ^ 2) * TauCeti.W1p.value (sol.u s) x * Φ (x, s)) volume 0 t := by
    refine (intervalIntegrable_inner_l2 sol.continuousOn_uVal hΨ₃_cd hΨ₃_cs ht).congr ?_
    rw [Set.uIoc_of_le ht.1]; intro s hs; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [(hΨ₃_hev s (Set.Ioc_subset_Icc_self hs) x).self_of_nhds]
    simp only [Pi.div_apply, id_eq]; ring
  have hadj_comb :
      (∫ s in (0 : ℝ)..t,
        ∫ x, TauCeti.W1p.value (sol.u s) x * adjointWaveOp μ ν (fun y τ ↦ Φ (y, τ)) x s) =
      (∫ s in (0 : ℝ)..t,
        ∫ x, TauCeti.W1p.value (sol.u s) x * deriv (fun r ↦ deriv (fun τ ↦ Φ (x, τ)) r) s) -
      (∫ s in (0 : ℝ)..t,
        ∫ x, TauCeti.W1p.value (sol.u s) x * Δ (fun y ↦ Φ (y, s)) x) -
      (∫ s in (0 : ℝ)..t,
        ∫ x, TauCeti.W1p.value (sol.u s) x * deriv (fun τ ↦ (μ / (1 + τ)) * Φ (x, τ)) s) +
      (∫ s in (0 : ℝ)..t,
        ∫ x, (ν ^ 2 / (1 + s) ^ 2) * TauCeti.W1p.value (sol.u s) x * Φ (x, s)) := by
    rw [← intervalIntegral.integral_sub hi_d2 hi_lap,
      ← intervalIntegral.integral_sub (hi_d2.sub hi_lap) hi_damp,
      ← intervalIntegral.integral_add ((hi_d2.sub hi_lap).sub hi_damp) hi_mass]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs0 : 0 ≤ s := by rw [Set.uIcc_of_le ht.1] at hs; exact hs.1
    have hloc := (memLp_h1_value (sol.u s)).locallyIntegrable one_le_two
    have hi1 : Integrable (fun x ↦
        TauCeti.W1p.value (sol.u s) x * deriv (fun τ ↦ deriv (fun τ ↦ Φ (x, τ)) τ) s) volume := by
      simpa using integrable_slice_prod_cs hloc (contDiff_timeDeriv_prod hdΦ_cd)
        (hasCompactSupport_timeDeriv_prod hdΦ_cs) s
    have hi2 : Integrable (fun x ↦
        TauCeti.W1p.value (sol.u s) x * Δ (fun y ↦ Φ (y, s)) x) volume := by
      simpa using integrable_slice_prod_cs hloc (contDiff_spatialLaplacian_prod hΦ.contDiff)
        (hasCompactSupport_spatialLaplacian_prod hΦ.hasCompactSupport) s
    have hiΦ := integrable_slice_prod_cs hloc hΦ.contDiff hΦ.hasCompactSupport s
    have hi3 : Integrable (fun x ↦
        TauCeti.W1p.value (sol.u s) x * deriv (fun τ ↦ (μ / (1 + τ)) * Φ (x, τ)) s) volume := by
      have hsub : (fun x ↦
          TauCeti.W1p.value (sol.u s) x * deriv (fun τ ↦ (μ / (1 + τ)) * Φ (x, τ)) s) =
          fun x ↦ (μ / (1 + s)) * (TauCeti.W1p.value (sol.u s) x * deriv (fun τ ↦ Φ (x, τ)) s) +
            (-μ / (1 + s) ^ 2) * (TauCeti.W1p.value (sol.u s) x * Φ (x, s)) := by
        ext x; have h1s : (1 : ℝ) + s ≠ 0 := by linarith
        have hfac : HasDerivAt (fun τ : ℝ ↦ μ / (1 + τ)) (-μ / (1 + s) ^ 2) s := by
          have hinv : HasDerivAt (fun τ : ℝ ↦ (1 + τ)⁻¹) (-((1 + s) ^ 2)⁻¹) s :=
            (((hasDerivAt_id' s).const_add (1 : ℝ)).fun_inv h1s).congr_deriv (by ring)
          simpa [div_eq_mul_inv, neg_div] using hinv.const_mul μ
        have hprod_d : HasDerivAt (fun τ ↦ (μ / (1 + τ)) * Φ (x, τ))
            ((-μ / (1 + s) ^ 2) * Φ (x, s) +
              (μ / (1 + s)) * deriv (fun τ ↦ Φ (x, τ)) s) s := by
          simpa [Pi.mul_def] using
            hfac.mul ((hΦ.contDiff_time_slice x).differentiable (by decide) s).hasDerivAt
        rw [hprod_d.deriv]; ring
      rw [hsub]
      exact ((integrable_slice_prod_cs hloc hdΦ_cd hdΦ_cs s).const_mul _).add (hiΦ.const_mul _)
    have hi4 : Integrable (fun x ↦
        (ν ^ 2 / (1 + s) ^ 2) * TauCeti.W1p.value (sol.u s) x * Φ (x, s)) volume := by
      simpa [mul_assoc, mul_left_comm] using hiΦ.const_mul (ν ^ 2 / (1 + s) ^ 2)
    have hcomb12 :
        (∫ x, TauCeti.W1p.value (sol.u s) x * deriv (fun τ ↦ deriv (fun τ ↦ Φ (x, τ)) τ) s) -
          (∫ x, TauCeti.W1p.value (sol.u s) x * Δ (fun y ↦ Φ (y, s)) x) =
        ∫ x, (TauCeti.W1p.value (sol.u s) x * deriv (fun τ ↦ deriv (fun τ ↦ Φ (x, τ)) τ) s -
          TauCeti.W1p.value (sol.u s) x * Δ (fun y ↦ Φ (y, s)) x) :=
      (integral_sub hi1 hi2).symm
    have hcomb123 :
        (∫ x, (TauCeti.W1p.value (sol.u s) x * deriv (fun τ ↦ deriv (fun τ ↦ Φ (x, τ)) τ) s -
            TauCeti.W1p.value (sol.u s) x * Δ (fun y ↦ Φ (y, s)) x)) -
          (∫ x, TauCeti.W1p.value (sol.u s) x * deriv (fun τ ↦ (μ / (1 + τ)) * Φ (x, τ)) s) =
        ∫ x, ((TauCeti.W1p.value (sol.u s) x * deriv (fun τ ↦ deriv (fun τ ↦ Φ (x, τ)) τ) s -
            TauCeti.W1p.value (sol.u s) x * Δ (fun y ↦ Φ (y, s)) x) -
          TauCeti.W1p.value (sol.u s) x * deriv (fun τ ↦ (μ / (1 + τ)) * Φ (x, τ)) s) :=
      (integral_sub (hi1.sub hi2) hi3).symm
    have hcomb1234 :
        (∫ x, ((TauCeti.W1p.value (sol.u s) x * deriv (fun τ ↦ deriv (fun τ ↦ Φ (x, τ)) τ) s -
              TauCeti.W1p.value (sol.u s) x * Δ (fun y ↦ Φ (y, s)) x) -
            TauCeti.W1p.value (sol.u s) x * deriv (fun τ ↦ (μ / (1 + τ)) * Φ (x, τ)) s)) +
          (∫ x, (ν ^ 2 / (1 + s) ^ 2) * TauCeti.W1p.value (sol.u s) x * Φ (x, s)) =
        ∫ x, ((TauCeti.W1p.value (sol.u s) x * deriv (fun τ ↦ deriv (fun τ ↦ Φ (x, τ)) τ) s -
              TauCeti.W1p.value (sol.u s) x * Δ (fun y ↦ Φ (y, s)) x) -
            TauCeti.W1p.value (sol.u s) x * deriv (fun τ ↦ (μ / (1 + τ)) * Φ (x, τ)) s +
          (ν ^ 2 / (1 + s) ^ 2) * TauCeti.W1p.value (sol.u s) x * Φ (x, s)) :=
      (integral_add ((hi1.sub hi2).sub hi3) hi4).symm
    rw [hcomb12, hcomb123, hcomb1234]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [adjointWaveOp_def]; ring
  have hinit_eq :
      (∫ x, sol.ut 0 x * Φ (x, 0)) +
        (∫ x, (μ / (1 + 0)) * TauCeti.W1p.value (sol.u 0) x * Φ (x, 0)) -
        (∫ x, TauCeti.W1p.value (sol.u 0) x * deriv (fun τ ↦ Φ (x, τ)) 0) =
      ε * ∫ x, ((μ * TauCeti.W1p.value f x + g x) * Φ (x, 0) -
        TauCeti.W1p.value f x * deriv (fun τ ↦ Φ (x, τ)) 0) := by
    have hloc_f := (memLp_h1_value f).locallyIntegrable one_le_two
    have hloc_g := (memLp_l2 g).locallyIntegrable one_le_two
    have hif1 := integrable_slice_prod_cs hloc_f hΦ.contDiff hΦ.hasCompactSupport 0
    have hig1 := integrable_slice_prod_cs hloc_g hΦ.contDiff hΦ.hasCompactSupport 0
    have hif2 : Integrable (fun x ↦
        TauCeti.W1p.value f x * deriv (fun τ ↦ Φ (x, τ)) 0) volume := by
      simpa using integrable_slice_prod_cs hloc_f hdΦ_cd hdΦ_cs 0
    have e1 : (∫ x, sol.ut 0 x * Φ (x, 0)) = ε * ∫ x, g x * Φ (x, 0) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (sol.ut_zero_ae.mono fun x hx ↦ by dsimp only; rw [hx]; ring)
    have e2 : (∫ x, (μ / (1 + 0)) * TauCeti.W1p.value (sol.u 0) x * Φ (x, 0)) =
        ε * (μ * ∫ x, TauCeti.W1p.value f x * Φ (x, 0)) := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (sol.u_zero_ae.mono fun x hx ↦ by dsimp only; rw [hx]; ring)
    have e3 : (∫ x, TauCeti.W1p.value (sol.u 0) x * deriv (fun τ ↦ Φ (x, τ)) 0) =
        ε * ∫ x, TauCeti.W1p.value f x * deriv (fun τ ↦ Φ (x, τ)) 0 := by
      rw [← integral_const_mul]
      exact integral_congr_ae (sol.u_zero_ae.mono fun x hx ↦ by dsimp only; rw [hx]; ring)
    have hlin : (μ * ∫ x, TauCeti.W1p.value f x * Φ (x, 0)) + (∫ x, g x * Φ (x, 0)) -
        (∫ x, TauCeti.W1p.value f x * deriv (fun τ ↦ Φ (x, τ)) 0) =
        ∫ x, ((μ * TauCeti.W1p.value f x + g x) * Φ (x, 0) -
          TauCeti.W1p.value f x * deriv (fun τ ↦ Φ (x, τ)) 0) := by
      have h12 : (μ * ∫ x, TauCeti.W1p.value f x * Φ (x, 0)) + (∫ x, g x * Φ (x, 0)) =
          ∫ x, (μ * (TauCeti.W1p.value f x * Φ (x, 0)) + g x * Φ (x, 0)) := by
        rw [← integral_const_mul μ]; exact (integral_add (hif1.const_mul μ) hig1).symm
      have h12' : Integrable (fun x ↦
          μ * (TauCeti.W1p.value f x * Φ (x, 0)) + g x * Φ (x, 0)) volume :=
        (hif1.const_mul μ).add hig1
      rw [h12, ← integral_sub h12' hif2]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only; ring
    rw [e1, e2, e3, ← hlin]; ring
  have ht_slice :
      (∫ x, (sol.ut t x * Φ (x, t) -
        TauCeti.W1p.value (sol.u t) x * deriv (fun τ ↦ Φ (x, τ)) t +
        (μ / (1 + t)) * TauCeti.W1p.value (sol.u t) x * Φ (x, t))) =
      (∫ x, sol.ut t x * Φ (x, t)) -
        (∫ x, TauCeti.W1p.value (sol.u t) x * deriv (fun τ ↦ Φ (x, τ)) t) +
        (∫ x, (μ / (1 + t)) * TauCeti.W1p.value (sol.u t) x * Φ (x, t)) := by
    have hloc_ut := (memLp_l2 (sol.ut t)).locallyIntegrable one_le_two
    have hloc_u := (memLp_h1_value (sol.u t)).locallyIntegrable one_le_two
    have hi1 := integrable_slice_prod_cs hloc_ut hΦ.contDiff hΦ.hasCompactSupport t
    have hi2 : Integrable (fun x ↦
        TauCeti.W1p.value (sol.u t) x * deriv (fun τ ↦ Φ (x, τ)) t) volume := by
      simpa using integrable_slice_prod_cs hloc_u hdΦ_cd hdΦ_cs t
    have hi3 : Integrable (fun x ↦
        (μ / (1 + t)) * TauCeti.W1p.value (sol.u t) x * Φ (x, t)) volume := by
      simpa [mul_assoc, mul_left_comm] using
        (integrable_slice_prod_cs hloc_u hΦ.contDiff hΦ.hasCompactSupport t).const_mul (μ / (1 + t))
    have hi12 : Integrable (fun x ↦
        sol.ut t x * Φ (x, t) - TauCeti.W1p.value (sol.u t) x * deriv (fun τ ↦ Φ (x, τ)) t)
        volume := hi1.sub hi2
    rw [← integral_sub hi1 hi2, ← integral_add hi12 hi3]
  simp only [intervalIntegral.integral_of_le ht.1, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    at hibp1 hibp2_clean hgrad_ibp hadj_comb ⊢
  rw [ht_slice, hadj_comb, hgrad_ibp, ← hinit_eq]
  constructor <;> intro h <;> linarith

/-- Integrated-by-parts adjoint weak formulation for any energy solution and any admissible test
function $\Phi \in C_0^\infty(\mathbb{R}^n \times [0, T))$ at any time $t \in [0, T)$. -/
theorem EnergySolution.weak_eq_bis {n : ℕ} {μ ν p ε T : ℝ}
    {f : H1Space n} {g : L2Space n} (sol : EnergySolution n μ ν p ε T f g)
    {Φ : Space n × ℝ → ℝ} (hΦ : IsAdmissibleTestFunction n T Φ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    (∫ x, (sol.ut t x * Φ (x, t) -
        TauCeti.W1p.value (sol.u t) x * deriv (fun τ ↦ Φ (x, τ)) t +
        (μ / (1 + t)) * TauCeti.W1p.value (sol.u t) x * Φ (x, t))) +
      (∫ s in (0 : ℝ)..t, ∫ x,
        TauCeti.W1p.value (sol.u s) x * adjointWaveOp μ ν (fun y τ ↦ Φ (y, τ)) x s) =
      (∫ s in (0 : ℝ)..t, ∫ x, |sol.utSpacetime (x, s)| ^ p * Φ (x, s)) +
        ε * ∫ x, ((μ * TauCeti.W1p.value f x + g x) * Φ (x, 0) -
          TauCeti.W1p.value f x * deriv (fun τ ↦ Φ (x, τ)) 0) :=
  (sol.weak_eq_bis_iff hΦ ht).mp (sol.weak_eq Φ hΦ t ht)

/-! ### Localization under forward light-cone support (`\label{rem-supp}`, `\eqref{e0}`) -/

/-- Localization of the adjoint weak formulation to the separable test function
$\psi_d^\eta(x, t) = (1 + t)^{d/2} e^{-\eta t} \phi^\eta(x)$ for any energy solution with
forward light-cone support `HasConeSupport sol R`, exponent $p > 0$, and $t \in [0, T)$. -/
theorem EnergySolution.weak_eq_bis_testPsi_of_hasConeSupport {n : ℕ} {μ ν p ε T R : ℝ}
    {f : H1Space n} {g : L2Space n} (sol : EnergySolution n μ ν p ε T f g)
    (hcone : HasConeSupport sol R) (hp : 0 < p) (d η : ℝ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    (∫ x, (sol.ut t x * testPsi n d η x t -
        TauCeti.W1p.value (sol.u t) x * deriv (fun τ ↦ testPsi n d η x τ) t +
        (μ / (1 + t)) * TauCeti.W1p.value (sol.u t) x * testPsi n d η x t)) +
      (∫ s in (0 : ℝ)..t, kernelK μ ν d η s *
        ∫ x, TauCeti.W1p.value (sol.u s) x * testPsi n d η x s) =
      (∫ s in (0 : ℝ)..t, ∫ x, |sol.utSpacetime (x, s)| ^ p * testPsi n d η x s) +
        ε * initConstC1 μ d η (TauCeti.W1p.value f) g := by
  obtain ⟨Φ, hΦ, hΦ_loc⟩ := exists_cone_localization_test (n := n) (R := R) ht d η
  have hbis := sol.weak_eq_bis hΦ ht
  have heq_t :
      (∫ x, (sol.ut t x * Φ (x, t) -
        TauCeti.W1p.value (sol.u t) x * deriv (fun τ ↦ Φ (x, τ)) t +
        (μ / (1 + t)) * TauCeti.W1p.value (sol.u t) x * Φ (x, t))) =
      ∫ x, (sol.ut t x * testPsi n d η x t -
        TauCeti.W1p.value (sol.u t) x * deriv (fun τ ↦ testPsi n d η x τ) t +
        (μ / (1 + t)) * TauCeti.W1p.value (sol.u t) x * testPsi n d η x t) := by
    refine integral_congr_ae ?_
    filter_upwards [(hasConeSupport_iff sol R).mp hcone t ht, hcone.ut_ae_eq_zero ht] with x hu hut
    by_cases hgt : t + R < ‖x‖
    · simp [hu hgt, hut hgt]
    · push Not at hgt; have hev := hΦ_loc t ⟨ht.1, le_rfl⟩ x hgt
      have hev_t : (fun τ ↦ Φ (x, τ)) =ᶠ[𝓝 t] fun τ ↦ testPsi n d η x τ :=
        hev.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
      rw [hev.self_of_nhds, hev_t.deriv_eq]
  have heq_adj :
      (∫ s in (0 : ℝ)..t, ∫ x,
        TauCeti.W1p.value (sol.u s) x * adjointWaveOp μ ν (fun y τ ↦ Φ (y, τ)) x s) =
      ∫ s in (0 : ℝ)..t, kernelK μ ν d η s *
        ∫ x, TauCeti.W1p.value (sol.u s) x * testPsi n d η x s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [Set.uIcc_of_le ht.1] at hs
    have hs_Ico : s ∈ Ico 0 T := Set.Icc_subset_Ico_right ht.2 hs
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [(hasConeSupport_iff sol R).mp hcone s hs_Ico] with x hu
    by_cases hgt : s + R < ‖x‖
    · simp [hu hgt]
    · push Not at hgt; have hev := hΦ_loc s hs x hgt
      have hadj_eq : adjointWaveOp μ ν (fun y τ ↦ Φ (y, τ)) x s =
          adjointWaveOp μ ν (testPsi n d η) x s := by
        have hev_t : (fun τ ↦ Φ (x, τ)) =ᶠ[𝓝 s] fun τ ↦ testPsi n d η x τ :=
          hev.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
        have hev_t2 : (fun r ↦ deriv (fun τ ↦ Φ (x, τ)) r) =ᶠ[𝓝 s]
            fun r ↦ deriv (fun τ ↦ testPsi n d η x τ) r := by
          rw [eventuallyEq_iff_exists_mem] at hev; obtain ⟨V, hV_nhds, hV_eq⟩ := hev
          obtain ⟨U, hUV, hU_open, hxsU⟩ := mem_nhds_iff.mp hV_nhds
          have hU_t : IsOpen {r : ℝ | (x, r) ∈ U} :=
            (continuous_const.prodMk continuous_id).isOpen_preimage U hU_open
          refine Filter.eventually_of_mem (hU_t.mem_nhds hxsU) fun r hr ↦ ?_
          have hev_r : (fun τ ↦ Φ (x, τ)) =ᶠ[𝓝 r] fun τ ↦ testPsi n d η x τ :=
            Filter.eventually_of_mem (hU_t.mem_nhds hr) fun τ hτ ↦ hV_eq (hUV hτ)
          exact hev_r.deriv_eq
        have hev_x2 : fderiv ℝ (fun y ↦ Φ (y, s)) =ᶠ[𝓝 x] fderiv ℝ (fun y ↦ testPsi n d η y s) :=
          (hev.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt).fderiv
        have hev_damp : (fun r ↦ (μ / (1 + r)) * Φ (x, r)) =ᶠ[𝓝 s]
            fun r ↦ (μ / (1 + r)) * testPsi n d η x r :=
          hev_t.mono fun r hr ↦ by dsimp only at hr ⊢; rw [hr]
        simp only [adjointWaveOp_def, TauCeti.laplacian_eq_traceL, hev_t.self_of_nhds,
          hev_t2.deriv_eq, hev_x2.fderiv_eq, hev_damp.deriv_eq]
      rw [hadj_eq, adjointWaveOp_testPsi n μ ν d η x (by linarith [hs.1])]; ring
  have heq_nonlin :
      (∫ s in (0 : ℝ)..t, ∫ x, |sol.utSpacetime (x, s)| ^ p * Φ (x, s)) =
      ∫ s in (0 : ℝ)..t, ∫ x, |sol.utSpacetime (x, s)| ^ p * testPsi n d η x s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_; rw [Set.uIcc_of_le ht.1] at hs
    refine integral_congr_ae ?_
    filter_upwards [hcone.utSpacetime_ae_eq_zero (Set.Icc_subset_Ico_right ht.2 hs)] with x hut
    by_cases hgt : s + R < ‖x‖
    · simp [hut hgt, Real.zero_rpow hp.ne']
    · push Not at hgt; rw [(hΦ_loc s hs x hgt).self_of_nhds]
  have heq_init :
      ε * (∫ x, ((μ * TauCeti.W1p.value f x + g x) * Φ (x, 0) -
        TauCeti.W1p.value f x * deriv (fun τ ↦ Φ (x, τ)) 0)) =
      ε * initConstC1 μ d η (TauCeti.W1p.value f) g := by
    by_cases hε : ε = 0
    · simp [hε]
    · have h0_Ico : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, ht.1.trans_lt ht.2⟩
      have hf_cone : ∀ᵐ x ∂(volume : Measure (Space n)), R < ‖x‖ → TauCeti.W1p.value f x = 0 := by
        filter_upwards [(hasConeSupport_iff sol R).mp hcone 0 h0_Ico, sol.u_zero_ae]
          with x hx0 hxeq hxR
        exact (mul_eq_zero.mp (hxeq.symm.trans (hx0 (by linarith)))).resolve_left hε
      have hg_cone : ∀ᵐ x ∂(volume : Measure (Space n)), R < ‖x‖ → g x = 0 := by
        filter_upwards [hcone.ut_ae_eq_zero h0_Ico, sol.ut_zero_ae] with x hx0 hxeq hxR
        exact (mul_eq_zero.mp (hxeq.symm.trans (hx0 (by linarith)))).resolve_left hε
      congr 1
      rw [← integral_initial_testPsi_eq_initConstC1 μ d η
        (integrable_of_ae_closedBall_zero_of_continuous _ hf_cone (continuous_spatialPhi n η))
        (integrable_of_ae_closedBall_zero_of_continuous g hg_cone (continuous_spatialPhi n η))]
      refine integral_congr_ae ?_; filter_upwards [hf_cone, hg_cone] with x hfx hgx
      by_cases hgt : R < ‖x‖
      · simp [hfx hgt, hgx hgt]
      · push Not at hgt; have hev := hΦ_loc 0 ⟨le_rfl, ht.1⟩ x (by linarith)
        have hev_t : (fun τ ↦ Φ (x, τ)) =ᶠ[𝓝 (0 : ℝ)] fun τ ↦ testPsi n d η x τ :=
          hev.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
        rw [hev.self_of_nhds, hev_t.deriv_eq]
  rw [heq_t, heq_adj, heq_nonlin, heq_init] at hbis; exact hbis

/-! ### Weighted functionals `functionalF`, `functionalG`, `nonlinearSlice`, and ODE identities -/

/-- The primary weighted displacement functional
$$\mathcal{F}_d^\eta(t) := \int_{\mathbb{R}^n} u(x, t) \psi_d^\eta(x, t) \, dx.$$ -/
def functionalF {n : ℕ} {μ ν p ε T : ℝ} {f : H1Space n} {g : L2Space n}
    (sol : EnergySolution n μ ν p ε T f g) (d η t : ℝ) : ℝ :=
  ∫ x, TauCeti.W1p.value (sol.u t) x * testPsi n d η x t

/-- Definitional unfolding of `functionalF`. -/
theorem functionalF_def {n : ℕ} {μ ν p ε T : ℝ} {f : H1Space n} {g : L2Space n}
    (sol : EnergySolution n μ ν p ε T f g) (d η t : ℝ) :
    functionalF sol d η t = ∫ x, TauCeti.W1p.value (sol.u t) x * testPsi n d η x t := by rfl

/-- Initial value $\mathcal{F}_d^\eta(0) = \varepsilon \int_{\mathbb{R}^n} f(x) \phi^\eta(x) \, dx$.
-/
@[simp, grind =]
theorem functionalF_zero {n : ℕ} {μ ν p ε T : ℝ} {f : H1Space n} {g : L2Space n}
    (sol : EnergySolution n μ ν p ε T f g) (d η : ℝ) :
    functionalF sol d η 0 = ε * ∫ x, TauCeti.W1p.value f x * spatialPhi n η x := by
  rw [functionalF_def, ← integral_const_mul]
  refine integral_congr_ae (sol.u_zero_ae.mono fun x hx ↦ ?_)
  dsimp only at hx ⊢; rw [hx, testPsi_zero]; ring

/-- The secondary weighted velocity functional
$$\mathcal{G}_d^\eta(t) := \int_{\mathbb{R}^n} \partial_t u(x, t) \psi_d^\eta(x, t) \, dx.$$ -/
def functionalG {n : ℕ} {μ ν p ε T : ℝ} {f : H1Space n} {g : L2Space n}
    (sol : EnergySolution n μ ν p ε T f g) (d η t : ℝ) : ℝ :=
  ∫ x, sol.ut t x * testPsi n d η x t

/-- Definitional unfolding of `functionalG`. -/
theorem functionalG_def {n : ℕ} {μ ν p ε T : ℝ} {f : H1Space n} {g : L2Space n}
    (sol : EnergySolution n μ ν p ε T f g) (d η t : ℝ) :
    functionalG sol d η t = ∫ x, sol.ut t x * testPsi n d η x t := by rfl

/-- Initial value $\mathcal{G}_d^\eta(0) = \varepsilon \int_{\mathbb{R}^n} g(x) \phi^\eta(x) \, dx$.
-/
@[simp, grind =]
theorem functionalG_zero {n : ℕ} {μ ν p ε T : ℝ} {f : H1Space n} {g : L2Space n}
    (sol : EnergySolution n μ ν p ε T f g) (d η : ℝ) :
    functionalG sol d η 0 = ε * ∫ x, g x * spatialPhi n η x := by
  rw [functionalG_def, ← integral_const_mul]
  refine integral_congr_ae (sol.ut_zero_ae.mono fun x hx ↦ ?_)
  dsimp only at hx ⊢; rw [hx, testPsi_zero]; ring

/-- The weighted nonlinear spatial slice integral
$$\int_{\mathbb{R}^n} |\partial_t u(x, t)|^p \psi_d^\eta(x, t) \, dx.$$ -/
def nonlinearSlice {n : ℕ} {μ ν p ε T : ℝ} {f : H1Space n} {g : L2Space n}
    (sol : EnergySolution n μ ν p ε T f g) (d η t : ℝ) : ℝ :=
  ∫ x, |sol.utSpacetime (x, t)| ^ p * testPsi n d η x t

/-- Definitional unfolding of `nonlinearSlice`. -/
theorem nonlinearSlice_def {n : ℕ} {μ ν p ε T : ℝ} {f : H1Space n} {g : L2Space n}
    (sol : EnergySolution n μ ν p ε T f g) (d η t : ℝ) :
    nonlinearSlice sol d η t = ∫ x, |sol.utSpacetime (x, t)| ^ p * testPsi n d η x t := by rfl

/-- Nonnegativity of `nonlinearSlice sol d η t` for `1 ≤ n` and `-1 < t`. -/
theorem nonlinearSlice_nonneg {n : ℕ} (hn : 1 ≤ n) {μ ν p ε T : ℝ} {f : H1Space n} {g : L2Space n}
    (sol : EnergySolution n μ ν p ε T f g) (d η : ℝ) {t : ℝ} (ht : -1 < t) :
    0 ≤ nonlinearSlice sol d η t :=
  integral_nonneg fun x ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (testPsi_pos hn ht d η x).le

/-- Under `HasConeSupport sol R` and `0 < p`, the weighted nonlinear slice `nonlinearSlice sol d η`
is interval-integrable on `0..t` for every `t ∈ [0, T)`. -/
theorem intervalIntegrable_nonlinearSlice {n : ℕ} {μ ν p ε T R : ℝ}
    {f : H1Space n} {g : L2Space n} (sol : EnergySolution n μ ν p ε T f g)
    (hcone : HasConeSupport sol R) (hp : 0 < p) (d η : ℝ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    IntervalIntegrable (nonlinearSlice sol d η) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
  obtain ⟨Φ, hΦ, hΦ_loc⟩ := exists_cone_localization_test (n := n) (R := R) ht d η
  have hprod : Integrable (fun q : Space n × ℝ ↦ |sol.utSpacetime q| ^ p * Φ q)
      (volume.prod (volume.restrict (Ioo 0 t))) := by
    have h1 : Integrable (fun q : Space n × ℝ ↦ |sol.utSpacetime q| ^ p * Φ q)
        ((volume.restrict Set.univ).prod (volume.restrict (Ioo 0 t))) := by
      rw [Measure.prod_restrict]; exact sol.integrableOn_nonlin Φ hΦ t ht
    simpa only [Measure.restrict_univ] using h1
  refine hprod.integral_prod_right.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_)
  dsimp only; refine integral_congr_ae ?_
  filter_upwards [hcone.utSpacetime_ae_eq_zero ⟨hs.1.le, hs.2.trans ht.2⟩] with x hut
  by_cases hgt : s + R < ‖x‖
  · simp [hut hgt, Real.zero_rpow hp.ne']
  · push Not at hgt; rw [(hΦ_loc s (Set.Ioo_subset_Icc_self hs) x hgt).self_of_nhds]

/-- Under `HasConeSupport sol R` and `0 < p`, the spatial integrand
`x ↦ |sol.utSpacetime (x, s)| ^ p * testPsi n d η x s` is integrable for a.e. `s ∈ (0, t)`. -/
theorem ae_integrable_nonlinearSlice {n : ℕ} {μ ν p ε T R : ℝ}
    {f : H1Space n} {g : L2Space n} (sol : EnergySolution n μ ν p ε T f g)
    (hcone : HasConeSupport sol R) (hp : 0 < p) (d η : ℝ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo 0 t),
      Integrable (fun x ↦ |sol.utSpacetime (x, s)| ^ p * testPsi n d η x s) volume := by
  obtain ⟨Φ, hΦ, hΦ_loc⟩ := exists_cone_localization_test (n := n) (R := R) ht d η
  have hprod : Integrable (fun q : Space n × ℝ ↦ |sol.utSpacetime q| ^ p * Φ q)
      (volume.prod (volume.restrict (Ioo 0 t))) := by
    have h1 : Integrable (fun q : Space n × ℝ ↦ |sol.utSpacetime q| ^ p * Φ q)
        ((volume.restrict Set.univ).prod (volume.restrict (Ioo 0 t))) := by
      rw [Measure.prod_restrict]; exact sol.integrableOn_nonlin Φ hΦ t ht
    simpa only [Measure.restrict_univ] using h1
  filter_upwards [hprod.prod_left_ae, ae_restrict_mem measurableSet_Ioo] with s hs_int hs
  refine hs_int.congr ?_
  filter_upwards [hcone.utSpacetime_ae_eq_zero ⟨hs.1.le, hs.2.trans ht.2⟩] with x hut
  by_cases hgt : s + R < ‖x‖
  · simp [hut hgt, Real.zero_rpow hp.ne']
  · push Not at hgt; rw [(hΦ_loc s (Set.Ioo_subset_Icc_self hs) x hgt).self_of_nhds]

/-- Exact time derivative of `functionalF sol d η` on `[0, T)` under forward light-cone support:
$$\frac{d}{dt} \mathcal{F}_d^\eta(t)
  = \mathcal{G}_d^\eta(t) + \left(\frac{d}{2(1 + t)} - \eta\right) \mathcal{F}_d^\eta(t).$$ -/
theorem hasDerivWithinAt_functionalF {n : ℕ} {μ ν p ε T R : ℝ}
    {f : H1Space n} {g : L2Space n} (sol : EnergySolution n μ ν p ε T f g)
    (hcone : HasConeSupport sol R) (d η : ℝ) :
    ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (functionalF sol d η)
        (functionalG sol d η t + (d / (2 * (1 + t)) - η) * functionalF sol d η t)
        (Ico 0 T) t := by
  intro t ht
  set t₁ : ℝ := (t + T) / 2
  have ht₁_Ico : t₁ ∈ Ico 0 T := by dsimp [t₁]; exact ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
  obtain ⟨Φ, hΦ, hΦ_loc⟩ := exists_cone_localization_test (n := n) (R := R) ht₁_Ico d η
  set hdΦ_cd := contDiff_timeDeriv_prod hΦ.contDiff
  set hdΦ_cs := hasCompactSupport_timeDeriv_prod hΦ.hasCompactSupport
  set g₁ := toLpSlice Φ hΦ.contDiff hΦ.hasCompactSupport
  set g₁' := toLpSlice (fun q : Space n × ℝ ↦ deriv (fun τ ↦ Φ (q.1, τ)) q.2) hdΦ_cd hdΦ_cs
  have hderiv_pair : HasDerivWithinAt (fun s ↦ ⟪(TauCeti.W1p.value (sol.u s) : L2Space n), g₁ s⟫_ℝ)
      (⟪sol.ut t, g₁ t⟫_ℝ + ⟪(TauCeti.W1p.value (sol.u t) : L2Space n), g₁' t⟫_ℝ)
      (Ico 0 T) t :=
    (HasDerivWithinAt.inner ℝ (sol.hasDerivWithinAt_u t ht)
      (hasDerivAt_toLpSlice Φ hΦ.contDiff hΦ.hasCompactSupport t).hasDerivWithinAt).congr_deriv
        (add_comm _ _)
  have hev_eq : (fun s ↦ ⟪(TauCeti.W1p.value (sol.u s) : L2Space n), g₁ s⟫_ℝ) =ᶠ[𝓝[Ico 0 T] t]
      functionalF sol d η := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by dsimp [t₁]; linarith [ht.2] : t < t₁)),
      self_mem_nhdsWithin] with s hs_lt hs_Ico
    rw [inner_toLpSlice, functionalF_def]; refine integral_congr_ae ?_
    filter_upwards [(hasConeSupport_iff sol R).mp hcone s hs_Ico] with x hu
    by_cases hgt : s + R < ‖x‖
    · simp [hu hgt]
    · push Not at hgt; rw [(hΦ_loc s ⟨hs_Ico.1, hs_lt.le⟩ x hgt).self_of_nhds]
  have hval_t : ⟪(TauCeti.W1p.value (sol.u t) : L2Space n), g₁ t⟫_ℝ = functionalF sol d η t :=
    hev_eq.self_of_nhdsWithin ht
  have hder_t : ⟪sol.ut t, g₁ t⟫_ℝ + ⟪(TauCeti.W1p.value (sol.u t) : L2Space n), g₁' t⟫_ℝ =
      functionalG sol d η t + (d / (2 * (1 + t)) - η) * functionalF sol d η t := by
    have ht_Icc : t ∈ Icc 0 t₁ := ⟨ht.1, by dsimp [t₁]; linarith [ht.2]⟩
    have hg_part : ⟪sol.ut t, g₁ t⟫_ℝ = functionalG sol d η t := by
      rw [inner_toLpSlice, functionalG_def]; refine integral_congr_ae ?_
      filter_upwards [hcone.ut_ae_eq_zero ht] with x hut
      by_cases hgt : t + R < ‖x‖
      · simp [hut hgt]
      · push Not at hgt; rw [(hΦ_loc t ht_Icc x hgt).self_of_nhds]
    have hf_part : ⟪(TauCeti.W1p.value (sol.u t) : L2Space n), g₁' t⟫_ℝ =
        (d / (2 * (1 + t)) - η) * functionalF sol d η t := by
      rw [inner_toLpSlice, functionalF_def, ← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [(hasConeSupport_iff sol R).mp hcone t ht] with x hu
      by_cases hgt : t + R < ‖x‖
      · simp [hu hgt]
      · push Not at hgt; have hev := hΦ_loc t ht_Icc x hgt
        have hev_t : (fun τ ↦ Φ (x, τ)) =ᶠ[𝓝 t] fun τ ↦ testPsi n d η x τ :=
          hev.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
        rw [hev_t.deriv_eq, deriv_testPsi n d η x (by linarith [ht.1])]; ring
    rw [hg_part, hf_part]
  rw [← hder_t]; exact hderiv_pair.congr_of_eventuallyEq hev_eq.symm hval_t.symm

/-- Continuity of `functionalF sol d η` on `[0, T)` under `HasConeSupport sol R`. -/
theorem continuousOn_functionalF {n : ℕ} {μ ν p ε T R : ℝ}
    {f : H1Space n} {g : L2Space n} (sol : EnergySolution n μ ν p ε T f g)
    (hcone : HasConeSupport sol R) (d η : ℝ) :
    ContinuousOn (functionalF sol d η) (Ico 0 T) :=
  fun t ht ↦ (hasDerivWithinAt_functionalF sol hcone d η t ht).continuousWithinAt

/-- Volterra integral identity relating $\mathcal{G}_d^\eta(t) +
(\eta + \frac{2\mu - d}{2(1 + t)})\mathcal{F}_d^\eta(t) +
\int_0^t \mathcal{K}_d^\eta(s)\mathcal{F}_d^\eta(s)\,ds$ to the integrated nonlinear slice plus
$\varepsilon C_1^\eta(f, g)$ on $[0, T)$ when `p > 0` and `HasConeSupport sol R`. -/
theorem functional_integral_eq09 {n : ℕ} {μ ν p ε T R : ℝ}
    {f : H1Space n} {g : L2Space n} (sol : EnergySolution n μ ν p ε T f g)
    (hcone : HasConeSupport sol R) (hp : 0 < p) (d η : ℝ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    functionalG sol d η t + (η + (2 * μ - d) / (2 * (1 + t))) * functionalF sol d η t +
      (∫ s in (0 : ℝ)..t, kernelK μ ν d η s * functionalF sol d η s) =
      (∫ s in (0 : ℝ)..t, nonlinearSlice sol d η s) +
        ε * initConstC1 μ d η (TauCeti.W1p.value f) g := by
  have he0 := sol.weak_eq_bis_testPsi_of_hasConeSupport hcone hp d η ht
  have h1t : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
  have hslice :
      (∫ x, (sol.ut t x * testPsi n d η x t -
        TauCeti.W1p.value (sol.u t) x * deriv (fun τ ↦ testPsi n d η x τ) t +
        (μ / (1 + t)) * TauCeti.W1p.value (sol.u t) x * testPsi n d η x t)) =
      functionalG sol d η t + (η + (2 * μ - d) / (2 * (1 + t))) * functionalF sol d η t := by
    have hut_int := integrable_of_ae_closedBall_zero_of_continuous _ (hcone.ut_ae_eq_zero ht)
      (contDiff_testPsi_left n d η t (k := 0)).continuous
    have hu_int := integrable_of_ae_closedBall_zero_of_continuous _
      ((hasConeSupport_iff sol R).mp hcone t ht) (contDiff_testPsi_left n d η t (k := 0)).continuous
    have heq : (fun x ↦ sol.ut t x * testPsi n d η x t -
        TauCeti.W1p.value (sol.u t) x * deriv (fun τ ↦ testPsi n d η x τ) t +
        (μ / (1 + t)) * TauCeti.W1p.value (sol.u t) x * testPsi n d η x t) =
        fun x ↦ sol.ut t x * testPsi n d η x t +
          (η + (2 * μ - d) / (2 * (1 + t))) *
            (TauCeti.W1p.value (sol.u t) x * testPsi n d η x t) := by
      ext x; rw [deriv_testPsi n d η x (by linarith [ht.1])]; field_simp [h1t]; ring
    rw [heq, integral_add hut_int (hu_int.const_mul _), integral_const_mul,
      functionalG_def, functionalF_def]
  rw [hslice] at he0; exact he0

/-- Differential-integral identity expressing
$\frac{d}{dt}\mathcal{F}_d^\eta(t) + \gamma(t)\mathcal{F}_d^\eta(t) +
\int_0^t \mathcal{K}_d^\eta(s)\mathcal{F}_d^\eta(s)\,ds$ as
$\int_0^t N(s)\,ds + \varepsilon C_1^\eta(f, g)$ on $[0, T)$ when `p > 0` and
`HasConeSupport sol R`. -/
theorem functional_diff_integral_eq6 {n : ℕ} {μ ν p ε T R : ℝ}
    {f : H1Space n} {g : L2Space n} (sol : EnergySolution n μ ν p ε T f g)
    (hcone : HasConeSupport sol R) (hp : 0 < p) (d η : ℝ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    (functionalG sol d η t + (d / (2 * (1 + t)) - η) * functionalF sol d η t) +
      coeffGamma μ d η t * functionalF sol d η t +
      (∫ s in (0 : ℝ)..t, kernelK μ ν d η s * functionalF sol d η s) =
      (∫ s in (0 : ℝ)..t, nonlinearSlice sol d η s) +
        ε * initConstC1 μ d η (TauCeti.W1p.value f) g := by
  have h09 := functional_integral_eq09 sol hcone hp d η ht
  have h1t : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
  have halg : (d / (2 * (1 + t)) - η) * functionalF sol d η t +
      coeffGamma μ d η t * functionalF sol d η t =
      (η + (2 * μ - d) / (2 * (1 + t))) * functionalF sol d η t := by
    rw [coeffGamma_def]; field_simp [h1t]; ring
  linarith

/-- Volterra integral identity relating $\mathcal{G}_d^\eta + \gamma_1 \mathcal{F}_d^\eta$ to
the integrated kernel and nonlinear slice on $[0, T)$ when `p > 0` and `HasConeSupport sol R`. -/
theorem functional_volterra_eq5bis {n : ℕ} {μ ν p ε T R : ℝ}
    {f : H1Space n} {g : L2Space n} (sol : EnergySolution n μ ν p ε T f g)
    (hcone : HasConeSupport sol R) (hp : 0 < p) (d η : ℝ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    functionalG sol d η t + coeffGamma1 μ d η t * functionalF sol d η t +
      (∫ s in (0 : ℝ)..t, kernelK μ ν d η s * functionalF sol d η s) =
      (∫ s in (0 : ℝ)..t, nonlinearSlice sol d η s) +
        ε * initConstC1 μ d η (TauCeti.W1p.value f) g := by
  rw [coeffGamma1_def]; exact functional_integral_eq09 sol hcone hp d η ht

/-! ### Localized Hölder lower bound (`\eqref{vt09}`) -/

/-- Localized Hölder lower bound on $[1, T)$: for `1 ≤ n`, `0 ≤ R`, `0 < η`, `1 < p`, and
`HasConeSupport sol R`, there exists `C > 0` such that whenever `t ∈ [1, T)`,
`0 ≤ functionalG sol d η t`, and the spatial slice `|∂_t u(·, t)|^p ψ_d^η(·, t)` is integrable,
$$C \big(\mathcal{G}_d^\eta(t)\big)^p (1 + t)^{-\frac{(d + n - 1)(p - 1)}{2}}
  \le \int_{\mathbb{R}^n} |\partial_t u(x, t)|^p \psi_d^\eta(x, t) \, dx.$$ -/
theorem exists_nonlinearSlice_ge_rpow_functionalG {n : ℕ} {μ ν p ε T : ℝ}
    {f : H1Space n} {g : L2Space n} (sol : EnergySolution n μ ν p ε T f g)
    (hn : 1 ≤ n) (d : ℝ) {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) (hp : 1 < p)
    (hcone : HasConeSupport sol R) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ico 1 T, 0 ≤ functionalG sol d η t →
      Integrable (fun x ↦ |sol.utSpacetime (x, t)| ^ p * testPsi n d η x t) volume →
      C * (functionalG sol d η t) ^ p *
          (1 + t) ^ (-(((d + (n : ℝ) - 1) * (p - 1)) / 2)) ≤
        nonlinearSlice sol d η t := by
  obtain ⟨C, hC, hpsi_bd⟩ := exists_rpow_integral_closedBall_testPsi_ge hn d hR hη hp
  refine ⟨C, hC, fun t ht hG hint ↦ ?_⟩
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have htm1 : -1 < t := by linarith [ht.1]
  have htR : 0 < t + R := by linarith [ht.1]
  have hp0 : 0 < p := zero_lt_one.trans hp
  set B : Set (Space n) := Metric.closedBall (0 : Space n) (t + R)
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have ht_Ico : t ∈ Ico 0 T := ⟨ht0, ht.2⟩
  have hG_ball : functionalG sol d η t = ∫ x in B, sol.ut t x * testPsi n d η x t := by
    rw [functionalG_def, ← integral_indicator hB_meas]; refine integral_congr_ae ?_
    filter_upwards [hcone.ut_ae_eq_zero ht_Ico] with x hut
    by_cases hxB : x ∈ B
    · simp [hxB]
    · simp [hxB, hut (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hxB)]
  have hN_ball : nonlinearSlice sol d η t = ∫ x in B, |sol.ut t x| ^ p * testPsi n d η x t := by
    rw [nonlinearSlice_def, ← integral_indicator hB_meas]; refine integral_congr_ae ?_
    filter_upwards [sol.utSpacetime_ae_eq t ht_Ico, hcone.utSpacetime_ae_eq_zero ht_Ico]
      with x hae hut
    by_cases hxB : x ∈ B
    · simp [hxB, hae]
    · simp [hxB, hut (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hxB),
        Real.zero_rpow hp0.ne']
  have hint_N_B : IntegrableOn (fun x ↦ |sol.ut t x| ^ p * testPsi n d η x t) B volume := by
    refine hint.integrableOn.congr_fun_ae ?_; rw [EventuallyEq, ae_restrict_iff' hB_meas]
    filter_upwards [sol.utSpacetime_ae_eq t ht_Ico] with x hae _; simp [hae]
  have hint_psi_B : IntegrableOn (fun x ↦ testPsi n d η x t) B volume :=
    integrableOn_testPsi n d η t (t + R)
  have hint_abs_B : IntegrableOn (fun x ↦ |sol.ut t x| * testPsi n d η x t) B volume := by
    have h0 : IntegrableOn (fun x ↦ sol.ut t x * testPsi n d η x t) B volume :=
      (integrable_of_ae_closedBall_zero_of_continuous _ (hcone.ut_ae_eq_zero ht_Ico)
        (contDiff_testPsi_left n d η t (k := 0)).continuous).integrableOn
    refine IntegrableOn.congr_fun_ae h0.norm (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (testPsi_pos hn htm1 d η x)]
  have h1p : 0 ≤ 1 / p := by positivity
  have h1q : 0 ≤ 1 - 1 / p := by have : 1 / p ≤ 1 := (div_le_one hp0).mpr hp.le; linarith
  have hsum : 1 / p + (1 - 1 / p) = 1 := by ring
  have hholder_enn :
      (∫⁻ x in B, ENNReal.ofReal (|sol.ut t x| * testPsi n d η x t)) ≤
        (∫⁻ x in B, ENNReal.ofReal (|sol.ut t x| ^ p * testPsi n d η x t)) ^ (1 / p) *
          (∫⁻ x in B, ENNReal.ofReal (testPsi n d η x t)) ^ (1 - 1 / p) := by
    refine Eq.trans_le ?_ (ENNReal.lintegral_mul_norm_pow_le
      hint_N_B.aemeasurable.ennreal_ofReal hint_psi_B.aemeasurable.ennreal_ofReal h1p h1q hsum)
    refine lintegral_congr fun x ↦ ?_
    have hpsi_nn : 0 ≤ testPsi n d η x t := (testPsi_pos hn htm1 d η x).le
    have hut_nn : 0 ≤ |sol.ut t x| := abs_nonneg _
    symm
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hut_nn _) hpsi_nn) h1p,
      ENNReal.ofReal_rpow_of_nonneg hpsi_nn h1q,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hut_nn _) hpsi_nn) _)]
    congr 1
    rw [Real.mul_rpow (Real.rpow_nonneg hut_nn _) hpsi_nn, ← Real.rpow_mul hut_nn,
      mul_one_div_cancel hp0.ne', Real.rpow_one, mul_assoc,
      ← Real.rpow_add (testPsi_pos hn htm1 d η x), hsum, Real.rpow_one]
  have hofReal_abs : ENNReal.ofReal (∫ x in B, |sol.ut t x| * testPsi n d η x t) =
      ∫⁻ x in B, ENNReal.ofReal (|sol.ut t x| * testPsi n d η x t) :=
    ofReal_integral_eq_lintegral_ofReal hint_abs_B
      (ae_of_all _ fun x ↦ mul_nonneg (abs_nonneg _) (testPsi_pos hn htm1 d η x).le)
  have hofReal_N : ENNReal.ofReal (nonlinearSlice sol d η t) =
      ∫⁻ x in B, ENNReal.ofReal (|sol.ut t x| ^ p * testPsi n d η x t) := by
    rw [hN_ball]
    exact ofReal_integral_eq_lintegral_ofReal hint_N_B
      (ae_of_all _ fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (testPsi_pos hn htm1 d η x).le)
  have hofReal_psi : ENNReal.ofReal (∫ x in B, testPsi n d η x t) =
      ∫⁻ x in B, ENNReal.ofReal (testPsi n d η x t) :=
    ofReal_integral_eq_lintegral_ofReal hint_psi_B
      (ae_of_all _ fun x ↦ (testPsi_pos hn htm1 d η x).le)
  rw [← hofReal_abs, ← hofReal_N, ← hofReal_psi] at hholder_enn
  have hN_nn : 0 ≤ nonlinearSlice sol d η t := nonlinearSlice_nonneg hn sol d η htm1
  have hpsi_pos : 0 < ∫ x in B, testPsi n d η x t :=
    integral_closedBall_testPsi_pos hn d η htm1 htR
  have hholder_real : ∫ x in B, |sol.ut t x| * testPsi n d η x t ≤
      (nonlinearSlice sol d η t) ^ (1 / p) * (∫ x in B, testPsi n d η x t) ^ (1 - 1 / p) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hN_nn h1p, ENNReal.ofReal_rpow_of_nonneg hpsi_pos.le h1q,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hN_nn _)] at hholder_enn
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hN_nn _)
      (Real.rpow_nonneg hpsi_pos.le _))).mp hholder_enn
  have hG_le_abs : functionalG sol d η t ≤ ∫ x in B, |sol.ut t x| * testPsi n d η x t := by
    rw [hG_ball]
    calc ∫ x in B, sol.ut t x * testPsi n d η x t
        ≤ ‖∫ x in B, sol.ut t x * testPsi n d η x t‖ := Real.le_norm_self _
      _ ≤ ∫ x in B, ‖sol.ut t x * testPsi n d η x t‖ := norm_integral_le_integral_norm _
      _ = ∫ x in B, |sol.ut t x| * testPsi n d η x t := by
          refine setIntegral_congr_fun hB_meas fun x _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (testPsi_pos hn htm1 d η x)]
  have hG_rpow : (functionalG sol d η t) ^ p ≤
      nonlinearSlice sol d η t * (∫ x in B, testPsi n d η x t) ^ (p - 1) := by
    calc (functionalG sol d η t) ^ p
        ≤ ((nonlinearSlice sol d η t) ^ (1 / p) *
            (∫ x in B, testPsi n d η x t) ^ (1 - 1 / p)) ^ p :=
          Real.rpow_le_rpow hG (hG_le_abs.trans hholder_real) hp0.le
      _ = ((nonlinearSlice sol d η t) ^ (1 / p)) ^ p *
            ((∫ x in B, testPsi n d η x t) ^ (1 - 1 / p)) ^ p :=
          Real.mul_rpow (Real.rpow_nonneg hN_nn _) (Real.rpow_nonneg hpsi_pos.le _)
      _ = nonlinearSlice sol d η t * (∫ x in B, testPsi n d η x t) ^ (p - 1) := by
          rw [← Real.rpow_mul hN_nn, one_div_mul_cancel hp0.ne', Real.rpow_one,
            ← Real.rpow_mul hpsi_pos.le]
          congr 2; field_simp [hp0.ne']
  calc C * (functionalG sol d η t) ^ p *
        (1 + t) ^ (-(((d + (n : ℝ) - 1) * (p - 1)) / 2))
      = (functionalG sol d η t) ^ p *
          (C * (1 + t) ^ (-((d + (n : ℝ) - 1) * (p - 1) / 2))) := by ring
    _ ≤ (functionalG sol d η t) ^ p * (∫ x in B, testPsi n d η x t) ^ (1 - p) :=
        mul_le_mul_of_nonneg_left (hpsi_bd t ht0 htR) (Real.rpow_nonneg hG _)
    _ ≤ (nonlinearSlice sol d η t * (∫ x in B, testPsi n d η x t) ^ (p - 1)) *
          (∫ x in B, testPsi n d η x t) ^ (1 - p) :=
        mul_le_mul_of_nonneg_right hG_rpow (Real.rpow_nonneg hpsi_pos.le _)
    _ = nonlinearSlice sol d η t := by
        rw [mul_assoc, ← Real.rpow_add hpsi_pos, show (p - 1) + (1 - p) = 0 by ring,
          Real.rpow_zero, mul_one]

end Papers.arxiv_2604_06478
