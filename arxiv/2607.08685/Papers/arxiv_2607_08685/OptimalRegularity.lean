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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2607_08685.Defs
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Basic
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Diffeomorph
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2607_08685.HarnackBetaGrowth
import Papers.arxiv_2607_08685.HolderRegularity
import Papers.arxiv_2607_08685.PositiveSetPoisson
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.MetricSpace.Holder

/-!
# Optimal $C^{1,\beta-1}$ Regularity for Minimizers of the Alt–Phillips Problem

Formalizes Theorem `thm:optimal_regularity` from Section 3 of
`main.tex` (`arXiv:2607.08685`) under standard Lean axioms.

For any dimension $d \ge 1$ and $\gamma \in (0, 1)$ with $\beta = \frac{2}{2 - \gamma} \in (1, 2)$,
every nonnegative local minimizer $u \in W^{1,2}(B_1)$ of $\mathcal{J}^\gamma$ (and more generally
$\mathcal{J}^\gamma_\lambda$ for $\lambda \in [0, 1]$) has precise representative $u^* \in
C^{1,\beta-1}_{\mathrm{loc}}(B_1)$ agreeing almost everywhere with $u$ and $\nabla u^*$ agreeing
almost everywhere with $W^{1,2}.\mathrm{gradient}\,u$, together with the uniform estimate
$$\|u^*\|_{L^\infty(\overline{B_{1/2}})} + \|\nabla u^*\|_{L^\infty(\overline{B_{1/2}})} +
  [\nabla u^*]_{C^{0,\beta-1}(\overline{B_{1/2}})}
  \le C(d,\gamma)\left(1 + \|u\|_{L^2(B_1)}\right).$$

## Main declarations

All declarations are in `Papers.arxiv_2607_08685`:

* `optimal_regularity_lambda`: interior $C^{1,\beta-1}_{\mathrm{loc}}(B_1)$ regularity and uniform
  $C^{1,\beta-1}(\overline{B_{1/2}})$ estimate for $\lambda$-Alt–Phillips minimizers with
  $\lambda \in [0, 1]$.
* `optimal_regularity`: Theorem `thm:optimal_regularity` for nonnegative minimizers of
  `altPhillipsEnergy γ (unitBallOpens (EuclideanSpace ℝ (Fin d)))`.
* `optimal_regularity_norm`: explicit combined $C^{1,\beta-1}(\overline{B_{1/2}})$ norm bound
  version of `optimal_regularity`.

## Source correspondence

Corresponds to Theorem `thm:optimal_regularity` in Section 3 of
`main.tex` (`arXiv:2607.08685`).

-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.MeasureTheory TauCeti.PDE PDE
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace Papers.arxiv_2607_08685

/-! ### Rescaling, positivity-point, and zero-point differentiability helpers -/

section OptimalRegularityHelpers

private lemma memLp_value_unitBall {d : ℕ}
    (u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2) :
    MemLp (W1p.value u) 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  simpa only [coe_unitBallOpens] using Lp.memLp (W1p.value u)

private lemma setAverage_ball_one_le_of_norm_le {d : ℕ}
    (u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2) :
    ‖W1p.value u‖ ≤
        Real.sqrt (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) →
      (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, (W1p.value u x) ^ 2 ∂volume) ≤ 1 := by
  intro hnorm
  set V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV₁ : 0 < V₁ := measureReal_ball_pos volume 0 one_pos
  have hsq : ‖W1p.value u‖ ^ 2 ≤ V₁ := by
    calc ‖W1p.value u‖ ^ 2 ≤ (Real.sqrt V₁) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = V₁ := Real.sq_sqrt hV₁.le
  have hint : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, (W1p.value u x) ^ 2 ∂volume =
      ‖W1p.value u‖ ^ 2 := by
    simp only [← coe_unitBallOpens]
    simpa only [Real.norm_eq_abs, sq_abs] using Lp.integral_norm_sq_eq_norm_sq (W1p.value u)
  rw [setAverage_eq, smul_eq_mul, hint, inv_mul_le_iff₀ hV₁, mul_one]
  exact hsq

private lemma norm_value_le_sqrt_volume_of_setAverage_le_one {d : ℕ}
    (u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2)
    (hu : (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      (W1p.value u x) ^ 2 ∂volume) ≤ 1) :
    ‖W1p.value u‖ ≤ Real.sqrt (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  set V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV₁ : 0 < V₁ := measureReal_ball_pos volume 0 one_pos
  have hint : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, (W1p.value u x) ^ 2 ∂volume =
      ‖W1p.value u‖ ^ 2 := by
    simp only [← coe_unitBallOpens]
    simpa only [Real.norm_eq_abs, sq_abs] using Lp.integral_norm_sq_eq_norm_sq (W1p.value u)
  rw [setAverage_eq, smul_eq_mul, hint, inv_mul_le_iff₀ hV₁, mul_one] at hu
  exact Real.le_sqrt_of_sq_le hu

private lemma isPerturbedDirichletMinimizer_smul_lambda {d : ℕ}
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {lam M : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hM : 1 ≤ M)
    {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2}
    (hu_min : IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam
      (unitBallOpens (EuclideanSpace ℝ (Fin d))) u) :
    lam * M ^ (γ - 2) ∈ Set.Icc (0 : ℝ) 1 ∧
      IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ)
        (lam * M ^ (γ - 2)) (unitBallOpens (EuclideanSpace ℝ (Fin d))) (M⁻¹ • u) := by
  have hM_pos : 0 < M := by linarith
  have hpow_le : M ^ (γ - 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM (by linarith)
  have hpow_nn : 0 ≤ M ^ (γ - 2) := Real.rpow_nonneg hM_pos.le _
  refine ⟨⟨mul_nonneg hlam.1 hpow_nn, by nlinarith [hlam.1, hlam.2]⟩, ?_⟩
  let B := unitBallOpens (EuclideanSpace ℝ (Fin d))
  let F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun _ z => (max z 0) ^ γ
  have henergy_scale : ∀ y : W1p volume B 2,
      perturbedDirichletEnergy F lam B (M • y) =
        M ^ 2 * perturbedDirichletEnergy F (lam * M ^ (γ - 2)) B y := by
    intro y
    rw [perturbedDirichletEnergy_def, perturbedDirichletEnergy_def, ← integral_const_mul (M ^ 2)]
    refine integral_congr_ae ?_
    have hval : W1p.value (M • y) =ᵐ[volume.restrict B]
        fun x => M * W1p.value y x := by
      rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
      exact (Lp.coeFn_smul M (W1p.value y)).mono fun x hx => by
        rw [hx, Pi.smul_apply, smul_eq_mul]
    have hgrad : W1p.gradient (M • y) =ᵐ[volume.restrict B]
        fun x => M • W1p.gradient y x := by
      rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
      exact Lp.coeFn_smul M (W1p.gradient y)
    filter_upwards [hval, hgrad] with x hvx hgx
    rw [hvx, hgx, norm_smul, Real.norm_of_nonneg hM_pos.le, mul_pow]
    dsimp only [F]
    have hmax : max (M * W1p.value y x) 0 = M * max (W1p.value y x) 0 := by
      rw [mul_max_of_nonneg (W1p.value y x) 0 hM_pos.le, mul_zero]
    rw [hmax, Real.mul_rpow hM_pos.le (le_max_right _ _)]
    have hexp : M ^ 2 * (lam * M ^ (γ - 2)) = lam * M ^ γ := by
      rw [← Real.rpow_two M]
      calc M ^ (2 : ℝ) * (lam * M ^ (γ - 2)) = lam * (M ^ (2 : ℝ) * M ^ (γ - 2)) := by ring
        _ = lam * M ^ (2 + (γ - 2)) := by rw [← Real.rpow_add hM_pos]
        _ = lam * M ^ γ := by ring_nf
    rw [← mul_assoc lam (M ^ γ) _, ← hexp]
    ring
  rw [isPerturbedDirichletMinimizer_iff]
  intro φ hφ
  have hsub : M • (M⁻¹ • u + φ) - u ∈ w1p0Submodule volume B 2 := by
    rw [smul_add, smul_inv_smul₀ hM_pos.ne', add_sub_cancel_left]
    exact Submodule.smul_mem _ M hφ
  have hmin_M := hu_min (M • (M⁻¹ • u + φ)) hsub
  rw [henergy_scale (M⁻¹ • u + φ)] at hmin_M
  have hu_eq : u = M • (M⁻¹ • u) := (smul_inv_smul₀ hM_pos.ne' u).symm
  have hmin_u : M ^ 2 * perturbedDirichletEnergy F (lam * M ^ (γ - 2)) B (M⁻¹ • u) =
      perturbedDirichletEnergy F lam B u := by
    conv_rhs => rw [hu_eq, henergy_scale (M⁻¹ • u)]
  rw [← hmin_u] at hmin_M
  exact le_of_mul_le_mul_left hmin_M (sq_pos_of_pos hM_pos)

private lemma nonneg_ae_smul_unitBall {d : ℕ}
    {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2}
    (hu : ∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d))), 0 ≤ W1p.value u x)
    {c : ℝ} (hc : 0 ≤ c) :
    ∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d))),
      0 ≤ W1p.value (c • u) x := by
  have hval : W1p.value (c • u) =ᵐ[volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d)))]
      fun x => c * W1p.value u x := by
    rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
    exact (Lp.coeFn_smul c (W1p.value u)).mono fun x hx => by
      rw [hx, Pi.smul_apply, smul_eq_mul]
  filter_upwards [hu, hval] with x hx hcx
  rw [hcx]
  exact mul_nonneg hc hx

private lemma preciseRepresentative_smul_eqOn {d : ℕ}
    (u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2) (c : ℝ)
    (hu_cont : ContinuousOn (preciseRepresentative volume (W1p.value u))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    (hu_ae : (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
      preciseRepresentative volume (W1p.value u)) :
    EqOn (preciseRepresentative volume (W1p.value (c • u)))
      (fun x => c * preciseRepresentative volume (W1p.value u) x)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hval : (W1p.value (c • u) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
      fun x => c * preciseRepresentative volume (W1p.value u) x := by
    have hs : W1p.value (c • u) =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
        fun x => c * W1p.value u x := by
      have hs0 : W1p.value (c • u) =ᵐ[volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d)))]
          fun x => c * W1p.value u x := by
        rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
        exact (Lp.coeFn_smul c (W1p.value u)).mono fun x hx => by
          rw [hx, Pi.smul_apply, smul_eq_mul]
      simpa only [coe_unitBallOpens] using hs0
    filter_upwards [hs, hu_ae] with x hx1 hx2
    rw [hx1, hx2]
  have hlocInt : LocallyIntegrableOn (W1p.value (c • u))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) volume :=
    (MeasureTheory.MemLp.integrableOn_of_subset (memLp_value_unitBall (c • u)) one_le_two
      subset_rfl measure_ball_lt_top.ne).locallyIntegrableOn
  exact eqOn_preciseRepresentative_of_continuousOn Metric.isOpen_ball hlocInt hval
    (continuousOn_const.mul hu_cont)

private lemma nonneg_on_ball_of_continuousOn_of_nonneg_ae {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2}
    (hf_cont : ContinuousOn f (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    (hf_ae : (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)] f)
    (hu_nonneg : ∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d))),
      0 ≤ W1p.value u x) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, 0 ≤ f x := by
  intro x hx
  by_contra! hlt
  set U : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ f ⁻¹' Set.Iio 0
  have hU_open : IsOpen U := hf_cont.isOpen_inter_preimage Metric.isOpen_ball isOpen_Iio
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x, hx, hlt⟩
  have hU_sub :
      U ⊆ (unitBallOpens (EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [coe_unitBallOpens]
    exact Set.inter_subset_left
  have hU_empty : ∀ᵐ z ∂volume.restrict U, False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hU_sub hu_nonneg,
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hf_ae,
      ae_restrict_mem hU_open.measurableSet] with z hz1 hz2 hzU
    rw [hz2] at hz1
    exact not_le_of_gt hzU.2 hz1
  have hU_zero : volume U = 0 := by simpa using ae_iff.1 hU_empty
  exact hU_pos.ne' hU_zero

private lemma center_rescaled_quarter_ball_harnack {d : ℕ}
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2}
    (hu_nonneg : ∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d))),
      0 ≤ W1p.value u x)
    (hu_L2 : (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      (W1p.value u x) ^ 2 ∂volume) ≤ 1)
    (hu_min : IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam
      (unitBallOpens (EuclideanSpace ℝ (Fin d))) u)
    (hu_cont : ContinuousOn (preciseRepresentative volume (W1p.value u))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    (hu_ae : (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
      preciseRepresentative volume (W1p.value u))
    {cH CH ηH : ℝ}
    (harnack_thm : ∀ {lam' : ℝ}, lam' ∈ Set.Icc (0 : ℝ) 1 →
      ∀ {v : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2},
        (∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d))), 0 ≤ W1p.value v x) →
        (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, (W1p.value v x) ^ 2 ∂volume) ≤ 1 →
        IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam'
          (unitBallOpens (EuclideanSpace ℝ (Fin d))) v →
        let vStar := preciseRepresentative volume (W1p.value v)
        (0 < vStar 0 ∧
          ∀ y : EuclideanSpace ℝ (Fin d),
            ‖y‖ ≤ ηH * (vStar 0) ^ (1 / altPhillipsExponent γ) →
            y ∈ (unitBallOpens (EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d))) ∧
            cH * vStar 0 ≤ vStar y ∧ vStar y ≤ CH * vStar 0) ∨
        (vStar 0 = 0 ∧
          ∀ r : ℝ, 0 < r → r < 1 / 2 →
            Real.sqrt (⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
              (W1p.value v y) ^ 2 ∂volume) ≤ CH * r ^ altPhillipsExponent γ))
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Metric.closedBall 0 (1 / 2))
    (hz_pos : 0 < preciseRepresentative volume (W1p.value u) z)
    {η₂ : ℝ}
    (hη₂_bd : 2 * η₂ ≤ ηH * ((4 : ℝ) ^ (altPhillipsExponent γ + (d : ℝ) / 2)) ^
      (-1 / altPhillipsExponent γ)) :
    ∀ x ∈ Metric.ball z (2 * (η₂ * (preciseRepresentative volume (W1p.value u) z) ^
        (1 / altPhillipsExponent γ))),
      cH * preciseRepresentative volume (W1p.value u) z ≤
        preciseRepresentative volume (W1p.value u) x ∧
      preciseRepresentative volume (W1p.value u) x ≤
        CH * preciseRepresentative volume (W1p.value u) z := by
  let B := unitBallOpens (EuclideanSpace ℝ (Fin d))
  set β : ℝ := altPhillipsExponent γ
  have hβ_pos : 0 < β := altPhillipsExponent_pos hγ1
  set r₀ : ℝ := 1 / 4
  have hr₀ : 0 < r₀ := by norm_num
  have hball : dist z 0 + r₀ ≤ 1 := by
    rw [Metric.mem_closedBall] at hz
    dsimp only [r₀]
    linarith
  set K₀ : ℝ := (4 : ℝ) ^ (β + (d : ℝ) / 2)
  have hK₀_ge : 1 ≤ K₀ := Real.one_le_rpow (by norm_num) (by positivity)
  have hK₀_pos : 0 < K₀ := by linarith
  set σ₀ : ℝ := r₀ ^ (-β)
  have hσ₀_pos : 0 < σ₀ := Real.rpow_pos_of_pos hr₀ _
  set w : W1p volume B 2 := rescaledUnitBallW1p u z r₀ hr₀ hball σ₀ 0
  set v : W1p volume B 2 := K₀⁻¹ • w
  have hw_nonneg : ∀ᵐ y ∂volume.restrict B, 0 ≤ W1p.value w y := by
    have hsub : Metric.ball (z + r₀ • (0 : EuclideanSpace ℝ (Fin d))) (r₀ * 1) ⊆
        (B : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [smul_zero, add_zero, mul_one, coe_unitBallOpens]
      intro y hy
      rw [Metric.mem_ball] at hy ⊢
      linarith [dist_triangle y z 0]
    have hmax : (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Metric.ball (z + r₀ • (0 : EuclideanSpace ℝ (Fin d))) (r₀ * 1))]
        fun x => max (W1p.value u x) 0 :=
      (ae_restrict_of_ae_restrict_of_subset hsub hu_nonneg).mono fun x hx => (max_eq_left hx).symm
    have hpull := ae_restrict_ball_add_smul z (0 : EuclideanSpace ℝ (Fin d)) hr₀ 1 hmax
    rw [← coe_unitBallOpens (EuclideanSpace ℝ (Fin d))] at hpull
    filter_upwards [value_rescaledUnitBallW1p_ae u z hr₀ hball σ₀ 0, hpull] with y hy1 hy2
    rw [hy1, sub_zero, hy2]
    exact mul_nonneg hσ₀_pos.le (le_max_right _ _)
  have hv_nonneg : ∀ᵐ y ∂volume.restrict B, 0 ≤ W1p.value v y :=
    nonneg_ae_smul_unitBall hw_nonneg (inv_nonneg.2 hK₀_pos.le)
  have hw_min : IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam B w :=
    isPerturbedDirichletMinimizer_altPhillips_rescaledUnitBallW1p hγ0 hγ1 hu_min hr₀ hball
  obtain ⟨hlam_v, hv_min⟩ := isPerturbedDirichletMinimizer_smul_lambda hγ0 hγ1 hlam hK₀_ge hw_min
  have hv_L2 : (⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      (W1p.value v y) ^ 2 ∂volume) ≤ 1 := by
    have hw_avg : (⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        (W1p.value w y) ^ 2 ∂volume) =
        σ₀ ^ 2 * ⨍ x in Metric.ball z r₀, (W1p.value u x) ^ 2 ∂volume := by
      have hae : (fun y => (W1p.value w y) ^ 2)
          =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
          fun y => σ₀ ^ 2 • (W1p.value u (z + r₀ • y)) ^ 2 := by
        have hw_val : (W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ)
            =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
            fun y => σ₀ * (W1p.value u (z + r₀ • y) - 0) := by
          simpa only [w, coe_unitBallOpens] using
            value_rescaledUnitBallW1p_ae u z hr₀ hball σ₀ 0
        refine hw_val.mono fun y hy => ?_
        dsimp only at hy ⊢
        rw [hy, sub_zero, mul_pow, smul_eq_mul]
      rw [average_congr hae, average_const_smul, smul_eq_mul,
        setAverage_ball_add_smul z 0 hr₀ one_pos (fun x => (W1p.value u x) ^ 2),
        smul_zero, add_zero, mul_one]
    have hv_avg : (⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        (W1p.value v y) ^ 2 ∂volume) =
        (K₀⁻¹) ^ 2 * ⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
          (W1p.value w y) ^ 2 ∂volume := by
      have hae : (fun y => (W1p.value v y) ^ 2)
          =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
          fun y => (K₀⁻¹) ^ 2 • (W1p.value w y) ^ 2 := by
        have hs : W1p.value v =ᵐ[volume.restrict B] fun y => K₀⁻¹ * W1p.value w y := by
          rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
          exact (Lp.coeFn_smul K₀⁻¹ (W1p.value w)).mono fun y hy => by
            rw [hy, Pi.smul_apply, smul_eq_mul]
        have hs_ball : (W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ)
            =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
            fun y => K₀⁻¹ * W1p.value w y := by
          simpa only [B, coe_unitBallOpens] using hs
        exact hs_ball.mono fun y hy => by dsimp only; rw [hy, mul_pow, smul_eq_mul]
      rw [average_congr hae, average_const_smul, smul_eq_mul]
    set V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    have hV₁ : 0 < V₁ := measureReal_ball_pos volume 0 one_pos
    have hball_sub : Metric.ball z r₀ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      intro y hy
      rw [Metric.mem_ball] at hy ⊢
      linarith [dist_triangle y z 0]
    have hint_u1 : IntegrableOn (fun x => (W1p.value u x) ^ 2)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) volume :=
      (memLp_value_unitBall u).integrable_sq
    have hint_mono : ∫ x in Metric.ball z r₀, (W1p.value u x) ^ 2 ∂volume ≤
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, (W1p.value u x) ^ 2 ∂volume :=
      setIntegral_mono_set hint_u1 (ae_of_all _ fun _ => sq_nonneg _) hball_sub.eventuallySubset
    have hvol_r₀ : volume.real (Metric.ball z r₀) = r₀ ^ d * V₁ := by
      dsimp only [V₁]
      rw [Measure.addHaar_real_ball_of_pos volume z hr₀, finrank_euclideanSpace_fin]
    have hu_ball_avg : ⨍ x in Metric.ball z r₀, (W1p.value u x) ^ 2 ∂volume ≤ (r₀ ^ d)⁻¹ := by
      rw [setAverage_eq, smul_eq_mul, hvol_r₀]
      have h1 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
          (W1p.value u x) ^ 2 ∂volume ≤ V₁ := by
        rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hV₁, mul_one] at hu_L2
        exact hu_L2
      calc (r₀ ^ d * V₁)⁻¹ * ∫ x in Metric.ball z r₀, (W1p.value u x) ^ 2 ∂volume
          ≤ (r₀ ^ d * V₁)⁻¹ * V₁ := mul_le_mul_of_nonneg_left (hint_mono.trans h1)
            (inv_nonneg.2 (by positivity))
        _ = (r₀ ^ d)⁻¹ := by field_simp [hV₁.ne', (pow_pos hr₀ d).ne']
    have hK₀_sq : (K₀⁻¹) ^ 2 * (σ₀ ^ 2 * (r₀ ^ d)⁻¹) = 1 := by
      have h4 : (4 : ℝ) = r₀⁻¹ := by dsimp only [r₀]; norm_num
      have hK_eq : K₀ = r₀ ^ (-β - (d : ℝ) / 2) := by
        dsimp only [K₀]
        rw [h4, Real.inv_rpow hr₀.le, ← Real.rpow_neg hr₀.le]
        congr 1; ring
      have hd_inv : (r₀ ^ d)⁻¹ = r₀ ^ (-(d : ℝ)) := by
        rw [← Real.rpow_natCast r₀ d, ← Real.rpow_neg hr₀.le]
      dsimp only [σ₀]
      rw [hK_eq, ← Real.rpow_neg hr₀.le, hd_inv, ← Real.rpow_two, ← Real.rpow_two,
        ← Real.rpow_mul hr₀.le, ← Real.rpow_mul hr₀.le, ← Real.rpow_add hr₀,
        ← Real.rpow_add hr₀]
      have hexp : -(-β - (d : ℝ) / 2) * 2 + (-β * 2 + -(d : ℝ)) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    calc (⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, (W1p.value v y) ^ 2 ∂volume)
        = (K₀⁻¹) ^ 2 * (σ₀ ^ 2 * ⨍ x in Metric.ball z r₀, (W1p.value u x) ^ 2 ∂volume) := by
          rw [hv_avg, hw_avg]
      _ ≤ (K₀⁻¹) ^ 2 * (σ₀ ^ 2 * (r₀ ^ d)⁻¹) := by gcongr
      _ = 1 := hK₀_sq
  have hmaps_z : MapsTo (fun y : EuclideanSpace ℝ (Fin d) => z + r₀ • y)
      (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy ⊢
    calc ‖z + r₀ • y‖ ≤ ‖z‖ + ‖r₀ • y‖ := norm_add_le _ _
      _ = dist z 0 + r₀ * ‖y‖ := by rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr₀.le]
      _ < dist z 0 + r₀ * 1 := by gcongr
      _ ≤ 1 := by linarith
  have hw_cont_fun : ContinuousOn (fun y : EuclideanSpace ℝ (Fin d) =>
      σ₀ * preciseRepresentative volume (W1p.value u) (z + r₀ • y))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    continuousOn_const.mul (hu_cont.comp ((continuous_const.add
      (continuous_id.const_smul r₀)).continuousOn) hmaps_z)
  have hw_ae_fun : (W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
      fun y => σ₀ * preciseRepresentative volume (W1p.value u) (z + r₀ • y) := by
    have hball_u : Metric.ball (z + r₀ • (0 : EuclideanSpace ℝ (Fin d))) (r₀ * 1) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [smul_zero, add_zero, mul_one]
      intro x hx
      rw [Metric.mem_ball] at hx ⊢
      linarith [dist_triangle x z 0]
    have hpull := ae_restrict_ball_add_smul z (0 : EuclideanSpace ℝ (Fin d)) hr₀ 1
      (ae_restrict_of_ae_restrict_of_subset hball_u hu_ae)
    have hw_val : (W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
        fun y => σ₀ * (W1p.value u (z + r₀ • y) - 0) := by
      simpa only [w, coe_unitBallOpens] using
        value_rescaledUnitBallW1p_ae u z hr₀ hball σ₀ 0
    filter_upwards [hw_val, hpull] with y hy1 hy2
    rw [hy1, sub_zero, hy2]
  have hw_locInt : LocallyIntegrableOn (W1p.value w)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) volume :=
    (MeasureTheory.MemLp.integrableOn_of_subset (memLp_value_unitBall w) one_le_two
      subset_rfl measure_ball_lt_top.ne).locallyIntegrableOn
  have hwStar_eq : EqOn (preciseRepresentative volume (W1p.value w))
      (fun y => σ₀ * preciseRepresentative volume (W1p.value u) (z + r₀ • y))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    eqOn_preciseRepresentative_of_continuousOn Metric.isOpen_ball hw_locInt hw_ae_fun hw_cont_fun
  have hw_cont : ContinuousOn (preciseRepresentative volume (W1p.value w))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    hw_cont_fun.congr fun y hy => hwStar_eq hy
  have hvStar_eq : EqOn (preciseRepresentative volume (W1p.value v))
      (fun y => K₀⁻¹ * (σ₀ * preciseRepresentative volume (W1p.value u) (z + r₀ • y)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    intro y hy
    have hw_ae_ball : (W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
        preciseRepresentative volume (W1p.value w) := by
      simpa only [B, coe_unitBallOpens] using W1p.ae_eq_preciseRepresentative w
    have h1 := preciseRepresentative_smul_eqOn w K₀⁻¹ hw_cont hw_ae_ball hy
    have h2 := hwStar_eq hy
    dsimp only at h1 h2 ⊢
    rw [h1, h2]
  have hv0_eq : preciseRepresentative volume (W1p.value v) 0 =
      K₀⁻¹ * σ₀ * preciseRepresentative volume (W1p.value u) z := by
    have h0 := hvStar_eq (Metric.mem_ball_self one_pos)
    simpa only [smul_zero, add_zero, mul_assoc] using h0
  have hv0_pos : 0 < preciseRepresentative volume (W1p.value v) 0 := by
    rw [hv0_eq]
    exact mul_pos (mul_pos (inv_pos.2 hK₀_pos) hσ₀_pos) hz_pos
  rcases harnack_thm hlam_v hv_nonneg hv_L2 hv_min with ⟨_, hv_harnack⟩ | ⟨hv0_zero, _⟩
  · intro x hx
    set ρ : ℝ := η₂ * (preciseRepresentative volume (W1p.value u) z) ^ (1 / β)
    set y : EuclideanSpace ℝ (Fin d) := r₀⁻¹ • (x - z)
    have hy_norm : ‖y‖ ≤ ηH * (preciseRepresentative volume (W1p.value v) 0) ^ (1 / β) := by
      have hxz : ‖x - z‖ < 2 * ρ := by rwa [← dist_eq_norm, ← Metric.mem_ball]
      have hy_eq : ‖y‖ = r₀⁻¹ * ‖x - z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr₀.le)]
      have hrad_eq : ηH * (preciseRepresentative volume (W1p.value v) 0) ^ (1 / β) =
          r₀⁻¹ * (ηH * K₀ ^ (-1 / β) *
            (preciseRepresentative volume (W1p.value u) z) ^ (1 / β)) := by
        rw [hv0_eq, Real.mul_rpow (mul_nonneg (inv_nonneg.2 hK₀_pos.le) hσ₀_pos.le) hz_pos.le,
          Real.mul_rpow (inv_nonneg.2 hK₀_pos.le) hσ₀_pos.le,
          Real.inv_rpow hK₀_pos.le, ← Real.rpow_neg hK₀_pos.le]
        have hσ_pow : σ₀ ^ (1 / β) = r₀⁻¹ := by
          dsimp only [σ₀]
          rw [← Real.rpow_mul hr₀.le, neg_mul, mul_one_div_cancel hβ_pos.ne',
            Real.rpow_neg_one]
        rw [hσ_pow, neg_div]
        ring
      rw [hy_eq, hrad_eq]
      calc r₀⁻¹ * ‖x - z‖ ≤ r₀⁻¹ * (2 * ρ) :=
            mul_le_mul_of_nonneg_left hxz.le (inv_nonneg.2 hr₀.le)
        _ = r₀⁻¹ * ((2 * η₂) * (preciseRepresentative volume (W1p.value u) z) ^ (1 / β)) := by
            dsimp only [ρ]; ring
        _ ≤ r₀⁻¹ * ((ηH * K₀ ^ (-1 / β)) *
              (preciseRepresentative volume (W1p.value u) z) ^ (1 / β)) := by
            gcongr
        _ = r₀⁻¹ * (ηH * K₀ ^ (-1 / β) *
              (preciseRepresentative volume (W1p.value u) z) ^ (1 / β)) := by ring
    obtain ⟨hy_unit, hv_low, hv_high⟩ := hv_harnack y hy_norm
    have hxy : z + r₀ • y = x := by
      dsimp only [y]
      rw [smul_inv_smul₀ hr₀.ne', add_sub_cancel]
    have hvy : preciseRepresentative volume (W1p.value v) y =
        K₀⁻¹ * σ₀ * preciseRepresentative volume (W1p.value u) x := by
      have hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        simpa only [coe_unitBallOpens] using hy_unit
      have h1 := hvStar_eq hy_ball
      dsimp only at h1
      rw [h1, hxy, mul_assoc]
    have hcoeff_pos : 0 < K₀⁻¹ * σ₀ := mul_pos (inv_pos.2 hK₀_pos) hσ₀_pos
    rw [hv0_eq, hvy] at hv_low hv_high
    refine ⟨?_, ?_⟩
    · have h1 : K₀⁻¹ * σ₀ * (cH * preciseRepresentative volume (W1p.value u) z) ≤
          K₀⁻¹ * σ₀ * preciseRepresentative volume (W1p.value u) x := by
        linarith only [hv_low]
      exact le_of_mul_le_mul_left h1 hcoeff_pos
    · have h1 : K₀⁻¹ * σ₀ * preciseRepresentative volume (W1p.value u) x ≤
          K₀⁻¹ * σ₀ * (CH * preciseRepresentative volume (W1p.value u) z) := by
        linarith only [hv_high]
      exact le_of_mul_le_mul_left h1 hcoeff_pos
  · exact absurd hv0_zero hv0_pos.ne'

private lemma hasFDerivAt_zero_of_zero_at_point {d : ℕ}
    {uStar : EuclideanSpace ℝ (Fin d) → ℝ} {β η₂ : ℝ} (hβ : 1 < β) (hη₂ : 0 < η₂)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀_ball : x₀ ∈ Metric.ball 0 (1 / 2))
    (hx₀_zero : uStar x₀ = 0)
    (hu_nonneg : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), 0 ≤ uStar y)
    (harnack : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), 0 < uStar y →
      ∀ z ∈ Metric.ball y (2 * (η₂ * (uStar y) ^ (1 / β))),
        (0 : ℝ) < uStar z) :
    HasFDerivAt uStar (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x₀ := by
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hβ1 : 0 < β - 1 := sub_pos.2 hβ
  set C₀ : ℝ := (2 * η₂) ^ (-β)
  have hC₀_pos : 0 < C₀ := Real.rpow_pos_of_pos (by positivity) _
  have hgrowth : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      uStar y ≤ C₀ * ‖y - x₀‖ ^ β := by
    intro y hy
    rcases eq_or_lt_of_le (hu_nonneg y hy) with hy0 | hy_pos
    · rw [← hy0]
      exact mul_nonneg hC₀_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
    · have hx_not_mem : x₀ ∉ Metric.ball y (2 * (η₂ * (uStar y) ^ (1 / β))) := by
        intro hx_mem
        have hpos := harnack y hy hy_pos x₀ hx_mem
        linarith [hx₀_zero]
      rw [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hx_not_mem
      have hpow_le : (uStar y) ^ (1 / β) ≤ (2 * η₂)⁻¹ * ‖y - x₀‖ := by
        have h1 : 2 * η₂ * (uStar y) ^ (1 / β) ≤ ‖y - x₀‖ := by linarith
        calc (uStar y) ^ (1 / β) = (2 * η₂)⁻¹ * (2 * η₂ * (uStar y) ^ (1 / β)) := by
              field_simp [hη₂.ne']
          _ ≤ (2 * η₂)⁻¹ * ‖y - x₀‖ := by gcongr
      calc uStar y = ((uStar y) ^ (1 / β)) ^ β := by
            rw [← Real.rpow_mul hy_pos.le, one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
        _ ≤ ((2 * η₂)⁻¹ * ‖y - x₀‖) ^ β :=
            Real.rpow_le_rpow (Real.rpow_nonneg hy_pos.le _) hpow_le hβ_pos.le
        _ = C₀ * ‖y - x₀‖ ^ β := by
            rw [Real.mul_rpow (inv_nonneg.2 (by positivity)) (norm_nonneg _),
              Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hr₀ : 0 < 1 / 2 - ‖x₀‖ := by
    rw [Metric.mem_ball, dist_zero_right] at hx₀_ball
    linarith
  set δ₁ : ℝ := (ε / C₀) ^ (1 / (β - 1))
  have hδ₁ : 0 < δ₁ := Real.rpow_pos_of_pos (div_pos hε hC₀_pos) _
  set δ : ℝ := min (1 / 2 - ‖x₀‖) δ₁
  have hδ : 0 < δ := lt_min hr₀ hδ₁
  refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have hy_mem : x₀ + h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    have hh1 : ‖h‖ < 1 / 2 - ‖x₀‖ := hh.trans_le (min_le_left _ _)
    calc ‖x₀ + h‖ ≤ ‖x₀‖ + ‖h‖ := norm_add_le _ _
      _ < ‖x₀‖ + (1 / 2 - ‖x₀‖) := by gcongr
      _ = 1 / 2 := by ring
  have hdiff : ‖uStar (x₀ + h) - uStar x₀ - (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) h‖ ≤
      C₀ * ‖h‖ ^ β := by
    simp only [zero_apply, sub_zero, hx₀_zero, Real.norm_eq_abs,
      abs_of_nonneg (hu_nonneg (x₀ + h) hy_mem)]
    simpa only [add_sub_cancel_left] using hgrowth (x₀ + h) hy_mem
  have hh_pow : ‖h‖ ^ (β - 1) ≤ ε / C₀ := by
    have hh2 : ‖h‖ ≤ δ₁ := hh.le.trans (min_le_right _ _)
    calc ‖h‖ ^ (β - 1) ≤ δ₁ ^ (β - 1) := Real.rpow_le_rpow (norm_nonneg _) hh2 hβ1.le
      _ = ε / C₀ := by
          dsimp only [δ₁]
          rw [← Real.rpow_mul (div_pos hε hC₀_pos).le, one_div_mul_cancel hβ1.ne',
            Real.rpow_one]
  have hsplit : ‖h‖ ^ β = ‖h‖ ^ (β - 1) * ‖h‖ := by
    rcases eq_or_lt_of_le (norm_nonneg h) with h0 | hpos
    · rw [← h0, Real.zero_rpow hβ_pos.ne', mul_zero]
    · conv_lhs => rw [show β = (β - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
  calc ‖uStar (x₀ + h) - uStar x₀ - (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) h‖
      ≤ C₀ * ‖h‖ ^ β := hdiff
    _ = C₀ * ‖h‖ ^ (β - 1) * ‖h‖ := by rw [hsplit]; ring
    _ ≤ C₀ * (ε / C₀) * ‖h‖ := by gcongr
    _ = ε * ‖h‖ := by field_simp [hC₀_pos.ne']

private lemma normalized_halfBall_optimal_regularity {d : ℕ} (hd : 0 < d)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {lam : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 →
      ∀ {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2},
        (∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d))), 0 ≤ W1p.value u x) →
        (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
          (W1p.value u x) ^ 2 ∂volume) ≤ 1 →
        IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam
          (unitBallOpens (EuclideanSpace ℝ (Fin d))) u →
        let uStar := preciseRepresentative volume (W1p.value u)
        ContDiffOn ℝ 1 uStar (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), |uStar x| ≤ C) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ‖gradient uStar x‖ ≤ C) ∧
        HolderOnWith C.toNNReal
          ⟨altPhillipsExponent γ - 1, (altPhillipsExponent_sub_one_pos hγ0 hγ1).le⟩
          (gradient uStar) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ∧
        (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)] uStar := by
  set β : ℝ := altPhillipsExponent γ
  have hβ1 : 1 < β := one_lt_altPhillipsExponent hγ0 hγ1
  have hα0 : 0 < β - 1 := altPhillipsExponent_sub_one_pos hγ0 hγ1
  set α : ℝ≥0 := ⟨β - 1, hα0.le⟩
  set V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV₁ : 0 < V₁ := measureReal_ball_pos volume 0 one_pos
  obtain ⟨C_hol, hC_hol, hholder⟩ := holder_cor_lambda hd hγ0 hγ1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  set C_sup : ℝ := (C_hol / 2) * (1 + Real.sqrt V₁)
  have hC_sup : 0 < C_sup := by positivity
  obtain ⟨cH, hcH, CH, hCH, ηH, hηH, harnack⟩ := harnack_and_beta_growth_lambda hd hγ0 hγ1
  set K₀ : ℝ := (4 : ℝ) ^ (β + (d : ℝ) / 2)
  have hK₀_pos : 0 < K₀ := Real.rpow_pos_of_pos (by norm_num) _
  set η₂ : ℝ := min ((1 / 2) * ηH * K₀ ^ (-1 / β)) ((1 / 4) * C_sup ^ (-1 / β))
  have hη₂ : 0 < η₂ := lt_min
    (mul_pos (mul_pos (by norm_num) hηH.1) (Real.rpow_pos_of_pos hK₀_pos _))
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos hC_sup _))
  have hη₂_harnack : 2 * η₂ ≤ ηH * K₀ ^ (-1 / β) := by
    have h1 : η₂ ≤ (1 / 2) * ηH * K₀ ^ (-1 / β) := min_le_left _ _
    linarith
  have hη₂_sup : 2 * η₂ ≤ (1 / 2) * C_sup ^ (-1 / β) := by
    have h1 : η₂ ≤ (1 / 4) * C_sup ^ (-1 / β) := min_le_right _ _
    linarith
  obtain ⟨C_grad, hC_grad, C_pt, hC_pt, hpos_ball⟩ :=
    gradient_holder_and_norm_on_pos_ball hd hγ0 hγ1 hcH.1 (hcH.2.le.trans hCH) hη₂
  set C_loc : ℝ := max C_grad (2 ^ (1 + (α : ℝ)) * C_pt)
  set C : ℝ := max C_sup (max C_pt C_loc)
  have hC_pos : 0 < C := lt_of_lt_of_le hC_sup (le_max_left _ _)
  refine ⟨C, hC_pos, fun {lam} hlam {u} hu_nonneg hu_L2 hu_min => ?_⟩
  dsimp only
  set uStar := preciseRepresentative volume (W1p.value u)
  obtain ⟨hlinfty, _, hu_cont, hu_ae, _⟩ := hholder hlam hu_min
  have hu_norm_le : ‖W1p.value u‖ ≤ Real.sqrt V₁ :=
    norm_value_le_sqrt_volume_of_setAverage_le_one u hu_L2
  have hu_sup_bd : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      |uStar x| ≤ C_sup := by
    intro x hx
    exact (hlinfty x hx).trans (by dsimp only [C_sup]; gcongr)
  have hu_nonneg_ball : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, 0 ≤ uStar x :=
    nonneg_on_ball_of_continuousOn_of_nonneg_ae hu_cont hu_ae hu_nonneg
  have hu_nonneg_half : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), 0 ≤ uStar x :=
    fun x hx => hu_nonneg_ball x (Metric.ball_subset_ball (by norm_num) hx)
  set ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => η₂ * (uStar x) ^ (1 / β)
  have hρ_nonneg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), 0 ≤ ρ x :=
    fun x hx => mul_nonneg hη₂.le (Real.rpow_nonneg (hu_nonneg_half x hx) _)
  have hpos_est : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), 0 < uStar z →
      ContDiffOn ℝ 1 uStar (Metric.ball z (ρ z / 2)) ∧
      HolderOnWith C_grad.toNNReal α (gradient uStar) (Metric.ball z (ρ z / 2)) ∧
      ‖gradient uStar z‖ ≤ C_pt * (ρ z) ^ (α : ℝ) := by
    intro z hz hz_pos
    have hz_cb : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) :=
      Metric.ball_subset_closedBall hz
    have hρz_bd : 2 * ρ z ≤ 1 / 2 := by
      have huz_le : uStar z ≤ C_sup := (abs_le.1 (hu_sup_bd z hz_cb)).2
      have huz_pow : (uStar z) ^ (1 / β) ≤ C_sup ^ (1 / β) :=
        Real.rpow_le_rpow (hu_nonneg_half z hz) huz_le (one_div_pos.2 (zero_lt_one.trans hβ1)).le
      have hCinv : C_sup ^ (-1 / β) * C_sup ^ (1 / β) = 1 := by
        rw [← Real.rpow_add hC_sup, neg_div, neg_add_cancel, Real.rpow_zero]
      calc 2 * ρ z = (2 * η₂) * (uStar z) ^ (1 / β) := by dsimp only [ρ]; ring
        _ ≤ ((1 / 2) * C_sup ^ (-1 / β)) * C_sup ^ (1 / β) :=
            mul_le_mul hη₂_sup huz_pow (Real.rpow_nonneg (hu_nonneg_half z hz) _)
              (mul_nonneg (by norm_num) (Real.rpow_nonneg hC_sup.le _))
        _ = (1 / 2) * (C_sup ^ (-1 / β) * C_sup ^ (1 / β)) := by ring
        _ = 1 / 2 := by rw [hCinv, mul_one]
    have hball_z : dist z 0 + 2 * ρ z ≤ 1 := by
      rw [Metric.mem_closedBall] at hz_cb
      linarith
    have hhar_z := center_rescaled_quarter_ball_harnack hγ0 hγ1 hlam hu_nonneg hu_L2 hu_min
      hu_cont hu_ae harnack hz_cb hz_pos hη₂_harnack
    exact hpos_ball hlam hu_min hz_pos hball_z
      (by simpa only [coe_unitBallOpens] using hu_ae) hhar_z
  have hzero_fderiv : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), uStar z = 0 →
      HasFDerivAt uStar (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) z := by
    intro z hz hz_zero
    refine hasFDerivAt_zero_of_zero_at_point hβ1 hη₂ hz hz_zero hu_nonneg_half
      fun y hy hy_pos x hx => ?_
    have hy_cb : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) :=
      Metric.ball_subset_closedBall hy
    have hhar := center_rescaled_quarter_ball_harnack hγ0 hγ1 hlam hu_nonneg hu_L2 hu_min
      hu_cont hu_ae harnack hy_cb hy_pos hη₂_harnack x hx
    exact lt_of_lt_of_le (mul_pos hcH.1 hy_pos) hhar.1
  have hdiff_on :
      DifferentiableOn ℝ uStar (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
    intro z hz
    rcases eq_or_lt_of_le (hu_nonneg_half z hz) with hz0 | hz_pos
    · exact (hzero_fderiv z hz hz0.symm).differentiableAt.differentiableWithinAt
    · obtain ⟨hcd, _, _⟩ := hpos_est z hz hz_pos
      have hρ_pos : 0 < ρ z := mul_pos hη₂ (Real.rpow_pos_of_pos hz_pos _)
      have hnhds : Metric.ball z (ρ z / 2) ∈ 𝓝 z :=
        Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hρ_pos))
      exact ((hcd.differentiableOn one_ne_zero).differentiableAt hnhds).differentiableWithinAt
  have hgrad_growth : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      ‖gradient uStar z‖ ≤ C_pt * (ρ z) ^ (α : ℝ) := by
    intro z hz
    rcases eq_or_lt_of_le (hu_nonneg_half z hz) with hz0 | hz_pos
    · have hfd := hzero_fderiv z hz hz0.symm
      have hg0 : gradient uStar z = 0 := by
        simpa [gradient] using congrArg (InnerProductSpace.toDual ℝ _).symm hfd.fderiv
      rw [hg0, norm_zero]
      exact mul_nonneg hC_pt.le (Real.rpow_nonneg (hρ_nonneg z hz) _)
    · exact (hpos_est z hz hz_pos).2.2
  have hgrad_loc : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      0 < ρ z → HolderOnWith C_grad.toNNReal α (gradient uStar) (Metric.ball z (ρ z / 2)) := by
    intro z hz hρ_pos
    have hz_pos : 0 < uStar z := by
      by_contra! hle
      have hz0 : uStar z = 0 := le_antisymm hle (hu_nonneg_half z hz)
      have hρ0 : ρ z = 0 := by
        dsimp only [ρ]
        rw [hz0, Real.zero_rpow (one_div_pos.2 (zero_lt_one.trans hβ1)).ne', mul_zero]
      linarith
    exact (hpos_est z hz hz_pos).2.1
  have hgrad_holder : HolderOnWith C_loc.toNNReal α (gradient uStar)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
    have h := holderOnWith_of_locally_holderOnWith_and_growth hα0 hρ_nonneg hgrad_growth hgrad_loc
    rwa [Real.coe_toNNReal C_grad hC_grad.le] at h
  have hgrad_cont : ContinuousOn (gradient uStar)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) :=
    hgrad_holder.continuousOn (Subtype.coe_lt_coe.1 hα0)
  have hfderiv_cont : ContinuousOn (fderiv ℝ uStar)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
    have heq : (fderiv ℝ uStar : EuclideanSpace ℝ (Fin d) →
        StrongDual ℝ (EuclideanSpace ℝ (Fin d))) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) ∘ gradient uStar := by
      ext x v
      simp [toDual_gradient]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp_continuousOn
      hgrad_cont
  have huStar_cd : ContDiffOn ℝ 1 uStar (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
    rw [show (1 : ℕ∞ω) = 0 + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    exact ⟨hdiff_on, fun h => absurd h (by simp), contDiffOn_zero.2 hfderiv_cont⟩
  have hgrad_bd : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      ‖gradient uStar z‖ ≤ C_pt := by
    intro z hz
    rcases eq_or_lt_of_le (hu_nonneg_half z hz) with hz0 | hz_pos
    · have hfd := hzero_fderiv z hz hz0.symm
      have hg0 : gradient uStar z = 0 := by
        simpa [gradient] using congrArg (InnerProductSpace.toDual ℝ _).symm hfd.fderiv
      rw [hg0, norm_zero]
      exact hC_pt.le
    · have hz_cb : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) :=
        Metric.ball_subset_closedBall hz
      have hρz_le1 : ρ z ≤ 1 := by
        have huz_le : uStar z ≤ C_sup := (abs_le.1 (hu_sup_bd z hz_cb)).2
        have huz_pow : (uStar z) ^ (1 / β) ≤ C_sup ^ (1 / β) :=
          Real.rpow_le_rpow (hu_nonneg_half z hz) huz_le (one_div_pos.2 (zero_lt_one.trans hβ1)).le
        have hCinv : C_sup ^ (-1 / β) * C_sup ^ (1 / β) = 1 := by
          rw [← Real.rpow_add hC_sup, neg_div, neg_add_cancel, Real.rpow_zero]
        have h1 : 2 * ρ z ≤ 1 / 2 := by
          calc 2 * ρ z = (2 * η₂) * (uStar z) ^ (1 / β) := by dsimp only [ρ]; ring
            _ ≤ ((1 / 2) * C_sup ^ (-1 / β)) * C_sup ^ (1 / β) :=
                mul_le_mul hη₂_sup huz_pow (Real.rpow_nonneg (hu_nonneg_half z hz) _)
                  (mul_nonneg (by norm_num) (Real.rpow_nonneg hC_sup.le _))
            _ = 1 / 2 := by rw [mul_assoc, hCinv, mul_one]
        linarith
      have hρ_pow : (ρ z) ^ (α : ℝ) ≤ 1 :=
        Real.rpow_le_one (hρ_nonneg z hz) hρz_le1 (NNReal.coe_nonneg α)
      exact (hgrad_growth z hz).trans (mul_le_of_le_one_right hC_pt.le hρ_pow)
  refine ⟨huStar_cd, fun x hx => (hu_sup_bd x hx).trans (le_max_left _ _),
    fun x hx => (hgrad_bd x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
    hgrad_holder.mono_const (Real.toNNReal_le_toNNReal
      ((le_max_right _ _).trans (le_max_right _ _))), hu_ae⟩

private lemma unnormalized_halfBall_optimal_regularity {d : ℕ} (hd : 0 < d)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {lam : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 →
      ∀ {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2},
        (∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d))), 0 ≤ W1p.value u x) →
        IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam
          (unitBallOpens (EuclideanSpace ℝ (Fin d))) u →
        let uStar := preciseRepresentative volume (W1p.value u)
        ContDiffOn ℝ 1 uStar (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          |uStar x| ≤ C * (1 + ‖W1p.value u‖)) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          ‖gradient uStar x‖ ≤ C * (1 + ‖W1p.value u‖)) ∧
        HolderOnWith (Real.toNNReal (C * (1 + ‖W1p.value u‖)))
          ⟨altPhillipsExponent γ - 1, (altPhillipsExponent_sub_one_pos hγ0 hγ1).le⟩
          (gradient uStar) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ∧
        ContinuousOn uStar (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
        (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)] uStar := by
  let B := unitBallOpens (EuclideanSpace ℝ (Fin d))
  set V₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV₁ : 0 < V₁ := measureReal_ball_pos volume 0 one_pos
  have hsqrtV₁ : 0 < Real.sqrt V₁ := Real.sqrt_pos.2 hV₁
  set A₀ : ℝ := max (Real.sqrt V₁)⁻¹ 1
  have hA₀_ge : 1 ≤ A₀ := le_max_right _ _
  have hA₀_pos : 0 < A₀ := by linarith
  have hA₀_inv : (Real.sqrt V₁)⁻¹ ≤ A₀ := le_max_left _ _
  obtain ⟨C₀, hC₀, hnorm_thm⟩ := normalized_halfBall_optimal_regularity hd hγ0 hγ1
  obtain ⟨_, _, hholder_u⟩ := holder_cor_lambda hd hγ0 hγ1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨C₀ * A₀, mul_pos hC₀ hA₀_pos, fun {lam} hlam {u} hu_nonneg hu_min => ?_⟩
  dsimp only
  set uStar := preciseRepresentative volume (W1p.value u)
  obtain ⟨_, _, hu_cont, hu_ae, _⟩ := hholder_u hlam hu_min
  set M₀ : ℝ := A₀ * (1 + ‖W1p.value u‖)
  have hM₀_ge : 1 ≤ M₀ := by nlinarith [norm_nonneg (W1p.value u)]
  have hM₀_pos : 0 < M₀ := by linarith
  set ũ : W1p volume B 2 := M₀⁻¹ • u
  set ũStar := preciseRepresentative volume (W1p.value ũ)
  have hũ_nonneg : ∀ᵐ x ∂volume.restrict B, 0 ≤ W1p.value ũ x :=
    nonneg_ae_smul_unitBall hu_nonneg (inv_nonneg.2 hM₀_pos.le)
  obtain ⟨hlam', hũ_min⟩ := isPerturbedDirichletMinimizer_smul_lambda hγ0 hγ1 hlam hM₀_ge hu_min
  have hũ_norm_le : ‖W1p.value ũ‖ ≤ Real.sqrt V₁ := by
    rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hM₀_pos.le)]
    calc M₀⁻¹ * ‖W1p.value u‖ ≤ M₀⁻¹ * (1 + ‖W1p.value u‖) := by gcongr; linarith
      _ = A₀⁻¹ := by
          dsimp only [M₀]
          field_simp [hA₀_pos.ne', (by positivity : 0 < 1 + ‖W1p.value u‖)]
      _ ≤ Real.sqrt V₁ := by
          rw [inv_le_comm₀ hA₀_pos hsqrtV₁]
          exact hA₀_inv
  have hũ_L2 : (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      (W1p.value ũ x) ^ 2 ∂volume) ≤ 1 :=
    setAverage_ball_one_le_of_norm_le ũ hũ_norm_le
  obtain ⟨hũ_cd, hũ_sup, hũ_grad_bd, hũ_grad_hol, _⟩ :=
    hnorm_thm hlam' hũ_nonneg hũ_L2 hũ_min
  have hũ_eq : EqOn ũStar (fun x => M₀⁻¹ * uStar x) (Metric.ball 0 1) :=
    preciseRepresentative_smul_eqOn u M₀⁻¹ hu_cont hu_ae
  have hu_eqOn : EqOn uStar (fun x => M₀ * ũStar x) (Metric.ball 0 (1 / 2)) := by
    intro x hx
    have hx1 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      Metric.ball_subset_ball (by norm_num) hx
    have h := hũ_eq hx1
    dsimp only at h ⊢
    rw [h, ← mul_assoc, mul_inv_cancel₀ hM₀_pos.ne', one_mul]
  have hu_cd_half : ContDiffOn ℝ 1 uStar (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) :=
    (hũ_cd.const_smul M₀).congr fun x hx => hu_eqOn hx
  have hgrad_eqOn : EqOn (gradient uStar) (fun x => M₀ • gradient ũStar x)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
    intro x hx
    have hnhds : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) ∈ 𝓝 x :=
      Metric.isOpen_ball.mem_nhds hx
    have hdiff_ũ : DifferentiableAt ℝ ũStar x :=
      (hũ_cd.differentiableOn one_ne_zero).differentiableAt hnhds
    have hhasfderiv : HasFDerivAt (fun y => M₀ * ũStar y)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (M₀ • gradient ũStar x)) x :=
      (hdiff_ũ.hasGradientAt.hasFDerivAt.const_mul M₀).congr_fderiv
        (map_smul (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) M₀
          (gradient ũStar x)).symm
    have hev : uStar =ᶠ[𝓝 x] fun y => M₀ * ũStar y :=
      Filter.eventually_of_mem hnhds fun y hy => hu_eqOn hy
    rw [hev.gradient_eq, hhasfderiv.hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply]
  have hCM : C₀ * M₀ = C₀ * A₀ * (1 + ‖W1p.value u‖) := by dsimp only [M₀]; ring
  refine ⟨hu_cd_half, fun x hx => ?_, fun x hx => ?_, ?_, hu_cont, hu_ae⟩
  · have hx1 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_closedBall] at hx
      rw [Metric.mem_ball]
      linarith
    have hux : uStar x = M₀ * ũStar x := by
      rw [hũ_eq hx1, ← mul_assoc, mul_inv_cancel₀ hM₀_pos.ne', one_mul]
    rw [hux, abs_mul, abs_of_pos hM₀_pos, mul_comm M₀ _, ← hCM]
    exact mul_le_mul_of_nonneg_right (hũ_sup x hx) hM₀_pos.le
  · rw [hgrad_eqOn hx, norm_smul, Real.norm_of_nonneg hM₀_pos.le, mul_comm M₀ _, ← hCM]
    exact mul_le_mul_of_nonneg_right (hũ_grad_bd x hx) hM₀_pos.le
  · refine HolderOnWith.of_dist_le fun x hx y hy => ?_
    rw [hgrad_eqOn hx, hgrad_eqOn hy, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hM₀_pos.le, Real.coe_toNNReal _ (by positivity), ← hCM]
    have hdist := hũ_grad_hol.dist_le hx hy
    rw [Real.coe_toNNReal _ hC₀.le, dist_eq_norm] at hdist
    calc M₀ * ‖gradient ũStar x - gradient ũStar y‖
        ≤ M₀ * (C₀ * dist x y ^ (altPhillipsExponent γ - 1)) :=
          mul_le_mul_of_nonneg_left hdist hM₀_pos.le
      _ = C₀ * M₀ * dist x y ^ (altPhillipsExponent γ - 1) := by ring

private lemma locally_c1_holder_on_unitBall {d : ℕ}
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2}
    (hu_nonneg : ∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d))),
      0 ≤ W1p.value u x)
    (hu_min : IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam
      (unitBallOpens (EuclideanSpace ℝ (Fin d))) u)
    (hu_cont : ContinuousOn (preciseRepresentative volume (W1p.value u))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    (hu_ae : (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
      preciseRepresentative volume (W1p.value u))
    (hstep : ∀ {lam' : ℝ}, lam' ∈ Set.Icc (0 : ℝ) 1 →
      ∀ {w : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2},
        (∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d))), 0 ≤ W1p.value w x) →
        IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam'
          (unitBallOpens (EuclideanSpace ℝ (Fin d))) w →
        let wStar := preciseRepresentative volume (W1p.value w)
        ContDiffOn ℝ 1 wStar (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ∧
        ∃ L : ℝ≥0, HolderOnWith L
          ⟨altPhillipsExponent γ - 1, (altPhillipsExponent_sub_one_pos hγ0 hγ1).le⟩
          (gradient wStar) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))) :
    ContDiffOn ℝ 1 (preciseRepresentative volume (W1p.value u))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
      ∀ S : Set (EuclideanSpace ℝ (Fin d)), IsCompact S →
        S ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 →
        ∃ C_S : ℝ≥0, HolderOnWith C_S
          ⟨altPhillipsExponent γ - 1, (altPhillipsExponent_sub_one_pos hγ0 hγ1).le⟩
          (gradient (preciseRepresentative volume (W1p.value u))) S := by
  let B := unitBallOpens (EuclideanSpace ℝ (Fin d))
  set α : ℝ≥0 := ⟨altPhillipsExponent γ - 1, (altPhillipsExponent_sub_one_pos hγ0 hγ1).le⟩
  set uStar := preciseRepresentative volume (W1p.value u)
  have hloc : ∀ x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∃ r > 0, ContDiffOn ℝ 1 uStar (Metric.ball x₀ r) ∧
        ∃ L : ℝ≥0, HolderOnWith L α (gradient uStar) (Metric.ball x₀ r) := by
    intro x₀ hx₀
    rw [Metric.mem_ball, dist_zero_right] at hx₀
    set r₀ : ℝ := (1 - ‖x₀‖) / 2
    have hr₀ : 0 < r₀ := by dsimp only [r₀]; linarith
    have hr₀_le : r₀ ≤ 1 := by dsimp only [r₀]; linarith [norm_nonneg x₀]
    have hball : dist x₀ 0 + r₀ ≤ 1 := by
      rw [dist_zero_right]; dsimp only [r₀]; linarith
    set w : W1p volume B 2 := rescaledUnitBallW1p u x₀ r₀ hr₀ hball 1 0
    have hw_nonneg : ∀ᵐ y ∂volume.restrict B, 0 ≤ W1p.value w y := by
      have hsub : Metric.ball (x₀ + r₀ • (0 : EuclideanSpace ℝ (Fin d))) (r₀ * 1) ⊆
          (B : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [smul_zero, add_zero, mul_one, coe_unitBallOpens]
        intro y hy
        rw [Metric.mem_ball] at hy ⊢
        linarith [dist_triangle y x₀ 0, show dist x₀ 0 = ‖x₀‖ from dist_zero_right x₀]
      have hmax : (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (Metric.ball (x₀ + r₀ • (0 : EuclideanSpace ℝ (Fin d))) (r₀ * 1))]
          fun x => max (W1p.value u x) 0 :=
        (ae_restrict_of_ae_restrict_of_subset hsub hu_nonneg).mono fun x hx => (max_eq_left hx).symm
      have hpull := ae_restrict_ball_add_smul x₀ (0 : EuclideanSpace ℝ (Fin d)) hr₀ 1 hmax
      rw [← coe_unitBallOpens (EuclideanSpace ℝ (Fin d))] at hpull
      filter_upwards [value_rescaledUnitBallW1p_ae u x₀ hr₀ hball 1 0, hpull] with y hy1 hy2
      rw [hy1, one_mul, sub_zero, hy2]
      exact le_max_right _ _
    have hw_min : IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ)
        (r₀ ^ 2 * lam) B w := by
      have halt : altPhillipsPotential (d := d) γ = fun _ z => (max z 0) ^ γ := by
        ext x z; rw [altPhillipsPotential_apply]
      have hu_min' : IsPerturbedDirichletMinimizer (altPhillipsPotential γ) lam B u := by
        rwa [halt]
      have hmin := isPerturbedDirichletMinimizer_altPhillipsPotential_rescaled
        hγ0 hγ1 hu_min' hr₀ hball one_pos
      dsimp only [w]
      rwa [Real.one_rpow, one_mul, halt] at hmin
    have hlam_r₀ : r₀ ^ 2 * lam ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg (sq_nonneg r₀) hlam.1, ?_⟩
      have hr₀_sq : r₀ ^ 2 ≤ 1 := by nlinarith
      nlinarith [hlam.1, hlam.2]
    obtain ⟨hw_cd, Lw, hw_hol⟩ := hstep hlam_r₀ hw_nonneg hw_min
    have hmaps_z : MapsTo (fun y : EuclideanSpace ℝ (Fin d) => x₀ + r₀ • y)
        (Metric.ball 0 1) (Metric.ball 0 1) := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right] at hy ⊢
      calc ‖x₀ + r₀ • y‖ ≤ ‖x₀‖ + ‖r₀ • y‖ := norm_add_le _ _
        _ = ‖x₀‖ + r₀ * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hr₀.le]
        _ < ‖x₀‖ + r₀ * 1 := by gcongr
        _ ≤ 1 := by dsimp only [r₀]; linarith
    have hw_cont_fun : ContinuousOn (fun y : EuclideanSpace ℝ (Fin d) =>
        uStar (x₀ + r₀ • y)) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      hu_cont.comp ((continuous_const.add (continuous_id.const_smul r₀)).continuousOn) hmaps_z
    have hw_ae_fun : (W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
        fun y => uStar (x₀ + r₀ • y) := by
      have hsub : Metric.ball (x₀ + r₀ • (0 : EuclideanSpace ℝ (Fin d))) (r₀ * 1) ⊆
          Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [smul_zero, add_zero, mul_one]
        intro y hy
        rw [Metric.mem_ball] at hy ⊢
        linarith [dist_triangle y x₀ 0, show dist x₀ 0 = ‖x₀‖ from dist_zero_right x₀]
      have hpull := ae_restrict_ball_add_smul x₀ (0 : EuclideanSpace ℝ (Fin d)) hr₀ 1
        (ae_restrict_of_ae_restrict_of_subset hsub hu_ae)
      have hw_val : (W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
          fun y => 1 * (W1p.value u (x₀ + r₀ • y) - 0) := by
        simpa only [w, coe_unitBallOpens] using
          value_rescaledUnitBallW1p_ae u x₀ hr₀ hball 1 0
      filter_upwards [hw_val, hpull] with y hy1 hy2
      rw [hy1, one_mul, sub_zero, hy2]
    have hw_locInt : LocallyIntegrableOn (W1p.value w)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) volume :=
      (MeasureTheory.MemLp.integrableOn_of_subset (memLp_value_unitBall w) one_le_two
        subset_rfl measure_ball_lt_top.ne).locallyIntegrableOn
    have hwStar_eq : EqOn (preciseRepresentative volume (W1p.value w))
        (fun y => uStar (x₀ + r₀ • y)) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      eqOn_preciseRepresentative_of_continuousOn Metric.isOpen_ball hw_locInt hw_ae_fun hw_cont_fun
    set g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z => r₀⁻¹ • (z - x₀)
    have hmaps_g : MapsTo g (Metric.ball x₀ (r₀ / 2))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
      intro z hz
      rw [Metric.mem_ball] at hz ⊢
      rw [dist_zero_right, show g z = r₀⁻¹ • (z - x₀) from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hr₀.le), ← dist_eq_norm, inv_mul_lt_iff₀ hr₀]
      linarith
    have hu_eq_g : EqOn uStar (fun z => preciseRepresentative volume (W1p.value w) (g z))
        (Metric.ball x₀ (r₀ / 2)) := by
      intro z hz
      have hy_ball : g z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 :=
        Metric.ball_subset_ball (by norm_num) (hmaps_g hz)
      have hback : x₀ + r₀ • g z = z := by
        dsimp only [g]
        rw [smul_inv_smul₀ hr₀.ne', add_sub_cancel]
      have h1 := hwStar_eq hy_ball
      dsimp only at h1 ⊢
      rw [h1, hback]
    have hg_cd : ContDiff ℝ 1 g :=
      ((contDiff_id.sub contDiff_const).const_smul r₀⁻¹).of_le le_top
    have hu_cd_loc : ContDiffOn ℝ 1 uStar (Metric.ball x₀ (r₀ / 2)) :=
      (hw_cd.comp hg_cd.contDiffOn hmaps_g).congr fun z hz => hu_eq_g hz
    have hgrad_eqOn : EqOn (gradient uStar)
        (fun z => r₀⁻¹ • gradient (preciseRepresentative volume (W1p.value w)) (g z))
        (Metric.ball x₀ (r₀ / 2)) := by
      intro z hz
      have hy : g z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) := hmaps_g hz
      have hdiff_w : DifferentiableAt ℝ (preciseRepresentative volume (W1p.value w)) (g z) :=
        (hw_cd.differentiableOn one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hy)
      have hg_fderiv : HasFDerivAt g (r₀⁻¹ • ContinuousLinearMap.id ℝ _) z :=
        ((hasFDerivAt_id z).sub_const x₀).const_smul r₀⁻¹
      have hcomp : HasFDerivAt (fun y => preciseRepresentative volume (W1p.value w) (g y))
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
            (r₀⁻¹ • gradient (preciseRepresentative volume (W1p.value w)) (g z))) z := by
        refine (hdiff_w.hasGradientAt.hasFDerivAt.comp z hg_fderiv).congr_fderiv ?_
        ext v
        simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
          toDual_apply_apply, real_inner_smul_right, real_inner_smul_left]
      have hnhds : Metric.ball x₀ (r₀ / 2) ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
      have hev : uStar =ᶠ[𝓝 z] fun y => preciseRepresentative volume (W1p.value w) (g y) :=
        Filter.eventually_of_mem hnhds fun y hy => hu_eq_g hy
      rw [hev.gradient_eq, hcomp.hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply]
    have hgrad_hol_loc : HolderOnWith
        (Real.toNNReal r₀⁻¹ * Lw * (Real.toNNReal r₀⁻¹) ^ (α : ℝ)) α
        (gradient uStar) (Metric.ball x₀ (r₀ / 2)) := by
      refine HolderOnWith.of_dist_le fun z₁ hz₁ z₂ hz₂ => ?_
      rw [hgrad_eqOn hz₁, hgrad_eqOn hz₂, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hr₀.le)]
      have hd_w := hw_hol.dist_le (hmaps_g hz₁) (hmaps_g hz₂)
      have hdist_g : dist (g z₁) (g z₂) = r₀⁻¹ * dist z₁ z₂ := by
        dsimp only [g]
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hr₀.le)]
        congr 1
        abel_nf
      rw [hdist_g, Real.mul_rpow (inv_nonneg.2 hr₀.le) dist_nonneg, dist_eq_norm] at hd_w
      rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_rpow,
        Real.coe_toNNReal _ (inv_nonneg.2 hr₀.le)]
      calc r₀⁻¹ * ‖gradient (preciseRepresentative volume (W1p.value w)) (g z₁) -
            gradient (preciseRepresentative volume (W1p.value w)) (g z₂)‖
          ≤ r₀⁻¹ * ((Lw : ℝ) * ((r₀⁻¹) ^ (α : ℝ) * dist z₁ z₂ ^ (α : ℝ))) :=
            mul_le_mul_of_nonneg_left hd_w (inv_nonneg.2 hr₀.le)
        _ = r₀⁻¹ * (Lw : ℝ) * (r₀⁻¹) ^ (α : ℝ) * dist z₁ z₂ ^ (α : ℝ) := by ring
    exact ⟨r₀ / 2, half_pos hr₀, hu_cd_loc, _, hgrad_hol_loc⟩
  refine ⟨contDiffOn_of_locally_contDiffOn fun x₀ hx₀ => ?_, fun S hS hS_sub => ?_⟩
  · obtain ⟨r, hr, hcd, _⟩ := hloc x₀ hx₀
    exact ⟨Metric.ball x₀ r, Metric.isOpen_ball, Metric.mem_ball_self hr,
      hcd.mono inter_subset_right⟩
  · exact holderOnWith_of_isCompact_of_locally_holderOnWith hS fun x₀ hx₀ =>
      let ⟨r, hr, _, L, hL⟩ := hloc x₀ (hS_sub hx₀)
      ⟨r, hr, L, hL⟩

private lemma norm_le_and_holderOnWith_closedBall_of_ball {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {B : ℝ} {α : ℝ≥0}
    (hf_cont : ContinuousOn f (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    (hf_bd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ‖f x‖ ≤ B)
    (hf_hol : HolderOnWith B.toNNReal α f
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))) :
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ‖f x‖ ≤ B) ∧
      HolderOnWith B.toNNReal α f (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) := by
  have hcl : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) :=
    closure_ball 0 (by norm_num)
  have hseq : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      ∃ s : ℕ → EuclideanSpace ℝ (Fin d),
        (∀ n, s n ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ∧
        Tendsto s atTop (𝓝 x) := fun x hx =>
    mem_closure_iff_seq_limit.1 (hcl.symm ▸ hx)
  have hcont_at : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      ContinuousAt f x := fun x hx => by
    have hx1 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_closedBall] at hx
      rw [Metric.mem_ball]
      linarith
    exact hf_cont.continuousAt (Metric.isOpen_ball.mem_nhds hx1)
  refine ⟨fun x hx => ?_, HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  · obtain ⟨s, hs_mem, hs_lim⟩ := hseq x hx
    have hlim : Tendsto (fun n => ‖f (s n)‖) atTop (𝓝 ‖f x‖) :=
      ((hcont_at x hx).tendsto.comp hs_lim).norm
    exact le_of_tendsto hlim (Eventually.of_forall fun n => hf_bd (s n) (hs_mem n))
  · obtain ⟨sx, hsx_mem, hsx_lim⟩ := hseq x hx
    obtain ⟨sy, hsy_mem, hsy_lim⟩ := hseq y hy
    have hlim_lhs : Tendsto (fun n => dist (f (sx n)) (f (sy n))) atTop
        (𝓝 (dist (f x) (f y))) :=
      ((hcont_at x hx).tendsto.comp hsx_lim).dist ((hcont_at y hy).tendsto.comp hsy_lim)
    have hlim_dist : Tendsto (fun n => dist (sx n) (sy n)) atTop (𝓝 (dist x y)) :=
      hsx_lim.dist hsy_lim
    have hlim_rpow : Tendsto (fun n => dist (sx n) (sy n) ^ (α : ℝ)) atTop
        (𝓝 (dist x y ^ (α : ℝ))) :=
      ((Real.continuous_rpow_const (NNReal.coe_nonneg α)).continuousAt.tendsto).comp hlim_dist
    have hlim_rhs : Tendsto (fun n => (B.toNNReal : ℝ) * dist (sx n) (sy n) ^ (α : ℝ)) atTop
        (𝓝 ((B.toNNReal : ℝ) * dist x y ^ (α : ℝ))) :=
      hlim_rpow.const_mul (B.toNNReal : ℝ)
    refine le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun n => ?_
    exact hf_hol.dist_le (hsx_mem n) (hsy_mem n)

end OptimalRegularityHelpers

/-! ### Main Optimal Regularity Theorems (`thm:optimal_regularity`) -/

/-- **Optimal $C^{1,\beta-1}$ regularity for $\lambda$-Alt–Phillips minimizers
(`thm:optimal_regularity` for $\lambda \in [0, 1]$).** For any dimension $d \ge 1$ and
exponent $\gamma \in (0, 1)$ with $\beta = \frac{2}{2 - \gamma}$, there exists a universal constant
$C = C(d, \gamma) > 0$ such that for any $\lambda \in [0, 1]$ and any nonnegative local minimizer
$u \in W^{1,2}(B_1)$ of
`perturbedDirichletEnergy (fun _ z => (max z 0) ^ γ) lam (unitBallOpens ...)`, its precise
representative $u^*$ belongs to $C^{1,\beta-1}_{\mathrm{loc}}(B_1)$ (agreeing with $u$ almost
everywhere and with $\nabla u^*$ agreeing with $W^{1,2}.\mathrm{gradient}\,u$ almost everywhere)
and satisfies on $\overline{B_{1/2}}$:
$$\|u^*\|_{L^\infty(\overline{B_{1/2}})} \le C(1 + \|u\|_{L^2(B_1)}), \qquad
  \|\nabla u^*\|_{L^\infty(\overline{B_{1/2}})} \le C(1 + \|u\|_{L^2(B_1)}), \qquad
  [\nabla u^*]_{C^{0,\beta-1}(\overline{B_{1/2}})} \le C(1 + \|u\|_{L^2(B_1)}).$$ -/
theorem optimal_regularity_lambda {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {lam : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 →
      ∀ {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2},
        (∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d))), 0 ≤ W1p.value u x) →
        IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam
          (unitBallOpens (EuclideanSpace ℝ (Fin d))) u →
        let uStar := preciseRepresentative volume (W1p.value u)
        ContDiffOn ℝ 1 uStar (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
        (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)] uStar ∧
        (W1p.gradient u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
          gradient uStar ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          |uStar x| ≤ C * (1 + ‖W1p.value u‖)) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          ‖gradient uStar x‖ ≤ C * (1 + ‖W1p.value u‖)) ∧
        HolderOnWith (Real.toNNReal (C * (1 + ‖W1p.value u‖)))
          ⟨altPhillipsExponent γ - 1, (altPhillipsExponent_sub_one_pos hγ0 hγ1).le⟩
          (gradient uStar) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ∧
        (∀ S : Set (EuclideanSpace ℝ (Fin d)), IsCompact S →
          S ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 →
          ∃ C_S : ℝ≥0, HolderOnWith C_S
            ⟨altPhillipsExponent γ - 1, (altPhillipsExponent_sub_one_pos hγ0 hγ1).le⟩
            (gradient uStar) S) := by
  obtain ⟨C, hC, hhalf⟩ := unnormalized_halfBall_optimal_regularity hd hγ0 hγ1
  refine ⟨C, hC, fun {lam} hlam {u} hu_nonneg hu_min => ?_⟩
  dsimp only
  set uStar := preciseRepresentative volume (W1p.value u)
  obtain ⟨_, hu_sup, hu_grad_bd, hu_grad_hol, hu_cont, hu_ae⟩ := hhalf hlam hu_nonneg hu_min
  obtain ⟨hu_cd, hu_compact⟩ := locally_c1_holder_on_unitBall hγ0 hγ1 hlam
    hu_nonneg hu_min hu_cont hu_ae fun {lam'} hlam' {w} hw_nonneg hw_min =>
    let ⟨hw_cd, _, _, hw_hol, _, _⟩ := hhalf hlam' hw_nonneg hw_min
    ⟨hw_cd, _, hw_hol⟩
  have hweak_u : HasWeakFDerivOn volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) uStar
      (fun x => innerSL ℝ (W1p.gradient u x)) :=
    (W1p.hasWeakFDerivOn u).congr_ae (by simpa only [coe_unitBallOpens] using hu_ae)
  have hweak_g : HasWeakFDerivOn volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) uStar
      (fun x => innerSL ℝ (gradient uStar x)) :=
    hasWeakFDerivOn_gradient_of_contDiffOn (by simpa only [coe_unitBallOpens] using hu_cd)
  have hgrad_ae : (W1p.gradient u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)] gradient uStar := by
    have hae : (fun x => innerSL ℝ (W1p.gradient u x))
        =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
        fun x => innerSL ℝ (gradient uStar x) := by
      simpa only [coe_unitBallOpens] using hweak_u.ae_eq hweak_g
    filter_upwards [hae] with x hx
    exact innerSL_inj.mp hx
  have hgrad_cont : ContinuousOn (gradient uStar)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    have hf := hu_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
    have heq : gradient uStar =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ uStar := rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
      hf
  obtain ⟨hgrad_cb_bd, hgrad_cb_hol⟩ := norm_le_and_holderOnWith_closedBall_of_ball
    hgrad_cont hu_grad_bd hu_grad_hol
  exact ⟨hu_cd, hu_ae, hgrad_ae, hu_sup, hgrad_cb_bd, hgrad_cb_hol, hu_compact⟩

/-- **Optimal $C^{1,\beta-1}$ regularity for Alt–Phillips minimizers (`thm:optimal_regularity`).**
For any dimension $d \ge 1$ and exponent $\gamma \in (0, 1)$ with $\beta = \frac{2}{2 - \gamma}$,
there exists a universal constant $C = C(d, \gamma) > 0$ such that for any nonnegative local
minimizer $u \in W^{1,2}(B_1)$ of
`altPhillipsEnergy γ (unitBallOpens (EuclideanSpace ℝ (Fin d)))`, its precise representative $u^*$
belongs to $C^{1,\beta-1}_{\mathrm{loc}}(B_1)$ and satisfies the uniform
$C^{1,\beta-1}(\overline{B_{1/2}})$ estimate controlled by $C(1 + \|u\|_{L^2(B_1)})$. -/
theorem optimal_regularity {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2},
        (∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d))), 0 ≤ W1p.value u x) →
        IsAltPhillipsMinimizer γ (unitBallOpens (EuclideanSpace ℝ (Fin d))) u →
        let uStar := preciseRepresentative volume (W1p.value u)
        ContDiffOn ℝ 1 uStar (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
        (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)] uStar ∧
        (W1p.gradient u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
          gradient uStar ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          |uStar x| ≤ C * (1 + ‖W1p.value u‖)) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          ‖gradient uStar x‖ ≤ C * (1 + ‖W1p.value u‖)) ∧
        HolderOnWith (Real.toNNReal (C * (1 + ‖W1p.value u‖)))
          ⟨altPhillipsExponent γ - 1, (altPhillipsExponent_sub_one_pos hγ0 hγ1).le⟩
          (gradient uStar) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ∧
        (∀ S : Set (EuclideanSpace ℝ (Fin d)), IsCompact S →
          S ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 →
          ∃ C_S : ℝ≥0, HolderOnWith C_S
            ⟨altPhillipsExponent γ - 1, (altPhillipsExponent_sub_one_pos hγ0 hγ1).le⟩
            (gradient uStar) S) := by
  obtain ⟨C, hC, hmain⟩ := optimal_regularity_lambda hd hγ0 hγ1
  exact ⟨C, hC, fun hu_nonneg hu_min =>
    hmain ⟨zero_le_one, le_rfl⟩ hu_nonneg ((isAltPhillipsMinimizer_def γ _ _).1 hu_min)⟩

/-- **Combined $C^{1,\beta-1}(\overline{B_{1/2}})$ norm estimate (`thm:optimal_regularity`).**
Under the hypotheses of `optimal_regularity`, there exists $C = C(d, \gamma) > 0$ such that
$$|u^*(x)| + \|\nabla u^*(x)\| + \frac{\|\nabla u^*(x) - \nabla u^*(y)\|}{\|x - y\|^{\beta - 1}}
  \le C\left(1 + \|u\|_{L^2(B_1)}\right)$$
for all distinct $x, y \in \overline{B_{1/2}}$, together with $C^{1,\beta-1}_{\mathrm{loc}}(B_1)$
regularity of $u^*$. -/
theorem optimal_regularity_norm {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2},
        (∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d))), 0 ≤ W1p.value u x) →
        IsAltPhillipsMinimizer γ (unitBallOpens (EuclideanSpace ℝ (Fin d))) u →
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          |preciseRepresentative volume (W1p.value u) x| ≤ C * (1 + ‖W1p.value u‖)) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          ‖gradient (preciseRepresentative volume (W1p.value u)) x‖ ≤
            C * (1 + ‖W1p.value u‖)) ∧
        HolderOnWith (Real.toNNReal (C * (1 + ‖W1p.value u‖)))
          ⟨altPhillipsExponent γ - 1, (altPhillipsExponent_sub_one_pos hγ0 hγ1).le⟩
          (gradient (preciseRepresentative volume (W1p.value u)))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
          ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
            x ≠ y →
              |preciseRepresentative volume (W1p.value u) x| +
                ‖gradient (preciseRepresentative volume (W1p.value u)) x‖ +
                dist (gradient (preciseRepresentative volume (W1p.value u)) x)
                  (gradient (preciseRepresentative volume (W1p.value u)) y) /
                  dist x y ^ (altPhillipsExponent γ - 1) ≤ C * (1 + ‖W1p.value u‖)) := by
  obtain ⟨C₀, hC₀, hmain⟩ := optimal_regularity hd hγ0 hγ1
  refine ⟨3 * C₀, by positivity, fun {u} hu_nonneg hu_min => ?_⟩
  obtain ⟨_, _, _, hsup, hgrad_bd, hgrad_hol, _⟩ := hmain hu_nonneg hu_min
  have hC_le : C₀ * (1 + ‖W1p.value u‖) ≤ 3 * C₀ * (1 + ‖W1p.value u‖) := by
    nlinarith [norm_nonneg (W1p.value u)]
  refine ⟨fun x hx => (hsup x hx).trans hC_le, fun x hx => (hgrad_bd x hx).trans hC_le,
    hgrad_hol.mono_const (Real.toNNReal_le_toNNReal hC_le), fun x hx y hy hxy => ?_⟩
  have hα0 : 0 < altPhillipsExponent γ - 1 := altPhillipsExponent_sub_one_pos hγ0 hγ1
  have hdist_le := hgrad_hol.dist_le hx hy
  rw [Real.coe_toNNReal _ (by positivity)] at hdist_le
  have hrpow_pos : 0 < dist x y ^ (altPhillipsExponent γ - 1) :=
    Real.rpow_pos_of_pos (dist_pos.2 hxy) _
  have hquot : dist (gradient (preciseRepresentative volume (W1p.value u)) x)
      (gradient (preciseRepresentative volume (W1p.value u)) y) /
      dist x y ^ (altPhillipsExponent γ - 1) ≤ C₀ * (1 + ‖W1p.value u‖) :=
    (div_le_iff₀ hrpow_pos).2 hdist_le
  have hxs := hsup x hx
  have hxg := hgrad_bd x hx
  linarith

end Papers.arxiv_2607_08685
