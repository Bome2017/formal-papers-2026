module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Basti, D. Ferretti, A. Teta, "A
   Zero-Range Model for the Efimov Effect in the Born-Oppenheimer Approximation",
   arXiv:2601.20762 (v1), https://arxiv.org/abs/2601.20762. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20762.Defs

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Distribution.TemperedDistribution.LaplacianResolvent
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Fast Dynamics and Three-Body Effective Potential

This module formalizes Section 2 (*Fast Dynamics*) and Theorem 1.1(i) of G. Basti, D. Ferretti,
and A. Teta, *A Zero-Range Model for the Efimov Effect in the Born-Oppenheimer Approximation*
(`arXiv:2601.20762v1`):

1. **Yukawa Green's function $G^\lambda$**: short-distance asymptotic expansion
   $G^\lambda(\vec{x}) = \frac{1}{\|\vec{x}\|} - \sqrt{\lambda\nu} + o(1)$ as
   $\vec{x} \to \vec{0}$ (`yukawaGreen3D_short_distance`), square-integrability
   $G^\lambda \in L^2(\mathbb{R}^3)$ (`yukawaGreen3D_memLp`), and the homogeneous screened
   Helmholtz equation $(-\frac{1}{\nu}\Delta + \lambda) G^\lambda = 0$ on
   $\mathbb{R}^3 \setminus \{\vec{0}\}$ (`yukawaGreen3D_helmholtz_away`).
2. **Non-local point-interaction boundary conditions**: verification that every function in
   `IsFastDomainDecomp` satisfies boundary condition `(c-2)` at $\pm \vec{y}/2$
   (`isFastDomainDecomp_satisfiesFastBoundaryCond`), and verification of `(c-1)` showing that
   vanishing at $\vec{y}/2$ forces $q = 0$ and $u = w^\lambda$ a.e.
   (`isFastDomainDecomp_free_of_tendsto_zero`).
3. **Trivial kernel of $h_0 + \lambda$ on $H^2(\mathbb{R}^3)$**: for $\nu > 0$ and $\lambda > 0$,
   $(-\frac{1}{\nu}\Delta + \lambda) w = 0$ implies $w = 0$ (`freeFastShiftedL2_eq_zero_iff`).
4. **Lambert $W$ eigenvalue characterization and Theorem 1.1(i)**: reduction of the spectral
   condition for $\lambda > 0$ under the sharp condition $\theta(\|\vec{y}\|) < 1$ to
   $s e^s = e^{\theta(\|\vec{y}\|)}$ with $s = \sqrt{\nu\lambda}\|\vec{y}\| +
   \theta(\|\vec{y}\|)$ (`fast_eigenvalue_lambertW_iff`), necessity of $\theta(\|\vec{y}\|) < 1$
   for any negative eigenpair (`exists_fastNegativeEigenpair_theta_lt_one`), uniqueness of the
   negative eigenvalue (`fast_negative_eigenvalue_unique`), Theorem 1.1(i) under
   $\theta(\|\vec{y}\|) < 1$ (`theorem_fast_eigenvalue`) and unconditionally for
   $\|\vec{y}\| \ge r_0$ (`theorem_fast_eigenvalue_of_ge`), and concrete counterexamples for
   $\theta(\|\vec{y}\|) = 1$ and $\theta(\|\vec{y}\|) > 1$
   (`fast_eigenvalue_counterexample_eq_one`, `fast_eigenvalue_counterexample_gt_one`).
5. **Properties of $\mathcal{E}(r)$ and numerical enclosure of $W(1)$**: compact-support
   inverse-square tail $\mathcal{E}(r) = -W(1)^2 / (\nu r^2)$ for $r \ge r_0$
   (`boEffectivePotential_eq_of_ge`), non-positivity (`boEffectivePotential_nonpos`), $C^2$
   regularity (`contDiff_boEffectivePotential`), continuity, lower boundedness, and attainment of
   a global minimum on $[0, \infty)$ (`continuousOn_boEffectivePotential`,
   `bddBelow_boEffectivePotential`, `boEffectivePotential_attains_min`), and the rigorous
   enclosure $0.5671 < W(1) < 0.5672$ (`lambertW_one_bounds`).

## Main declarations

* `yukawaGreen3D_short_distance`, `yukawaGreen3D_memLp`, `yukawaGreen3D_helmholtz_away`: short-range
  expansion, $L^2(\mathbb{R}^3)$ regularity, and off-origin Helmholtz PDE for $G^\lambda$.
* `isFastDomainDecomp_satisfiesFastBoundaryCond`, `isFastDomainDecomp_free_of_tendsto_zero`:
  verification of boundary condition `(c-2)` and free-action condition `(c-1)`.
* `freeFastShiftedL2_eq_zero_iff`: trivial kernel of $-\frac{1}{\nu}\Delta + \lambda$ on
  $H^2(\mathbb{R}^3)$.
* `lambertW_exp_sub_pos`, `fast_eigenvalue_lambertW_iff`,
  `exists_fastNegativeEigenpair_theta_lt_one`, `fast_negative_eigenvalue_unique`,
  `fastGroundEigenfunction`, `theorem_fast_eigenvalue`, `theorem_fast_eigenvalue_of_ge`,
  `fast_eigenvalue_counterexample_eq_one`, `fast_eigenvalue_counterexample_gt_one`: Lambert $W$
  secular equation, necessity of $\theta(\|\vec{y}\|) < 1$, uniqueness, Theorem 1.1(i), and
  boundary counterexamples.
* `boEffectivePotential_eq_of_ge`, `boEffectivePotential_nonpos`, `contDiff_boEffectivePotential`,
  `continuousOn_boEffectivePotential`, `bddBelow_boEffectivePotential`,
  `boEffectivePotential_attains_min`, `lambertW_one_bounds`: regularity, tail behavior, global
  minimum attainment, and numerical constant bounds for $\mathcal{E}(r)$.

## Source correspondence

* `Proceeding_28-1-2026.tex` (`arXiv:2601.20762v1`):
  - Theorem 1.1(i), `\label{aule}` (lines 541–549): `theorem_fast_eigenvalue`,
    `theorem_fast_eigenvalue_of_ge`.
  - Eq. `\label{lege}` (line 563): `lambertW_one_bounds`.
  - Section 2, `\label{sec:fast}` (lines 606–613): `yukawaGreen3D_short_distance`,
    `yukawaGreen3D_memLp`, `yukawaGreen3D_helmholtz_away`.
  - Lines 516–526 and 618–634,
    `\label{bc1}`: `isFastDomainDecomp_satisfiesFastBoundaryCond`,
    `isFastDomainDecomp_free_of_tendsto_zero`.
  - Lines 645–666: `freeFastShiftedL2_eq_zero_iff`, `lambertW_exp_sub_pos`,
    `fast_eigenvalue_lambertW_iff`, `exists_fastNegativeEigenpair_theta_lt_one`,
    `fast_negative_eigenvalue_unique`.
  - Lines 669–677: `boEffectivePotential_eq_of_ge`, `boEffectivePotential_nonpos`,
    `contDiff_boEffectivePotential`, `continuousOn_boEffectivePotential`,
    `bddBelow_boEffectivePotential`, `boEffectivePotential_attains_min`,
    `fastGroundEigenfunction`.

## Formalization notes

* **Boundary conditions `(c-1)` and `(c-2)` (`Proceeding_28-1-2026.tex`, lines 516–526 and
  618–634, `arXiv:2601.20762v1`)**: `isFastDomainDecomp_satisfiesFastBoundaryCond` proves condition
  `(c-2)` (`SatisfiesFastBoundaryCond`) from the asymptotic expansion of $G^\lambda$ and the
  boundary condition on $w^\lambda$. `isFastDomainDecomp_free_of_tendsto_zero` proves condition
  `(c-1)`: if the pointwise representative of $u \in D(h(\vec{y}))$ tends to $0$ as
  $\vec{x} \to \vec{y}/2$, then the singular coefficient vanishes ($q = 0$) and $u = w^\lambda$
  a.e., so $(h(\vec{y}) + \lambda)u = (h_0 + \lambda)w^\lambda$.
* **Sharp condition `c.θ ‖y‖ < 1` for Theorem 1.1(i) (`Proceeding_28-1-2026.tex`, lines 467–468,
  541–555, 645–666, `arXiv:2601.20762v1`)**: Eq. `\eqref{BC}` (lines 467–468) requires only that
  $\theta : \mathbb{R}^+ \to \mathbb{R}$ is smooth with $\theta(0) = 1$ and $\theta(r) = 0$ for
  $r \ge r_0 > 0$. However, the secular equation
  $\sqrt{\nu\lambda}\|\vec{y}\| = W(e^{\theta(\|\vec{y}\|)}) - \theta(\|\vec{y}\|)$ admits a
  solution $\lambda > 0$ if and only if $\theta(\|\vec{y}\|) < 1$ (`lambertW_exp_sub_pos`,
  `exists_fastNegativeEigenpair_theta_lt_one`). When $\theta(\|\vec{y}\|) = 1$,
  $\mathcal{E}(\|\vec{y}\|) = 0$ is not strictly negative and $h(\vec{y})$ has no negative
  eigenvalue (`fast_eigenvalue_counterexample_eq_one`); when $\theta(\|\vec{y}\|) > 1$,
  $\mathcal{E}(\|\vec{y}\|) < 0$ yet $h(\vec{y})$ still has no negative eigenvalue
  (`fast_eigenvalue_counterexample_gt_one`). Accordingly, `theorem_fast_eigenvalue` assumes the
  sharp condition `c.θ ‖y‖ < 1`, which holds automatically for $\|\vec{y}\| \ge r_0$
  (`theorem_fast_eigenvalue_of_ge`) and for all $\vec{y} \neq \vec{0}$ whenever $\theta(r) < 1$
  on $r > 0$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BesselPotentialSpace ContDiff Distributions ENNReal InnerProductSpace Laplacian Real
  SchwartzMap Topology ZeroAtInfty

namespace Papers.arxiv_2601_20762

/-! ### Three-Dimensional Yukawa Green's Function $G^\lambda$ -/

/-- Parity invariance $G^\lambda(-\vec{x}) = G^\lambda(\vec{x})$. -/
@[simp]
theorem yukawaGreen3D_neg (ν lam : ℝ) (x : Vec3) :
    yukawaGreen3D ν lam (-x) = yukawaGreen3D ν lam x := by
  simp [yukawaGreen3D_def]

/-- Away from the origin, the real radial value of $G^\lambda(\vec{x})$ is strictly positive. -/
theorem yukawaGreen3D_real_pos (ν lam : ℝ) {x : Vec3} (hx : x ≠ 0) :
    0 < Real.exp (-Real.sqrt (lam * ν) * ‖x‖) / ‖x‖ :=
  div_pos (Real.exp_pos _) (norm_pos_iff.mpr hx)

/-- Continuity of $G^\lambda$ away from the origin $\vec{x} \neq \vec{0}$. -/
theorem continuousAt_yukawaGreen3D (ν lam : ℝ) {x : Vec3} (hx : x ≠ 0) :
    ContinuousAt (yukawaGreen3D ν lam) x := by
  have heq : yukawaGreen3D ν lam =
      fun z : Vec3 ↦ ((Real.exp (-Real.sqrt (lam * ν) * ‖z‖) / ‖z‖ : ℝ) : ℂ) :=
    funext (yukawaGreen3D_def ν lam)
  rw [heq]
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  fun_prop (disch := assumption)

/-- Short-distance asymptotic expansion $G^\lambda(\vec{x}) = \frac{1}{\|\vec{x}\|} -
\sqrt{\lambda\nu} + o(1)$ as $\vec{x} \to \vec{0}$ for $\nu > 0$ and $\lambda > 0$. -/
theorem yukawaGreen3D_short_distance {ν lam : ℝ} (_hν : 0 < ν) (_hlam : 0 < lam) :
    Tendsto (fun x : Vec3 ↦ yukawaGreen3D ν lam x - ((‖x‖⁻¹ : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 (-((Real.sqrt (lam * ν) : ℝ) : ℂ))) := by
  set c : ℝ := Real.sqrt (lam * ν)
  have hderiv : HasDerivAt (fun r : ℝ ↦ Real.exp (-c * r)) (-c) 0 := by
    have hlin : HasDerivAt (fun r : ℝ ↦ -c * r) (-c) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-c)
    refine ((Real.hasDerivAt_exp (-c * 0)).comp 0 hlin).congr_deriv ?_
    simp
  have hslope : Tendsto (fun r : ℝ ↦ (Real.exp (-c * r) - 1) / r) (𝓝[≠] 0) (𝓝 (-c)) := by
    simpa [div_eq_inv_mul] using hderiv.tendsto_slope_zero
  have hnorm_tendsto : Tendsto (fun x : Vec3 ↦ ‖x‖) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_norm_zero.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hx ↦ norm_ne_zero_iff.mpr hx⟩
  have hreal : Tendsto (fun x : Vec3 ↦ (Real.exp (-c * ‖x‖) - 1) / ‖x‖) (𝓝[≠] 0) (𝓝 (-c)) :=
    hslope.comp hnorm_tendsto
  have hcpx : Tendsto (fun x : Vec3 ↦ (((Real.exp (-c * ‖x‖) - 1) / ‖x‖ : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 (-((c : ℝ) : ℂ))) := by
    have hlim : Complex.ofReal (-c) = -((c : ℝ) : ℂ) := Complex.ofReal_neg c
    rw [← hlim]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  refine hcpx.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [yukawaGreen3D_def, c, ← Complex.ofReal_sub]
  congr 1
  field_simp [hnx]

/-- Square-integrability $G^\lambda \in L^2(\mathbb{R}^3)$ for $\nu > 0$ and $\lambda > 0$. -/
theorem yukawaGreen3D_memLp {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) :
    MemLp (yukawaGreen3D ν lam) 2 (volume : Measure Vec3) := by
  have heq_G : yukawaGreen3D ν lam =
      fun z : Vec3 ↦ ((Real.exp (-Real.sqrt (lam * ν) * ‖z‖) / ‖z‖ : ℝ) : ℂ) :=
    funext (yukawaGreen3D_def ν lam)
  have hmeas : AEStronglyMeasurable (yukawaGreen3D ν lam) (volume : Measure Vec3) := by
    rw [heq_G]
    exact (by fun_prop : Measurable
      (fun z : Vec3 ↦
        ((Real.exp (-Real.sqrt (lam * ν) * ‖z‖) / ‖z‖ : ℝ) : ℂ))).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hfin : 1 ≤ Module.finrank ℝ Vec3 := by simp
  have hα : (2 : ℝ) < Module.finrank ℝ Vec3 := by simp; norm_num
  have hsq_meas : AEStronglyMeasurable (fun x : Vec3 ↦ ‖yukawaGreen3D ν lam x‖ ^ 2) volume := by
    simp only [yukawaGreen3D_def]
    exact (by fun_prop : Measurable
      (fun x : Vec3 ↦
        ‖((Real.exp (-Real.sqrt (lam * ν) * ‖x‖) / ‖x‖ : ℝ) : ℂ)‖ ^ 2)).aestronglyMeasurable
  have hball : IntegrableOn (fun x : Vec3 ↦ ‖yukawaGreen3D ν lam x‖ ^ 2)
      (Metric.ball 0 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) hfin hα
      (ae_restrict_of_ae (.of_forall fun x ↦ ?_)) hsq_meas
    rw [Real.norm_of_nonneg (sq_nonneg _), yukawaGreen3D_def, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    have hexp_le : Real.exp (-Real.sqrt (lam * ν) * ‖x‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))
    have hsq_le : (Real.exp (-Real.sqrt (lam * ν) * ‖x‖) / ‖x‖) ^ 2 ≤ (1 / ‖x‖) ^ 2 := by
      gcongr
    refine hsq_le.trans_eq ?_
    rw [one_div, inv_pow, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_neg (norm_nonneg _), one_mul]
    norm_num
  set c : ℝ := 2 * Real.sqrt (lam * ν)
  have hc : 0 < c := mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hlam hν))
  set C : ℝ := max 2 (48 / c ^ 4)
  have hC : 0 < C := lt_of_lt_of_le two_pos (le_max_left _ _)
  have hdom : Integrable (fun x : Vec3 ↦ C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) volume := by
    have hjp := integrable_rpow_neg_one_add_norm_sq (E := Vec3) (μ := volume) (r := 4)
      (by simp; norm_num)
    have hjp' : Integrable (fun x : Vec3 ↦ (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) volume := by
      refine hjp.congr (.of_forall fun x ↦ ?_)
      norm_num
    exact hjp'.const_mul C
  have hcompl : IntegrableOn (fun x : Vec3 ↦ ‖yukawaGreen3D ν lam x‖ ^ 2)
      (Metric.ball (0 : Vec3) 1)ᶜ volume := by
    refine hdom.integrableOn.mono' hsq_meas.restrict ?_
    refine (ae_restrict_iff' measurableSet_ball.compl).mpr (.of_forall fun x hx ↦ ?_)
    rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
    have hxpos : 0 < ‖x‖ := zero_lt_one.trans_le hx
    rw [Real.norm_of_nonneg (sq_nonneg _), yukawaGreen3D_def, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hxpos.le), div_pow, ← Real.exp_nat_mul]
    have hdiv_le : Real.exp ((2 : ℕ) * (-Real.sqrt (lam * ν) * ‖x‖)) / ‖x‖ ^ 2 ≤
        Real.exp (-c * ‖x‖) := by
      have heq : (2 : ℕ) * (-Real.sqrt (lam * ν) * ‖x‖) = -c * ‖x‖ := by
        simp only [Nat.cast_ofNat, c]
        ring
      rw [heq]
      exact div_le_self (Real.exp_pos _).le (one_le_pow₀ hx)
    refine hdiv_le.trans ?_
    have htaylor : 1 + (c ^ 4 / 24) * ‖x‖ ^ 4 ≤ Real.exp (c * ‖x‖) := by
      have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hc.le hxpos.le) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
      have h1 : 0 ≤ c * ‖x‖ := by positivity
      have h2 : 0 ≤ (c * ‖x‖) ^ 2 / 2 := by positivity
      have h3 : 0 ≤ (c * ‖x‖) ^ 3 / 6 := by positivity
      have h4 : (c ^ 4 / 24) * ‖x‖ ^ 4 = (c * ‖x‖) ^ 4 / 24 := by ring
      linarith
    have hpoly : (1 + ‖x‖ ^ 2) ^ 2 ≤ C * Real.exp (c * ‖x‖) := by
      have hsq : (1 + ‖x‖ ^ 2) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 4) := by
        nlinarith [sq_nonneg (‖x‖ ^ 2 - 1)]
      have hC1 : 2 ≤ C := le_max_left _ _
      have hC2 : 48 / c ^ 4 ≤ C := le_max_right _ _
      have hterm1 : 2 ≤ C * 1 := by linarith
      have hterm2 : 2 * ‖x‖ ^ 4 ≤ C * ((c ^ 4 / 24) * ‖x‖ ^ 4) := by
        have hmul : 2 ≤ C * (c ^ 4 / 24) := by
          have := mul_le_mul_of_nonneg_right hC2 (by positivity : 0 ≤ c ^ 4 / 24)
          have hcancel : (48 / c ^ 4) * (c ^ 4 / 24) = 2 := by
            field_simp [hc.ne']
            norm_num
          linarith
        exact (mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ ‖x‖ ^ 4)).trans_eq (by ring)
      calc (1 + ‖x‖ ^ 2) ^ 2 ≤ 2 + 2 * ‖x‖ ^ 4 := by linarith
        _ ≤ C * (1 + (c ^ 4 / 24) * ‖x‖ ^ 4) := by linarith
        _ ≤ C * Real.exp (c * ‖x‖) := mul_le_mul_of_nonneg_left htaylor hC.le
    have hbase_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hbase_pos.le,
      Real.rpow_natCast, show -c * ‖x‖ = -(c * ‖x‖) by ring, Real.exp_neg,
      ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hbase_pos),
      inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]
    exact hpoly
  have hunion : IntegrableOn (fun x : Vec3 ↦ ‖yukawaGreen3D ν lam x‖ ^ 2)
      (Metric.ball 0 1 ∪ (Metric.ball (0 : Vec3) 1)ᶜ) volume :=
    hball.union hcompl
  rwa [union_compl_self, integrableOn_univ] at hunion

/-- Square-integrability of translated Yukawa Green's functions
$\vec{x} \mapsto G^\lambda(\vec{x} + \vec{a}) \in L^2(\mathbb{R}^3)$. -/
theorem yukawaGreen3D_shift_memLp {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (a : Vec3) :
    MemLp (fun x : Vec3 ↦ yukawaGreen3D ν lam (x + a)) 2 (volume : Measure Vec3) :=
  (yukawaGreen3D_memLp hν hlam).comp_measurePreserving (measurePreserving_add_right volume a)

/-- The Yukawa Green's function solves the homogeneous screened Helmholtz equation
$(-\frac{1}{\nu}\Delta + \lambda) G^\lambda(\vec{x}) = 0$ away from the origin
$\vec{x} \neq \vec{0}$. -/
theorem yukawaGreen3D_helmholtz_away {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    {x : Vec3} (hx : x ≠ 0) :
    -(ν⁻¹) * Δ (fun z : Vec3 ↦ Real.exp (-Real.sqrt (lam * ν) * ‖z‖) / ‖z‖) x +
      lam * (Real.exp (-Real.sqrt (lam * ν) * ‖x‖) / ‖x‖) = 0 := by
  set c : ℝ := Real.sqrt (lam * ν)
  set F : ℝ → ℝ := fun r ↦ Real.exp (-c * r) / r
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hF_cd : ContDiffAt ℝ 2 F ‖x‖ := by
    have hr : ‖x‖ ≠ 0 := hnx.ne'
    unfold F
    fun_prop (disch := assumption)
  have hd_at : ∀ r : ℝ, r ≠ 0 →
      HasDerivAt F ((-c * r - 1) * Real.exp (-c * r) / r ^ 2) r := by
    intro r hr
    have hnum : HasDerivAt (fun t : ℝ ↦ Real.exp (-c * t)) (-c * Real.exp (-c * r)) r := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) r := by
        simpa using (hasDerivAt_id r).const_mul (-c)
      refine ((Real.hasDerivAt_exp (-c * r)).comp r hlin).congr_deriv ?_
      ring
    refine (hnum.div (hasDerivAt_id r) hr).congr_deriv ?_
    simp only [id_eq]
    ring
  have hdd_at : ∀ r : ℝ, r ≠ 0 →
      HasDerivAt (fun t : ℝ ↦ (-c * t - 1) * Real.exp (-c * t) / t ^ 2)
        ((c ^ 2 * r ^ 2 + 2 * c * r + 2) * Real.exp (-c * r) / r ^ 3) r := by
    intro r hr
    have h1 : HasDerivAt (fun t : ℝ ↦ -c * t - 1) (-c) r := by
      simpa using ((hasDerivAt_id r).const_mul (-c)).sub_const (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-c * t)) (-c * Real.exp (-c * r)) r := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) r := by
        simpa using (hasDerivAt_id r).const_mul (-c)
      refine ((Real.hasDerivAt_exp (-c * r)).comp r hlin).congr_deriv ?_
      ring
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r)
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    refine ((h1.mul h2).div h3 hr2).congr_deriv ?_
    simp only [Pi.mul_apply]
    field_simp [hr]
    ring
  have hd_eq : deriv F =ᶠ[𝓝 ‖x‖] fun t : ℝ ↦ (-c * t - 1) * Real.exp (-c * t) / t ^ 2 := by
    filter_upwards [eventually_ne_nhds hnx.ne'] with t ht
    exact (hd_at t ht).deriv
  have hdd_val : deriv (deriv F) ‖x‖ =
      (c ^ 2 * ‖x‖ ^ 2 + 2 * c * ‖x‖ + 2) * Real.exp (-c * ‖x‖) / ‖x‖ ^ 3 := by
    rw [hd_eq.deriv_eq]
    exact (hdd_at ‖x‖ hnx.ne').deriv
  have hd_val : deriv F ‖x‖ = (-c * ‖x‖ - 1) * Real.exp (-c * ‖x‖) / ‖x‖ ^ 2 :=
    (hd_at ‖x‖ hnx.ne').deriv
  have hΔ : Δ (fun z : Vec3 ↦ F ‖z‖) x = (lam * ν) * F ‖x‖ := by
    rw [hF_cd.laplacian_comp_norm hx, hdd_val, hd_val]
    have hfin : (Module.finrank ℝ Vec3 : ℝ) = 3 := by simp
    have hcsq : c ^ 2 = lam * ν := Real.sq_sqrt (mul_pos hlam hν).le
    rw [hfin]
    dsimp only [F]
    rw [← hcsq]
    field_simp [hnx.ne']
    ring
  change -(ν⁻¹) * Δ (fun z : Vec3 ↦ F ‖z‖) x + lam * F ‖x‖ = 0
  rw [hΔ]
  field_simp [hν.ne']
  ring

/-! ### Non-Local Point-Interaction Boundary Conditions `(c-1)` and `(c-2)` -/

/-- Every element in the fast Hamiltonian domain decomposition `IsFastDomainDecomp` satisfies
boundary condition `(c-2)` (`SatisfiesFastBoundaryCond`) at $\pm \vec{y}/2$. -/
theorem isFastDomainDecomp_satisfiesFastBoundaryCond {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    {c : ThreeBodyCutoff} {y : Vec3} (hy : y ≠ 0) {u : L2R3} {q : ℂ} {w : H2R3}
    {wCont : C₀(Vec3, ℂ)} (hdecomp : IsFastDomainDecomp ν c y lam u q w wCont) :
    SatisfiesFastBoundaryCond c y q (fun x : Vec3 ↦
      wCont x + q * yukawaGreen3D ν lam (x + (1 / 2 : ℝ) • y) +
        q * yukawaGreen3D ν lam (x - (1 / 2 : ℝ) • y)) := by
  have hshort := yukawaGreen3D_short_distance hν hlam
  have hG_cont : ContinuousAt (yukawaGreen3D ν lam) y := continuousAt_yukawaGreen3D ν lam hy
  have hG_neg_cont : ContinuousAt (yukawaGreen3D ν lam) (-y) :=
    continuousAt_yukawaGreen3D ν lam (neg_ne_zero.mpr hy)
  constructor
  · have hw_lim : Tendsto (fun x : Vec3 ↦ wCont x) (𝓝[≠] ((1 / 2 : ℝ) • y))
        (𝓝 (wCont ((1 / 2 : ℝ) • y))) :=
      wCont.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hplus_pt : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y = y := by module
    have hplus_cont : Continuous (fun x : Vec3 ↦ x + (1 / 2 : ℝ) • y) :=
      continuous_id.add continuous_const
    have hplus_lim : Tendsto (fun x : Vec3 ↦ q * yukawaGreen3D ν lam (x + (1 / 2 : ℝ) • y))
        (𝓝[≠] ((1 / 2 : ℝ) • y)) (𝓝 (q * yukawaGreen3D ν lam y)) := by
      have harg : Tendsto (fun x : Vec3 ↦ x + (1 / 2 : ℝ) • y)
          (𝓝[≠] ((1 / 2 : ℝ) • y)) (𝓝 y) := by
        have h1 := (hplus_cont.continuousAt (x := (1 / 2 : ℝ) • y)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := {((1 / 2 : ℝ) • y)}ᶜ))
        rwa [hplus_pt] at h1
      exact tendsto_const_nhds.mul (hG_cont.tendsto.comp harg)
    have hsub_cont : Continuous (fun x : Vec3 ↦ x - (1 / 2 : ℝ) • y) :=
      continuous_id.sub continuous_const
    have hsub_lim0 : Tendsto (fun x : Vec3 ↦ x - (1 / 2 : ℝ) • y)
        (𝓝[≠] ((1 / 2 : ℝ) • y)) (𝓝 0) := by
      have h1 := (hsub_cont.continuousAt (x := (1 / 2 : ℝ) • y)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {((1 / 2 : ℝ) • y)}ᶜ))
      rwa [sub_self] at h1
    have hsub_tendsto : Tendsto (fun x : Vec3 ↦ x - (1 / 2 : ℝ) • y)
        (𝓝[≠] ((1 / 2 : ℝ) • y)) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hsub_lim0, eventually_nhdsWithin_of_forall fun _ hx ↦ sub_ne_zero.mpr hx⟩
    have hminus_lim : Tendsto (fun x : Vec3 ↦
          q * (yukawaGreen3D ν lam (x - (1 / 2 : ℝ) • y) - ((‖x - (1 / 2 : ℝ) • y‖⁻¹ : ℝ) : ℂ)))
        (𝓝[≠] ((1 / 2 : ℝ) • y)) (𝓝 (q * (-((Real.sqrt (lam * ν) : ℝ) : ℂ)))) :=
      tendsto_const_nhds.mul (hshort.comp hsub_tendsto)
    have htot := ((hw_lim.add hplus_lim).add hminus_lim).sub
      (tendsto_const_nhds (x := ((c.θ ‖y‖ / ‖y‖ : ℝ) : ℂ) * q))
    have hval : wCont ((1 / 2 : ℝ) • y) + q * yukawaGreen3D ν lam y +
        q * (-((Real.sqrt (lam * ν) : ℝ) : ℂ)) - ((c.θ ‖y‖ / ‖y‖ : ℝ) : ℂ) * q = 0 := by
      rw [hdecomp.2.2.1]
      push_cast
      ring
    rw [hval] at htot
    refine htot.congr fun x ↦ ?_
    ring
  · have hw_lim : Tendsto (fun x : Vec3 ↦ wCont x) (𝓝[≠] (-(1 / 2 : ℝ) • y))
        (𝓝 (wCont (-(1 / 2 : ℝ) • y))) :=
      wCont.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hminus_pt : -(1 / 2 : ℝ) • y - (1 / 2 : ℝ) • y = -y := by module
    have hsub_cont : Continuous (fun x : Vec3 ↦ x - (1 / 2 : ℝ) • y) :=
      continuous_id.sub continuous_const
    have hminus_lim : Tendsto (fun x : Vec3 ↦ q * yukawaGreen3D ν lam (x - (1 / 2 : ℝ) • y))
        (𝓝[≠] (-(1 / 2 : ℝ) • y)) (𝓝 (q * yukawaGreen3D ν lam y)) := by
      have harg : Tendsto (fun x : Vec3 ↦ x - (1 / 2 : ℝ) • y)
          (𝓝[≠] (-(1 / 2 : ℝ) • y)) (𝓝 (-y)) := by
        have h1 := (hsub_cont.continuousAt (x := -(1 / 2 : ℝ) • y)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := {-(1 / 2 : ℝ) • y}ᶜ))
        rwa [hminus_pt] at h1
      simpa [yukawaGreen3D_neg] using tendsto_const_nhds.mul (hG_neg_cont.tendsto.comp harg)
    have hadd_cont : Continuous (fun x : Vec3 ↦ x + (1 / 2 : ℝ) • y) :=
      continuous_id.add continuous_const
    have hadd_lim0 : Tendsto (fun x : Vec3 ↦ x + (1 / 2 : ℝ) • y)
        (𝓝[≠] (-(1 / 2 : ℝ) • y)) (𝓝 0) := by
      have h1 := (hadd_cont.continuousAt (x := -(1 / 2 : ℝ) • y)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {-(1 / 2 : ℝ) • y}ᶜ))
      have hzero : -(1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y = 0 := by module
      rwa [hzero] at h1
    have hadd_tendsto : Tendsto (fun x : Vec3 ↦ x + (1 / 2 : ℝ) • y)
        (𝓝[≠] (-(1 / 2 : ℝ) • y)) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hadd_lim0, eventually_nhdsWithin_of_forall fun _ hx hzero ↦ by
          apply hx
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_left hzero⟩
    have hplus_lim : Tendsto (fun x : Vec3 ↦
          q * (yukawaGreen3D ν lam (x + (1 / 2 : ℝ) • y) - ((‖x + (1 / 2 : ℝ) • y‖⁻¹ : ℝ) : ℂ)))
        (𝓝[≠] (-(1 / 2 : ℝ) • y)) (𝓝 (q * (-((Real.sqrt (lam * ν) : ℝ) : ℂ)))) :=
      tendsto_const_nhds.mul (hshort.comp hadd_tendsto)
    have htot := ((hw_lim.add hplus_lim).add hminus_lim).sub
      (tendsto_const_nhds (x := ((c.θ ‖y‖ / ‖y‖ : ℝ) : ℂ) * q))
    have hval : wCont (-(1 / 2 : ℝ) • y) + q * (-((Real.sqrt (lam * ν) : ℝ) : ℂ)) +
        q * yukawaGreen3D ν lam y - ((c.θ ‖y‖ / ‖y‖ : ℝ) : ℂ) * q = 0 := by
      rw [hdecomp.2.2.2]
      push_cast
      ring
    rw [hval] at htot
    refine htot.congr fun x ↦ ?_
    ring

/-- Verification of condition `(c-1)`: if the pointwise representative of an element `u` in the
fast domain decomposition `IsFastDomainDecomp ν c y lam u q w wCont` tends to `0` at $\vec{y}/2$,
then the singular charge vanishes ($q = 0$) and $u$ agrees almost everywhere with
$w \in H^2(\mathbb{R}^3)$, so that $(h(\vec{y}) + \lambda) u = (h_0 + \lambda) w$. -/
theorem isFastDomainDecomp_free_of_tendsto_zero {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    {c : ThreeBodyCutoff} {y : Vec3} (hy : y ≠ 0) {u : L2R3} {q : ℂ} {w : H2R3}
    {wCont : C₀(Vec3, ℂ)} (hdecomp : IsFastDomainDecomp ν c y lam u q w wCont)
    (hu_zero : Tendsto (fun x : Vec3 ↦
      wCont x + q * yukawaGreen3D ν lam (x + (1 / 2 : ℝ) • y) +
        q * yukawaGreen3D ν lam (x - (1 / 2 : ℝ) • y)) (𝓝[≠] ((1 / 2 : ℝ) • y)) (𝓝 0)) :
    q = 0 ∧
      (u : Vec3 → ℂ) =ᵐ[volume]
        (BesselPotentialSpace.inclusionLp (by norm_num : (0 : ℝ) ≤ 2) w : Vec3 → ℂ) := by
  have hq : q = 0 := by
    by_contra hq0
    have hbc := (isFastDomainDecomp_satisfiesFastBoundaryCond hν hlam hy hdecomp).1
    have hdiff : Tendsto (fun x : Vec3 ↦ q * ((‖x - (1 / 2 : ℝ) • y‖⁻¹ : ℝ) : ℂ))
        (𝓝[≠] ((1 / 2 : ℝ) • y)) (𝓝 (-(((c.θ ‖y‖ / ‖y‖ : ℝ) : ℂ) * q))) := by
      have hsub := (hu_zero.sub hbc).sub
        (tendsto_const_nhds (x := ((c.θ ‖y‖ / ‖y‖ : ℝ) : ℂ) * q))
      have hlim : (0 : ℂ) - 0 - ((c.θ ‖y‖ / ‖y‖ : ℝ) : ℂ) * q =
          -(((c.θ ‖y‖ / ‖y‖ : ℝ) : ℂ) * q) := by ring
      rw [hlim] at hsub
      refine hsub.congr fun x ↦ ?_
      ring
    have hinv : Tendsto (fun x : Vec3 ↦ ((‖x - (1 / 2 : ℝ) • y‖⁻¹ : ℝ) : ℂ))
        (𝓝[≠] ((1 / 2 : ℝ) • y))
        (𝓝 (q⁻¹ * (-(((c.θ ‖y‖ / ‖y‖ : ℝ) : ℂ) * q)))) := by
      refine (tendsto_const_nhds.mul hdiff).congr fun x ↦ ?_
      field_simp [hq0]
    have hnorm : Tendsto (fun x : Vec3 ↦ ‖x - (1 / 2 : ℝ) • y‖⁻¹)
        (𝓝[≠] ((1 / 2 : ℝ) • y))
        (𝓝 ‖q⁻¹ * (-(((c.θ ‖y‖ / ‖y‖ : ℝ) : ℂ) * q))‖) := by
      refine (continuous_norm.continuousAt.tendsto.comp hinv).congr fun x ↦ ?_
      simp [Complex.norm_real]
    let e : Vec3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    have he : ‖e‖ = 1 :=
      (PiLp.norm_single 2 (fun _ : Fin 3 ↦ ℝ) 0 (1 : ℝ)).trans norm_one
    let seq : ℕ → Vec3 := fun n ↦ (1 / 2 : ℝ) • y + ((n + 1 : ℝ)⁻¹) • e
    have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hseq_tendsto : Tendsto seq atTop (𝓝[≠] ((1 / 2 : ℝ) • y)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n h_eq ↦ ?_⟩
      · have h0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp htop
        have h_smul : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) • e) atTop (𝓝 (0 : Vec3)) := by
          simpa using h0.smul_const e
        simpa [seq] using tendsto_const_nhds.add h_smul
      · have hzero : ((n + 1 : ℝ)⁻¹) • e = 0 := by
          simpa [seq] using sub_eq_zero.mpr h_eq
        have hpos : (n + 1 : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
        have he0 : e = 0 := (smul_eq_zero.mp hzero).resolve_left hpos
        rw [he0, norm_zero] at he
        norm_num at he
    have hfin : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop
        (𝓝 ‖q⁻¹ * (-(((c.θ ‖y‖ / ‖y‖ : ℝ) : ℂ) * q))‖) := by
      refine (hnorm.comp hseq_tendsto).congr fun n ↦ ?_
      have hsub : seq n - (1 / 2 : ℝ) • y = ((n + 1 : ℝ)⁻¹) • e := by
        dsimp only [seq]
        abel
      dsimp only [Function.comp_apply]
      rw [hsub, norm_smul, he, mul_one, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),
        inv_inv]
    exact not_tendsto_atTop_of_tendsto_nhds hfin htop
  refine ⟨hq, ?_⟩
  subst hq
  have hu_wCont : (u : Vec3 → ℂ) =ᵐ[volume] (wCont : Vec3 → ℂ) := by
    refine hdecomp.2.1.trans (EventuallyEq.of_eq ?_)
    funext x
    simp
  exact hu_wCont.trans hdecomp.1.symm

/-! ### Injectivity of the Free Shifted Kinetic Operator $h_0 + \lambda$ -/

/-- For $\nu > 0$ and $\lambda > 0$, the free shifted kinetic operator
$(h_0 + \lambda) w = (-\frac{1}{\nu}\Delta + \lambda) w$ has trivial kernel on
$H^2(\mathbb{R}^3)$. -/
theorem freeFastShiftedL2_eq_zero_iff {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (w : H2R3) :
    freeFastShiftedL2 ν lam w = 0 ↔ w = 0 := by
  constructor
  · intro h
    have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
    have hscaled : -Δ (w : 𝓢'(Vec3, ℂ)) + (lam * ν) • (w : 𝓢'(Vec3, ℂ)) = 0 := by
      calc -Δ (w : 𝓢'(Vec3, ℂ)) + (lam * ν) • (w : 𝓢'(Vec3, ℂ))
          = (-1 : ℂ) • Δ (w : 𝓢'(Vec3, ℂ)) + ((ν : ℂ) * (lam : ℂ)) • (w : 𝓢'(Vec3, ℂ)) := by
              rw [neg_one_smul, ← algebraMap_smul ℂ (lam * ν) (w : 𝓢'(Vec3, ℂ))]
              congr 1
              simp [mul_comm]
        _ = ((ν : ℂ) * -((ν : ℂ)⁻¹)) • Δ (w : 𝓢'(Vec3, ℂ)) +
              ((ν : ℂ) * (lam : ℂ)) • (w : 𝓢'(Vec3, ℂ)) := by
              congr 2
              field_simp [hνc]
        _ = (ν : ℂ) • ((-((ν : ℂ)⁻¹)) • (Δ (w : 𝓢'(Vec3, ℂ))) +
              (lam : ℂ) • (w : 𝓢'(Vec3, ℂ))) := by
              simp only [smul_add, smul_smul]
        _ = (ν : ℂ) • freeFastShiftedL2 ν lam w := rfl
        _ = 0 := by rw [h]; simp
    have hw_dist : (w : 𝓢'(Vec3, ℂ)) = 0 :=
      TemperedDistribution.eq_zero_of_neg_laplacian_add_smul_eq_zero (mul_pos hlam hν) hscaled
    exact BesselPotentialSpace.ext hw_dist
  · rintro rfl
    have hΔ0 : Δ (0 : 𝓢'(Vec3, ℂ)) = 0 := by
      rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM, map_zero, smul_zero]
    change (-((ν : ℂ)⁻¹)) • (Δ (0 : 𝓢'(Vec3, ℂ))) + (lam : ℂ) • (0 : 𝓢'(Vec3, ℂ)) = 0
    simp [hΔ0]

/-! ### Lambert $W$ Secular Equation and Theorem 1.1(i) -/

/-- The fixed-point equation $W_0(e^t) = t$ holds if and only if $t = 1$. -/
theorem lambertW_exp_eq_self_iff (t : ℝ) :
    Real.lambertW (Real.exp t) = t ↔ t = 1 := by
  constructor
  · intro h
    have hexp_ge : -Real.exp (-1) ≤ Real.exp t :=
      (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans (Real.exp_pos t).le
    have hmul : t * Real.exp t = 1 * Real.exp t := by
      have hW := Real.lambertW_mul_exp hexp_ge
      rw [h] at hW
      exact hW.trans (one_mul (Real.exp t)).symm
    exact mul_right_cancel₀ (Real.exp_ne_zero t) hmul
  · rintro rfl
    exact Real.lambertW_exp_one

/-- Positivity characterization $W_0(e^t) - t > 0 \iff t < 1$. -/
theorem lambertW_exp_sub_pos (t : ℝ) :
    0 < Real.lambertW (Real.exp t) - t ↔ t < 1 := by
  have hexp_ge : -Real.exp (-1) ≤ Real.exp t :=
    (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans (Real.exp_pos t).le
  rw [sub_pos]
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have hm1 : -1 ≤ t := by linarith
    have hle : Real.lambertW (Real.exp t) ≤ t := by
      rw [Real.lambertW_le_iff hexp_ge hm1]
      exact le_mul_of_one_le_left (Real.exp_pos t).le hge
    linarith
  · intro hlt
    by_cases hm1 : t < -1
    · exact lt_of_lt_of_le hm1 (Real.lambertW_ge_neg_one hexp_ge)
    · push Not at hm1
      by_contra hle
      push Not at hle
      rw [Real.lambertW_le_iff hexp_ge hm1] at hle
      have h1 : 1 ≤ t := by
        nlinarith [Real.exp_pos t]
      linarith

private lemma fast_secular_eq_iff_sqrt_mul_norm {ν lam : ℝ} (c : ThreeBodyCutoff)
    {y : Vec3} (hy : y ≠ 0) {q : ℂ} (hq : q ≠ 0) :
    q * (((c.θ ‖y‖ / ‖y‖ + Real.sqrt (lam * ν) : ℝ) : ℂ) - yukawaGreen3D ν lam y) = 0 ↔
      Real.sqrt (lam * ν) * ‖y‖ = Real.lambertW (Real.exp (c.θ ‖y‖)) - c.θ ‖y‖ := by
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [mul_eq_zero, or_iff_right hq]
  simp only [yukawaGreen3D_def, ← Complex.ofReal_sub, Complex.ofReal_eq_zero]
  set r : ℝ := ‖y‖
  set s : ℝ := Real.sqrt (lam * ν) * r + c.θ r
  have hstep1 : c.θ r / r + Real.sqrt (lam * ν) - Real.exp (-Real.sqrt (lam * ν) * r) / r = 0 ↔
      s * Real.exp s = Real.exp (c.θ r) := by
    have hdiv : c.θ r / r + Real.sqrt (lam * ν) - Real.exp (-Real.sqrt (lam * ν) * r) / r = 0 ↔
        s = Real.exp (-Real.sqrt (lam * ν) * r) := by
      constructor
      · intro h
        have hmul := congrArg (· * r) h
        change (c.θ r / r + Real.sqrt (lam * ν) -
          Real.exp (-Real.sqrt (lam * ν) * r) / r) * r = 0 * r at hmul
        field_simp [hr.ne'] at hmul
        have hexp_eq : Real.exp (-(r * Real.sqrt (lam * ν))) =
            Real.exp (-Real.sqrt (lam * ν) * r) := by
          congr 1
          ring
        rw [hexp_eq] at hmul
        dsimp only [s]
        linarith
      · intro hs
        have hsub : c.θ r + Real.sqrt (lam * ν) * r - Real.exp (-Real.sqrt (lam * ν) * r) = 0 := by
          dsimp only [s] at hs
          linarith
        calc c.θ r / r + Real.sqrt (lam * ν) - Real.exp (-Real.sqrt (lam * ν) * r) / r
            = (c.θ r + Real.sqrt (lam * ν) * r - Real.exp (-Real.sqrt (lam * ν) * r)) / r := by
                field_simp [hr.ne']
          _ = 0 / r := by rw [hsub]
          _ = 0 := zero_div r
    rw [hdiv]
    have hexp_rel : Real.exp (-Real.sqrt (lam * ν) * r) * Real.exp s = Real.exp (c.θ r) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [s]
      ring
    constructor
    · intro hs
      rw [← hs] at hexp_rel
      exact hexp_rel
    · intro hse
      apply mul_right_cancel₀ (Real.exp_ne_zero s)
      rw [hse, hexp_rel]
  have hstep2 : s * Real.exp s = Real.exp (c.θ r) ↔ s = Real.lambertW (Real.exp (c.θ r)) := by
    have hexp_ge : -Real.exp (-1) ≤ Real.exp (c.θ r) :=
      (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans (Real.exp_pos _).le
    constructor
    · intro hse
      have hs_pos : 0 < s := by
        by_contra hs_le
        push Not at hs_le
        have hnonpos : s * Real.exp s ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hs_le (Real.exp_pos s).le
        linarith [Real.exp_pos (c.θ r)]
      rw [← hse, Real.lambertW_mul_exp_self (by linarith : -1 ≤ s)]
    · intro hW
      rw [hW, Real.lambertW_mul_exp hexp_ge]
  rw [hstep1, hstep2]
  dsimp only [s]
  constructor <;> intro h <;> linarith

/-- Reduction of the fast-Hamiltonian boundary secular equation at $\lambda > 0$ under the sharp
condition $\theta(\|\vec{y}\|) < 1$ to the Lambert $W$ eigenvalue formula
$\lambda = -\mathcal{E}(\|\vec{y}\|)$ via
$s = \sqrt{\nu\lambda}\|\vec{y}\| + \theta(\|\vec{y}\|)$ solving
$s e^s = e^{\theta(\|\vec{y}\|)}$. -/
theorem fast_eigenvalue_lambertW_iff {ν lam : ℝ} (hν : 0 < ν) (c : ThreeBodyCutoff)
    {y : Vec3} (hy : y ≠ 0) (hlam : 0 < lam) {q : ℂ} (hq : q ≠ 0) (hθ : c.θ ‖y‖ < 1) :
    q * (((c.θ ‖y‖ / ‖y‖ + Real.sqrt (lam * ν) : ℝ) : ℂ) - yukawaGreen3D ν lam y) = 0 ↔
      lam = -boEffectivePotential ν c ‖y‖ := by
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [fast_secular_eq_iff_sqrt_mul_norm c hy hq, boEffectivePotential_of_ne_zero ν c hr.ne']
  set r : ℝ := ‖y‖
  have hdiff_pos : 0 < Real.lambertW (Real.exp (c.θ r)) - c.θ r :=
    (lambertW_exp_sub_pos (c.θ r)).mpr hθ
  have hlhs_pos : 0 < Real.sqrt (lam * ν) * r :=
    mul_pos (Real.sqrt_pos.mpr (mul_pos hlam hν)) hr
  constructor
  · intro heq
    have hsq :
        (Real.sqrt (lam * ν) * r) ^ 2 = (Real.lambertW (Real.exp (c.θ r)) - c.θ r) ^ 2 :=
      congrArg (· ^ 2) heq
    rw [mul_pow, Real.sq_sqrt (mul_pos hlam hν).le] at hsq
    field_simp [hν.ne', hr.ne']
    linarith
  · intro hlam_eq
    have hsq : (Real.sqrt (lam * ν) * r) ^ 2 = (Real.lambertW (Real.exp (c.θ r)) - c.θ r) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_pos hlam hν).le]
      have hmul : lam * (ν * r ^ 2) = (Real.lambertW (Real.exp (c.θ r)) - c.θ r) ^ 2 := by
        rw [hlam_eq]
        field_simp [hν.ne', hr.ne']
      linarith
    nlinarith [hlhs_pos, hdiff_pos]

private lemma fastNegativeEigenpair_bc {ν : ℝ} (hν : 0 < ν) (c : ThreeBodyCutoff)
    {y : Vec3} {E : ℝ} {u : L2R3} (heig : IsFastNegativeEigenpair ν c y E u) :
    E < 0 ∧ ∃ q : ℂ, q ≠ 0 ∧
      q * (((c.θ ‖y‖ / ‖y‖ + Real.sqrt (-E * ν) : ℝ) : ℂ) - yukawaGreen3D ν (-E) y) = 0 := by
  obtain ⟨hE, hu, q, w, wCont, hdecomp, hfree⟩ := heig
  have hlam : 0 < -E := neg_pos.mpr hE
  have hw_zero : w = 0 := (freeFastShiftedL2_eq_zero_iff hν hlam w).mp hfree
  have hwCont_ae : (wCont : Vec3 → ℂ) =ᵐ[volume] 0 := by
    have hw_ae :
        (BesselPotentialSpace.inclusionLp (by norm_num : (0 : ℝ) ≤ 2) w : Vec3 → ℂ) =ᵐ[volume]
          0 := by
      rw [hw_zero, map_zero]
      exact Lp.coeFn_zero ℂ 2 volume
    exact hdecomp.1.symm.trans hw_ae
  have hwCont_zero : wCont = 0 := by
    have hfun : (wCont : Vec3 → ℂ) = (0 : Vec3 → ℂ) :=
      (wCont.continuous.ae_eq_iff_eq volume continuous_zero).mp hwCont_ae
    ext x
    exact congrFun hfun x
  have hq : q ≠ 0 := by
    rintro rfl
    apply hu
    ext1
    refine hdecomp.2.1.trans (EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 volume).symm)
    filter_upwards with x
    simp [hwCont_zero]
  have hbc : q * (((c.θ ‖y‖ / ‖y‖ + Real.sqrt (-E * ν) : ℝ) : ℂ) - yukawaGreen3D ν (-E) y) = 0 := by
    have h1 := hdecomp.2.2.1
    rw [hwCont_zero, FunLike.coe_zero, Pi.zero_apply] at h1
    exact h1.symm
  exact ⟨hE, q, hq, hbc⟩

/-- Necessity of $\theta(\|\vec{y}\|) < 1$ for any negative eigenpair of $h(\vec{y})$ at
$\vec{y} \neq \vec{0}$: $\lambda = -E > 0$ and $q \neq 0$ force
$W_0(e^{\theta(\|\vec{y}\|)}) - \theta(\|\vec{y}\|) = \sqrt{\nu\lambda}\|\vec{y}\| > 0$,
so $\theta(\|\vec{y}\|) < 1$. -/
theorem exists_fastNegativeEigenpair_theta_lt_one {ν : ℝ} (hν : 0 < ν) (c : ThreeBodyCutoff)
    {y : Vec3} (hy : y ≠ 0) {E : ℝ} {u : L2R3}
    (heig : IsFastNegativeEigenpair ν c y E u) :
    c.θ ‖y‖ < 1 := by
  obtain ⟨hE, q, hq, hbc⟩ := fastNegativeEigenpair_bc hν c heig
  have hlam : 0 < -E := neg_pos.mpr hE
  have hsec := (fast_secular_eq_iff_sqrt_mul_norm c hy hq).mp hbc
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hpos : 0 < Real.lambertW (Real.exp (c.θ ‖y‖)) - c.θ ‖y‖ := by
    rw [← hsec]
    exact mul_pos (Real.sqrt_pos.mpr (mul_pos hlam hν)) hr
  exact (lambertW_exp_sub_pos (c.θ ‖y‖)).mp hpos

/-- Uniqueness of the negative eigenvalue of $h(\vec{y})$: any negative eigenpair $(E, u)$ with
$E < 0$ must satisfy $E = \mathcal{E}(\|\vec{y}\|)$. -/
theorem fast_negative_eigenvalue_unique {ν : ℝ} (hν : 0 < ν) (c : ThreeBodyCutoff)
    {y : Vec3} (hy : y ≠ 0) {E : ℝ} {u : L2R3}
    (heig : IsFastNegativeEigenpair ν c y E u) :
    E = boEffectivePotential ν c ‖y‖ := by
  have hθ : c.θ ‖y‖ < 1 := exists_fastNegativeEigenpair_theta_lt_one hν c hy heig
  obtain ⟨hE, q, hq, hbc⟩ := fastNegativeEigenpair_bc hν c heig
  have hlam : 0 < -E := neg_pos.mpr hE
  have hlam_eq := (fast_eigenvalue_lambertW_iff hν c hy hlam hq hθ).mp hbc
  linarith

/-- Explicit ground-state eigenfunction
$\phi(\vec{x}; \vec{y}) = q \big(G^\lambda(\vec{x} + \vec{y}/2) +
G^\lambda(\vec{x} - \vec{y}/2)\big) \in L^2(\mathbb{R}^3)$ for $\nu > 0$, $\lambda > 0$. -/
def fastGroundEigenfunction {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (y : Vec3) (q : ℂ) : L2R3 :=
  q • (yukawaGreen3D_shift_memLp hν hlam ((1 / 2 : ℝ) • y)).toLp _ +
    q • (yukawaGreen3D_shift_memLp hν hlam (-(1 / 2 : ℝ) • y)).toLp _

/-- Non-vanishing of `fastGroundEigenfunction` in $L^2(\mathbb{R}^3)$ whenever $q \neq 0$ and
$\vec{y} \neq \vec{0}$. -/
theorem fastGroundEigenfunction_ne_zero {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    {y : Vec3} (hy : y ≠ 0) {q : ℂ} (hq : q ≠ 0) :
    fastGroundEigenfunction hν hlam y q ≠ 0 := by
  intro hzero
  have hae : (fun x : Vec3 ↦
      q * (yukawaGreen3D ν lam (x + (1 / 2 : ℝ) • y) +
        yukawaGreen3D ν lam (x - (1 / 2 : ℝ) • y))) =ᵐ[volume] 0 := by
    have h0 : (fastGroundEigenfunction hν hlam y q : Vec3 → ℂ) =ᵐ[volume] 0 := by
      rw [hzero]
      exact Lp.coeFn_zero ℂ 2 volume
    have hplus := (yukawaGreen3D_shift_memLp hν hlam ((1 / 2 : ℝ) • y)).coeFn_toLp
    have hminus := (yukawaGreen3D_shift_memLp hν hlam (-(1 / 2 : ℝ) • y)).coeFn_toLp
    have hadd := Lp.coeFn_add
      (q • (yukawaGreen3D_shift_memLp hν hlam ((1 / 2 : ℝ) • y)).toLp _)
      (q • (yukawaGreen3D_shift_memLp hν hlam (-(1 / 2 : ℝ) • y)).toLp _)
    have hsmul1 := Lp.coeFn_smul q ((yukawaGreen3D_shift_memLp hν hlam ((1 / 2 : ℝ) • y)).toLp _)
    have hsmul2 := Lp.coeFn_smul q ((yukawaGreen3D_shift_memLp hν hlam (-(1 / 2 : ℝ) • y)).toLp _)
    filter_upwards [h0, hadd, hsmul1, hsmul2, hplus, hminus] with x hx0 hxadd hxs1 hxs2 hxp hxm
    have hval : (fastGroundEigenfunction hν hlam y q) x = 0 := hx0
    rw [fastGroundEigenfunction, hxadd, Pi.add_apply, hxs1, hxs2, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, hxp, hxm, neg_smul, ← sub_eq_add_neg, ← mul_add] at hval
    exact hval
  set U : Set Vec3 := ({-(1 / 2 : ℝ) • y}ᶜ : Set Vec3) ∩ ({(1 / 2 : ℝ) • y}ᶜ : Set Vec3)
  have hU_open : IsOpen U :=
    isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl
  have hyU : y ∈ U := by
    simp only [U, mem_inter_iff, mem_compl_iff, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · intro h
      apply hy
      rw [neg_smul] at h
      have : y + (1 / 2 : ℝ) • y = 0 := add_eq_zero_iff_eq_neg.mpr h
      have h32 : ((3 / 2 : ℝ)) • y = 0 := by
        convert this using 1
        module
      exact (smul_eq_zero.mp h32).resolve_left (by norm_num)
    · intro h
      apply hy
      have h12 : ((1 / 2 : ℝ)) • y = 0 := by
        have : y - (1 / 2 : ℝ) • y = 0 := sub_eq_zero.mpr h
        convert this using 1
        module
      exact (smul_eq_zero.mp h12).resolve_left (by norm_num)
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨y, hyU⟩
  have hnull : volume {x : Vec3 |
      q * (yukawaGreen3D ν lam (x + (1 / 2 : ℝ) • y) +
        yukawaGreen3D ν lam (x - (1 / 2 : ℝ) • y)) ≠ 0} = 0 := hae
  have hdiff_pos : 0 < volume (U \ {x : Vec3 |
      q * (yukawaGreen3D ν lam (x + (1 / 2 : ℝ) • y) +
        yukawaGreen3D ν lam (x - (1 / 2 : ℝ) • y)) ≠ 0}) := by
    rwa [measure_sdiff_null hnull]
  obtain ⟨x, hxU, hx_not_ne⟩ := nonempty_of_measure_ne_zero hdiff_pos.ne'
  have hx_eq : q * (yukawaGreen3D ν lam (x + (1 / 2 : ℝ) • y) +
      yukawaGreen3D ν lam (x - (1 / 2 : ℝ) • y)) = 0 :=
    not_not.mp hx_not_ne
  have hsum_zero : yukawaGreen3D ν lam (x + (1 / 2 : ℝ) • y) +
      yukawaGreen3D ν lam (x - (1 / 2 : ℝ) • y) = 0 :=
    (mul_eq_zero.mp hx_eq).resolve_left hq
  simp only [U, mem_inter_iff, mem_compl_iff, mem_singleton_iff, neg_smul] at hxU
  have hx1 : x + (1 / 2 : ℝ) • y ≠ 0 := fun h ↦ hxU.1 (eq_neg_of_add_eq_zero_left h)
  have hx2 : x - (1 / 2 : ℝ) • y ≠ 0 := sub_ne_zero.mpr hxU.2
  have hre := congrArg Complex.re hsum_zero
  simp only [yukawaGreen3D_def, Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
  linarith [yukawaGreen3D_real_pos ν lam hx1, yukawaGreen3D_real_pos ν lam hx2]

/-- **Theorem 1.1(i)**: for every mass configuration `p`, three-body cutoff `c`, and nonzero
relative boson separation $\vec{y} \neq \vec{0}$ satisfying the sharp condition
$\theta(\|\vec{y}\|) < 1$, the Born–Oppenheimer effective potential
$\mathcal{E}(\|\vec{y}\|)$ is strictly negative and is a negative eigenvalue of the fast
one-body Hamiltonian $h(\vec{y})$ in $L^2(\mathbb{R}^3)$. -/
theorem theorem_fast_eigenvalue (p : MassParams) (c : ThreeBodyCutoff)
    {y : Vec3} (hy : y ≠ 0) (hθ : c.θ ‖y‖ < 1) :
    boEffectivePotential p.reducedMassX c ‖y‖ < 0 ∧
      ∃ u : L2R3, u ≠ 0 ∧
        IsFastNegativeEigenpair p.reducedMassX c y
          (boEffectivePotential p.reducedMassX c ‖y‖) u := by
  set ν : ℝ := p.reducedMassX
  have hν : 0 < ν := p.reducedMassX_pos
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set E : ℝ := boEffectivePotential ν c ‖y‖
  have hE : E < 0 := by
    rw [show E = boEffectivePotential ν c ‖y‖ from rfl,
      boEffectivePotential_of_ne_zero ν c hr.ne']
    have hpos_num : 0 < (Real.lambertW (Real.exp (c.θ ‖y‖)) - c.θ ‖y‖) ^ 2 :=
      sq_pos_of_pos ((lambertW_exp_sub_pos (c.θ ‖y‖)).mpr hθ)
    have hpos_den : 0 < ν * ‖y‖ ^ 2 := mul_pos hν (sq_pos_of_pos hr)
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos_num) hpos_den
  set lam : ℝ := -E
  have hlam : 0 < lam := neg_pos.mpr hE
  refine ⟨hE, fastGroundEigenfunction hν hlam y 1,
    fastGroundEigenfunction_ne_zero hν hlam hy one_ne_zero, hE,
    fastGroundEigenfunction_ne_zero hν hlam hy one_ne_zero, 1, 0, 0, ?_, ?_⟩
  · have hsec := (fast_eigenvalue_lambertW_iff hν c hy hlam one_ne_zero hθ).mpr
      (show lam = -boEffectivePotential ν c ‖y‖ from rfl)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [map_zero]
      exact Lp.coeFn_zero ℂ 2 volume
    · have hplus := (yukawaGreen3D_shift_memLp hν hlam ((1 / 2 : ℝ) • y)).coeFn_toLp
      have hminus := (yukawaGreen3D_shift_memLp hν hlam (-(1 / 2 : ℝ) • y)).coeFn_toLp
      have hadd := Lp.coeFn_add
        ((1 : ℂ) • (yukawaGreen3D_shift_memLp hν hlam ((1 / 2 : ℝ) • y)).toLp _)
        ((1 : ℂ) • (yukawaGreen3D_shift_memLp hν hlam (-(1 / 2 : ℝ) • y)).toLp _)
      filter_upwards [hadd, hplus, hminus] with x hxadd hxp hxm
      rw [fastGroundEigenfunction, hxadd, Pi.add_apply, one_smul, one_smul, hxp, hxm,
        neg_smul, ← sub_eq_add_neg]
      simp [lam]
    · simpa [lam] using hsec.symm
    · simpa [lam] using hsec.symm
  · have hΔ0 : Δ (0 : 𝓢'(Vec3, ℂ)) = 0 := by
      rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM, map_zero, smul_zero]
    change (-((ν : ℂ)⁻¹)) • (Δ (0 : 𝓢'(Vec3, ℂ))) + ((-E : ℝ) : ℂ) • (0 : 𝓢'(Vec3, ℂ)) = 0
    simp [hΔ0]

/-- Unconditional form of Theorem 1.1(i) outside the cutoff support $r_0 \le \|\vec{y}\|$, where
$\theta(\|\vec{y}\|) = 0 < 1$ holds automatically. -/
theorem theorem_fast_eigenvalue_of_ge (p : MassParams) (c : ThreeBodyCutoff)
    {y : Vec3} (hr : c.r₀ ≤ ‖y‖) :
    boEffectivePotential p.reducedMassX c ‖y‖ < 0 ∧
      ∃ u : L2R3, u ≠ 0 ∧
        IsFastNegativeEigenpair p.reducedMassX c y
          (boEffectivePotential p.reducedMassX c ‖y‖) u := by
  have hy : y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le c.hr₀ hr)
  have hθ : c.θ ‖y‖ < 1 := by
    rw [c.support_bound ‖y‖ hr]
    exact zero_lt_one
  exact theorem_fast_eigenvalue p c hy hθ

/-- Sharpness counterexample at $\theta(\|\vec{y}\|) = 1$: for every $\nu > 0$, there exists a
valid `ThreeBodyCutoff` (`θ r = Real.smoothTransition (2 - 4 * r)`, `r₀ = 1`) and $\vec{y} \neq 0$
(`‖y‖ = 1/4`) with $\theta(\|\vec{y}\|) = 1$, $\mathcal{E}(\|\vec{y}\|) = 0$ (not $< 0$), and no
negative eigenpair for $h(\vec{y})$. -/
theorem fast_eigenvalue_counterexample_eq_one {ν : ℝ} (hν : 0 < ν) :
    ∃ (c : ThreeBodyCutoff) (y : Vec3),
      y ≠ 0 ∧ c.θ ‖y‖ = 1 ∧
        boEffectivePotential ν c ‖y‖ = 0 ∧ ¬ ∃ E u, IsFastNegativeEigenpair ν c y E u := by
  let c : ThreeBodyCutoff :=
    { θ := fun r ↦ Real.smoothTransition (2 - 4 * r)
      r₀ := 1
      hr₀ := zero_lt_one
      smooth := Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_const.mul contDiff_id))
      at_zero := Real.smoothTransition.one_of_one_le (by norm_num)
      support_bound := fun r hr ↦ Real.smoothTransition.zero_of_nonpos (by linarith) }
  let y : Vec3 := EuclideanSpace.single (0 : Fin 3) (1 / 4 : ℝ)
  have hy_norm : ‖y‖ = 1 / 4 := by
    rw [show y = PiLp.single 2 (0 : Fin 3) (1 / 4 : ℝ) from rfl, PiLp.norm_single,
      Real.norm_of_nonneg (by norm_num)]
  have hy : y ≠ 0 := norm_pos_iff.mp (by rw [hy_norm]; norm_num)
  have hθ : c.θ ‖y‖ = 1 := by
    dsimp [c]
    rw [hy_norm]
    exact Real.smoothTransition.one_of_one_le (by norm_num)
  have hE : boEffectivePotential ν c ‖y‖ = 0 := by
    rw [boEffectivePotential_of_ne_zero ν c (by rw [hy_norm]; norm_num), hθ, Real.lambertW_exp_one]
    norm_num
  have hno : ¬ ∃ E u, IsFastNegativeEigenpair ν c y E u := by
    rintro ⟨E, u, heig⟩
    have hlt := exists_fastNegativeEigenpair_theta_lt_one hν c hy heig
    linarith
  exact ⟨c, y, hy, hθ, hE, hno⟩

/-- Sharpness counterexample at $\theta(\|\vec{y}\|) > 1$: for every $\nu > 0$, there exists a
valid `ThreeBodyCutoff` (`θ r = (1 + 4 * r ^ 2) * Real.smoothTransition (2 - 4 * r)`, `r₀ = 1`)
and $\vec{y} \neq 0$ (`‖y‖ = 1/4`) with $\theta(\|\vec{y}\|) = 5/4 > 1$ and
$\mathcal{E}(\|\vec{y}\|) < 0$, yet $h(\vec{y})$ has no negative eigenpair. -/
theorem fast_eigenvalue_counterexample_gt_one {ν : ℝ} (hν : 0 < ν) :
    ∃ (c : ThreeBodyCutoff) (y : Vec3),
      y ≠ 0 ∧ 1 < c.θ ‖y‖ ∧
        boEffectivePotential ν c ‖y‖ < 0 ∧ ¬ ∃ E u, IsFastNegativeEigenpair ν c y E u := by
  let c : ThreeBodyCutoff :=
    { θ := fun r ↦ (1 + 4 * r ^ 2) * Real.smoothTransition (2 - 4 * r)
      r₀ := 1
      hr₀ := zero_lt_one
      smooth := (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
      at_zero := by simp [Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2)]
      support_bound := fun r hr ↦ by
        simp [Real.smoothTransition.zero_of_nonpos (by linarith : 2 - 4 * r ≤ 0)] }
  let y : Vec3 := EuclideanSpace.single (0 : Fin 3) (1 / 4 : ℝ)
  have hy_norm : ‖y‖ = 1 / 4 := by
    rw [show y = PiLp.single 2 (0 : Fin 3) (1 / 4 : ℝ) from rfl, PiLp.norm_single,
      Real.norm_of_nonneg (by norm_num)]
  have hy : y ≠ 0 := norm_pos_iff.mp (by rw [hy_norm]; norm_num)
  have hθ_eq : c.θ ‖y‖ = 5 / 4 := by
    dsimp [c]
    rw [hy_norm, show (2 - 4 * (1 / 4 : ℝ)) = 1 by norm_num, Real.smoothTransition.one]
    norm_num
  have hθ_gt : 1 < c.θ ‖y‖ := by linarith
  have hE : boEffectivePotential ν c ‖y‖ < 0 := by
    rw [boEffectivePotential_of_ne_zero ν c (by rw [hy_norm]; norm_num)]
    have hne : Real.lambertW (Real.exp (c.θ ‖y‖)) ≠ c.θ ‖y‖ :=
      mt (lambertW_exp_eq_self_iff (c.θ ‖y‖)).mp (by linarith)
    have hnum : 0 < (Real.lambertW (Real.exp (c.θ ‖y‖)) - c.θ ‖y‖) ^ 2 :=
      sq_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hden : 0 < ν * ‖y‖ ^ 2 := by
      rw [hy_norm]
      positivity
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden
  have hno : ¬ ∃ E u, IsFastNegativeEigenpair ν c y E u := by
    rintro ⟨E, u, heig⟩
    have hlt := exists_fastNegativeEigenpair_theta_lt_one hν c hy heig
    linarith
  exact ⟨c, y, hy, hθ_gt, hE, hno⟩

/-! ### Properties of the Born–Oppenheimer Effective Potential $\mathcal{E}(r)$ and $W(1)$ -/

/-- Outside the cutoff support $r \ge r_0$, the effective potential takes the universal
inverse-square Efimov form $\mathcal{E}(r) = -\frac{W(1)^2}{\nu r^2}$. -/
theorem boEffectivePotential_eq_of_ge (ν : ℝ) (c : ThreeBodyCutoff) {r : ℝ} (hr : c.r₀ ≤ r) :
    boEffectivePotential ν c r = -(Real.lambertW 1) ^ 2 / (ν * r ^ 2) := by
  have hr_pos : 0 < r := lt_of_lt_of_le c.hr₀ hr
  rw [boEffectivePotential_of_ne_zero ν c hr_pos.ne', c.support_bound r hr, Real.exp_zero, sub_zero]

/-- Non-positivity $\mathcal{E}(r) \le 0$ for all $\nu > 0$ and $r \ge 0$. -/
theorem boEffectivePotential_nonpos {ν : ℝ} (hν : 0 < ν) (c : ThreeBodyCutoff) {r : ℝ}
    (_hr : 0 ≤ r) :
    boEffectivePotential ν c r ≤ 0 := by
  by_cases hr0 : r = 0
  · subst hr0
    rw [boEffectivePotential_zero]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  · rw [boEffectivePotential_of_ne_zero ν c hr0]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- Derivative of $r \mapsto W_0(e^{\theta(r)}) - \theta(r)$ at $r = 0$, equal to
$-\theta'(0)/2$. -/
theorem hasDerivAt_lambertW_exp_theta_sub_zero (c : ThreeBodyCutoff) :
    HasDerivAt (fun r : ℝ ↦ Real.lambertW (Real.exp (c.θ r)) - c.θ r) (-deriv c.θ 0 / 2) 0 := by
  have hθ_diff : DifferentiableAt ℝ c.θ 0 := (c.smooth.differentiable (by simp)) 0
  have hθ : HasDerivAt c.θ (deriv c.θ 0) 0 := hθ_diff.hasDerivAt
  have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (c.θ r)) (Real.exp 1 * deriv c.θ 0) 0 := by
    have h1 := (Real.hasDerivAt_exp (c.θ 0)).comp 0 hθ
    rwa [c.at_zero] at h1
  have hW_gt : -Real.exp (-1) < Real.exp 1 :=
    (neg_lt_zero.mpr (Real.exp_pos (-1))).trans (Real.exp_pos 1)
  have hW0 : HasDerivAt Real.lambertW (Real.exp (-1) / 2) (Real.exp (c.θ 0)) := by
    rw [c.at_zero]
    have h1 := Real.hasDerivAt_lambertW hW_gt
    rw [Real.lambertW_exp_one] at h1
    norm_num at h1
    exact h1
  have hcomp : HasDerivAt (fun r : ℝ ↦ Real.lambertW (Real.exp (c.θ r)))
      ((Real.exp (-1) / 2) * (Real.exp 1 * deriv c.θ 0)) 0 :=
    hW0.comp 0 hexp
  refine (hcomp.sub hθ).congr_deriv ?_
  have hexp_mul : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    simp
  calc (Real.exp (-1) / 2) * (Real.exp 1 * deriv c.θ 0) - deriv c.θ 0
      = ((Real.exp (-1) * Real.exp 1) / 2 - 1) * deriv c.θ 0 := by ring
    _ = -deriv c.θ 0 / 2 := by rw [hexp_mul]; ring

/-- Global continuity of the Born–Oppenheimer effective potential $\mathcal{E}$ on $\mathbb{R}$
for $\nu > 0$. -/
theorem continuous_boEffectivePotential {ν : ℝ} (hν : 0 < ν) (c : ThreeBodyCutoff) :
    Continuous (boEffectivePotential ν c) := by
  rw [continuous_iff_continuousAt]
  intro r
  by_cases hr : r = 0
  · subst hr
    rw [continuousAt_iff_punctured_nhds]
    set g : ℝ → ℝ := fun t ↦ Real.lambertW (Real.exp (c.θ t)) - c.θ t
    have hg0 : g 0 = 0 := by
      simp [g, c.at_zero]
    have hslope : Tendsto (fun t : ℝ ↦ g t / t) (𝓝[≠] 0) (𝓝 (-deriv c.θ 0 / 2)) := by
      simpa [g, hg0, div_eq_inv_mul] using
        (hasDerivAt_lambertW_exp_theta_sub_zero c).tendsto_slope_zero
    have hlim : Tendsto (fun t : ℝ ↦ -(g t / t) ^ 2 / ν) (𝓝[≠] 0)
        (𝓝 (-(-deriv c.θ 0 / 2) ^ 2 / ν)) :=
      ((hslope.pow 2).neg.div_const ν)
    have hlim_val : -(-deriv c.θ 0 / 2) ^ 2 / ν = boEffectivePotential ν c 0 := by
      rw [boEffectivePotential_zero]
      ring
    rw [hlim_val] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [boEffectivePotential_of_ne_zero ν c ht]
    dsimp only [g]
    field_simp [hν.ne', ht]
  · have hθ_cont : Continuous c.θ := c.smooth.continuous
    have hexp_cont : Continuous (fun t : ℝ ↦ Real.exp (c.θ t)) := Real.continuous_exp.comp hθ_cont
    have hexp_gt : -Real.exp (-1) < Real.exp (c.θ r) :=
      (neg_lt_zero.mpr (Real.exp_pos (-1))).trans (Real.exp_pos _)
    have hW_cont : ContinuousAt (fun t : ℝ ↦ Real.lambertW (Real.exp (c.θ t))) r :=
      (Real.continuousAt_lambertW hexp_gt).comp (f := fun t : ℝ ↦ Real.exp (c.θ t))
        hexp_cont.continuousAt
    have hden : ν * r ^ 2 ≠ 0 := mul_ne_zero hν.ne' (pow_ne_zero 2 hr)
    have hexpr : ContinuousAt
        (fun t : ℝ ↦ -((Real.lambertW (Real.exp (c.θ t)) - c.θ t) ^ 2) / (ν * t ^ 2)) r := by
      refine (((hW_cont.sub hθ_cont.continuousAt).pow 2).neg).div ?_ hden
      fun_prop
    refine hexpr.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hr] with t ht
    exact boEffectivePotential_of_ne_zero ν c ht

/-- Continuity of the Born–Oppenheimer effective potential $\mathcal{E}(r)$ on $[0, \infty)$ for
$\nu > 0$. -/
theorem continuousOn_boEffectivePotential {ν : ℝ} (hν : 0 < ν) (c : ThreeBodyCutoff) :
    ContinuousOn (boEffectivePotential ν c) (Ici 0) :=
  (continuous_boEffectivePotential hν c).continuousOn

/-- Lower boundedness of the Born–Oppenheimer effective potential $\mathcal{E}(r)$ on
$[0, \infty)$ for $\nu > 0$. -/
theorem bddBelow_boEffectivePotential {ν : ℝ} (hν : 0 < ν) (c : ThreeBodyCutoff) :
    BddBelow (boEffectivePotential ν c '' Ici 0) := by
  obtain ⟨M₁, hM₁⟩ :=
    isCompact_Icc.bddBelow_image (continuous_boEffectivePotential hν c).continuousOn
  set M₂ : ℝ := -(Real.lambertW 1) ^ 2 / (ν * c.r₀ ^ 2)
  refine ⟨min M₁ M₂, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  rcases le_total r c.r₀ with hle | hge
  · exact (min_le_left M₁ M₂).trans (hM₁ ⟨r, ⟨hr, hle⟩, rfl⟩)
  · refine (min_le_right M₁ M₂).trans ?_
    rw [boEffectivePotential_eq_of_ge ν c hge]
    have hden : ν * c.r₀ ^ 2 ≤ ν * r ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [c.hr₀]) hge) hν.le
    have hden_pos : 0 < ν * c.r₀ ^ 2 := mul_pos hν (sq_pos_of_pos c.hr₀)
    have hinv : (ν * r ^ 2)⁻¹ ≤ (ν * c.r₀ ^ 2)⁻¹ := inv_anti₀ hden_pos hden
    have hnum_nonneg : 0 ≤ (Real.lambertW 1) ^ 2 := sq_nonneg _
    simp only [M₂, div_eq_mul_inv, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hinv hnum_nonneg)

private lemma contDiffOn_lambertW_nat (n : ℕ) :
    ContDiffOn ℝ n Real.lambertW (Ioi (-Real.exp (-1))) := by
  induction n with
  | zero =>
    exact contDiffOn_zero.mpr (Real.continuousOn_lambertW.mono Ioi_subset_Ici_self)
  | succ k hk =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨Real.differentiableOn_lambertW, fun htop ↦ False.elim (WithTop.coe_ne_top htop), ?_⟩
    have hdiv : ContDiffOn ℝ k
        (fun x : ℝ ↦ Real.exp (-Real.lambertW x) / (1 + Real.lambertW x))
        (Ioi (-Real.exp (-1))) :=
      (Real.contDiff_exp.comp_contDiffOn hk.neg).div (contDiffOn_const.add hk)
        fun x hx ↦ by linarith [Real.lambertW_neg_one_lt hx]
    exact hdiv.congr fun x hx ↦ Real.deriv_lambertW hx

/-- Twice continuous differentiability ($C^2$) of the Born–Oppenheimer effective potential
$\mathcal{E}$ on $\mathbb{R}$ for $\nu > 0$. -/
theorem contDiff_boEffectivePotential {ν : ℝ} (hν : 0 < ν) (c : ThreeBodyCutoff) :
    ContDiff ℝ 2 (boEffectivePotential ν c) := by
  let g : ℝ → ℝ := fun r ↦ Real.lambertW (Real.exp (c.θ r)) - c.θ r
  have hθ3 : ContDiff ℝ (3 : ℕ) c.θ := c.smooth.of_le (by simp)
  have hW3 := contDiffOn_lambertW_nat 3
  have hexp3 : ContDiff ℝ (3 : ℕ) (fun r : ℝ ↦ Real.exp (c.θ r)) := Real.contDiff_exp.comp hθ3
  have hg3 : ContDiff ℝ (3 : ℕ) g := by
    refine (hW3.comp_contDiff hexp3 fun r ↦ ?_).sub hθ3
    exact (neg_lt_zero.mpr (Real.exp_pos (-1))).trans (Real.exp_pos (c.θ r))
  have hg' : ContDiff ℝ (2 : ℕ∞) (deriv g) :=
    (hg3.of_le (by norm_num : ((2 : ℕ∞) + 1 : WithTop ℕ∞) ≤ (3 : ℕ))).deriv'
  have hg_diff : Differentiable ℝ g := hg3.differentiable (by norm_num)
  have hg'_cont : Continuous (deriv g) := hg'.continuous
  have hg0 : g 0 = 0 := by simp [g, c.at_zero]
  have hderiv_g0 : deriv g 0 = -deriv c.θ 0 / 2 :=
    (hasDerivAt_lambertW_exp_theta_sub_zero c).deriv
  have h_eq : ∀ r : ℝ,
      boEffectivePotential ν c r = -(∫ t in (0 : ℝ)..1, deriv g (t * r)) ^ 2 / ν := by
    intro r
    by_cases hr : r = 0
    · subst hr
      simp only [mul_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
        hderiv_g0, boEffectivePotential_zero]
      ring
    · have hint : ∫ t in (0 : ℝ)..1, deriv g (t * r) * r = g r := by
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦ g (s * r)) (deriv g (t * r) * r) t := by
          intro t _
          have hl : HasDerivAt (fun s : ℝ ↦ s * r) r t := by
            simpa using (hasDerivAt_id t).mul_const r
          exact (hg_diff (t * r)).hasDerivAt.comp t hl
        have hic : IntervalIntegrable (fun t : ℝ ↦ deriv g (t * r) * r) volume 0 1 :=
          ((hg'_cont.comp (continuous_id.mul continuous_const)).mul
            continuous_const).intervalIntegrable 0 1
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hic
        simpa [hg0] using hftc
      rw [intervalIntegral.integral_mul_const] at hint
      rw [boEffectivePotential_of_ne_zero ν c hr]
      set I : ℝ := ∫ t in (0 : ℝ)..1, deriv g (t * r)
      have hgr : g r = I * r := hint.symm
      change -(g r) ^ 2 / (ν * r ^ 2) = -I ^ 2 / ν
      rw [hgr]
      field_simp [hr]
  have hcomp : ContDiff ℝ (2 : ℕ∞) (fun p : ℝ × ℝ ↦ deriv g (p.2 * p.1)) :=
    hg'.comp (contDiff_snd.mul contDiff_fst)
  have hint_cd : ContDiff ℝ (2 : ℕ∞) (fun r : ℝ ↦ ∫ t in (0 : ℝ)..1, deriv g (t * r)) :=
    hcomp.parametric_intervalIntegral
  have hpot_cd : ContDiff ℝ (2 : ℕ∞)
      (fun r : ℝ ↦ -(∫ t in (0 : ℝ)..1, deriv g (t * r)) ^ 2 / ν) :=
    ((hint_cd.pow 2).neg).div_const ν
  have hpot_eq : boEffectivePotential ν c =
      fun r : ℝ ↦ -(∫ t in (0 : ℝ)..1, deriv g (t * r)) ^ 2 / ν :=
    funext h_eq
  rw [hpot_eq]
  exact hpot_cd

/-- Attainment of the global minimum of the Born–Oppenheimer effective potential $\mathcal{E}$ on
$[0, \infty)$ for $\nu > 0$. -/
theorem boEffectivePotential_attains_min {ν : ℝ} (hν : 0 < ν) (c : ThreeBodyCutoff) :
    ∃ r_min ∈ Ici (0 : ℝ),
      ∀ r ∈ Ici (0 : ℝ), boEffectivePotential ν c r_min ≤ boEffectivePotential ν c r := by
  obtain ⟨r_min, hr_min_Icc, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), left_mem_Icc.mpr c.hr₀.le⟩
      (continuous_boEffectivePotential hν c).continuousOn
  refine ⟨r_min, hr_min_Icc.1, fun r hr ↦ ?_⟩
  rcases le_total r c.r₀ with hle | hge
  · exact hmin ⟨hr, hle⟩
  · refine (hmin ⟨c.hr₀.le, le_rfl⟩).trans ?_
    rw [boEffectivePotential_eq_of_ge ν c le_rfl, boEffectivePotential_eq_of_ge ν c hge]
    have hden : ν * c.r₀ ^ 2 ≤ ν * r ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [c.hr₀]) hge) hν.le
    have hden_pos : 0 < ν * c.r₀ ^ 2 := mul_pos hν (sq_pos_of_pos c.hr₀)
    have hinv : (ν * r ^ 2)⁻¹ ≤ (ν * c.r₀ ^ 2)⁻¹ := inv_anti₀ hden_pos hden
    simp only [div_eq_mul_inv, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hinv (sq_nonneg _))

/-- Rigorous numerical enclosure $0.5671 < W_0(1) < 0.5672$ for the universal Lambert $W$
constant $W(1) \simeq 0.5671$. -/
theorem lambertW_one_bounds :
    (0.5671 : ℝ) < Real.lambertW 1 ∧ Real.lambertW 1 < 0.5672 := by
  have h1_ge : -Real.exp (-1) ≤ (1 : ℝ) :=
    (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans zero_le_one
  constructor
  · by_contra hle
    push Not at hle
    rw [Real.lambertW_le_iff h1_ge (by norm_num)] at hle
    have hexp_ub := Real.exp_bound' (x := (0.5671 : ℝ)) (by norm_num) (by norm_num)
      (n := 7) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp_ub
    norm_num at hexp_ub
    linarith
  · by_contra hle
    push Not at hle
    rw [Real.le_lambertW_iff h1_ge (by norm_num)] at hle
    have hexp_lb := Real.sum_le_exp_of_nonneg (x := (0.5672 : ℝ)) (by norm_num) 7
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp_lb
    norm_num at hexp_lb
    linarith

end Papers.arxiv_2601_20762

end
