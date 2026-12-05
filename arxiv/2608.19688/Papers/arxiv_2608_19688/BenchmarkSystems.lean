module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Brantner, Tomasz Tyranowski,
   "Learning Deterministic and Stochastic Forced Hamiltonian Systems", arXiv:2608.19688 (v1),
   https://arxiv.org/abs/2608.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_19688.StochasticMidpoint
public import Papers.arxiv_2608_19688.TimeDependentSystems

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Benchmark Forced Hamiltonian Systems: Pendulum, Time-Periodic Oscillator, and Kubo Oscillator

Analytical and geometric properties of the nonlinear, time-periodic, and stochastic benchmark
forced Hamiltonian systems studied in the numerical experiments:
1. Quadratically damped pendulum ($C^1$ aerodynamic drag $f(q, p) = -\nu |p| p$ failing $C^2$ at
   $p = 0$, energy dissipation $\frac{d}{dt} H = -\nu |p|^3 \le 0$, global forward existence and
   uniqueness, and compact-set momentum-cutoff realization in `LagrangeDAlembertMapSet 1 0`).
2. Time-dependent sinusoidally driven damped harmonic oscillator (closed-form underdamped
   solution, global ODE regularity, time-periodicity $F_{t + 2\pi/\Omega, t_0 + 2\pi/\Omega} =
   F_{t, t_0}$, and parametric Lagrange-d'Alembert membership).
3. Stochastic forced Kubo oscillator (combined midpoint generator factorization, time-changed
   closed-form solution, pathwise Stratonovich ODE identity, Wiener-increment step identity, and
   parametric Lagrange-d'Alembert membership on `kuboParamOpenSet`).

## Main declarations

- **Quadratically damped pendulum**: `quadPendulumHam`, `quadPendulumForce`,
  `contDiff_quadPendulumForce`, `not_contDiff_two_quadPendulumForce`,
  `hasDerivAt_quadPendulumHam_traj`, `exists_unique_quadPendulum_forward_traj`,
  `exists_quadPendulum_cutoff_lagrangeDAlembert`.
- **Time-dependent damped harmonic oscillator**: `timeDepDampedOscHam`,
  `timeDepDampedOscExactSol`, `timeDepDampedOsc_denom_pos`, `timeDepDampedOscExactSol_zero`,
  `hasDerivAt_timeDepDampedOscExactSol`, `isRegularForcedHamiltonianSystem_timeDepDampedOsc`,
  `lagrangeDAlembertFlow_timeDepDampedOsc_eq`,
  `lagrangeDAlembertFlow_timeDepDampedOsc_periodic`, `timeDepDampedOsc_paramFlow_mem_mapSet`.
- **Forced Kubo oscillator**: `kuboDriftHam`, `kuboNoiseHam`, `kuboDriftForce`, `kuboNoiseForce`,
  `combinedMidpoint_kubo_eq`, `kuboExactSol`, `kuboExactSol_zero`, `hasDerivAt_kuboExactSol`,
  `kuboExactSol_step_eq`, `kuboParamOpenSet`, `isOpen_kuboParamOpenSet`,
  `kuboParamOpenSet_nonempty`, `kuboParamFlow_mem_paramLagrangeDAlembertMapSet`.

## Source correspondence

From `main.tex` (`arXiv:2608.19688v1`), proven under standard
Lean axioms:
- Section 6.2: `quadPendulumHam`,
  `quadPendulumForce`, `contDiff_quadPendulumForce`, `not_contDiff_two_quadPendulumForce`,
  `hasDerivAt_quadPendulumHam_traj`, `exists_unique_quadPendulum_forward_traj`,
  `exists_quadPendulum_cutoff_lagrangeDAlembert`.
- Section 6.3:
  `timeDepDampedOscHam`, `timeDepDampedOscExactSol`, `hasDerivAt_timeDepDampedOscExactSol`,
  `isRegularForcedHamiltonianSystem_timeDepDampedOsc`,
  `lagrangeDAlembertFlow_timeDepDampedOsc_eq`,
  `lagrangeDAlembertFlow_timeDepDampedOsc_periodic`, `timeDepDampedOsc_paramFlow_mem_mapSet`.
- Section 6.4: `kuboDriftHam`,
  `kuboNoiseHam`, `kuboDriftForce`, `kuboNoiseForce`, `combinedMidpoint_kubo_eq`,
  `kuboExactSol`, `kuboExactSol_zero`, `hasDerivAt_kuboExactSol`, `kuboExactSol_step_eq`,
  `kuboParamOpenSet`, `isOpen_kuboParamOpenSet`, `kuboParamOpenSet_nonempty`,
  `kuboParamFlow_mem_paramLagrangeDAlembertMapSet`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped ContDiff InnerProductSpace Topology

namespace Papers.arxiv_2608_19688

/-! ### 1. One-Dimensional Coordinate Calculus Helpers -/

section Helpers1D

private def coord0CLM : ConfigSpace 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
    (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap

@[simp] private lemma coord0CLM_apply (u : ConfigSpace 1) : coord0CLM u = u 0 := by rfl

private lemma contDiff_coord0 {s : ℕ∞ω} : ContDiff ℝ s (fun u : ConfigSpace 1 ↦ u 0) :=
  coord0CLM.contDiff

private lemma continuous_coord0 : Continuous (fun u : ConfigSpace 1 ↦ u 0) :=
  coord0CLM.continuous

private lemma config1_ext {u v : ConfigSpace 1} (h : u 0 = v 0) : u = v := by
  ext i; rw [Fin.eq_zero i]; exact h

private lemma phase1_ext {z w : PhaseSpace 1} (h1 : z.1 0 = w.1 0) (h2 : z.2 0 = w.2 0) :
    z = w :=
  Prod.ext (config1_ext h1) (config1_ext h2)

private lemma hasDerivAt_sub_const_real (t c : ℝ) : HasDerivAt (fun τ : ℝ ↦ τ - c) 1 t :=
  ((hasDerivAt_id t).sub_const c).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_fst_coord0 {γ : ℝ → PhaseSpace 1} {w : PhaseSpace 1} {t : ℝ}
    (hγ : HasDerivAt γ w t) : HasDerivAt (fun τ ↦ (γ τ).1 0) (w.1 0) t :=
  ((coord0CLM.comp (ContinuousLinearMap.fst ℝ (ConfigSpace 1) (ConfigSpace 1))).hasFDerivAt
    |>.comp_hasDerivAt t hγ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_snd_coord0 {γ : ℝ → PhaseSpace 1} {w : PhaseSpace 1} {t : ℝ}
    (hγ : HasDerivAt γ w t) : HasDerivAt (fun τ ↦ (γ τ).2 0) (w.2 0) t :=
  ((coord0CLM.comp (ContinuousLinearMap.snd ℝ (ConfigSpace 1) (ConfigSpace 1))).hasFDerivAt
    |>.comp_hasDerivAt t hγ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivWithinAt_fst_coord0 {γ : ℝ → PhaseSpace 1} {w : PhaseSpace 1}
    {s : Set ℝ} {t : ℝ} (hγ : HasDerivWithinAt γ w s t) :
    HasDerivWithinAt (fun τ ↦ (γ τ).1 0) (w.1 0) s t := by
  have hd := (coord0CLM.comp (ContinuousLinearMap.fst ℝ (ConfigSpace 1)
    (ConfigSpace 1))).hasFDerivAt.comp_hasDerivWithinAt t hγ
  exact hd.congr (fun _ _ ↦ rfl) rfl

private lemma hasDerivWithinAt_snd_coord0 {γ : ℝ → PhaseSpace 1} {w : PhaseSpace 1}
    {s : Set ℝ} {t : ℝ} (hγ : HasDerivWithinAt γ w s t) :
    HasDerivWithinAt (fun τ ↦ (γ τ).2 0) (w.2 0) s t := by
  have hd := (coord0CLM.comp (ContinuousLinearMap.snd ℝ (ConfigSpace 1)
    (ConfigSpace 1))).hasFDerivAt.comp_hasDerivWithinAt t hγ
  exact hd.congr (fun _ _ ↦ rfl) rfl

private def scalarToConfig1CLM : ℝ →L[ℝ] ConfigSpace 1 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (scalarToConfig1 1)

@[simp] private lemma scalarToConfig1CLM_apply (s : ℝ) :
    scalarToConfig1CLM s = scalarToConfig1 s :=
  config1_ext (by simp [scalarToConfig1CLM])

private lemma hasDerivAt_scalarToConfig1 {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun τ ↦ scalarToConfig1 (f τ)) (scalarToConfig1 f') t := by
  have hd := scalarToConfig1CLM.hasFDerivAt.comp_hasDerivAt t hf
  rw [scalarToConfig1CLM_apply] at hd
  exact hd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ (scalarToConfig1CLM_apply (f τ)).symm)

private lemma norm_config1 (u : ConfigSpace 1) : ‖u‖ = |u 0| := by
  rw [← Real.sqrt_sq (norm_nonneg u), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
  simp [Real.sqrt_sq_eq_abs]

private lemma diffAt_half_coord0_sq (u : ConfigSpace 1) :
    DifferentiableAt ℝ (fun y : ConfigSpace 1 ↦ (1 / 2 : ℝ) * (y 0) ^ 2) u :=
  (contDiff_const.mul ((contDiff_coord0 (s := 1)).pow 2)).differentiable one_ne_zero u

private lemma gradVec_half_coord0_sq (u : ConfigSpace 1) :
    gradVec (fun y : ConfigSpace 1 ↦ (1 / 2 : ℝ) * (y 0) ^ 2) u = u := by
  have heq : (fun y : ConfigSpace 1 ↦ (1 / 2 : ℝ) * (y 0) ^ 2) =
      fun y : ConfigSpace 1 ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    funext y; simp [PiLp.norm_sq_eq_of_L2]
  rw [heq]; exact gradVec_half_norm_sq u

private lemma diffAt_dampedOscHam_snd (z : PhaseSpace 1) (t : ℝ) :
    DifferentiableAt ℝ (fun p ↦ dampedOscHam ((z.1, p), t)) z.2 :=
  ((contDiff_dampedOscHam (s := 1)).comp
    ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).differentiable one_ne_zero z.2

private lemma diffAt_dampedOscHam_fst (z : PhaseSpace 1) (t : ℝ) :
    DifferentiableAt ℝ (fun q ↦ dampedOscHam ((q, z.2), t)) z.1 :=
  ((contDiff_dampedOscHam (s := 1)).comp
    ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)).differentiable one_ne_zero z.1

end Helpers1D

/-! ### 2. Quadratically Damped Pendulum -/

section QuadraticallyDampedPendulum

/-- Pendulum Hamiltonian `H(q, p) = (1 / 2) p² + cos(q)` on `PhaseSpace 1`. -/
def quadPendulumHam (x : PhaseSpace 1 × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x.1.2 0) ^ 2 + Real.cos (x.1.1 0)

theorem quadPendulumHam_def (x : PhaseSpace 1 × ℝ) :
    quadPendulumHam x = (1 / 2 : ℝ) * (x.1.2 0) ^ 2 + Real.cos (x.1.1 0) := by rfl

@[simp, grind =] theorem quadPendulumHam_apply (z : PhaseSpace 1) (t : ℝ) :
    quadPendulumHam (z, t) = (1 / 2 : ℝ) * (z.2 0) ^ 2 + Real.cos (z.1 0) := by rfl

/-- Quadratic aerodynamic drag force `f(q, p) = -ν |p| p` on `PhaseSpace 1`. -/
def quadPendulumForce (ν : ℝ) (x : PhaseSpace 1 × ℝ) : ConfigSpace 1 :=
  scalarToConfig1 (-ν * |x.1.2 0| * x.1.2 0)

theorem quadPendulumForce_def (ν : ℝ) (x : PhaseSpace 1 × ℝ) :
    quadPendulumForce ν x = scalarToConfig1 (-ν * |x.1.2 0| * x.1.2 0) := by rfl

@[simp, grind =] theorem quadPendulumForce_apply (ν : ℝ) (z : PhaseSpace 1) (t : ℝ) :
    quadPendulumForce ν (z, t) = scalarToConfig1 (-ν * |z.2 0| * z.2 0) := by rfl

private lemma contDiff_quadPendulumHam {s : ℕ∞ω} : ContDiff ℝ s quadPendulumHam :=
  (contDiff_const.mul ((contDiff_coord0.comp (contDiff_snd.comp contDiff_fst)).pow 2)).add
    (Real.contDiff_cos.comp (contDiff_coord0.comp (contDiff_fst.comp contDiff_fst)))

private lemma hasDerivAt_abs_mul_self (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| * x) (2 * |s|) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hd : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)) (2 * |s|) s := by
      rw [abs_of_neg hs]; exact (hasDerivAt_pow 2 s).neg.congr_deriv (by ring)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs] with x hx; rw [abs_of_neg hx]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hsl : (fun t : ℝ ↦ t⁻¹ • (|(0 : ℝ) + t| * (0 + t) - |(0 : ℝ)| * 0)) = abs := by
      funext t
      by_cases ht : t = 0
      · simp [ht]
      · simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_eq_mul]; field_simp [ht]
    rw [hsl]
    have hlim : Filter.Tendsto (abs : ℝ → ℝ) (𝓝 (0 : ℝ)) (𝓝 (2 * |(0 : ℝ)|)) := by
      simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto
    exact hlim.mono_left nhdsWithin_le_nhds
  · have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * |s|) s := by
      rw [abs_of_pos hs]; exact (hasDerivAt_pow 2 s).congr_deriv (by ring)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with x hx; rw [abs_of_pos hx]; ring

private lemma contDiff_one_abs_mul_self : ContDiff ℝ 1 (fun x : ℝ ↦ |x| * x) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun s ↦ (hasDerivAt_abs_mul_self s).differentiableAt, ?_⟩
  have hf : fderiv ℝ (fun x : ℝ ↦ |x| * x) =
      fun s ↦ (2 * |s|) • ContinuousLinearMap.id ℝ ℝ := by
    funext s; rw [(hasDerivAt_abs_mul_self s).hasFDerivAt.fderiv]; ext; simp [mul_comm]
  rw [hf]; exact (continuous_const.mul continuous_abs).smul continuous_const

/-- The quadratic damping force `quadPendulumForce ν` is $C^1$ smooth on `PhaseSpace 1 × ℝ`. -/
theorem contDiff_quadPendulumForce (ν : ℝ) : ContDiff ℝ 1 (quadPendulumForce ν) := by
  have heq : quadPendulumForce ν = fun x : PhaseSpace 1 × ℝ ↦
      scalarToConfig1 (-ν * ((fun s : ℝ ↦ |s| * s) (x.1.2 0))) := by
    funext x; simp [quadPendulumForce_def, mul_assoc]
  rw [heq]
  exact contDiff_scalarToConfig1.comp (contDiff_const.mul
    (contDiff_one_abs_mul_self.comp (contDiff_coord0.comp (contDiff_snd.comp contDiff_fst))))

private lemma not_differentiableAt_abs_zero : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  intro habs
  have hid_pos : HasDerivAt (fun x : ℝ ↦ x) 1 0 := hasDerivAt_id 0
  have hid_neg : HasDerivAt (fun x : ℝ ↦ -x) (-1) 0 :=
    (hasDerivAt_neg' (x := (0 : ℝ))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hd_pos : HasDerivWithinAt (abs : ℝ → ℝ) 1 (Set.Ici 0) 0 :=
    hid_pos.hasDerivWithinAt.congr (fun _ hx ↦ abs_of_nonneg hx) (by simp)
  have hd_neg : HasDerivWithinAt (abs : ℝ → ℝ) (-1) (Set.Iic 0) 0 :=
    hid_neg.hasDerivWithinAt.congr (fun _ hx ↦ abs_of_nonpos hx) (by simp)
  have h1 := hd_pos.derivWithin (uniqueDiffOn_Ici 0 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0))
  have h1' := (habs.hasDerivAt.hasDerivWithinAt (s := Set.Ici 0)).derivWithin
    (uniqueDiffOn_Ici 0 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0))
  have h2 := hd_neg.derivWithin (uniqueDiffOn_Iic 0 0 (le_rfl : (0 : ℝ) ∈ Set.Iic 0))
  have h2' := (habs.hasDerivAt.hasDerivWithinAt (s := Set.Iic 0)).derivWithin
    (uniqueDiffOn_Iic 0 0 (le_rfl : (0 : ℝ) ∈ Set.Iic 0))
  linarith

/-- For `ν ≠ 0`, `quadPendulumForce ν` is not $C^2$ smooth because `p ↦ |p| p` fails to be
twice differentiable at `p = 0`. -/
theorem not_contDiff_two_quadPendulumForce {ν : ℝ} (hν : ν ≠ 0) :
    ¬ ContDiff ℝ 2 (quadPendulumForce ν) := by
  intro hc
  let inj : ℝ → PhaseSpace 1 × ℝ := fun s ↦ (((0 : ConfigSpace 1), scalarToConfig1 s), (0 : ℝ))
  let proj : ConfigSpace 1 → ℝ := fun u ↦ (-(1 / ν)) * u 0
  have hinj : ContDiff ℝ 2 inj :=
    (contDiff_const.prodMk contDiff_scalarToConfig1).prodMk contDiff_const
  have hproj : ContDiff ℝ 2 proj := contDiff_const.mul contDiff_coord0
  have hg_eq : (fun s : ℝ ↦ |s| * s) = proj ∘ quadPendulumForce ν ∘ inj := by
    funext s; simp only [Function.comp_apply, proj, inj, quadPendulumForce_apply,
      scalarToConfig1_apply_zero]; field_simp [hν]
  have hg : ContDiff ℝ 2 (fun s : ℝ ↦ |s| * s) := hg_eq ▸ hproj.comp (hc.comp hinj)
  have hdf : Differentiable ℝ (fderiv ℝ (fun s : ℝ ↦ |s| * s)) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have heval : ContDiff ℝ 2 (fun L : ℝ →L[ℝ] ℝ ↦ (1 / 2 : ℝ) * L 1) :=
    contDiff_const.mul (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff
  have habs_diff : DifferentiableAt ℝ
      ((fun L : ℝ →L[ℝ] ℝ ↦ (1 / 2 : ℝ) * L 1) ∘ fderiv ℝ (fun s : ℝ ↦ |s| * s)) 0 :=
    (heval.differentiable (by norm_num) _).comp 0 (hdf 0)
  have heq_abs : ((fun L : ℝ →L[ℝ] ℝ ↦ (1 / 2 : ℝ) * L 1) ∘
      fderiv ℝ (fun s : ℝ ↦ |s| * s)) = abs := by
    funext s
    rw [Function.comp_apply, (hasDerivAt_abs_mul_self s).hasFDerivAt.fderiv]
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  rw [heq_abs] at habs_diff
  exact not_differentiableAt_abs_zero habs_diff

private lemma gradVec_cos_coord0 (q : ConfigSpace 1) :
    gradVec (fun y : ConfigSpace 1 ↦ Real.cos (y 0)) q = scalarToConfig1 (-Real.sin (q 0)) := by
  have hfd : HasFDerivAt (fun y : ConfigSpace 1 ↦ Real.cos (y 0))
      (-Real.sin (q 0) • coord0CLM) q := coord0CLM.hasFDerivAt (x := q) |>.cos
  apply ext_inner_right ℝ; intro v
  rw [inner_gradVec_left, hfd.fderiv, PiLp.inner_apply]; simp [mul_comm]

private lemma fiberDeriv_quadPendulumHam (t : ℝ) (z : PhaseSpace 1) :
    fiberDeriv quadPendulumHam t z = z := by
  refine Prod.ext rfl ?_
  simp only [fiberDeriv_snd, quadPendulumHam_apply]
  rw [gradVec_add (diffAt_half_coord0_sq z.2) (differentiableAt_const _),
    gradVec_half_coord0_sq, gradVec_const, add_zero]

private lemma vecField_quadPendulum_gen (g : PhaseSpace 1 × ℝ → ConfigSpace 1)
    (z : PhaseSpace 1) (t : ℝ) :
    forcedHamiltonianVecField quadPendulumHam g z t =
      (scalarToConfig1 (z.2 0), scalarToConfig1 (Real.sin (z.1 0) + g (z, t) 0)) := by
  refine Prod.ext ?_ ?_
  · simp only [forcedHamiltonianVecField_fst, quadPendulumHam_apply]
    rw [gradVec_add (diffAt_half_coord0_sq z.2) (differentiableAt_const _),
      gradVec_half_coord0_sq, gradVec_const, add_zero, scalarToConfig1_coord]
  · simp only [forcedHamiltonianVecField_snd, quadPendulumHam_apply]
    have hcos : DifferentiableAt ℝ (fun y : ConfigSpace 1 ↦ Real.cos (y 0)) z.1 :=
      coord0CLM.differentiableAt.cos
    rw [gradVec_add (differentiableAt_const _) hcos, gradVec_const, gradVec_cos_coord0, zero_add]
    exact config1_ext (by simp)

/-- Energy dissipation law `d/dt H(q(t), p(t)) = -ν |p(t)|³` along trajectories of the
quadratically damped pendulum, which is nonpositive for `0 ≤ ν`. -/
theorem hasDerivAt_quadPendulumHam_traj {ν : ℝ} {γ : ℝ → PhaseSpace 1} {t : ℝ}
    (hγ : HasDerivAt γ (forcedHamiltonianVecField quadPendulumHam
      (quadPendulumForce ν) (γ t) t) t) :
    HasDerivAt (fun τ ↦ quadPendulumHam (γ τ, τ)) (-ν * |(γ t).2 0| ^ 3) t := by
  rw [vecField_quadPendulum_gen] at hγ
  have hq : HasDerivAt (fun τ ↦ (γ τ).1 0) ((γ t).2 0) t := by
    simpa using hasDerivAt_fst_coord0 hγ
  have hp : HasDerivAt (fun τ ↦ (γ τ).2 0)
      (Real.sin ((γ t).1 0) + quadPendulumForce ν (γ t, t) 0) t := by
    simpa using hasDerivAt_snd_coord0 hγ
  have h1 := ((hp.pow 2).const_mul (1 / 2 : ℝ)).add hq.cos
  have hpow : |(γ t).2 0| * ((γ t).2 0) ^ 2 = |(γ t).2 0| ^ 3 := by rw [pow_succ' _ 2, sq_abs]
  refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [quadPendulumForce_apply, scalarToConfig1_apply_zero]
  linear_combination -ν * hpow

private lemma noninc_of_hasDerivWithinAt_nonpos {T : ℝ} {h d : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc 0 T))
    (hder : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt h (d τ) (Set.Icc 0 T) τ)
    (hd_le : ∀ τ ∈ Set.Icc 0 T, d τ ≤ 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    h t ≤ h 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · exact le_rfl
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope h d hpos
      (hcont.mono (Set.Icc_subset_Icc le_rfl ht.2)) fun τ hτ ↦
        (hder τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩).hasDerivAt
          (Icc_mem_nhds hτ.1 (lt_of_lt_of_le hτ.2 ht.2))
    have hdc : d c ≤ 0 := hd_le c ⟨hc_mem.1.le, hc_mem.2.le.trans ht.2⟩
    rw [eq_div_iff (sub_ne_zero.mpr hpos.ne')] at hc_eq
    linarith [mul_nonpos_of_nonpos_of_nonneg hdc (by linarith : 0 ≤ t - 0)]

private lemma quadPendulum_apriori_momentum_bound {ν T : ℝ} (hν : 0 ≤ ν)
    {ψ : ℝ → ℝ} (hψ : ∀ s : ℝ, 0 ≤ ψ s) {γ : ℝ → PhaseSpace 1}
    (hγ_cont : ContinuousOn γ (Set.Icc 0 T))
    (hγ_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ
      (forcedHamiltonianVecField quadPendulumHam
        (fun x ↦ scalarToConfig1 (-ψ (x.1.2 0) * ν * |x.1.2 0| * x.1.2 0)) (γ t) t)
      (Set.Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |(γ t).2 0| ≤ Real.sqrt (((γ 0).2 0) ^ 2 + 4) := by
  have hH_cont : ContinuousOn (fun τ ↦ quadPendulumHam (γ τ, τ)) (Set.Icc 0 T) :=
    (contDiff_quadPendulumHam (s := ∞)).continuous.comp_continuousOn
      (hγ_cont.prodMk continuousOn_id)
  have hH_der : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt (fun s ↦ quadPendulumHam (γ s, s))
      (-ψ ((γ τ).2 0) * ν * |(γ τ).2 0| ^ 3) (Set.Icc 0 T) τ := fun τ hτ ↦ by
    have hd := hγ_deriv τ hτ
    rw [vecField_quadPendulum_gen] at hd
    have hq : HasDerivWithinAt (fun s ↦ (γ s).1 0) ((γ τ).2 0) (Set.Icc 0 T) τ := by
      simpa using hasDerivWithinAt_fst_coord0 hd
    have hp : HasDerivWithinAt (fun s ↦ (γ s).2 0)
        (Real.sin ((γ τ).1 0) + (-ψ ((γ τ).2 0) * ν * |(γ τ).2 0| * (γ τ).2 0))
        (Set.Icc 0 T) τ := by
      simpa using hasDerivWithinAt_snd_coord0 hd
    have h1 := ((hp.pow 2).const_mul (1 / 2 : ℝ)).add hq.cos
    have hpow : |(γ τ).2 0| * ((γ τ).2 0) ^ 2 = |(γ τ).2 0| ^ 3 := by rw [pow_succ' _ 2, sq_abs]
    refine (h1.congr (fun _ _ ↦ rfl) rfl).congr_deriv ?_
    linear_combination -(ψ ((γ τ).2 0) * ν) * hpow
  have hle : quadPendulumHam (γ t, t) ≤ quadPendulumHam (γ 0, 0) :=
    noninc_of_hasDerivWithinAt_nonpos hH_cont hH_der
      (fun τ _ ↦ by
        have hnn := mul_nonneg (mul_nonneg (hψ ((γ τ).2 0)) hν)
          (pow_nonneg (abs_nonneg ((γ τ).2 0)) 3)
        linarith) ht
  simp only [quadPendulumHam_apply] at hle
  have hsq : ((γ t).2 0) ^ 2 ≤ ((γ 0).2 0) ^ 2 + 4 := by
    linarith [Real.neg_one_le_cos ((γ t).1 0), Real.cos_le_one ((γ 0).1 0)]
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq

private lemma exists_momentumCutoff (P : ℝ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ ∧ (∀ s : ℝ, 0 ≤ ψ s) ∧
      (∀ s : ℝ, |s| ≤ max P 1 → ψ s = 1) ∧ (∀ s : ℝ, max P 1 + 1 ≤ |s| → ψ s = 0) := by
  let b : ContDiffBump (0 : ℝ) :=
    ⟨max P 1, max P 1 + 1, lt_of_lt_of_le zero_lt_one (le_max_right P 1), by linarith⟩
  refine ⟨fun s ↦ b s, b.contDiff, fun _ ↦ b.nonneg, fun s hs ↦ b.one_of_mem_closedBall ?_,
    fun s hs ↦ b.zero_of_le_dist ?_⟩
  · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hs
  · rw [Real.dist_eq, sub_zero]; exact hs

private def quadPendulumCutoffForce (ν : ℝ) (ψ : ℝ → ℝ) (x : PhaseSpace 1 × ℝ) : ConfigSpace 1 :=
  scalarToConfig1 (-ψ (x.1.2 0) * ν * |x.1.2 0| * x.1.2 0)

private lemma lipschitz_cutoff_drag (ν : ℝ) {ψ : ℝ → ℝ} (hψ_c1 : ContDiff ℝ 1 ψ) {R_out : ℝ}
    (hψ_zero : ∀ s : ℝ, R_out ≤ |s| → ψ s = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s₁ s₂ : ℝ,
      |(-ψ s₁ * ν * (|s₁| * s₁)) - (-ψ s₂ * ν * (|s₂| * s₂))| ≤ M * |s₁ - s₂| := by
  let φ : ℝ → ℝ := fun s ↦ -ψ s * ν * (|s| * s)
  have hφ_c1 : ContDiff ℝ 1 φ := (hψ_c1.neg.mul contDiff_const).mul contDiff_one_abs_mul_self
  let B : ℝ := max R_out 0 + 1
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    (hφ_c1.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max C 0, le_max_right C 0, fun s₁ s₂ ↦ ?_⟩
  have hbnd : ∀ s : ℝ, ‖fderiv ℝ φ s‖ ≤ max C 0 := fun s ↦ by
    by_cases hs : |s| ≤ B
    · exact (hC s (abs_le.mp hs)).trans (le_max_left _ _)
    · push Not at hs
      have hzero : φ =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
          (lt_of_le_of_lt (le_max_left R_out 0) (by dsimp [B] at hs; linarith))] with x hx
        dsimp only [φ]; rw [hψ_zero x hx.le]; ring
      rw [hzero.fderiv_eq, (hasFDerivAt_const (0 : ℝ) s).fderiv, norm_zero]
      exact le_max_right _ _
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ hφ_c1.differentiable one_ne_zero x) (fun x _ ↦ hbnd x)
    (Set.mem_univ s₂) (Set.mem_univ s₁)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  exact hmv

private lemma contDiff_quadPendulumCutoffForce (ν : ℝ) {ψ : ℝ → ℝ} (hψ_c1 : ContDiff ℝ 1 ψ) :
    ContDiff ℝ 1 (quadPendulumCutoffForce ν ψ) := by
  have hφ_c1 : ContDiff ℝ 1 (fun s : ℝ ↦ -ψ s * ν * (|s| * s)) :=
    (hψ_c1.neg.mul contDiff_const).mul contDiff_one_abs_mul_self
  have heq : quadPendulumCutoffForce ν ψ =
      fun x : PhaseSpace 1 × ℝ ↦ scalarToConfig1 (-ψ (x.1.2 0) * ν * (|x.1.2 0| * x.1.2 0)) :=
    funext fun _ ↦ congrArg scalarToConfig1 (mul_assoc _ _ _)
  rw [heq]
  exact contDiff_scalarToConfig1.comp
    (hφ_c1.comp (contDiff_coord0.comp (contDiff_snd.comp contDiff_fst)))

private lemma lip_quadPendulumCutoffVecField (ν : ℝ) {ψ : ℝ → ℝ} (hψ_c1 : ContDiff ℝ 1 ψ)
    {R_out : ℝ} (hψ_zero : ∀ s : ℝ, R_out ≤ |s| → ψ s = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ, ∀ y z : PhaseSpace 1,
      ‖forcedHamiltonianVecField quadPendulumHam (quadPendulumCutoffForce ν ψ) y τ -
        forcedHamiltonianVecField quadPendulumHam (quadPendulumCutoffForce ν ψ) z τ‖ ≤
        (M + 2) * ‖y - z‖ := by
  obtain ⟨M, hM0, hφ_lip⟩ := lipschitz_cutoff_drag ν hψ_c1 hψ_zero
  refine ⟨M, hM0, fun τ y z ↦ ?_⟩
  have hq_le : |y.1 0 - z.1 0| ≤ ‖y - z‖ :=
    (norm_config1 (y.1 - z.1)).symm.trans_le (norm_fst_le (y - z))
  have hp_le : |y.2 0 - z.2 0| ≤ ‖y - z‖ :=
    (norm_config1 (y.2 - z.2)).symm.trans_le (norm_snd_le (y - z))
  have hfst :
      ‖(forcedHamiltonianVecField quadPendulumHam (quadPendulumCutoffForce ν ψ) y τ -
        forcedHamiltonianVecField quadPendulumHam (quadPendulumCutoffForce ν ψ) z τ).1‖ ≤
        (M + 2) * ‖y - z‖ := by
    have heq :
        (forcedHamiltonianVecField quadPendulumHam (quadPendulumCutoffForce ν ψ) y τ -
          forcedHamiltonianVecField quadPendulumHam (quadPendulumCutoffForce ν ψ) z τ).1 =
          scalarToConfig1 (y.2 0 - z.2 0) := by
      simp [vecField_quadPendulum_gen, scalarToConfig1_sub]
    rw [heq, norm_config1, scalarToConfig1_apply_zero]
    exact hp_le.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
  have hsnd :
      ‖(forcedHamiltonianVecField quadPendulumHam (quadPendulumCutoffForce ν ψ) y τ -
        forcedHamiltonianVecField quadPendulumHam (quadPendulumCutoffForce ν ψ) z τ).2‖ ≤
        (M + 2) * ‖y - z‖ := by
    let φ : ℝ → ℝ := fun s ↦ -ψ s * ν * (|s| * s)
    have heq :
        (forcedHamiltonianVecField quadPendulumHam (quadPendulumCutoffForce ν ψ) y τ -
          forcedHamiltonianVecField quadPendulumHam (quadPendulumCutoffForce ν ψ) z τ).2 =
          scalarToConfig1 ((Real.sin (y.1 0) - Real.sin (z.1 0)) + (φ (y.2 0) - φ (z.2 0))) := by
      refine config1_ext ?_
      simp only [vecField_quadPendulum_gen, Prod.snd_sub, PiLp.sub_apply,
        scalarToConfig1_apply_zero, quadPendulumCutoffForce, φ]
      ring
    rw [heq, norm_config1, scalarToConfig1_apply_zero]
    have hsin := Real.abs_sin_sub_sin_le (y.1 0) (z.1 0)
    have htri := abs_add_le (Real.sin (y.1 0) - Real.sin (z.1 0)) (φ (y.2 0) - φ (z.2 0))
    calc |(Real.sin (y.1 0) - Real.sin (z.1 0)) + (φ (y.2 0) - φ (z.2 0))|
        ≤ |Real.sin (y.1 0) - Real.sin (z.1 0)| + |φ (y.2 0) - φ (z.2 0)| := htri
      _ ≤ |y.1 0 - z.1 0| + M * |y.2 0 - z.2 0| := add_le_add hsin (hφ_lip (y.2 0) (z.2 0))
      _ ≤ ‖y - z‖ + M * ‖y - z‖ := add_le_add hq_le (mul_le_mul_of_nonneg_left hp_le hM0)
      _ = (M + 1) * ‖y - z‖ := by ring
      _ ≤ (M + 2) * ‖y - z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  exact max_le hfst hsnd

private lemma isRegularForcedHamiltonianSystem_quadPendulumCutoff (ν : ℝ) {ψ : ℝ → ℝ}
    (hψ_c1 : ContDiff ℝ 1 ψ) {R_out : ℝ} (hψ_zero : ∀ s : ℝ, R_out ≤ |s| → ψ s = 0)
    {T : ℝ} (hT : 0 < T) :
    IsRegularForcedHamiltonianSystem 0 T quadPendulumHam (quadPendulumCutoffForce ν ψ) := by
  obtain ⟨M, _, hLip⟩ := lip_quadPendulumCutoffVecField ν hψ_c1 hψ_zero
  have hf_c1 : ContDiff ℝ 1 (quadPendulumCutoffForce ν ψ) :=
    contDiff_quadPendulumCutoffForce ν hψ_c1
  refine ⟨hT, contDiff_quadPendulumHam.contDiffOn, hf_c1.contDiffOn,
    fun t _ ↦ by
      rw [show fiberDeriv quadPendulumHam t = id from funext (fiberDeriv_quadPendulumHam t)]
      exact IsCrDiffeomorph.id 1,
    fun z₀ t₀ ht₀ ↦ ?_⟩
  let F_aut : ℝ → PhaseSpace 1 → PhaseSpace 1 := fun τ z ↦
    forcedHamiltonianVecField quadPendulumHam (quadPendulumCutoffForce ν ψ) z τ
  have hF_cont0 : ContinuousOn
      (fun x : PhaseSpace 1 × ℝ ↦
        forcedHamiltonianVecField quadPendulumHam (quadPendulumCutoffForce ν ψ) x.1 x.2)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    (contDiffOn_forcedHamiltonianVecField (r := 0) hT
      (contDiff_quadPendulumHam (s := 2)).contDiffOn hf_c1.contDiffOn).continuousOn
  have hF_cont : ContinuousOn (Function.uncurry F_aut) (Set.Icc 0 T ×ˢ Set.univ) := by
    rw [show Function.uncurry F_aut =
      (fun x : PhaseSpace 1 × ℝ ↦
        forcedHamiltonianVecField quadPendulumHam (quadPendulumCutoffForce ν ψ) x.1 x.2) ∘
        Prod.swap from rfl]
    exact hF_cont0.comp continuous_swap.continuousOn fun _ hp ↦ ⟨trivial, hp.1⟩
  exact ⟨ODE.nonautFlow F_aut 0 T t₀ z₀,
    ODE.continuousOn_nonautFlow ht₀ hF_cont (fun τ _ y z ↦ hLip τ y z) z₀,
    ODE.nonautFlow_init F_aut ht₀ z₀,
    fun t ht ↦ ODE.hasDerivWithinAt_nonautFlow ht₀ hF_cont (fun τ _ y z ↦ hLip τ y z) z₀ ht⟩

/-- Global forward existence and uniqueness on `[0, T]` for the quadratically damped pendulum
from every initial phase-space state `z₀` when `0 ≤ ν` and `0 < T`. -/
theorem exists_unique_quadPendulum_forward_traj {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    (z₀ : PhaseSpace 1) :
    ∃ γ : ℝ → PhaseSpace 1,
      ContinuousOn γ (Set.Icc 0 T) ∧ γ 0 = z₀ ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ
        (forcedHamiltonianVecField quadPendulumHam (quadPendulumForce ν) (γ t) t)
        (Set.Icc 0 T) t) ∧
      ∀ η : ℝ → PhaseSpace 1, ContinuousOn η (Set.Icc 0 T) → η 0 = z₀ →
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt η
          (forcedHamiltonianVecField quadPendulumHam (quadPendulumForce ν) (η t) t)
          (Set.Icc 0 T) t) →
        Set.EqOn η γ (Set.Icc 0 T) := by
  let P : ℝ := Real.sqrt ((z₀.2 0) ^ 2 + 4) + 1
  obtain ⟨ψ, hψ_c1, hψ_nonneg, hψ_one, hψ_zero⟩ := exists_momentumCutoff P
  have hsys := isRegularForcedHamiltonianSystem_quadPendulumCutoff ν hψ_c1 hψ_zero hT
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hT.le
  let γ : ℝ → PhaseSpace 1 := fun t ↦
    lagrangeDAlembertFlow T quadPendulumHam (quadPendulumCutoffForce ν ψ) t 0 z₀
  have hγ_cont : ContinuousOn γ (Set.Icc 0 T) :=
    continuousOn_odeTimeFlow hsys.isRegularGlobalOde h0 z₀
  have hγ_init : γ 0 = z₀ := lagrangeDAlembertFlow_self _ _ _ h0 z₀
  have hγ_cut : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ
      (forcedHamiltonianVecField quadPendulumHam (quadPendulumCutoffForce ν ψ) (γ t) t)
      (Set.Icc 0 T) t := fun t ht ↦ hasDerivWithinAt_lagrangeDAlembertFlow hsys h0 z₀ ht
  have hbump_one : ∀ s : ℝ, |s| ≤ Real.sqrt ((z₀.2 0) ^ 2 + 4) → ψ s = 1 :=
    fun s hs ↦ hψ_one s ((hs.trans (by dsimp [P]; linarith)).trans (le_max_left P 1))
  have hγ_exact : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ
      (forcedHamiltonianVecField quadPendulumHam (quadPendulumForce ν) (γ t) t)
      (Set.Icc 0 T) t := fun t ht ↦ by
    have hbnd := quadPendulum_apriori_momentum_bound hν hψ_nonneg hγ_cont hγ_cut ht
    rw [hγ_init] at hbnd
    have hfeq : quadPendulumCutoffForce ν ψ (γ t, t) 0 = quadPendulumForce ν (γ t, t) 0 := by
      simp only [quadPendulumCutoffForce, quadPendulumForce_apply, scalarToConfig1_apply_zero,
        hbump_one _ hbnd, neg_one_mul]
    exact (hγ_cut t ht).congr_deriv (by
      rw [vecField_quadPendulum_gen, vecField_quadPendulum_gen, hfeq])
  refine ⟨γ, hγ_cont, hγ_init, hγ_exact, fun η hη_cont hη_init hη_deriv t ht ↦ ?_⟩
  have hη_cut : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt η
      (forcedHamiltonianVecField quadPendulumHam (quadPendulumCutoffForce ν ψ) (η s) s)
      (Set.Icc 0 T) s := fun s hs ↦ by
    have hη_one : ∀ u ∈ Set.Icc 0 T, HasDerivWithinAt η
        (forcedHamiltonianVecField quadPendulumHam
          (fun x ↦ scalarToConfig1 (-(1 : ℝ) * ν * |x.1.2 0| * x.1.2 0)) (η u) u)
        (Set.Icc 0 T) u := fun u hu ↦ (hη_deriv u hu).congr_deriv (by
      rw [vecField_quadPendulum_gen, vecField_quadPendulum_gen]; simp)
    have hbnd := quadPendulum_apriori_momentum_bound hν (ψ := fun _ ↦ 1) (fun _ ↦ zero_le_one)
      hη_cont hη_one hs
    rw [hη_init] at hbnd
    have hfeq : quadPendulumCutoffForce ν ψ (η s, s) 0 = quadPendulumForce ν (η s, s) 0 := by
      simp only [quadPendulumCutoffForce, quadPendulumForce_apply, scalarToConfig1_apply_zero,
        hbump_one _ hbnd, neg_one_mul]
    exact (hη_deriv s hs).congr_deriv (by
      rw [vecField_quadPendulum_gen, vecField_quadPendulum_gen, hfeq])
  exact (lagrangeDAlembertFlow_eq_of_traj hsys h0 hη_cont hη_init hη_cut t ht).symm

/-- For every compact set `K ⊆ PhaseSpace 1`, `0 ≤ ν`, and `0 < T`, truncating the quadratic
damping outside the forward momentum tube of `K` yields a globally regular $C^1$-forced system in
`LagrangeDAlembertMapSet 1 0` whose flow agrees identically on `K × [0, T]` with the exact
quadratically damped pendulum forward trajectories. -/
theorem exists_quadPendulum_cutoff_lagrangeDAlembert {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    {K : Set (PhaseSpace 1)} (hK : IsCompact K) :
    ∃ f_K : PhaseSpace 1 × ℝ → ConfigSpace 1,
      IsRegularForcedHamiltonianSystem 0 T quadPendulumHam f_K ∧
      lagrangeDAlembertFlow T quadPendulumHam f_K T 0 ∈ LagrangeDAlembertMapSet 1 0 ∧
      (∀ z₀ ∈ K, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun τ ↦ lagrangeDAlembertFlow T quadPendulumHam f_K τ 0 z₀)
          (forcedHamiltonianVecField quadPendulumHam (quadPendulumForce ν)
            (lagrangeDAlembertFlow T quadPendulumHam f_K t 0 z₀) t) (Set.Icc 0 T) t) ∧
      ∀ z₀ ∈ K, ∀ γ : ℝ → PhaseSpace 1, ContinuousOn γ (Set.Icc 0 T) → γ 0 = z₀ →
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ
          (forcedHamiltonianVecField quadPendulumHam (quadPendulumForce ν) (γ t) t)
          (Set.Icc 0 T) t) →
        ∀ t ∈ Set.Icc 0 T, lagrangeDAlembertFlow T quadPendulumHam f_K t 0 z₀ = γ t := by
  obtain ⟨R, hR_pos, hR_bound⟩ := hK.isBounded.exists_pos_norm_le
  let P : ℝ := Real.sqrt (R ^ 2 + 4) + 1
  obtain ⟨ψ, hψ_c1, hψ_nonneg, hψ_one, hψ_zero⟩ := exists_momentumCutoff P
  have hsys := isRegularForcedHamiltonianSystem_quadPendulumCutoff ν hψ_c1 hψ_zero hT
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hT.le
  have hp_le_R : ∀ z₀ ∈ K, |z₀.2 0| ≤ R := fun z₀ hz₀ ↦
    ((norm_config1 z₀.2).symm.trans_le (norm_snd_le z₀)).trans (hR_bound z₀ hz₀)
  have hbump_K : ∀ z₀ ∈ K, ∀ s : ℝ, |s| ≤ Real.sqrt ((z₀.2 0) ^ 2 + 4) → ψ s = 1 :=
    fun z₀ hz₀ s hs ↦ by
      have h1 : |z₀.2 0| ^ 2 ≤ R ^ 2 :=
        sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hR_pos]; exact hp_le_R z₀ hz₀)
      have hsq : (z₀.2 0) ^ 2 ≤ R ^ 2 := by simpa [sq_abs] using h1
      have hsqrt : Real.sqrt ((z₀.2 0) ^ 2 + 4) ≤ Real.sqrt (R ^ 2 + 4) :=
        Real.sqrt_le_sqrt (by linarith)
      exact hψ_one s ((hs.trans (by dsimp [P]; linarith)).trans (le_max_left P 1))
  have hexact : ∀ z₀ ∈ K, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt
        (fun τ ↦ lagrangeDAlembertFlow T quadPendulumHam (quadPendulumCutoffForce ν ψ) τ 0 z₀)
        (forcedHamiltonianVecField quadPendulumHam (quadPendulumForce ν)
          (lagrangeDAlembertFlow T quadPendulumHam (quadPendulumCutoffForce ν ψ) t 0 z₀) t)
        (Set.Icc 0 T) t := fun z₀ hz₀ t ht ↦ by
    let γ_K := fun τ ↦
      lagrangeDAlembertFlow T quadPendulumHam (quadPendulumCutoffForce ν ψ) τ 0 z₀
    have hcont : ContinuousOn γ_K (Set.Icc 0 T) :=
      continuousOn_odeTimeFlow hsys.isRegularGlobalOde h0 z₀
    have hinit : γ_K 0 = z₀ := lagrangeDAlembertFlow_self _ _ _ h0 z₀
    have hcut : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt γ_K
        (forcedHamiltonianVecField quadPendulumHam (quadPendulumCutoffForce ν ψ) (γ_K s) s)
        (Set.Icc 0 T) s := fun s hs ↦ hasDerivWithinAt_lagrangeDAlembertFlow hsys h0 z₀ hs
    have hbnd := quadPendulum_apriori_momentum_bound hν hψ_nonneg hcont hcut ht
    rw [hinit] at hbnd
    have hfeq : quadPendulumCutoffForce ν ψ (γ_K t, t) 0 = quadPendulumForce ν (γ_K t, t) 0 := by
      simp only [quadPendulumCutoffForce, quadPendulumForce_apply, scalarToConfig1_apply_zero,
        hbump_K z₀ hz₀ _ hbnd, neg_one_mul]
    exact (hcut t ht).congr_deriv (by
      rw [vecField_quadPendulum_gen, vecField_quadPendulum_gen, hfeq])
  refine ⟨quadPendulumCutoffForce ν ψ, hsys, lagrangeDAlembertFlow_mem_mapSet hsys, hexact,
    fun z₀ hz₀ γ hγ_cont hγ_init hγ_deriv t ht ↦ ?_⟩
  obtain ⟨_, _, _, _, hγu_uniq⟩ := exists_unique_quadPendulum_forward_traj hν hT z₀
  exact (hγu_uniq _ (continuousOn_odeTimeFlow hsys.isRegularGlobalOde h0 z₀)
    (lagrangeDAlembertFlow_self _ _ _ h0 z₀) (hexact z₀ hz₀) ht).trans
    (hγu_uniq γ hγ_cont hγ_init hγ_deriv ht).symm

end QuadraticallyDampedPendulum

/-! ### 3. Time-Dependent Damped Harmonic Oscillator -/

section TimeDependentDampedOscillator

/-- Time-periodic sinusoidally driven harmonic oscillator Hamiltonian
`H(q, p, t) = (1 / 2) p² + (1 / 2) q² - V₀ q sin(Ω t)`. -/
def timeDepDampedOscHam (V₀ Ω : ℝ) (x : PhaseSpace 1 × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x.1.2 0) ^ 2 + (1 / 2 : ℝ) * (x.1.1 0) ^ 2 -
    V₀ * (x.1.1 0) * Real.sin (Ω * x.2)

theorem timeDepDampedOscHam_def (V₀ Ω : ℝ) (x : PhaseSpace 1 × ℝ) :
    timeDepDampedOscHam V₀ Ω x = (1 / 2 : ℝ) * (x.1.2 0) ^ 2 + (1 / 2 : ℝ) * (x.1.1 0) ^ 2 -
      V₀ * (x.1.1 0) * Real.sin (Ω * x.2) := by rfl

@[simp, grind =] theorem timeDepDampedOscHam_apply (V₀ Ω : ℝ) (z : PhaseSpace 1) (t : ℝ) :
    timeDepDampedOscHam V₀ Ω (z, t) = (1 / 2 : ℝ) * (z.2 0) ^ 2 + (1 / 2 : ℝ) * (z.1 0) ^ 2 -
      V₀ * (z.1 0) * Real.sin (Ω * t) := by rfl

private lemma contDiff_timeDepDampedOscHam (V₀ Ω : ℝ) {s : ℕ∞ω} :
    ContDiff ℝ s (timeDepDampedOscHam V₀ Ω) := by
  have heq : timeDepDampedOscHam V₀ Ω =
      fun x : PhaseSpace 1 × ℝ ↦ dampedOscHam x - V₀ * (x.1.1 0) * Real.sin (Ω * x.2) := by
    funext ⟨z, t⟩; simp
  rw [heq]
  exact contDiff_dampedOscHam.sub
    ((contDiff_const.mul (contDiff_coord0.comp (contDiff_fst.comp contDiff_fst))).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)))

private lemma gradVec_linear_coord0 (c : ℝ) (q : ConfigSpace 1) :
    gradVec (fun y : ConfigSpace 1 ↦ c * y 0) q = scalarToConfig1 c := by
  have hfd : HasFDerivAt (fun y : ConfigSpace 1 ↦ c * y 0) (c • coord0CLM) q := by
    simpa using (coord0CLM.hasFDerivAt (x := q)).const_mul c
  apply ext_inner_right ℝ; intro v
  rw [inner_gradVec_left, hfd.fderiv, PiLp.inner_apply]; simp [mul_comm]

private lemma fiberDeriv_timeDepDampedOscHam (V₀ Ω t : ℝ) (z : PhaseSpace 1) :
    fiberDeriv (timeDepDampedOscHam V₀ Ω) t z = z := by
  refine Prod.ext rfl ?_
  simp only [fiberDeriv_snd, timeDepDampedOscHam_apply]
  have hp_damped : DifferentiableAt ℝ
      (fun p : ConfigSpace 1 ↦ (1 / 2 : ℝ) * (p 0) ^ 2 + (1 / 2 : ℝ) * (z.1 0) ^ 2) z.2 :=
    (diffAt_half_coord0_sq z.2).fun_add (differentiableAt_const _)
  rw [gradVec_sub hp_damped (differentiableAt_const _),
    gradVec_add (diffAt_half_coord0_sq z.2) (differentiableAt_const _),
    gradVec_half_coord0_sq, gradVec_const, gradVec_const, add_zero, sub_zero]

private lemma vecField_timeDepDampedOsc_eq (V₀ Ω ν : ℝ) (z : PhaseSpace 1) (t : ℝ) :
    forcedHamiltonianVecField (timeDepDampedOscHam V₀ Ω) (dampedOscForce ν) z t =
      (scalarToConfig1 (z.2 0),
       scalarToConfig1 (-z.1 0 + V₀ * Real.sin (Ω * t) - ν * z.2 0)) := by
  refine Prod.ext ?_ ?_
  · exact congrArg Prod.snd (fiberDeriv_timeDepDampedOscHam V₀ Ω t z) |>.trans
      (scalarToConfig1_coord z.2).symm
  · simp only [forcedHamiltonianVecField_snd, timeDepDampedOscHam_apply, dampedOscForce_apply]
    have hq1 : DifferentiableAt ℝ
        (fun q : ConfigSpace 1 ↦ (1 / 2 : ℝ) * (z.2 0) ^ 2 + (1 / 2 : ℝ) * (q 0) ^ 2) z.1 :=
      (differentiableAt_const _).fun_add (diffAt_half_coord0_sq z.1)
    have hq2 : DifferentiableAt ℝ
        (fun q : ConfigSpace 1 ↦ (V₀ * Real.sin (Ω * t)) * q 0) z.1 :=
      coord0CLM.differentiableAt.const_mul _
    have hrew : (fun q : ConfigSpace 1 ↦ (1 / 2 : ℝ) * (z.2 0) ^ 2 + (1 / 2 : ℝ) * (q 0) ^ 2 -
        V₀ * (q 0) * Real.sin (Ω * t)) =
      fun q : ConfigSpace 1 ↦ ((1 / 2 : ℝ) * (z.2 0) ^ 2 + (1 / 2 : ℝ) * (q 0) ^ 2) -
        (V₀ * Real.sin (Ω * t)) * q 0 := by funext q; ring
    rw [hrew, gradVec_sub hq1 hq2,
      gradVec_add (differentiableAt_const _) (diffAt_half_coord0_sq z.1),
      gradVec_const, gradVec_half_coord0_sq, gradVec_linear_coord0]
    exact config1_ext (by simp; ring)

/-- Exact closed-form underdamped trajectory `(q̄(t), p̄(t))` of the sinusoidally driven damped
harmonic oscillator starting from `z₀` at `t = 0`. -/
def timeDepDampedOscExactSol (V₀ Ω ν : ℝ) (z₀ : PhaseSpace 1) (t : ℝ) : PhaseSpace 1 :=
  let q₀ := z₀.1 0
  let p₀ := z₀.2 0
  let ω₀ := dampedOscFreq ν
  let γ := 1 / ((1 - Ω ^ 2) ^ 2 + ν ^ 2 * Ω ^ 2)
  let A := (1 / ω₀) * (p₀ + (ν / 2) * q₀ + γ * V₀ * Ω * (Ω ^ 2 + ν ^ 2 / 2 - 1))
  let B := q₀ + γ * V₀ * ν * Ω
  let e := Real.exp (-(ν / 2) * t)
  (scalarToConfig1 (A * e * Real.sin (ω₀ * t) + B * e * Real.cos (ω₀ * t) +
      γ * V₀ * (1 - Ω ^ 2) * Real.sin (Ω * t) - γ * V₀ * ν * Ω * Real.cos (Ω * t)),
   scalarToConfig1 ((-(ν / 2) * A - ω₀ * B) * e * Real.sin (ω₀ * t) +
      (ω₀ * A - (ν / 2) * B) * e * Real.cos (ω₀ * t) +
      γ * V₀ * ν * Ω ^ 2 * Real.sin (Ω * t) + γ * V₀ * Ω * (1 - Ω ^ 2) * Real.cos (Ω * t)))

theorem timeDepDampedOscExactSol_def (V₀ Ω ν : ℝ) (z₀ : PhaseSpace 1) (t : ℝ) :
    timeDepDampedOscExactSol V₀ Ω ν z₀ t =
      let q₀ := z₀.1 0
      let p₀ := z₀.2 0
      let ω₀ := dampedOscFreq ν
      let γ := 1 / ((1 - Ω ^ 2) ^ 2 + ν ^ 2 * Ω ^ 2)
      let A := (1 / ω₀) * (p₀ + (ν / 2) * q₀ + γ * V₀ * Ω * (Ω ^ 2 + ν ^ 2 / 2 - 1))
      let B := q₀ + γ * V₀ * ν * Ω
      let e := Real.exp (-(ν / 2) * t)
      (scalarToConfig1 (A * e * Real.sin (ω₀ * t) + B * e * Real.cos (ω₀ * t) +
          γ * V₀ * (1 - Ω ^ 2) * Real.sin (Ω * t) - γ * V₀ * ν * Ω * Real.cos (Ω * t)),
       scalarToConfig1 ((-(ν / 2) * A - ω₀ * B) * e * Real.sin (ω₀ * t) +
          (ω₀ * A - (ν / 2) * B) * e * Real.cos (ω₀ * t) +
          γ * V₀ * ν * Ω ^ 2 * Real.sin (Ω * t) +
            γ * V₀ * Ω * (1 - Ω ^ 2) * Real.cos (Ω * t))) := by rfl

/-- Non-resonance denominator `(1 - Ω²)² + ν² Ω²` is strictly positive whenever `0 < ν`. -/
theorem timeDepDampedOsc_denom_pos {Ω ν : ℝ} (hν : 0 < ν) :
    0 < (1 - Ω ^ 2) ^ 2 + ν ^ 2 * Ω ^ 2 := by
  by_cases hΩ : Ω = 0
  · simp [hΩ]
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (sq_pos_of_pos hν) (sq_pos_of_ne_zero hΩ))

/-- Initial-condition evaluation `timeDepDampedOscExactSol V₀ Ω ν z₀ 0 = z₀` for `0 ≤ ν < 2`. -/
@[simp] theorem timeDepDampedOscExactSol_zero (V₀ Ω : ℝ) {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₂ : ν < 2)
    (z₀ : PhaseSpace 1) :
    timeDepDampedOscExactSol V₀ Ω ν z₀ 0 = z₀ := by
  have habs : |ν| < 2 := abs_lt.mpr ⟨by linarith, hν₂⟩
  have hω_ne : dampedOscFreq ν ≠ 0 := (dampedOscFreq_pos habs).ne'
  refine phase1_ext (by simp [timeDepDampedOscExactSol_def]) ?_
  simp only [timeDepDampedOscExactSol_def, scalarToConfig1_apply_zero, mul_zero,
    Real.sin_zero, Real.cos_zero, Real.exp_zero, mul_one, add_zero, zero_add]
  field_simp [hω_ne]; ring

private def timeDepPartSol (V₀ Ω ν : ℝ) (t : ℝ) : PhaseSpace 1 :=
  let γ := 1 / ((1 - Ω ^ 2) ^ 2 + ν ^ 2 * Ω ^ 2)
  (scalarToConfig1 (γ * V₀ * (1 - Ω ^ 2) * Real.sin (Ω * t) -
      γ * V₀ * ν * Ω * Real.cos (Ω * t)),
   scalarToConfig1 (γ * V₀ * ν * Ω ^ 2 * Real.sin (Ω * t) +
      γ * V₀ * Ω * (1 - Ω ^ 2) * Real.cos (Ω * t)))

private lemma hasDerivAt_timeDepPartSol (V₀ : ℝ) {Ω ν : ℝ}
    (hres : (1 - Ω ^ 2) ^ 2 + ν ^ 2 * Ω ^ 2 ≠ 0) (t : ℝ) :
    HasDerivAt (timeDepPartSol V₀ Ω ν)
      (forcedHamiltonianVecField (timeDepDampedOscHam V₀ Ω) (dampedOscForce ν)
        (timeDepPartSol V₀ Ω ν t) t) t := by
  rw [vecField_timeDepDampedOsc_eq]
  have hΩt : HasDerivAt (fun τ ↦ Ω * τ) Ω t := by simpa using (hasDerivAt_id t).const_mul Ω
  let γ₀ := 1 / ((1 - Ω ^ 2) ^ 2 + ν ^ 2 * Ω ^ 2)
  have hq : HasDerivAt
      (fun τ ↦ (γ₀ * V₀ * (1 - Ω ^ 2)) * Real.sin (Ω * τ) -
        (γ₀ * V₀ * ν * Ω) * Real.cos (Ω * τ))
      ((timeDepPartSol V₀ Ω ν t).2 0) t := by
    refine ((hΩt.sin.const_mul (γ₀ * V₀ * (1 - Ω ^ 2))).sub
      (hΩt.cos.const_mul (γ₀ * V₀ * ν * Ω))).congr_deriv ?_
    simp only [timeDepPartSol, scalarToConfig1_apply_zero, γ₀]; ring
  have hp : HasDerivAt
      (fun τ ↦ (γ₀ * V₀ * ν * Ω ^ 2) * Real.sin (Ω * τ) +
        (γ₀ * V₀ * Ω * (1 - Ω ^ 2)) * Real.cos (Ω * τ))
      (-(timeDepPartSol V₀ Ω ν t).1 0 + V₀ * Real.sin (Ω * t) -
        ν * (timeDepPartSol V₀ Ω ν t).2 0) t := by
    refine ((hΩt.sin.const_mul (γ₀ * V₀ * ν * Ω ^ 2)).add
      (hΩt.cos.const_mul (γ₀ * V₀ * Ω * (1 - Ω ^ 2)))).congr_deriv ?_
    simp only [timeDepPartSol, scalarToConfig1_apply_zero, γ₀]
    generalize hgeq : 1 / ((1 - Ω ^ 2) ^ 2 + ν ^ 2 * Ω ^ 2) = g
    have hmul : ((1 - Ω ^ 2) ^ 2 + ν ^ 2 * Ω ^ 2) * g = 1 := by
      rw [← hgeq]; exact mul_one_div_cancel hres
    linear_combination (V₀ * Real.sin (Ω * t)) * hmul
  exact ((hasDerivAt_scalarToConfig1 hq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).prodMk
    ((hasDerivAt_scalarToConfig1 hp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl))

private lemma timeDepExactSol_eq_part_add_hom (V₀ Ω : ℝ) {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₂ : ν < 2)
    (z₀ : PhaseSpace 1) (t : ℝ) :
    timeDepDampedOscExactSol V₀ Ω ν z₀ t =
      timeDepPartSol V₀ Ω ν t + dampedOscExactSol ν (z₀ - timeDepPartSol V₀ Ω ν 0) t := by
  have habs : |ν| < 2 := abs_lt.mpr ⟨by linarith, hν₂⟩
  have hω_ne : dampedOscFreq ν ≠ 0 := (dampedOscFreq_pos habs).ne'
  have hω2 : (dampedOscFreq ν) ^ 2 = 1 - (ν / 2) ^ 2 := by
    linear_combination dampedOscFreq_sq_add habs.le
  refine phase1_ext ?_ ?_
  · simp only [timeDepDampedOscExactSol_def, timeDepPartSol, dampedOscExactSol_def,
      Prod.fst_add, Prod.fst_sub, Prod.snd_sub, PiLp.add_apply, PiLp.sub_apply,
      scalarToConfig1_apply_zero, mul_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_sub]
    ring
  · simp only [timeDepDampedOscExactSol_def, timeDepPartSol, dampedOscExactSol_def,
      Prod.snd_add, Prod.fst_sub, Prod.snd_sub, PiLp.add_apply, PiLp.sub_apply,
      scalarToConfig1_apply_zero, mul_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_sub]
    generalize 1 / ((1 - Ω ^ 2) ^ 2 + ν ^ 2 * Ω ^ 2) = g
    field_simp [hω_ne]; ring_nf; rw [hω2]; ring

/-- Under `0 ≤ ν < 2` and non-resonance `(1 - Ω²)² + ν² Ω² ≠ 0`, `timeDepDampedOscExactSol`
solves the time-dependent forced Hamiltonian ODE of `(timeDepDampedOscHam V₀ Ω, dampedOscForce ν)`
for all `t ∈ ℝ`. -/
theorem hasDerivAt_timeDepDampedOscExactSol (V₀ : ℝ) {Ω ν : ℝ} (hν₀ : 0 ≤ ν) (hν₂ : ν < 2)
    (hres : (1 - Ω ^ 2) ^ 2 + ν ^ 2 * Ω ^ 2 ≠ 0) (z₀ : PhaseSpace 1) (t : ℝ) :
    HasDerivAt (timeDepDampedOscExactSol V₀ Ω ν z₀)
      (forcedHamiltonianVecField (timeDepDampedOscHam V₀ Ω) (dampedOscForce ν)
        (timeDepDampedOscExactSol V₀ Ω ν z₀ t) t) t := by
  let δz := z₀ - timeDepPartSol V₀ Ω ν 0
  have hsum := ((hasDerivAt_timeDepPartSol V₀ hres t).add
    (hasDerivAt_dampedOscExactSol hν₀ hν₂ δz t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦
        timeDepExactSol_eq_part_add_hom V₀ Ω hν₀ hν₂ z₀ τ)
  refine hsum.congr_deriv ?_
  rw [vecField_timeDepDampedOsc_eq, vecField_timeDepDampedOsc_eq, vecField_dampedOsc_eq,
    timeDepExactSol_eq_part_add_hom V₀ Ω hν₀ hν₂ z₀ t]
  exact phase1_ext (by simp [δz]) (by simp [δz]; ring)

private def timeDepShiftSol (V₀ Ω ν : ℝ) (z₀ : PhaseSpace 1) (t₀ t : ℝ) : PhaseSpace 1 :=
  timeDepPartSol V₀ Ω ν t + dampedOscExactSol ν (z₀ - timeDepPartSol V₀ Ω ν t₀) (t - t₀)

private lemma hasDerivAt_timeDepShiftSol (V₀ : ℝ) {Ω ν : ℝ} (hν₀ : 0 ≤ ν)
    (hν₂ : ν < 2) (hres : (1 - Ω ^ 2) ^ 2 + ν ^ 2 * Ω ^ 2 ≠ 0) (z₀ : PhaseSpace 1) (t₀ : ℝ) :
    timeDepShiftSol V₀ Ω ν z₀ t₀ t₀ = z₀ ∧ ∀ t : ℝ, HasDerivAt (timeDepShiftSol V₀ Ω ν z₀ t₀)
      (forcedHamiltonianVecField (timeDepDampedOscHam V₀ Ω) (dampedOscForce ν)
        (timeDepShiftSol V₀ Ω ν z₀ t₀ t) t) t := by
  refine ⟨by simp [timeDepShiftSol], fun t ↦ ?_⟩
  have hhom := (hasDerivAt_dampedOscExactSol hν₀ hν₂ (z₀ - timeDepPartSol V₀ Ω ν t₀)
    (t - t₀)).scomp t (hasDerivAt_sub_const_real t t₀)
  rw [one_smul] at hhom
  refine (((hasDerivAt_timeDepPartSol V₀ hres t).add hhom).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [vecField_timeDepDampedOsc_eq, vecField_timeDepDampedOsc_eq, vecField_dampedOsc_eq]
  exact phase1_ext (by simp [timeDepShiftSol]) (by simp [timeDepShiftSol]; ring)

/-- For `0 ≤ ν < 2`, `(1 - Ω²)² + ν² Ω² ≠ 0`, and `0 < T`, `(timeDepDampedOscHam V₀ Ω,
dampedOscForce ν)` satisfies `IsRegularForcedHamiltonianSystem r T` for every `r : ℕ`. -/
theorem isRegularForcedHamiltonianSystem_timeDepDampedOsc (r : ℕ) (V₀ : ℝ) {Ω ν T : ℝ}
    (hν₀ : 0 ≤ ν) (hν₂ : ν < 2) (hres : (1 - Ω ^ 2) ^ 2 + ν ^ 2 * Ω ^ 2 ≠ 0) (hT : 0 < T) :
    IsRegularForcedHamiltonianSystem r T (timeDepDampedOscHam V₀ Ω) (dampedOscForce ν) := by
  refine ⟨hT, (contDiff_timeDepDampedOscHam V₀ Ω).contDiffOn,
    (contDiff_dampedOscForce ν).contDiffOn,
    fun t _ ↦ by
      rw [show fiberDeriv (timeDepDampedOscHam V₀ Ω) t = id from
        funext (fiberDeriv_timeDepDampedOscHam V₀ Ω t)]
      exact IsCrDiffeomorph.id (r + 1),
    fun z₀ t₀ _ ↦ ?_⟩
  obtain ⟨hi, hd⟩ := hasDerivAt_timeDepShiftSol V₀ hν₀ hν₂ hres z₀ t₀
  exact ⟨_, (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt).continuousOn,
    hi, fun t _ ↦ (hd t).hasDerivWithinAt⟩

/-- Exact flow identity `lagrangeDAlembertFlow T (timeDepDampedOscHam V₀ Ω) (dampedOscForce ν) t 0
z₀ = timeDepDampedOscExactSol V₀ Ω ν z₀ t` across `[0, T]`. -/
theorem lagrangeDAlembertFlow_timeDepDampedOsc_eq (V₀ : ℝ) {Ω ν T : ℝ}
    (hν₀ : 0 ≤ ν) (hν₂ : ν < 2) (hres : (1 - Ω ^ 2) ^ 2 + ν ^ 2 * Ω ^ 2 ≠ 0) (hT : 0 < T)
    (z₀ : PhaseSpace 1) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    lagrangeDAlembertFlow T (timeDepDampedOscHam V₀ Ω) (dampedOscForce ν) t 0 z₀ =
      timeDepDampedOscExactSol V₀ Ω ν z₀ t := by
  have hsys := isRegularForcedHamiltonianSystem_timeDepDampedOsc 0 V₀ hν₀ hν₂ hres hT
  have hd := hasDerivAt_timeDepDampedOscExactSol V₀ hν₀ hν₂ hres z₀
  exact lagrangeDAlembertFlow_eq_of_traj hsys (Set.left_mem_Icc.mpr hT.le)
    (continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt).continuousOn
    (timeDepDampedOscExactSol_zero V₀ Ω hν₀ hν₂ z₀)
    (fun s _ ↦ (hd s).hasDerivWithinAt) t ht

/-- Time-periodicity `F_{t + T_p, t₀ + T_p}(z) = F_{t, t₀}(z)` with period `T_p = 2π / Ω` for the
time-dependent damped harmonic oscillator whenever `Ω ≠ 0`. -/
theorem lagrangeDAlembertFlow_timeDepDampedOsc_periodic (V₀ : ℝ) {Ω ν T t₀ t : ℝ}
    (hν₀ : 0 ≤ ν) (hν₂ : ν < 2) (hΩ : Ω ≠ 0)
    (hres : (1 - Ω ^ 2) ^ 2 + ν ^ 2 * Ω ^ 2 ≠ 0) (hT : 0 < T)
    (ht₀ : t₀ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T)
    (ht₀p : t₀ + 2 * Real.pi / Ω ∈ Set.Icc 0 T)
    (htp : t + 2 * Real.pi / Ω ∈ Set.Icc 0 T) (z : PhaseSpace 1) :
    lagrangeDAlembertFlow T (timeDepDampedOscHam V₀ Ω) (dampedOscForce ν)
        (t + 2 * Real.pi / Ω) (t₀ + 2 * Real.pi / Ω) z =
      lagrangeDAlembertFlow T (timeDepDampedOscHam V₀ Ω) (dampedOscForce ν) t t₀ z := by
  have hsys := isRegularForcedHamiltonianSystem_timeDepDampedOsc 0 V₀ hν₀ hν₂ hres hT
  obtain ⟨hi₁, hd₁⟩ := hasDerivAt_timeDepShiftSol V₀ hν₀ hν₂ hres z t₀
  obtain ⟨hi₂, hd₂⟩ := hasDerivAt_timeDepShiftSol V₀ hν₀ hν₂ hres z (t₀ + 2 * Real.pi / Ω)
  have heq₁ := lagrangeDAlembertFlow_eq_of_traj hsys ht₀
    (continuous_iff_continuousAt.mpr fun s ↦ (hd₁ s).continuousAt).continuousOn hi₁
    (fun s _ ↦ (hd₁ s).hasDerivWithinAt) t ht
  have heq₂ := lagrangeDAlembertFlow_eq_of_traj hsys ht₀p
    (continuous_iff_continuousAt.mpr fun s ↦ (hd₂ s).continuousAt).continuousOn hi₂
    (fun s _ ↦ (hd₂ s).hasDerivWithinAt) (t + 2 * Real.pi / Ω) htp
  have hpart_per : ∀ s : ℝ, timeDepPartSol V₀ Ω ν (s + 2 * Real.pi / Ω) =
      timeDepPartSol V₀ Ω ν s := fun s ↦ by
    have hmul : Ω * (s + 2 * Real.pi / Ω) = Ω * s + 2 * Real.pi := by field_simp [hΩ]
    simp only [timeDepPartSol, hmul, Real.sin_add_two_pi, Real.cos_add_two_pi]
  rw [heq₂, heq₁]; dsimp only [timeDepShiftSol]
  rw [hpart_per t, hpart_per t₀,
    show (t + 2 * Real.pi / Ω) - (t₀ + 2 * Real.pi / Ω) = t - t₀ by ring]

/-- Parametric Lagrange-d'Alembert membership over `Set.univ : Set (ConfigSpace 1)` for the
time-stepped flow `(z, t) ↦ F_{t + Δt, t}(z)` of the time-dependent damped harmonic oscillator. -/
theorem timeDepDampedOsc_paramFlow_mem_mapSet (r : ℕ) (V₀ : ℝ) {Ω ν Δt : ℝ}
    (hν₀ : 0 ≤ ν) (hν₂ : ν < 2) (hres : (1 - Ω ^ 2) ^ 2 + ν ^ 2 * Ω ^ 2 ≠ 0) (hΔt : 0 < Δt) :
    paramLagrangeDAlembertFlow Δt (timeShiftedParamHam (timeDepDampedOscHam V₀ Ω))
        (timeShiftedParamForce (dampedOscForce ν)) Δt 0 ∈
      ParamLagrangeDAlembertMapSet 1 1 r Set.univ := by
  refine paramLagrangeDAlembertFlow_mem_mapSet
    (isRegularParamForcedHamiltonianSystem_timeShifted_univ hΔt
      (contDiff_timeDepDampedOscHam V₀ Ω) (contDiff_dampedOscForce ν) (fun t ↦ ?_)
      fun z₀ t₀ ↦ ⟨timeDepShiftSol V₀ Ω ν z₀ t₀,
        hasDerivAt_timeDepShiftSol V₀ hν₀ hν₂ hres z₀ t₀⟩)
  rw [show fiberDeriv (timeDepDampedOscHam V₀ Ω) t = id from
    funext (fiberDeriv_timeDepDampedOscHam V₀ Ω t)]
  exact IsCrDiffeomorph.id (r + 1)

end TimeDependentDampedOscillator

/-! ### 4. Forced Kubo Oscillator -/

section ForcedKuboOscillator

/-- Deterministic drift Hamiltonian `H₀(q, p) = (1 / 2) p² + (1 / 2) q²` of the forced Kubo
oscillator. -/
def kuboDriftHam (z : PhaseSpace 1) : ℝ :=
  (1 / 2 : ℝ) * (z.2 0) ^ 2 + (1 / 2 : ℝ) * (z.1 0) ^ 2

theorem kuboDriftHam_def (z : PhaseSpace 1) :
    kuboDriftHam z = (1 / 2 : ℝ) * (z.2 0) ^ 2 + (1 / 2 : ℝ) * (z.1 0) ^ 2 := by rfl

@[simp, grind =] theorem kuboDriftHam_apply (z : PhaseSpace 1) :
    kuboDriftHam z = (1 / 2 : ℝ) * (z.2 0) ^ 2 + (1 / 2 : ℝ) * (z.1 0) ^ 2 := by rfl

/-- Stochastic diffusion Hamiltonian `H₁(q, p) = β ((1 / 2) p² + (1 / 2) q²)` of the forced Kubo
oscillator with noise intensity `β`. -/
def kuboNoiseHam (β : ℝ) (z : PhaseSpace 1) : ℝ :=
  β * ((1 / 2 : ℝ) * (z.2 0) ^ 2 + (1 / 2 : ℝ) * (z.1 0) ^ 2)

theorem kuboNoiseHam_def (β : ℝ) (z : PhaseSpace 1) :
    kuboNoiseHam β z = β * ((1 / 2 : ℝ) * (z.2 0) ^ 2 + (1 / 2 : ℝ) * (z.1 0) ^ 2) := by rfl

@[simp, grind =] theorem kuboNoiseHam_apply (β : ℝ) (z : PhaseSpace 1) :
    kuboNoiseHam β z = β * ((1 / 2 : ℝ) * (z.2 0) ^ 2 + (1 / 2 : ℝ) * (z.1 0) ^ 2) := by rfl

/-- Deterministic linear damping force `f₀(q, p) = -ν p` of the forced Kubo oscillator. -/
def kuboDriftForce (ν : ℝ) (z : PhaseSpace 1) : ConfigSpace 1 :=
  scalarToConfig1 (-ν * z.2 0)

theorem kuboDriftForce_def (ν : ℝ) (z : PhaseSpace 1) :
    kuboDriftForce ν z = scalarToConfig1 (-ν * z.2 0) := by rfl

@[simp, grind =] theorem kuboDriftForce_apply (ν : ℝ) (z : PhaseSpace 1) :
    kuboDriftForce ν z = scalarToConfig1 (-ν * z.2 0) := by rfl

/-- Stochastic linear damping force `f₁(q, p) = -β ν p` of the forced Kubo oscillator. -/
def kuboNoiseForce (ν β : ℝ) (z : PhaseSpace 1) : ConfigSpace 1 :=
  scalarToConfig1 (-β * ν * z.2 0)

theorem kuboNoiseForce_def (ν β : ℝ) (z : PhaseSpace 1) :
    kuboNoiseForce ν β z = scalarToConfig1 (-β * ν * z.2 0) := by rfl

@[simp, grind =] theorem kuboNoiseForce_apply (ν β : ℝ) (z : PhaseSpace 1) :
    kuboNoiseForce ν β z = scalarToConfig1 (-β * ν * z.2 0) := by rfl

/-- The combined midpoint Hamiltonian and force for the forced Kubo oscillator factor as
`(Δt + β μ₀)` times the deterministic drift Hamiltonian and force. -/
theorem combinedMidpoint_kubo_eq (ν β Δt : ℝ) (μ : ConfigSpace 1) (z : PhaseSpace 1) :
    combinedMidpointHamiltonian kuboDriftHam (fun _ : Fin 1 ↦ kuboNoiseHam β) Δt μ z =
      (Δt + β * μ 0) * kuboDriftHam z ∧
    combinedMidpointForce (kuboDriftForce ν) (fun _ : Fin 1 ↦ kuboNoiseForce ν β) Δt μ z =
      (Δt + β * μ 0) • kuboDriftForce ν z :=
  ⟨by simp [combinedMidpointHamiltonian_apply]; ring,
   config1_ext (by simp [combinedMidpointForce_apply]; ring)⟩

/-- Exact closed-form underdamped trajectory `(q̄(t), p̄(t)) = dampedOscExactSol ν z₀ (t + β W(t))`
of the forced Kubo oscillator driven by a scalar sample path `W : ℝ → ℝ`. -/
def kuboExactSol (ν β : ℝ) (W : ℝ → ℝ) (z₀ : PhaseSpace 1) (t : ℝ) : PhaseSpace 1 :=
  dampedOscExactSol ν z₀ (t + β * W t)

theorem kuboExactSol_def (ν β : ℝ) (W : ℝ → ℝ) (z₀ : PhaseSpace 1) (t : ℝ) :
    kuboExactSol ν β W z₀ t = dampedOscExactSol ν z₀ (t + β * W t) := by rfl

/-- When the driving path satisfies `W(0) = 0`, `kuboExactSol ν β W z₀ 0 = z₀`. -/
@[simp] theorem kuboExactSol_zero (ν β : ℝ) {W : ℝ → ℝ} (hW : W 0 = 0) (z₀ : PhaseSpace 1) :
    kuboExactSol ν β W z₀ 0 = z₀ := by
  simp [kuboExactSol_def, hW]

/-- Smooth pathwise Stratonovich (Wong–Zakai) ODE identity for `kuboExactSol`: along any scalar
path `W` differentiable at `t` with derivative `w'`, `kuboExactSol ν β W z₀` satisfies
`ż = X_{H₀, f₀}(z) + w' • X_{H₁, f₁}(z)` in the underdamped regime `0 ≤ ν < 2`. -/
theorem hasDerivAt_kuboExactSol {ν β w' t : ℝ} (hν₀ : 0 ≤ ν) (hν₂ : ν < 2)
    {W : ℝ → ℝ} (hW : HasDerivAt W w' t) (z₀ : PhaseSpace 1) :
    HasDerivAt (kuboExactSol ν β W z₀)
      (forcedHamiltonianVecField (fun x ↦ kuboDriftHam x.1) (fun x ↦ kuboDriftForce ν x.1)
          (kuboExactSol ν β W z₀ t) t +
        w' • forcedHamiltonianVecField (fun x ↦ kuboNoiseHam β x.1)
          (fun x ↦ kuboNoiseForce ν β x.1) (kuboExactSol ν β W z₀ t) t) t := by
  have harg : HasDerivAt (fun τ : ℝ ↦ τ + β * W τ) (1 + β * w') t :=
    ((hasDerivAt_id t).add (hW.const_mul β)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hcomp := ((hasDerivAt_dampedOscExactSol hν₀ hν₂ z₀ (t + β * W t)).scomp t harg)
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hcomp.congr_deriv ?_
  set z := kuboExactSol ν β W z₀ t
  have hH₀ : (fun x : PhaseSpace 1 × ℝ ↦ kuboDriftHam x.1) = dampedOscHam := by
    funext ⟨w, s⟩; simp
  have hf₀ : (fun x : PhaseSpace 1 × ℝ ↦ kuboDriftForce ν x.1) = dampedOscForce ν := by
    funext ⟨w, s⟩; simp
  have hH₁ : (fun x : PhaseSpace 1 × ℝ ↦ kuboNoiseHam β x.1) = fun x ↦ β * dampedOscHam x := by
    funext ⟨w, s⟩; simp
  have hdrift : forcedHamiltonianVecField (fun x : PhaseSpace 1 × ℝ ↦ kuboDriftHam x.1)
      (fun x : PhaseSpace 1 × ℝ ↦ kuboDriftForce ν x.1) z t =
      (scalarToConfig1 (z.2 0), scalarToConfig1 (-z.1 0 - ν * z.2 0)) := by
    rw [hH₀, hf₀]; exact vecField_dampedOsc_eq ν z t
  have hnoise : forcedHamiltonianVecField (fun x : PhaseSpace 1 × ℝ ↦ kuboNoiseHam β x.1)
      (fun x : PhaseSpace 1 × ℝ ↦ kuboNoiseForce ν β x.1) z t =
      (scalarToConfig1 (β * z.2 0), scalarToConfig1 (β * (-z.1 0 - ν * z.2 0))) := by
    rw [hH₁]
    refine Prod.ext ?_ ?_
    · simp only [forcedHamiltonianVecField_fst]
      rw [gradVec_const_smul β (diffAt_dampedOscHam_snd z t)]
      have hgp : gradVec (fun p ↦ dampedOscHam ((z.1, p), t)) z.2 = z.2 := by
        simpa [fiberDeriv_snd] using congrArg Prod.snd (fiberDeriv_dampedOscHam t z)
      rw [hgp]; exact config1_ext (by simp)
    · simp only [forcedHamiltonianVecField_snd, kuboNoiseForce_apply]
      rw [gradVec_const_smul β (diffAt_dampedOscHam_fst z t)]
      have hgq : gradVec (fun q ↦ dampedOscHam ((q, z.2), t)) z.1 = z.1 := by
        simp only [dampedOscHam_apply]
        rw [gradVec_add (differentiableAt_const _) (diffAt_half_coord0_sq z.1),
          gradVec_const, gradVec_half_coord0_sq, zero_add]
      rw [hgq]; exact config1_ext (by simp; ring)
  rw [hdrift, hnoise]
  change (1 + β * w') • forcedHamiltonianVecField dampedOscHam (dampedOscForce ν) z
    (t + β * W t) = _
  rw [vecField_dampedOsc_eq]
  exact phase1_ext (by simp; ring) (by simp; ring)

/-- Exact increment evolution `kuboExactSol ν β W z₀ (t + Δt) = dampedOscExactSol ν (kuboExactSol
ν β W z₀ t) (Δt + β (W(t + Δt) - W(t)))` for every scalar path `W` (smooth or rough/Wiener). -/
theorem kuboExactSol_step_eq {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₂ : ν < 2) (β : ℝ) (W : ℝ → ℝ)
    (z₀ : PhaseSpace 1) (t Δt : ℝ) :
    kuboExactSol ν β W z₀ (t + Δt) =
      dampedOscExactSol ν (kuboExactSol ν β W z₀ t) (Δt + β * (W (t + Δt) - W t)) := by
  simp only [kuboExactSol_def]
  rw [show (t + Δt) + β * W (t + Δt) = (t + β * W t) + (Δt + β * (W (t + Δt) - W t)) by ring,
    dampedOscExactSol_add hν₀ hν₂]

/-- Open parameter domain `{ μ ∈ ℝ¹ | Δt + β μ₀ ≠ 0 }` of non-degenerate rescaled time steps
for the forced Kubo oscillator. -/
def kuboParamOpenSet (Δt β : ℝ) : Set (ConfigSpace 1) :=
  { μ | Δt + β * μ 0 ≠ 0 }

theorem kuboParamOpenSet_def (Δt β : ℝ) :
    kuboParamOpenSet Δt β = { μ | Δt + β * μ 0 ≠ 0 } := by rfl

@[simp, grind =] theorem mem_kuboParamOpenSet {Δt β : ℝ} {μ : ConfigSpace 1} :
    μ ∈ kuboParamOpenSet Δt β ↔ Δt + β * μ 0 ≠ 0 := by rfl

/-- The Kubo parameter domain `kuboParamOpenSet Δt β` is open in `ConfigSpace 1`. -/
theorem isOpen_kuboParamOpenSet (Δt β : ℝ) : IsOpen (kuboParamOpenSet Δt β) :=
  isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_coord0))

/-- Whenever `Δt ≠ 0`, `0 ∈ kuboParamOpenSet Δt β` and hence `kuboParamOpenSet Δt β` is nonempty. -/
theorem kuboParamOpenSet_nonempty {Δt : ℝ} (hΔt : Δt ≠ 0) (β : ℝ) :
    (kuboParamOpenSet Δt β).Nonempty :=
  ⟨0, by simp [hΔt]⟩

/-- Parametric Lagrange-d'Alembert membership of `(z, μ) ↦ dampedOscExactSol ν z (Δt + β μ₀)` in
`ParamLagrangeDAlembertMapSet 1 1 r (kuboParamOpenSet Δt β)` for `0 ≤ ν < 2` and `0 < Δt`. -/
theorem kuboParamFlow_mem_paramLagrangeDAlembertMapSet (r : ℕ) {ν Δt : ℝ} (β : ℝ)
    (hν₀ : 0 ≤ ν) (hν₂ : ν < 2) (hΔt : 0 < Δt) :
    (fun x : PhaseSpace 1 × ConfigSpace 1 ↦ dampedOscExactSol ν x.1 (Δt + β * x.2 0)) ∈
      ParamLagrangeDAlembertMapSet 1 1 r (kuboParamOpenSet Δt β) := by
  let scale : ConfigSpace 1 → ℝ := fun μ ↦ (Δt + β * μ 0) / Δt
  let H_k : PhaseSpace 1 × ℝ × ConfigSpace 1 → ℝ :=
    fun x ↦ scale x.2.2 * dampedOscHam (x.1, x.2.1)
  let f_k : PhaseSpace 1 × ℝ × ConfigSpace 1 → ConfigSpace 1 :=
    fun x ↦ scale x.2.2 • dampedOscForce ν (x.1, x.2.1)
  have hscale_smooth : ∀ {s : ℕ∞ω}, ContDiff ℝ s scale :=
    (contDiff_const.add (contDiff_const.mul contDiff_coord0)).mul contDiff_const
  have hHk : ContDiff ℝ ((r + 2 : ℕ) : ℕ∞) H_k :=
    (hscale_smooth.comp (contDiff_snd.comp contDiff_snd)).mul
      (contDiff_dampedOscHam.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
  have hfk : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) f_k :=
    (hscale_smooth.comp (contDiff_snd.comp contDiff_snd)).smul
      ((contDiff_dampedOscForce ν).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
  have hvec_k : ∀ z t μ, paramForcedHamiltonianVecField H_k f_k z t μ =
      scale μ • forcedHamiltonianVecField dampedOscHam (dampedOscForce ν) z t := fun z t μ ↦ by
    refine Prod.ext ?_ ?_
    · change gradVec (fun p ↦ scale μ * dampedOscHam ((z.1, p), t)) z.2 = _
      rw [gradVec_const_smul (scale μ) (diffAt_dampedOscHam_snd z t)]; rfl
    · change -gradVec (fun q ↦ scale μ * dampedOscHam ((q, z.2), t)) z.1 +
        scale μ • dampedOscForce ν (z, t) = _
      rw [gradVec_const_smul (scale μ) (diffAt_dampedOscHam_fst z t)]; simp [smul_add, smul_neg]
  have hsys : IsRegularParamForcedHamiltonianSystem r Δt (kuboParamOpenSet Δt β) H_k f_k := by
    refine ⟨hΔt, isOpen_kuboParamOpenSet Δt β, hHk.contDiffOn, hfk.contDiffOn,
      fun t _ μ hμ ↦ ?_, fun z₀ μ _ t₀ _ ↦ ?_⟩
    · have hc_ne : scale μ ≠ 0 := div_ne_zero hμ hΔt.ne'
      have hfib : paramFiberDeriv H_k t μ = fun z : PhaseSpace 1 ↦ (z.1, scale μ • z.2) := by
        funext z; refine Prod.ext rfl ?_
        change gradVec (fun p ↦ scale μ * dampedOscHam ((z.1, p), t)) z.2 = _
        rw [gradVec_const_smul (scale μ) (diffAt_dampedOscHam_snd z t)]
        exact congrArg (scale μ • ·) (congrArg Prod.snd (fiberDeriv_dampedOscHam t z))
      rw [hfib]
      refine ⟨contDiff_fst.prodMk ((contDiff_const (c := scale μ)).smul contDiff_snd),
        fun z ↦ (z.1, (scale μ)⁻¹ • z.2),
        contDiff_fst.prodMk ((contDiff_const (c := (scale μ)⁻¹)).smul contDiff_snd),
        fun z ↦ Prod.ext rfl (by simp [inv_smul_smul₀ hc_ne]),
        fun z ↦ Prod.ext rfl (by simp [smul_inv_smul₀ hc_ne])⟩
    · let γ : ℝ → PhaseSpace 1 := fun τ ↦ dampedOscExactSol ν z₀ (scale μ * (τ - t₀))
      have hd : ∀ τ : ℝ, HasDerivAt γ (paramForcedHamiltonianVecField H_k f_k (γ τ) τ μ) τ :=
        fun τ ↦ by
          have hlin : HasDerivAt (fun s : ℝ ↦ scale μ * (s - t₀)) (scale μ) τ := by
            simpa using (hasDerivAt_sub_const_real τ t₀).const_mul (scale μ)
          have hc := ((hasDerivAt_dampedOscExactSol hν₀ hν₂ z₀ (scale μ * (τ - t₀))).scomp τ hlin)
            |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
          refine hc.congr_deriv ?_
          rw [hvec_k, vecField_dampedOsc_eq, vecField_dampedOsc_eq]
      exact ⟨γ, (continuous_iff_continuousAt.mpr fun τ ↦ (hd τ).continuousAt).continuousOn,
        by simp [γ], fun τ _ ↦ (hd τ).hasDerivWithinAt⟩
  have heq : Set.EqOn
      (fun x : PhaseSpace 1 × ConfigSpace 1 ↦ dampedOscExactSol ν x.1 (Δt + β * x.2 0))
      (paramLagrangeDAlembertFlow Δt H_k f_k Δt 0)
      (Set.univ ×ˢ kuboParamOpenSet Δt β) := by
    rintro ⟨z₀, μ⟩ ⟨_, hμ⟩
    let γ : ℝ → PhaseSpace 1 := fun τ ↦ dampedOscExactSol ν z₀ (scale μ * τ)
    have hd : ∀ τ : ℝ, HasDerivAt γ (paramForcedHamiltonianVecField H_k f_k (γ τ) τ μ) τ :=
      fun τ ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ scale μ * s) (scale μ) τ := by
          simpa using (hasDerivAt_id τ).const_mul (scale μ)
        have hc := ((hasDerivAt_dampedOscExactSol hν₀ hν₂ z₀ (scale μ * τ)).scomp τ hlin)
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
        refine hc.congr_deriv ?_
        rw [hvec_k, vecField_dampedOsc_eq, vecField_dampedOsc_eq]
    have hflow := paramLagrangeDAlembertFlow_eq_of_traj hsys (Set.left_mem_Icc.mpr hΔt.le)
      (x := (z₀, μ)) hμ
      (continuous_iff_continuousAt.mpr fun τ ↦ (hd τ).continuousAt).continuousOn
      (by simp [γ]) (fun τ _ ↦ (hd τ).hasDerivWithinAt)
      Δt (Set.right_mem_Icc.mpr hΔt.le)
    have hmul : scale μ * Δt = Δt + β * μ 0 := div_mul_cancel₀ _ hΔt.ne'
    simpa only [γ, hmul] using hflow.symm
  rw [mem_paramLagrangeDAlembertMapSet]
  exact ⟨(contDiffOn_paramLagrangeDAlembertFlow hsys (Set.left_mem_Icc.mpr hΔt.le)
    (Set.right_mem_Icc.mpr hΔt.le)).congr heq, Δt, H_k, f_k, hsys, heq⟩

end ForcedKuboOscillator

end Papers.arxiv_2608_19688
end
end
