module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Carbone, "Teleported free energy
   simulations", arXiv:2610.40428 (v1), https://arxiv.org/abs/2610.40428v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Teleported Free Energy Simulations: Continuous-Time Fokker–Planck Dynamics

This module formalizes the continuous-time Fokker–Planck and Feynman–Kac theory of teleported
free energy simulations on Euclidean phase space `EuclideanSpace ℝ (Fin d)` (together with
one-dimensional specializations on `ℝ` and `EuclideanSpace ℝ (Fin 1)`):

1. **Euclidean spatial differential calculus**: `spatialGrad`, `spatialDiv`,
   `inner_spatialGrad_eq_fderiv`, `spatialGrad_exp_neg_mul`, and the divergence product rule
   `spatialDiv_smul`.
2. **Teleported Fokker–Planck operator and generalized work rate**: `jumpKernel`, `jumpOp`,
   `jumpOp_eq_inflow_sub`, `teleportedFPOp`, and `genDerivH`.
3. **Sink PDE verification**: `boltzmannSink` and `boltzmannSink_solves_sinkPDE`, verifying that
   the unnormalized Boltzmann density $e^{-\beta H(\mathbf{z}, \lambda_t)} / Z_A$ solves the
   teleported Fokker–Planck sink equation.
4. **$L^2$-uniqueness via Grönwall and the nonequilibrium identity**:
   `l2_energy_eq_zero_of_gronwall`, `hasDerivAt_l2_sq_integral_of_dominated`,
   `sinkPDE_uniqueness_gronwall`, `partitionFn`, `pEq`, `freeEnergy`, and
   `jarzynski_of_weighted_density`.
5. **Zero-dissipation theorem and time-reversed trajectory work**: `perfect_escort_teleport_eq`,
   `pathWork`, `work_eq_freeEnergy_diff_of_perfect`, `localJumpTerm`, `localTrajectoryWork`,
   `localJumpTerm_eq_zero_of_timeReversal`, `a_rev_eq_inflow_of_timeReversal`,
   `neg_sub_a_rev_eq_inflow_sub`, and `localTrajectoryWork_eq_mul_pathWork_of_timeReversal`.
6. **Overdamped Langevin witness**: `langevinFP`, `langevinFP_exp_neg_mul`, `langevinFPOp`,
   `langevinFPOp_exp_neg_mul`, `langevinFPOp_finOne_eq_langevinFP`, and the concrete tilted
   quadratic instantiation `boltzmannSink_solves_quadTilt_langevin`.

## Main declarations

* `Papers.arxiv_2610_40428.spatialGrad`, `Papers.arxiv_2610_40428.inner_spatialGrad_eq_fderiv`,
  `Papers.arxiv_2610_40428.spatialGrad_exp_neg_mul`, `Papers.arxiv_2610_40428.spatialDiv`,
  `Papers.arxiv_2610_40428.spatialDiv_smul`.
* `Papers.arxiv_2610_40428.jumpKernel`, `Papers.arxiv_2610_40428.jumpOp`,
  `Papers.arxiv_2610_40428.jumpOp_eq_inflow_sub`,
  `Papers.arxiv_2610_40428.teleportedFPOp`, `Papers.arxiv_2610_40428.genDerivH`.
* `Papers.arxiv_2610_40428.boltzmannSink`,
  `Papers.arxiv_2610_40428.boltzmannSink_solves_sinkPDE`.
* `Papers.arxiv_2610_40428.l2_energy_eq_zero_of_gronwall`,
  `Papers.arxiv_2610_40428.sinkPDE_uniqueness_gronwall`,
  `Papers.arxiv_2610_40428.jarzynski_of_weighted_density`.
* `Papers.arxiv_2610_40428.perfect_escort_teleport_eq`,
  `Papers.arxiv_2610_40428.work_eq_freeEnergy_diff_of_perfect`,
  `Papers.arxiv_2610_40428.localJumpTerm_eq_zero_of_timeReversal`,
  `Papers.arxiv_2610_40428.a_rev_eq_inflow_of_timeReversal`,
  `Papers.arxiv_2610_40428.localTrajectoryWork_eq_mul_pathWork_of_timeReversal`.
* `Papers.arxiv_2610_40428.langevinFP`, `Papers.arxiv_2610_40428.langevinFP_exp_neg_mul`,
  `Papers.arxiv_2610_40428.langevinFPOp`, `Papers.arxiv_2610_40428.langevinFPOp_exp_neg_mul`,
  `Papers.arxiv_2610_40428.boltzmannSink_solves_quadTilt_langevin`.

## Source correspondence

* Source: `paper.tex` (`arXiv:2610.40428v1`, lines 43–103).
* `eq:FP`: `Papers.arxiv_2610_40428.teleportedFPOp`.
* `eq:J`: `Papers.arxiv_2610_40428.jumpOp`, `Papers.arxiv_2610_40428.jumpOp_eq_inflow_sub`.
* `eq:kernel`: `Papers.arxiv_2610_40428.jumpKernel`, equilibrium preservation hypothesis in
  `Papers.arxiv_2610_40428.boltzmannSink_solves_sinkPDE` and
  `Papers.arxiv_2610_40428.langevinFPOp_exp_neg_mul`.
* `eq:dHdl`: `Papers.arxiv_2610_40428.genDerivH`.
* `eq:wt`: `Papers.arxiv_2610_40428.pathWork`,
  `Papers.arxiv_2610_40428.work_eq_freeEnergy_diff_of_perfect`.
* `eq:FK`: weighted density hypothesis in
  `Papers.arxiv_2610_40428.jarzynski_of_weighted_density`, together with
  `Papers.arxiv_2610_40428.sinkPDE_uniqueness_gronwall`.
* `eq:identity`: `Papers.arxiv_2610_40428.jarzynski_of_weighted_density`.
* `eq:Wlocal`: `Papers.arxiv_2610_40428.localJumpTerm`,
  `Papers.arxiv_2610_40428.localTrajectoryWork`,
  `Papers.arxiv_2610_40428.localJumpTerm_eq_zero_of_timeReversal`,
  `Papers.arxiv_2610_40428.a_rev_eq_inflow_of_timeReversal`,
  `Papers.arxiv_2610_40428.localTrajectoryWork_eq_mul_pathWork_of_timeReversal`.
* `eq:perfect`: `Papers.arxiv_2610_40428.perfect_escort_teleport_eq`,
  `Papers.arxiv_2610_40428.work_eq_freeEnergy_diff_of_zeroDissipationPDE`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_40428

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

/-! ### 1. Differential Calculus Helpers on `EuclideanSpace ℝ (Fin d)` -/

section SpatialCalculus

variable {d : ℕ}

/-- Spatial gradient of a scalar function `f : EuclideanSpace ℝ (Fin d) → ℝ` at `z`, expanded in
the standard orthonormal basis `EuclideanSpace.single i 1`. -/
def spatialGrad (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin d, fderiv ℝ f z (EuclideanSpace.single i 1) • EuclideanSpace.single i 1

/-- Definitional expansion of `spatialGrad`. -/
theorem spatialGrad_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    spatialGrad f z =
      ∑ i : Fin d, fderiv ℝ f z (EuclideanSpace.single i 1) • EuclideanSpace.single i 1 := rfl

/-- Coordinate evaluation of `spatialGrad`. -/
@[simp, grind =]
theorem spatialGrad_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    spatialGrad f z i = fderiv ℝ f z (EuclideanSpace.single i 1) := by
  simp [spatialGrad_def, Pi.single_apply]

private lemma sum_coord_smul_single (u : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, u i • EuclideanSpace.single i (1 : ℝ) = u := by
  ext j
  simp [Pi.single_apply]

/-- Inner product with `spatialGrad f z` recovers the Fréchet derivative `fderiv ℝ f z u`. -/
@[simp]
theorem inner_spatialGrad_eq_fderiv (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, spatialGrad f z⟫ = fderiv ℝ f z u := by
  rw [spatialGrad_def, inner_sum]
  simp_rw [inner_smul_right, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
    mul_comm (fderiv ℝ f z _), ← smul_eq_mul, ← map_smul]
  rw [← map_sum, sum_coord_smul_single]

/-- Scalar-multiplication homogeneity for `spatialGrad`. -/
theorem spatialGrad_const_mul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    spatialGrad (fun w ↦ c * f w) z = c • spatialGrad f z := by
  ext i
  have hfun : (fun w ↦ c * f w) = c • f := rfl
  simp [hfun, fderiv_const_smul_field]

/-- Chain rule for the gradient of a Boltzmann exponential `w ↦ Real.exp (-β * H w)`. -/
theorem spatialGrad_exp_neg_mul {β : ℝ} {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hH : DifferentiableAt ℝ H z) :
    spatialGrad (fun w ↦ Real.exp (-β * H w)) z =
      (-β * Real.exp (-β * H z)) • spatialGrad H z := by
  have hfd : HasFDerivAt (fun w ↦ Real.exp (-β * H w))
      ((-β * Real.exp (-β * H z)) • fderiv ℝ H z) z := by
    have hmul : HasFDerivAt (fun w ↦ -β * H w) (-β • fderiv ℝ H z) z :=
      hH.hasFDerivAt.const_smul (-β)
    convert hmul.exp using 1
    rw [smul_smul, mul_comm]
  ext i
  simp only [spatialGrad_apply, hfd.fderiv, smul_apply, smul_eq_mul, PiLp.smul_apply]

/-- Spatial divergence of a vector field `u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`
at `z`, defined as the trace of `fderiv ℝ u z` in the standard orthonormal basis. -/
def spatialDiv (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, inner ℝ (EuclideanSpace.single i (1 : ℝ)) (fderiv ℝ u z (EuclideanSpace.single i 1))

/-- Definitional expansion of `spatialDiv`. -/
theorem spatialDiv_def (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    spatialDiv u z = ∑ i : Fin d,
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (fderiv ℝ u z (EuclideanSpace.single i 1)) := rfl

/-- Evaluation formula for `spatialDiv`. -/
@[simp, grind =]
theorem spatialDiv_apply (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    spatialDiv u z = ∑ i : Fin d, (fderiv ℝ u z (EuclideanSpace.single i 1)) i := by
  simp [spatialDiv_def, EuclideanSpace.inner_single_left]

/-- Subtractivity of `spatialDiv` at a common Fréchet differentiability point. -/
theorem spatialDiv_sub {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    spatialDiv (fun w ↦ u w - v w) z = spatialDiv u z - spatialDiv v z := by
  simp only [spatialDiv_def, fderiv_fun_sub hu hv, sub_apply, inner_sub_right,
    Finset.sum_sub_distrib]

/-- Constant scalar homogeneity of `spatialDiv`. -/
theorem spatialDiv_const_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (fun w ↦ c • u w) z = c * spatialDiv u z := by
  have hfun : (fun w ↦ c • u w) = c • u := rfl
  rw [spatialDiv_def, spatialDiv_def, hfun, fderiv_const_smul_field]
  simp only [Pi.smul_apply, smul_apply, inner_smul_right, Finset.mul_sum]

/-- Product rule for the spatial divergence of a scalar multiple of a vector field:
`spatialDiv (fun z ↦ f z • u z) z = f z * spatialDiv u z + ⟪u z, spatialGrad f z⟫`. -/
theorem spatialDiv_smul {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {z : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f z) (hu : DifferentiableAt ℝ u z) :
    spatialDiv (fun w ↦ f w • u w) z =
      f z * spatialDiv u z + ⟪u z, spatialGrad f z⟫ := by
  have hfd : fderiv ℝ (fun w ↦ f w • u w) z =
      f z • fderiv ℝ u z + (fderiv ℝ f z).smulRight (u z) :=
    fderiv_fun_smul hf hu
  rw [spatialDiv_def, spatialDiv_def, spatialGrad_def, hfd]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_right,
    inner_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum, EuclideanSpace.inner_single_left,
    map_one, one_mul, inner_sum, EuclideanSpace.inner_single_right, conj_trivial, mul_comm]

end SpatialCalculus

/-! ### 2. Teleported Fokker–Planck Operator and Generalized Derivative -/

section TeleportedOperators

variable {d : ℕ}

/-- State-dependent jump transition rate kernel `k_λ(z → z') = a(z, λ) * q(z, λ, z')`. -/
def jumpKernel (a : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (z z' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  a z lam * q z lam z'

/-- Definitional expansion of `jumpKernel`. -/
theorem jumpKernel_def (a : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (z z' : EuclideanSpace ℝ (Fin d)) :
    jumpKernel a q lam z z' = a z lam * q z lam z' := rfl

/-- Evaluation formula for `jumpKernel`. -/
@[simp, grind =]
theorem jumpKernel_apply (a : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (z z' : EuclideanSpace ℝ (Fin d)) :
    jumpKernel a q lam z z' = a z lam * q z lam z' := rfl

/-- Master-equation jump operator `∫ z', [k(z', z) * f(z') - k(z, z') * f(z)] dν(z')`. -/
def jumpOp (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z', (k z' z * f z' - k z z' * f z) ∂ν

/-- Definitional expansion of `jumpOp`. -/
theorem jumpOp_def (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    jumpOp ν k f z = ∫ z', (k z' z * f z' - k z z' * f z) ∂ν := rfl

/-- Evaluation formula for `jumpOp`. -/
@[simp, grind =]
theorem jumpOp_apply (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    jumpOp ν k f z = ∫ z', (k z' z * f z' - k z z' * f z) ∂ν := rfl

/-- When the outgoing jump kernel factors as `a z * q z z'` with normalized landing density
`∫ z', q z z' ∂ν = 1`, the jump operator splits into inflow minus outflow rate `a z * f z`. -/
theorem jumpOp_eq_inflow_sub {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {a : EuclideanSpace ℝ (Fin d) → ℝ}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hk : ∀ z', k z z' = a z * q z z')
    (hq_norm : ∫ z', q z z' ∂ν = 1)
    (hk_int : Integrable (fun z' ↦ k z' z * f z') ν)
    (hq_int : Integrable (fun z' ↦ q z z') ν) :
    jumpOp ν k f z = (∫ z', k z' z * f z' ∂ν) - a z * f z := by
  have hout_int : Integrable (fun z' ↦ k z z' * f z) ν := by
    refine (hq_int.const_mul (a z * f z)).congr (ae_of_all ν fun z' ↦ ?_)
    dsimp only
    rw [hk z']
    ring
  rw [jumpOp_def, integral_sub hk_int hout_int]
  congr 1
  calc ∫ z', k z z' * f z ∂ν
      = ∫ z', (a z * f z) * q z z' ∂ν := by
          refine integral_congr_ae (ae_of_all ν fun z' ↦ ?_)
          dsimp only
          rw [hk z']
          ring
    _ = (a z * f z) * ∫ z', q z z' ∂ν := integral_const_mul _ _
    _ = a z * f z := by rw [hq_norm, mul_one]

/-- Linearity (subtractivity) of `jumpOp` under integrability of both arguments. -/
theorem jumpOp_sub {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hin₁ : Integrable (fun z' ↦ k z' z * f₁ z') ν)
    (hin₂ : Integrable (fun z' ↦ k z' z * f₂ z') ν)
    (hout : Integrable (fun z' ↦ k z z') ν) :
    jumpOp ν k (fun w ↦ f₁ w - f₂ w) z = jumpOp ν k f₁ z - jumpOp ν k f₂ z := by
  have hi₁ : Integrable (fun z' ↦ k z' z * f₁ z' - k z z' * f₁ z) ν :=
    hin₁.sub (hout.mul_const _)
  have hi₂ : Integrable (fun z' ↦ k z' z * f₂ z' - k z z' * f₂ z) ν :=
    hin₂.sub (hout.mul_const _)
  rw [jumpOp_def, jumpOp_def, jumpOp_def, ← integral_sub hi₁ hi₂]
  refine integral_congr_ae (ae_of_all ν fun z' ↦ ?_)
  ring

/-- Right-hand side of the teleported Fokker–Planck equation at driving parameter `lam` and rate
`lam_dot`. -/
def teleportedFPOp (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (L : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam_dot lam : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  L lam f z - lam_dot * spatialDiv (fun w ↦ f w • u w lam) z +
    lam_dot * jumpOp ν (fun z₁ z₂ ↦ jumpKernel a q lam z₁ z₂) f z

/-- Definitional expansion of `teleportedFPOp`. -/
theorem teleportedFPOp_def (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (L : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam_dot lam : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    teleportedFPOp ν L u a q lam_dot lam f z =
      L lam f z - lam_dot * spatialDiv (fun w ↦ f w • u w lam) z +
        lam_dot * jumpOp ν (fun z₁ z₂ ↦ jumpKernel a q lam z₁ z₂) f z := rfl

/-- Evaluation formula for `teleportedFPOp`. -/
@[simp, grind =]
theorem teleportedFPOp_apply (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (L : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam_dot lam : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    teleportedFPOp ν L u a q lam_dot lam f z =
      L lam f z - lam_dot * spatialDiv (fun w ↦ f w • u w lam) z +
        lam_dot * jumpOp ν (fun z₁ z₂ ↦ jumpKernel a q lam z₁ z₂) f z := rfl

/-- Subtractivity of `teleportedFPOp` when the physical generator `L lam` is subtractive and
both densities are spatially differentiable and jump-integrable. -/
theorem teleportedFPOp_sub {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {L : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {a : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam_dot lam : ℝ} {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d)}
    (hL_sub : L lam (fun w ↦ f₁ w - f₂ w) z = L lam f₁ z - L lam f₂ z)
    (hf₁ : DifferentiableAt ℝ f₁ z) (hf₂ : DifferentiableAt ℝ f₂ z)
    (hu : DifferentiableAt ℝ (fun w ↦ u w lam) z)
    (hin₁ : Integrable (fun z' ↦ jumpKernel a q lam z' z * f₁ z') ν)
    (hin₂ : Integrable (fun z' ↦ jumpKernel a q lam z' z * f₂ z') ν)
    (hout : Integrable (fun z' ↦ jumpKernel a q lam z z') ν) :
    teleportedFPOp ν L u a q lam_dot lam (fun w ↦ f₁ w - f₂ w) z =
      teleportedFPOp ν L u a q lam_dot lam f₁ z -
        teleportedFPOp ν L u a q lam_dot lam f₂ z := by
  have hdiv : spatialDiv (fun w ↦ (f₁ w - f₂ w) • u w lam) z =
      spatialDiv (fun w ↦ f₁ w • u w lam) z - spatialDiv (fun w ↦ f₂ w • u w lam) z := by
    have heq : (fun w ↦ (f₁ w - f₂ w) • u w lam) =
        fun w ↦ f₁ w • u w lam - f₂ w • u w lam := by
      ext w
      simp [sub_smul]
    rw [heq]
    exact spatialDiv_sub (hf₁.smul hu) (hf₂.smul hu)
  have hjmp := jumpOp_sub hin₁ hin₂ hout
  simp only [teleportedFPOp_def, hL_sub, hdiv, hjmp]
  ring

/-- Generalized Hamiltonian derivative `δH/δλ` incorporating flow compression and teleportation
inflow/outflow corrections. -/
def genDerivH (ν : Measure (EuclideanSpace ℝ (Fin d))) (β : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun l ↦ H z l) lam +
    ⟪u z lam, spatialGrad (fun w ↦ H w lam) z⟫ -
    β⁻¹ * spatialDiv (fun w ↦ u w lam) z +
    β⁻¹ * ((∫ z', jumpKernel a q lam z' z * Real.exp (β * (H z lam - H z' lam)) ∂ν) -
      a z lam)

/-- Definitional expansion of `genDerivH`. -/
theorem genDerivH_def (ν : Measure (EuclideanSpace ℝ (Fin d))) (β : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    genDerivH ν β H u a q lam z =
      deriv (fun l ↦ H z l) lam +
        ⟪u z lam, spatialGrad (fun w ↦ H w lam) z⟫ -
        β⁻¹ * spatialDiv (fun w ↦ u w lam) z +
        β⁻¹ * ((∫ z', jumpKernel a q lam z' z *
          Real.exp (β * (H z lam - H z' lam)) ∂ν) - a z lam) := rfl

/-- Evaluation formula for `genDerivH`. -/
@[simp, grind =]
theorem genDerivH_apply (ν : Measure (EuclideanSpace ℝ (Fin d))) (β : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    genDerivH ν β H u a q lam z =
      deriv (fun l ↦ H z l) lam +
        ⟪u z lam, spatialGrad (fun w ↦ H w lam) z⟫ -
        β⁻¹ * spatialDiv (fun w ↦ u w lam) z +
        β⁻¹ * ((∫ z', jumpKernel a q lam z' z *
          Real.exp (β * (H z lam - H z' lam)) ∂ν) - a z lam) := rfl

end TeleportedOperators

/-! ### 3. Sink PDE Verification (`boltzmannSink_solves_sinkPDE`) -/

section SinkPDE

variable {d : ℕ}

/-- Unnormalized instantaneous Boltzmann density `g(z, t) = exp(-β H(z, λ(t))) / Z_A`. -/
def boltzmannSink (β : ℝ) (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (lam : ℝ → ℝ) (Z_A : ℝ) (z : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  Real.exp (-β * H z (lam t)) / Z_A

/-- Definitional expansion of `boltzmannSink`. -/
theorem boltzmannSink_def (β : ℝ) (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (lam : ℝ → ℝ) (Z_A : ℝ) (z : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    boltzmannSink β H lam Z_A z t = Real.exp (-β * H z (lam t)) / Z_A := rfl

/-- Evaluation formula for `boltzmannSink`. -/
@[simp, grind =]
theorem boltzmannSink_apply (β : ℝ) (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (lam : ℝ → ℝ) (Z_A : ℝ) (z : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    boltzmannSink β H lam Z_A z t = Real.exp (-β * H z (lam t)) / Z_A := rfl

private lemma jumpOp_exp_neg_mul_div {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ} {β lam Z : ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hq_norm : ∫ z', q z lam z' ∂ν = 1)
    (hq_int : Integrable (fun z' ↦ q z lam z') ν)
    (hk_int : Integrable (fun z' ↦ jumpKernel a q lam z' z * Real.exp (-β * H z')) ν) :
    jumpOp ν (fun z₁ z₂ ↦ jumpKernel a q lam z₁ z₂)
        (fun w ↦ Real.exp (-β * H w) / Z) z =
      ((∫ z', jumpKernel a q lam z' z * Real.exp (β * (H z - H z')) ∂ν) - a z lam) *
        (Real.exp (-β * H z) / Z) := by
  have hf_int : Integrable (fun z' ↦ jumpKernel a q lam z' z * (Real.exp (-β * H z') / Z)) ν := by
    refine (hk_int.const_mul Z⁻¹).congr (ae_of_all ν fun z' ↦ ?_)
    ring
  rw [jumpOp_eq_inflow_sub (a := fun w ↦ a w lam) (q := fun w w' ↦ q w lam w')
    (fun _ ↦ rfl) hq_norm hf_int hq_int]
  have hin : ∫ z', jumpKernel a q lam z' z * (Real.exp (-β * H z') / Z) ∂ν =
      (∫ z', jumpKernel a q lam z' z * Real.exp (β * (H z - H z')) ∂ν) *
        (Real.exp (-β * H z) / Z) := by
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all ν fun z' ↦ ?_)
    have hexp : Real.exp (β * (H z - H z')) * Real.exp (-β * H z) = Real.exp (-β * H z') := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc jumpKernel a q lam z' z * (Real.exp (-β * H z') / Z)
        = (jumpKernel a q lam z' z * Real.exp (-β * H z')) / Z := by ring
      _ = (jumpKernel a q lam z' z * (Real.exp (β * (H z - H z')) * Real.exp (-β * H z))) / Z := by
            rw [hexp]
      _ = jumpKernel a q lam z' z * Real.exp (β * (H z - H z')) * (Real.exp (-β * H z) / Z) := by
            ring
  rw [hin]
  ring

/-- The unnormalized Boltzmann density `boltzmannSink` satisfies the teleported Fokker–Planck
sink PDE whenever `L` preserves the equilibrium Boltzmann factor and scales homogeneously. -/
theorem boltzmannSink_solves_sinkPDE {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {L : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {a : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : ℝ → ℝ} {β Z_A t lam_dot dHl : ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hβ : β ≠ 0) (hZ : Z_A ≠ 0)
    (hlam : HasDerivAt lam lam_dot t)
    (hHl : HasDerivAt (fun l ↦ H z l) dHl (lam t))
    (hHz : DifferentiableAt ℝ (fun w ↦ H w (lam t)) z)
    (huz : DifferentiableAt ℝ (fun w ↦ u w (lam t)) z)
    (hL_eq : L (lam t) (fun w ↦ Real.exp (-β * H w (lam t))) z = 0)
    (hL_hom : ∀ f, L (lam t) (fun w ↦ Z_A⁻¹ * f w) z = Z_A⁻¹ * L (lam t) f z)
    (hq_norm : ∫ z', q z (lam t) z' ∂ν = 1)
    (hq_int : Integrable (fun z' ↦ q z (lam t) z') ν)
    (hk_int : Integrable
      (fun z' ↦ jumpKernel a q (lam t) z' z * Real.exp (-β * H z' (lam t))) ν) :
    HasDerivAt (fun s ↦ boltzmannSink β H lam Z_A z s)
      (teleportedFPOp ν L u a q lam_dot (lam t) (fun w ↦ boltzmannSink β H lam Z_A w t) z -
        β * lam_dot * genDerivH ν β H u a q (lam t) z * boltzmannSink β H lam Z_A z t) t := by
  have _ := hZ
  have hcomp : HasDerivAt (fun s ↦ H z (lam s)) (dHl * lam_dot) t := hHl.comp t hlam
  have hdt : HasDerivAt (fun s ↦ boltzmannSink β H lam Z_A z s)
      ((-β * (dHl * lam_dot)) * Real.exp (-β * H z (lam t)) / Z_A) t := by
    have hmul : HasDerivAt (fun s ↦ -β * H z (lam s)) (-β * (dHl * lam_dot)) t :=
      hcomp.const_mul (-β)
    unfold boltzmannSink
    exact (hmul.exp.div_const Z_A).congr_deriv (by ring)
  refine hdt.congr_deriv ?_
  have hL_sink : L (lam t) (fun w ↦ boltzmannSink β H lam Z_A w t) z = 0 := by
    have hfun : (fun w ↦ boltzmannSink β H lam Z_A w t) =
        fun w ↦ Z_A⁻¹ * Real.exp (-β * H w (lam t)) := by
      ext w
      simp [div_eq_inv_mul]
    rw [hfun, hL_hom, hL_eq, mul_zero]
  have hdiff_sink : DifferentiableAt ℝ (fun w ↦ boltzmannSink β H lam Z_A w t) z := by
    have hfun : (fun w ↦ boltzmannSink β H lam Z_A w t) =
        fun w ↦ Real.exp (-β * H w (lam t)) * Z_A⁻¹ := by
      ext w
      simp [div_eq_mul_inv]
    rw [hfun]
    exact ((hHz.const_mul (-β)).exp).mul_const Z_A⁻¹
  have hgrad_sink : spatialGrad (fun w ↦ boltzmannSink β H lam Z_A w t) z =
      (-β * boltzmannSink β H lam Z_A z t) • spatialGrad (fun w ↦ H w (lam t)) z := by
    have hfun : (fun w ↦ boltzmannSink β H lam Z_A w t) =
        fun w ↦ Z_A⁻¹ * Real.exp (-β * H w (lam t)) := by
      ext w
      simp [div_eq_inv_mul]
    rw [hfun, spatialGrad_const_mul, spatialGrad_exp_neg_mul hHz, smul_smul]
    congr 1
    simp only [boltzmannSink_def, div_eq_inv_mul]
    ring
  have hdiv_sink :
      spatialDiv (fun w ↦ boltzmannSink β H lam Z_A w t • u w (lam t)) z =
        boltzmannSink β H lam Z_A z t * spatialDiv (fun w ↦ u w (lam t)) z -
          β * boltzmannSink β H lam Z_A z t *
            ⟪u z (lam t), spatialGrad (fun w ↦ H w (lam t)) z⟫ := by
    rw [spatialDiv_smul hdiff_sink huz, hgrad_sink, inner_smul_right]
    ring
  have hjump_sink :
      jumpOp ν (fun z₁ z₂ ↦ jumpKernel a q (lam t) z₁ z₂)
          (fun w ↦ boltzmannSink β H lam Z_A w t) z =
        ((∫ z', jumpKernel a q (lam t) z' z *
          Real.exp (β * (H z (lam t) - H z' (lam t))) ∂ν) - a z (lam t)) *
          boltzmannSink β H lam Z_A z t := by
    simpa [boltzmannSink_def] using
      jumpOp_exp_neg_mul_div (Z := Z_A) hq_norm hq_int hk_int
  have hderiv_H : deriv (fun l ↦ H z l) (lam t) = dHl := hHl.deriv
  rw [teleportedFPOp_def, hL_sink, hdiv_sink, hjump_sink, genDerivH_def, hderiv_H,
    boltzmannSink_def]
  field_simp [hβ]
  ring

end SinkPDE

/-! ### 4. Sink PDE $L^2$-Uniqueness via Grönwall and the Jarzynski Identity -/

section GronwallAndJarzynski

variable {d : ℕ}

/-- Grönwall $L^2$-vanishing principle: if `E₂(t) = ∫ z, h(z, t)^2 dν` starts at zero, is
continuous on `[0, τ]`, and has right derivative on `[0, τ)` bounded by `C * E₂(t)`, then
`E₂(t) = 0` for every `t ∈ [0, τ]`. -/
theorem l2_energy_eq_zero_of_gronwall {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {E' : ℝ → ℝ} {τ C : ℝ}
    (h0 : ∀ z, h z 0 = 0)
    (hE_cont : ContinuousOn (fun t ↦ ∫ z, h z t ^ 2 ∂ν) (Set.Icc 0 τ))
    (hE_deriv : ∀ t ∈ Set.Ico 0 τ,
      HasDerivWithinAt (fun s ↦ ∫ z, h z s ^ 2 ∂ν) (E' t) (Set.Ici t) t)
    (hE_bound : ∀ t ∈ Set.Ico 0 τ, E' t ≤ C * ∫ z, h z t ^ 2 ∂ν) :
    ∀ t ∈ Set.Icc 0 τ, ∫ z, h z t ^ 2 ∂ν = 0 := by
  let E₂ : ℝ → ℝ := fun t ↦ ∫ z, h z t ^ 2 ∂ν
  have hliminf : ∀ t ∈ Set.Ico 0 τ, ∀ r, E' t < r →
      ∃ᶠ s in 𝓝[>] t, (s - t)⁻¹ * (E₂ s - E₂ t) < r := by
    intro t ht r hr
    refine ((hE_deriv t ht).liminf_right_slope_le hr).mono fun s hs ↦ ?_
    rw [slope_def_field, div_eq_inv_mul] at hs
    exact hs
  have hE0 : E₂ 0 ≤ 0 := by
    simp [E₂, h0]
  have hbound : ∀ t ∈ Set.Ico 0 τ, E' t ≤ C * E₂ t + 0 := fun t ht ↦ by
    simpa only [add_zero] using hE_bound t ht
  have hle := le_gronwallBound_of_liminf_deriv_right_le hE_cont hliminf hE0 hbound
  intro t ht
  have hupper : E₂ t ≤ 0 := by
    simpa [gronwallBound_ε0_δ0] using hle t ht
  have hlower : 0 ≤ E₂ t := integral_nonneg fun z ↦ sq_nonneg (h z t)
  exact le_antisymm hupper hlower

/-- Differentiation under the integral sign for the $L^2$ energy `t ↦ ∫ z, h(z, t)^2 dν` via
dominated convergence (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`). -/
theorem hasDerivAt_l2_sq_integral_of_dominated {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {h dh : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {bound : EuclideanSpace ℝ (Fin d) → ℝ}
    {s : Set ℝ} {t₀ : ℝ}
    (hs : s ∈ 𝓝 t₀)
    (h_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun z ↦ h z t ^ 2) ν)
    (h_int : Integrable (fun z ↦ h z t₀ ^ 2) ν)
    (h_deriv_meas : AEStronglyMeasurable (fun z ↦ 2 * (h z t₀ * dh z t₀)) ν)
    (h_bound : ∀ᵐ z ∂ν, ∀ t ∈ s, ‖2 * (h z t * dh z t)‖ ≤ bound z)
    (h_bound_int : Integrable bound ν)
    (h_diff : ∀ᵐ z ∂ν, ∀ t ∈ s, HasDerivAt (fun r ↦ h z r) (dh z t) t) :
    Integrable (fun z ↦ 2 * (h z t₀ * dh z t₀)) ν ∧
      HasDerivAt (fun t ↦ ∫ z, h z t ^ 2 ∂ν) (2 * ∫ z, h z t₀ * dh z t₀ ∂ν) t₀ := by
  have h_sq_diff : ∀ᵐ z ∂ν, ∀ t ∈ s,
      HasDerivAt (fun r ↦ h z r ^ 2) (2 * (h z t * dh z t)) t := by
    refine h_diff.mono fun z hz t ht ↦ ?_
    convert (hz t ht).pow 2 using 1
    ring
  obtain ⟨hint, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs h_meas h_int h_deriv_meas h_bound h_bound_int h_sq_diff
  refine ⟨hint, ?_⟩
  convert hder using 1
  rw [← integral_const_mul]

/-- $L^2$-uniqueness of solutions to the linear teleported Fokker–Planck sink PDE on `[0, τ]`:
any two solutions agreeing at `t = 0`, for which the spatial operator satisfies an $L^2$
dissipativity bound and the sink coefficient is bounded above, coincide `ν`-a.e. at every
`t ∈ [0, τ]`. -/
theorem sinkPDE_uniqueness_gronwall {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {L : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {a : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam lam_dot : ℝ → ℝ} {β τ C₁ C₂ : ℝ}
    {g₁ g₂ dh₁ dh₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (h0 : ∀ z, g₁ z 0 = g₂ z 0)
    (hg₁_pde : ∀ t ∈ Set.Ico 0 τ, ∀ z,
      dh₁ z t = teleportedFPOp ν L u a q (lam_dot t) (lam t) (fun w ↦ g₁ w t) z -
        β * lam_dot t * genDerivH ν β H u a q (lam t) z * g₁ z t)
    (hg₂_pde : ∀ t ∈ Set.Ico 0 τ, ∀ z,
      dh₂ z t = teleportedFPOp ν L u a q (lam_dot t) (lam t) (fun w ↦ g₂ w t) z -
        β * lam_dot t * genDerivH ν β H u a q (lam t) z * g₂ z t)
    (hL_sub : ∀ t ∈ Set.Ico 0 τ, ∀ z,
      L (lam t) (fun w ↦ g₁ w t - g₂ w t) z =
        L (lam t) (fun w ↦ g₁ w t) z - L (lam t) (fun w ↦ g₂ w t) z)
    (hg₁_diff : ∀ t ∈ Set.Ico 0 τ, ∀ z, DifferentiableAt ℝ (fun w ↦ g₁ w t) z)
    (hg₂_diff : ∀ t ∈ Set.Ico 0 τ, ∀ z, DifferentiableAt ℝ (fun w ↦ g₂ w t) z)
    (hu_diff : ∀ t ∈ Set.Ico 0 τ, ∀ z, DifferentiableAt ℝ (fun w ↦ u w (lam t)) z)
    (hkin₁ : ∀ t ∈ Set.Ico 0 τ, ∀ z,
      Integrable (fun z' ↦ jumpKernel a q (lam t) z' z * g₁ z' t) ν)
    (hkin₂ : ∀ t ∈ Set.Ico 0 τ, ∀ z,
      Integrable (fun z' ↦ jumpKernel a q (lam t) z' z * g₂ z' t) ν)
    (hkout : ∀ t ∈ Set.Ico 0 τ, ∀ z,
      Integrable (fun z' ↦ jumpKernel a q (lam t) z z') ν)
    (hE_cont : ContinuousOn (fun t ↦ ∫ z, (g₁ z t - g₂ z t) ^ 2 ∂ν) (Set.Icc 0 τ))
    (hE_deriv : ∀ t ∈ Set.Ico 0 τ,
      HasDerivWithinAt (fun s ↦ ∫ z, (g₁ z s - g₂ z s) ^ 2 ∂ν)
        (2 * ∫ z, (g₁ z t - g₂ z t) * (dh₁ z t - dh₂ z t) ∂ν) (Set.Ici t) t)
    (h_sq_int : ∀ t ∈ Set.Icc 0 τ, Integrable (fun z ↦ (g₁ z t - g₂ z t) ^ 2) ν)
    (hFP_int : ∀ t ∈ Set.Ico 0 τ,
      Integrable (fun z ↦ (g₁ z t - g₂ z t) *
        teleportedFPOp ν L u a q (lam_dot t) (lam t) (fun w ↦ g₁ w t - g₂ w t) z) ν)
    (hSink_int : ∀ t ∈ Set.Ico 0 τ,
      Integrable (fun z ↦ -(β * lam_dot t * genDerivH ν β H u a q (lam t) z) *
        (g₁ z t - g₂ z t) ^ 2) ν)
    (hFP_diss : ∀ t ∈ Set.Ico 0 τ,
      ∫ z, (g₁ z t - g₂ z t) *
        teleportedFPOp ν L u a q (lam_dot t) (lam t) (fun w ↦ g₁ w t - g₂ w t) z ∂ν ≤
          C₁ * ∫ z, (g₁ z t - g₂ z t) ^ 2 ∂ν)
    (hSink_bound : ∀ t ∈ Set.Ico 0 τ, ∀ z,
      -(β * lam_dot t * genDerivH ν β H u a q (lam t) z) ≤ C₂) :
    (∀ t ∈ Set.Icc 0 τ, ∫ z, (g₁ z t - g₂ z t) ^ 2 ∂ν = 0) ∧
      (∀ t ∈ Set.Icc 0 τ, ∀ᵐ z ∂ν, g₁ z t = g₂ z t) := by
  let h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun z t ↦ g₁ z t - g₂ z t
  let E' : ℝ → ℝ := fun t ↦ 2 * ∫ z, h z t * (dh₁ z t - dh₂ z t) ∂ν
  have hh0 : ∀ z, h z 0 = 0 := fun z ↦ sub_eq_zero.mpr (h0 z)
  have hE_bound : ∀ t ∈ Set.Ico 0 τ, E' t ≤ (2 * (C₁ + C₂)) * ∫ z, h z t ^ 2 ∂ν := by
    intro t ht
    have h_pde_diff : ∀ z, h z t * (dh₁ z t - dh₂ z t) =
        h z t * teleportedFPOp ν L u a q (lam_dot t) (lam t) (fun w ↦ h w t) z +
          (-(β * lam_dot t * genDerivH ν β H u a q (lam t) z) * h z t ^ 2) := by
      intro z
      have hsub := teleportedFPOp_sub (lam_dot := lam_dot t) (hL_sub t ht z)
        (hg₁_diff t ht z) (hg₂_diff t ht z) (hu_diff t ht z) (hkin₁ t ht z) (hkin₂ t ht z)
        (hkout t ht z)
      rw [hg₁_pde t ht z, hg₂_pde t ht z]
      change h z t * _ = h z t * _ + _
      rw [hsub]
      ring
    have hint_eq : ∫ z, h z t * (dh₁ z t - dh₂ z t) ∂ν =
        (∫ z, h z t * teleportedFPOp ν L u a q (lam_dot t) (lam t) (fun w ↦ h w t) z ∂ν) +
          ∫ z, -(β * lam_dot t * genDerivH ν β H u a q (lam t) z) * h z t ^ 2 ∂ν := by
      rw [← integral_add (hFP_int t ht) (hSink_int t ht)]
      exact integral_congr_ae (ae_of_all ν h_pde_diff)
    have h_sink_le :
        ∫ z, -(β * lam_dot t * genDerivH ν β H u a q (lam t) z) * h z t ^ 2 ∂ν ≤
          C₂ * ∫ z, h z t ^ 2 ∂ν := by
      rw [← integral_const_mul]
      refine integral_mono (hSink_int t ht) ((h_sq_int t (Ico_subset_Icc_self ht)).const_mul C₂)
        fun z ↦ ?_
      exact mul_le_mul_of_nonneg_right (hSink_bound t ht z) (sq_nonneg _)
    have h_sum_le :
        ∫ z, h z t * (dh₁ z t - dh₂ z t) ∂ν ≤ (C₁ + C₂) * ∫ z, h z t ^ 2 ∂ν := by
      rw [hint_eq]
      linarith [hFP_diss t ht, h_sink_le]
    dsimp only [E']
    linarith
  have hzero := l2_energy_eq_zero_of_gronwall hh0 hE_cont hE_deriv hE_bound
  refine ⟨hzero, fun t ht ↦ ?_⟩
  have hsq_ae : ∀ᵐ z ∂ν, (g₁ z t - g₂ z t) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all ν fun z ↦ sq_nonneg _) (h_sq_int t ht)).mp
      (hzero t ht)
  exact hsq_ae.mono fun z hz ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- Partition function `Z(λ) = ∫ w, exp(-β H(w, λ)) dν(w)`. -/
def partitionFn (ν : Measure (EuclideanSpace ℝ (Fin d))) (β : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (lam : ℝ) : ℝ :=
  ∫ w, Real.exp (-β * H w lam) ∂ν

/-- Definitional expansion of `partitionFn`. -/
theorem partitionFn_def (ν : Measure (EuclideanSpace ℝ (Fin d))) (β : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (lam : ℝ) :
    partitionFn ν β H lam = ∫ w, Real.exp (-β * H w lam) ∂ν := rfl

/-- Evaluation formula for `partitionFn`. -/
@[simp, grind =]
theorem partitionFn_apply (ν : Measure (EuclideanSpace ℝ (Fin d))) (β : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (lam : ℝ) :
    partitionFn ν β H lam = ∫ w, Real.exp (-β * H w lam) ∂ν := rfl

/-- Equilibrium Boltzmann probability density `p_eq(z, λ) = exp(-β H(z, λ)) / Z(λ)`. -/
def pEq (ν : Measure (EuclideanSpace ℝ (Fin d))) (β : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (lam : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-β * H z lam) / ∫ w, Real.exp (-β * H w lam) ∂ν

/-- Definitional expansion of `pEq`. -/
theorem pEq_def (ν : Measure (EuclideanSpace ℝ (Fin d))) (β : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (lam : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    pEq ν β H lam z = Real.exp (-β * H z lam) / ∫ w, Real.exp (-β * H w lam) ∂ν := rfl

/-- Evaluation formula for `pEq`. -/
@[simp, grind =]
theorem pEq_apply (ν : Measure (EuclideanSpace ℝ (Fin d))) (β : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (lam : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    pEq ν β H lam z = Real.exp (-β * H z lam) / ∫ w, Real.exp (-β * H w lam) ∂ν := rfl

/-- Helmholtz free energy `F(λ) = -β⁻¹ * log (∫ w, exp(-β H(w, λ)) dν(w))`. -/
def freeEnergy (ν : Measure (EuclideanSpace ℝ (Fin d))) (β : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (lam : ℝ) : ℝ :=
  -β⁻¹ * Real.log (∫ w, Real.exp (-β * H w lam) ∂ν)

/-- Definitional expansion of `freeEnergy`. -/
theorem freeEnergy_def (ν : Measure (EuclideanSpace ℝ (Fin d))) (β : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (lam : ℝ) :
    freeEnergy ν β H lam = -β⁻¹ * Real.log (∫ w, Real.exp (-β * H w lam) ∂ν) := rfl

/-- Evaluation formula for `freeEnergy`. -/
@[simp, grind =]
theorem freeEnergy_apply (ν : Measure (EuclideanSpace ℝ (Fin d))) (β : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (lam : ℝ) :
    freeEnergy ν β H lam = -β⁻¹ * Real.log (∫ w, Real.exp (-β * H w lam) ∂ν) := rfl

/-- Nonequilibrium Jarzynski–teleportation identity: if the weighted path density `g(z, τ)`
coincides `ν`-a.e. with `exp(-β H(z, λ(τ))) / Z_A` and integrates to `𝔼[exp(-β W)]`, then
`𝔼[exp(-β W)] = Z_B / Z_A = exp(-β ΔF)`. -/
theorem jarzynski_of_weighted_density {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω}
    {W : Ω → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {lam : ℝ → ℝ} {β τ : ℝ}
    (hβ : β ≠ 0)
    (hZA : 0 < partitionFn ν β H (lam 0))
    (hZB : 0 < partitionFn ν β H (lam τ))
    (hFK : ∀ᵐ z ∂ν, g z τ = Real.exp (-β * H z (lam τ)) / partitionFn ν β H (lam 0))
    (hExp : ∫ z, g z τ ∂ν = ∫ ω, Real.exp (-β * W ω) ∂P) :
    ∫ ω, Real.exp (-β * W ω) ∂P = partitionFn ν β H (lam τ) / partitionFn ν β H (lam 0) ∧
      ∫ ω, Real.exp (-β * W ω) ∂P =
        Real.exp (-β * (freeEnergy ν β H (lam τ) - freeEnergy ν β H (lam 0))) := by
  have h1 : ∫ ω, Real.exp (-β * W ω) ∂P =
      partitionFn ν β H (lam τ) / partitionFn ν β H (lam 0) := by
    rw [← hExp, integral_congr_ae hFK, integral_div]
    simp only [partitionFn_def]
  have h2 : partitionFn ν β H (lam τ) / partitionFn ν β H (lam 0) =
      Real.exp (-β * (freeEnergy ν β H (lam τ) - freeEnergy ν β H (lam 0))) := by
    have hpow : -β * (freeEnergy ν β H (lam τ) - freeEnergy ν β H (lam 0)) =
        Real.log (partitionFn ν β H (lam τ)) - Real.log (partitionFn ν β H (lam 0)) := by
      simp only [freeEnergy_def, partitionFn_def]
      field_simp [hβ]
      ring
    rw [hpow, Real.exp_sub, Real.exp_log hZB, Real.exp_log hZA]
  exact ⟨h1, h1.trans h2⟩

end GronwallAndJarzynski

/-! ### 5. Zero-Dissipation Theorem and Time-Reversed Trajectory Work -/

section ZeroDissipationAndTimeReversal

variable {d : ℕ}

/-- **Zero-dissipation theorem**: if the flow field `u` and jump kernel `(a, q)` transport the
instantaneous equilibrium density `p_eq` along the protocol (i.e., `∂_λ p_eq + ∇·(u p_eq) =
J_λ p_eq`), then the generalized work rate `genDerivH` is spatially constant and equals
`dF/dλ`. -/
theorem perfect_escort_teleport_eq {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {a : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {β lam Z' dHl : ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hβ : β ≠ 0)
    (hZ_pos : 0 < ∫ w, Real.exp (-β * H w lam) ∂ν)
    (hZ_deriv : HasDerivAt (fun l ↦ ∫ w, Real.exp (-β * H w l) ∂ν) Z' lam)
    (hHl : HasDerivAt (fun l ↦ H z l) dHl lam)
    (hHz : DifferentiableAt ℝ (fun w ↦ H w lam) z)
    (huz : DifferentiableAt ℝ (fun w ↦ u w lam) z)
    (hq_norm : ∫ z', q z lam z' ∂ν = 1)
    (hq_int : Integrable (fun z' ↦ q z lam z') ν)
    (hk_int : Integrable (fun z' ↦ jumpKernel a q lam z' z * Real.exp (-β * H z' lam)) ν)
    (hPDE : deriv (fun l ↦ pEq ν β H l z) lam +
        spatialDiv (fun w ↦ pEq ν β H lam w • u w lam) z =
      jumpOp ν (fun z₁ z₂ ↦ jumpKernel a q lam z₁ z₂) (pEq ν β H lam) z) :
    genDerivH ν β H u a q lam z = deriv (fun l ↦ freeEnergy ν β H l) lam := by
  let Z : ℝ → ℝ := fun l ↦ ∫ w, Real.exp (-β * H w l) ∂ν
  have hZ_ne : Z lam ≠ 0 := hZ_pos.ne'
  have hp_pos : 0 < pEq ν β H lam z := div_pos (Real.exp_pos _) hZ_pos
  have hp_ne : pEq ν β H lam z ≠ 0 := hp_pos.ne'
  have hp_deriv : HasDerivAt (fun l ↦ pEq ν β H l z)
      (((-β * dHl) * Real.exp (-β * H z lam) * Z lam -
        Real.exp (-β * H z lam) * Z') / Z lam ^ 2) lam := by
    have he : HasDerivAt (fun l ↦ Real.exp (-β * H z l))
        ((-β * dHl) * Real.exp (-β * H z lam)) lam :=
      ((hHl.const_mul (-β)).exp).congr_deriv (by ring)
    exact he.div hZ_deriv hZ_ne
  have hF_deriv : HasDerivAt (fun l ↦ freeEnergy ν β H l) (-β⁻¹ * (Z' / Z lam)) lam :=
    (hZ_deriv.log hZ_ne).const_mul (-β⁻¹)
  have hp_diff : DifferentiableAt ℝ (fun w ↦ pEq ν β H lam w) z := by
    have hfun : (fun w ↦ pEq ν β H lam w) =
        fun w ↦ Real.exp (-β * H w lam) * (Z lam)⁻¹ := by
      ext w
      simp [Z, div_eq_mul_inv]
    rw [hfun]
    exact ((hHz.const_mul (-β)).exp).mul_const (Z lam)⁻¹
  have hgrad_p : spatialGrad (fun w ↦ pEq ν β H lam w) z =
      (-β * pEq ν β H lam z) • spatialGrad (fun w ↦ H w lam) z := by
    have hfun : (fun w ↦ pEq ν β H lam w) =
        fun w ↦ (Z lam)⁻¹ * Real.exp (-β * H w lam) := by
      ext w
      simp [Z, div_eq_inv_mul]
    rw [hfun, spatialGrad_const_mul, spatialGrad_exp_neg_mul hHz, smul_smul]
    congr 1
    simp only [pEq_def, Z, div_eq_inv_mul]
    ring
  have hdiv_p : spatialDiv (fun w ↦ pEq ν β H lam w • u w lam) z =
      pEq ν β H lam z * spatialDiv (fun w ↦ u w lam) z -
        β * pEq ν β H lam z * ⟪u z lam, spatialGrad (fun w ↦ H w lam) z⟫ := by
    rw [spatialDiv_smul hp_diff huz, hgrad_p, inner_smul_right]
    ring
  have hjump_p :
      jumpOp ν (fun z₁ z₂ ↦ jumpKernel a q lam z₁ z₂) (pEq ν β H lam) z =
        ((∫ z', jumpKernel a q lam z' z *
          Real.exp (β * (H z lam - H z' lam)) ∂ν) - a z lam) * pEq ν β H lam z := by
    simpa [pEq_def, Z] using
      jumpOp_exp_neg_mul_div (Z := Z lam) hq_norm hq_int hk_int
  rw [hp_deriv.deriv, hdiv_p, hjump_p] at hPDE
  have hF_eq : deriv (fun l ↦ freeEnergy ν β H l) lam = -β⁻¹ * (Z' / Z lam) := hF_deriv.deriv
  have hHl_eq : deriv (fun l ↦ H z l) lam = dHl := hHl.deriv
  rw [genDerivH_def, hF_eq, hHl_eq]
  have hcancel :
      (((-β * dHl) * Real.exp (-β * H z lam) * Z lam - Real.exp (-β * H z lam) * Z') /
          Z lam ^ 2 +
        (pEq ν β H lam z * spatialDiv (fun w ↦ u w lam) z -
          β * pEq ν β H lam z * ⟪u z lam, spatialGrad (fun w ↦ H w lam) z⟫)) /
        pEq ν β H lam z =
      ((∫ z', jumpKernel a q lam z' z * Real.exp (β * (H z lam - H z' lam)) ∂ν) - a z lam) := by
    rw [hPDE]
    field_simp [hp_ne]
  have hsimp :
      (((-β * dHl) * Real.exp (-β * H z lam) * Z lam - Real.exp (-β * H z lam) * Z') /
          Z lam ^ 2 +
        (pEq ν β H lam z * spatialDiv (fun w ↦ u w lam) z -
          β * pEq ν β H lam z * ⟪u z lam, spatialGrad (fun w ↦ H w lam) z⟫)) /
        pEq ν β H lam z =
      -β * dHl - Z' / Z lam + spatialDiv (fun w ↦ u w lam) z -
        β * ⟪u z lam, spatialGrad (fun w ↦ H w lam) z⟫ := by
    simp only [pEq_def]
    change (((-β * dHl) * Real.exp (-β * H z lam) * Z lam - Real.exp (-β * H z lam) * Z') /
          Z lam ^ 2 +
        ((Real.exp (-β * H z lam) / Z lam) * spatialDiv (fun w ↦ u w lam) z -
          β * (Real.exp (-β * H z lam) / Z lam) *
            ⟪u z lam, spatialGrad (fun w ↦ H w lam) z⟫)) /
        (Real.exp (-β * H z lam) / Z lam) = _
    have hexp_ne : Real.exp (-β * H z lam) ≠ 0 := Real.exp_ne_zero _
    field_simp [hZ_ne, hexp_ne]
    ring
  rw [hsimp] at hcancel
  rw [← hcancel]
  field_simp [hβ]
  ring

/-- Accumulated trajectory work `w_t = ∫_{0}^{t} λ̇(s) (δH/δλ)(z_s, λ_s) ds`. -/
def pathWork (ν : Measure (EuclideanSpace ℝ (Fin d))) (β : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ → ℝ) (traj : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, deriv lam s * genDerivH ν β H u a q (lam s) (traj s)

/-- Definitional expansion of `pathWork`. -/
theorem pathWork_def (ν : Measure (EuclideanSpace ℝ (Fin d))) (β : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ → ℝ) (traj : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    pathWork ν β H u a q lam traj t =
      ∫ s in (0 : ℝ)..t, deriv lam s * genDerivH ν β H u a q (lam s) (traj s) := rfl

/-- Evaluation formula for `pathWork`. -/
@[simp, grind =]
theorem pathWork_apply (ν : Measure (EuclideanSpace ℝ (Fin d))) (β : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ → ℝ) (traj : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    pathWork ν β H u a q lam traj t =
      ∫ s in (0 : ℝ)..t, deriv lam s * genDerivH ν β H u a q (lam s) (traj s) := rfl

/-- **Trajectory zero dissipation**: if `genDerivH` equals `dF/dλ` everywhere along `(traj t,
lam t)` for `t ∈ [0, τ]`, then the trajectory work equals the exact free energy difference
`F(λ(τ)) - F(λ(0))`. -/
theorem work_eq_freeEnergy_diff_of_perfect {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {a : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : ℝ → ℝ} {traj : ℝ → EuclideanSpace ℝ (Fin d)} {β τ : ℝ}
    (hτ : 0 ≤ τ)
    (hlam : ∀ t ∈ Set.Icc 0 τ, DifferentiableAt ℝ lam t)
    (hF : ∀ t ∈ Set.Icc 0 τ, DifferentiableAt ℝ (fun l ↦ freeEnergy ν β H l) (lam t))
    (hperf : ∀ t ∈ Set.Icc 0 τ,
      genDerivH ν β H u a q (lam t) (traj t) = deriv (fun l ↦ freeEnergy ν β H l) (lam t))
    (hint : IntervalIntegrable
      (fun s ↦ deriv lam s * genDerivH ν β H u a q (lam s) (traj s)) volume 0 τ) :
    pathWork ν β H u a q lam traj τ =
      freeEnergy ν β H (lam τ) - freeEnergy ν β H (lam 0) := by
  have hderiv : ∀ t ∈ Set.uIcc 0 τ,
      HasDerivAt (fun s ↦ freeEnergy ν β H (lam s))
        (deriv lam t * genDerivH ν β H u a q (lam t) (traj t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hτ] at ht
    rw [hperf t ht, mul_comm]
    exact (hF t ht).hasDerivAt.comp t (hlam t ht).hasDerivAt
  rw [pathWork_def]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Trajectory zero dissipation directly from the zero-dissipation PDE along a trajectory. -/
theorem work_eq_freeEnergy_diff_of_zeroDissipationPDE {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {a : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : ℝ → ℝ} {traj : ℝ → EuclideanSpace ℝ (Fin d)} {β τ : ℝ}
    (hβ : β ≠ 0) (hτ : 0 ≤ τ)
    (hlam : ∀ t ∈ Set.Icc 0 τ, DifferentiableAt ℝ lam t)
    (hZ_pos : ∀ t ∈ Set.Icc 0 τ, 0 < ∫ w, Real.exp (-β * H w (lam t)) ∂ν)
    (hZ_diff : ∀ t ∈ Set.Icc 0 τ,
      DifferentiableAt ℝ (fun l ↦ ∫ w, Real.exp (-β * H w l) ∂ν) (lam t))
    (hHl_diff : ∀ t ∈ Set.Icc 0 τ, DifferentiableAt ℝ (fun l ↦ H (traj t) l) (lam t))
    (hHz_diff : ∀ t ∈ Set.Icc 0 τ, DifferentiableAt ℝ (fun w ↦ H w (lam t)) (traj t))
    (huz_diff : ∀ t ∈ Set.Icc 0 τ, DifferentiableAt ℝ (fun w ↦ u w (lam t)) (traj t))
    (hq_norm : ∀ t ∈ Set.Icc 0 τ, ∫ z', q (traj t) (lam t) z' ∂ν = 1)
    (hq_int : ∀ t ∈ Set.Icc 0 τ, Integrable (fun z' ↦ q (traj t) (lam t) z') ν)
    (hk_int : ∀ t ∈ Set.Icc 0 τ, Integrable
      (fun z' ↦ jumpKernel a q (lam t) z' (traj t) * Real.exp (-β * H z' (lam t))) ν)
    (hPDE : ∀ t ∈ Set.Icc 0 τ,
      deriv (fun l ↦ pEq ν β H l (traj t)) (lam t) +
          spatialDiv (fun w ↦ pEq ν β H (lam t) w • u w (lam t)) (traj t) =
        jumpOp ν (fun z₁ z₂ ↦ jumpKernel a q (lam t) z₁ z₂) (pEq ν β H (lam t)) (traj t))
    (hint : IntervalIntegrable
      (fun s ↦ deriv lam s * genDerivH ν β H u a q (lam s) (traj s)) volume 0 τ) :
    pathWork ν β H u a q lam traj τ =
      freeEnergy ν β H (lam τ) - freeEnergy ν β H (lam 0) := by
  have hF : ∀ t ∈ Set.Icc 0 τ, DifferentiableAt ℝ (fun l ↦ freeEnergy ν β H l) (lam t) := by
    intro t ht
    exact ((hZ_diff t ht).log (hZ_pos t ht).ne').const_mul (-β⁻¹)
  have hperf : ∀ t ∈ Set.Icc 0 τ,
      genDerivH ν β H u a q (lam t) (traj t) = deriv (fun l ↦ freeEnergy ν β H l) (lam t) := by
    intro t ht
    exact perfect_escort_teleport_eq hβ (hZ_pos t ht) (hZ_diff t ht).hasDerivAt
      (hHl_diff t ht).hasDerivAt (hHz_diff t ht) (huz_diff t ht)
      (hq_norm t ht) (hq_int t ht) (hk_int t ht) (hPDE t ht)
  exact work_eq_freeEnergy_diff_of_perfect hτ hlam hF hperf hint

/-- Single-jump contribution to `β W` in the time-reversed local work functional for a jump
`z⁻ → z⁺` at protocol value `lam`. -/
def localJumpTerm (β : ℝ) (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (a a_rev : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (q q_rev : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (z_minus z_plus : EuclideanSpace ℝ (Fin d)) (lam : ℝ) : ℝ :=
  β * (H z_plus lam - H z_minus lam) +
    Real.log ((a z_minus lam * q z_minus lam z_plus) /
      (a_rev z_plus lam * q_rev z_plus lam z_minus))

/-- Definitional expansion of `localJumpTerm`. -/
theorem localJumpTerm_def (β : ℝ) (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (a a_rev : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (q q_rev : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (z_minus z_plus : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    localJumpTerm β H a a_rev q q_rev z_minus z_plus lam =
      β * (H z_plus lam - H z_minus lam) +
        Real.log ((a z_minus lam * q z_minus lam z_plus) /
          (a_rev z_plus lam * q_rev z_plus lam z_minus)) := rfl

/-- Evaluation formula for `localJumpTerm`. -/
@[simp, grind =]
theorem localJumpTerm_apply (β : ℝ) (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (a a_rev : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (q q_rev : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (z_minus z_plus : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    localJumpTerm β H a a_rev q q_rev z_minus z_plus lam =
      β * (H z_plus lam - H z_minus lam) +
        Real.log ((a z_minus lam * q z_minus lam z_plus) /
          (a_rev z_plus lam * q_rev z_plus lam z_minus)) := rfl

/-- Local trajectory work `β W` combining continuous escorted driving, jump-rate mismatch, and
discrete jump log-ratios along a jump list `jumps` of triples `(z⁻, z⁺, λ)`. -/
def localTrajectoryWork (β : ℝ) (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a a_rev : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (q q_rev : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ → ℝ) (traj : ℝ → EuclideanSpace ℝ (Fin d))
    (jumps : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ)) (τ : ℝ) : ℝ :=
  (β * ∫ t in (0 : ℝ)..τ, deriv lam t *
      (deriv (fun l ↦ H (traj t) l) (lam t) +
        ⟪u (traj t) (lam t), spatialGrad (fun w ↦ H w (lam t)) (traj t)⟫ -
        β⁻¹ * spatialDiv (fun w ↦ u w (lam t)) (traj t))) -
    (∫ t in (0 : ℝ)..τ, deriv lam t * (a (traj t) (lam t) - a_rev (traj t) (lam t))) +
    (jumps.map fun j ↦ localJumpTerm β H a a_rev q q_rev j.1 j.2.1 j.2.2).sum

/-- Definitional expansion of `localTrajectoryWork`. -/
theorem localTrajectoryWork_def (β : ℝ) (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a a_rev : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (q q_rev : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : ℝ → ℝ) (traj : ℝ → EuclideanSpace ℝ (Fin d))
    (jumps : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ)) (τ : ℝ) :
    localTrajectoryWork β H u a a_rev q q_rev lam traj jumps τ =
      (β * ∫ t in (0 : ℝ)..τ, deriv lam t *
          (deriv (fun l ↦ H (traj t) l) (lam t) +
            ⟪u (traj t) (lam t), spatialGrad (fun w ↦ H w (lam t)) (traj t)⟫ -
            β⁻¹ * spatialDiv (fun w ↦ u w (lam t)) (traj t))) -
        (∫ t in (0 : ℝ)..τ, deriv lam t * (a (traj t) (lam t) - a_rev (traj t) (lam t))) +
        (jumps.map fun j ↦ localJumpTerm β H a a_rev q q_rev j.1 j.2.1 j.2.2).sum := rfl

private lemma pEq_div_pEq_eq_exp {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {β : ℝ} {H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {lam : ℝ}
    {z z' : EuclideanSpace ℝ (Fin d)}
    (hZ_pos : 0 < ∫ w, Real.exp (-β * H w lam) ∂ν) :
    pEq ν β H lam z / pEq ν β H lam z' = Real.exp (β * (H z' lam - H z lam)) := by
  have hZ_ne : (∫ w, Real.exp (-β * H w lam) ∂ν) ≠ 0 := hZ_pos.ne'
  rw [pEq_def, pEq_def, div_div_div_cancel_right₀ hZ_ne, ← Real.exp_sub]
  congr 1
  ring

/-- When reverse jumps satisfy exact time-reversal balance against `pEq`, every discrete jump
term in the local work functional vanishes identically. -/
theorem localJumpTerm_eq_zero_of_timeReversal {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {a a_rev : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {q q_rev : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {β lam : ℝ} {z z' : EuclideanSpace ℝ (Fin d)}
    (hZ_pos : 0 < ∫ w, Real.exp (-β * H w lam) ∂ν)
    (hfwd_pos : 0 < a z lam * q z lam z')
    (hrev : a_rev z' lam * q_rev z' lam z =
      a z lam * q z lam z' * (pEq ν β H lam z / pEq ν β H lam z')) :
    β * (H z' lam - H z lam) +
      Real.log ((a z lam * q z lam z') / (a_rev z' lam * q_rev z' lam z)) = 0 := by
  rw [hrev, pEq_div_pEq_eq_exp hZ_pos]
  have hne : a z lam * q z lam z' ≠ 0 := hfwd_pos.ne'
  have hratio : (a z lam * q z lam z') /
      (a z lam * q z lam z' * Real.exp (β * (H z' lam - H z lam))) =
      Real.exp (-(β * (H z' lam - H z lam))) := by
    rw [Real.exp_neg, div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [hratio, Real.log_exp]
  ring

/-- Integrating the time-reversed jump rate against normalized `q_rev` shows that `a_rev z' lam`
equals the exact inflow integral appearing in `genDerivH`. -/
theorem a_rev_eq_inflow_of_timeReversal {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {a a_rev : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {q q_rev : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {β lam : ℝ} {z' : EuclideanSpace ℝ (Fin d)}
    (hZ_pos : 0 < ∫ w, Real.exp (-β * H w lam) ∂ν)
    (hq_rev_norm : ∫ z, q_rev z' lam z ∂ν = 1)
    (hrev : ∀ z, a_rev z' lam * q_rev z' lam z =
      a z lam * q z lam z' * (pEq ν β H lam z / pEq ν β H lam z')) :
    a_rev z' lam = ∫ z, jumpKernel a q lam z z' * Real.exp (β * (H z' lam - H z lam)) ∂ν := by
  calc a_rev z' lam
      = a_rev z' lam * ∫ z, q_rev z' lam z ∂ν := by rw [hq_rev_norm, mul_one]
    _ = ∫ z, a_rev z' lam * q_rev z' lam z ∂ν := (integral_const_mul _ _).symm
    _ = ∫ z, jumpKernel a q lam z z' * Real.exp (β * (H z' lam - H z lam)) ∂ν := by
        refine integral_congr_ae (ae_of_all ν fun z ↦ ?_)
        dsimp only
        rw [hrev z, pEq_div_pEq_eq_exp hZ_pos, jumpKernel_def]

/-- Under time-reversal balance, `-(a z lam - a_rev z lam)` equals the inflow bracket in
`β * genDerivH`. -/
theorem neg_sub_a_rev_eq_inflow_sub {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {a a_rev : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {q q_rev : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {β lam : ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hZ_pos : 0 < ∫ w, Real.exp (-β * H w lam) ∂ν)
    (hq_rev_norm : ∫ z', q_rev z lam z' ∂ν = 1)
    (hrev : ∀ z', a_rev z lam * q_rev z lam z' =
      a z' lam * q z' lam z * (pEq ν β H lam z' / pEq ν β H lam z)) :
    -(a z lam - a_rev z lam) =
      (∫ z', jumpKernel a q lam z' z * Real.exp (β * (H z lam - H z' lam)) ∂ν) - a z lam := by
  rw [a_rev_eq_inflow_of_timeReversal hZ_pos hq_rev_norm hrev]
  ring

/-- Trajectory-by-trajectory equivalence between the time-reversed local work functional and
`β * pathWork` when reverse jumps satisfy exact time-reversal balance. -/
theorem localTrajectoryWork_eq_mul_pathWork_of_timeReversal
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {a a_rev : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {q q_rev : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : ℝ → ℝ} {traj : ℝ → EuclideanSpace ℝ (Fin d)}
    {jumps : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ)} {β τ : ℝ}
    (hβ : β ≠ 0)
    (hZ_pos : ∀ l, 0 < ∫ w, Real.exp (-β * H w l) ∂ν)
    (hq_rev_norm : ∀ z l, ∫ z', q_rev z l z' ∂ν = 1)
    (hrev : ∀ z z' l, a_rev z' l * q_rev z' l z =
      a z l * q z l z' * (pEq ν β H l z / pEq ν β H l z'))
    (hjumps_pos : ∀ j ∈ jumps, 0 < a j.1 j.2.2 * q j.1 j.2.2 j.2.1)
    (hint₁ : IntervalIntegrable
      (fun t ↦ deriv lam t *
        (deriv (fun l ↦ H (traj t) l) (lam t) +
          ⟪u (traj t) (lam t), spatialGrad (fun w ↦ H w (lam t)) (traj t)⟫ -
          β⁻¹ * spatialDiv (fun w ↦ u w (lam t)) (traj t))) volume 0 τ)
    (hint₂ : IntervalIntegrable
      (fun t ↦ deriv lam t * (a (traj t) (lam t) - a_rev (traj t) (lam t))) volume 0 τ) :
    localTrajectoryWork β H u a a_rev q q_rev lam traj jumps τ =
      β * pathWork ν β H u a q lam traj τ := by
  have hj_zero : (jumps.map fun j ↦ localJumpTerm β H a a_rev q q_rev j.1 j.2.1 j.2.2).sum = 0 := by
    refine List.sum_eq_zero fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨j, hj_mem, rfl⟩
    exact localJumpTerm_eq_zero_of_timeReversal (hZ_pos j.2.2) (hjumps_pos j hj_mem)
      (hrev j.1 j.2.1 j.2.2)
  rw [localTrajectoryWork_def, hj_zero, add_zero, pathWork_def,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hint₁.const_mul β) hint₂]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hin : -(a (traj t) (lam t) - a_rev (traj t) (lam t)) =
      (∫ z', jumpKernel a q (lam t) z' (traj t) *
        Real.exp (β * (H (traj t) (lam t) - H z' (lam t))) ∂ν) - a (traj t) (lam t) :=
    neg_sub_a_rev_eq_inflow_sub (hZ_pos (lam t)) (hq_rev_norm (traj t) (lam t))
      (fun z' ↦ hrev z' (traj t) (lam t))
  rw [genDerivH_def]
  have hmul_sub : β * (deriv lam t *
      (deriv (fun l ↦ H (traj t) l) (lam t) +
        ⟪u (traj t) (lam t), spatialGrad (fun w ↦ H w (lam t)) (traj t)⟫ -
        β⁻¹ * spatialDiv (fun w ↦ u w (lam t)) (traj t))) -
      deriv lam t * (a (traj t) (lam t) - a_rev (traj t) (lam t)) =
      deriv lam t * (β * (deriv (fun l ↦ H (traj t) l) (lam t) +
        ⟪u (traj t) (lam t), spatialGrad (fun w ↦ H w (lam t)) (traj t)⟫ -
        β⁻¹ * spatialDiv (fun w ↦ u w (lam t)) (traj t)) +
        (-(a (traj t) (lam t) - a_rev (traj t) (lam t)))) := by
    ring
  rw [hmul_sub, hin]
  field_simp [hβ]

end ZeroDissipationAndTimeReversal

/-! ### 6. Concrete Non-Degenerate Physical Generator Witness (Overdamped Langevin) -/

section LangevinWitness

/-- One-dimensional overdamped Langevin Fokker–Planck operator on `ℝ`:
`(L_λ f)(z) = ∂_z (f(z) ∂_z H(z, λ) + β⁻¹ ∂_z f(z))`. -/
def langevinFP (β : ℝ) (H : ℝ → ℝ → ℝ) (lam : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (fun w ↦ f w * deriv (fun x ↦ H x lam) w + β⁻¹ * deriv f w) z

/-- Definitional expansion of `langevinFP`. -/
theorem langevinFP_def (β : ℝ) (H : ℝ → ℝ → ℝ) (lam : ℝ) (f : ℝ → ℝ) (z : ℝ) :
    langevinFP β H lam f z =
      deriv (fun w ↦ f w * deriv (fun x ↦ H x lam) w + β⁻¹ * deriv f w) z := rfl

/-- Evaluation formula for `langevinFP`. -/
@[simp, grind =]
theorem langevinFP_apply (β : ℝ) (H : ℝ → ℝ → ℝ) (lam : ℝ) (f : ℝ → ℝ) (z : ℝ) :
    langevinFP β H lam f z =
      deriv (fun w ↦ f w * deriv (fun x ↦ H x lam) w + β⁻¹ * deriv f w) z := rfl

/-- For any locally differentiable potential `H` and `β ≠ 0`, the 1D overdamped Langevin
operator annihilates the Boltzmann factor `w ↦ exp(-β * H w lam)`. -/
theorem langevinFP_exp_neg_mul {β lam z : ℝ} {H : ℝ → ℝ → ℝ} (hβ : β ≠ 0)
    (hH : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ (fun x ↦ H x lam) w) :
    langevinFP β H lam (fun w ↦ Real.exp (-β * H w lam)) z = 0 := by
  have heq : (fun w ↦ Real.exp (-β * H w lam) * deriv (fun x ↦ H x lam) w +
      β⁻¹ * deriv (fun x ↦ Real.exp (-β * H x lam)) w) =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [hH] with w hw
    have hder : HasDerivAt (fun x ↦ Real.exp (-β * H x lam))
        ((-β * deriv (fun x ↦ H x lam) w) * Real.exp (-β * H w lam)) w :=
      ((hw.hasDerivAt.const_mul (-β)).exp).congr_deriv (by ring)
    rw [hder.deriv]
    field_simp [hβ]
    ring
  rw [langevinFP_def, heq.deriv_eq, deriv_const']

/-- Multi-dimensional overdamped Langevin Fokker–Planck operator on `EuclideanSpace ℝ (Fin d)`:
`(L_λ f)(z) = ∇ · (f(z) ∇ H(z, λ) + β⁻¹ ∇ f(z))`. -/
def langevinFPOp {d : ℕ} (β : ℝ) (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  spatialDiv (fun w ↦ f w • spatialGrad (fun x ↦ H x lam) w + β⁻¹ • spatialGrad f w) z

/-- Definitional expansion of `langevinFPOp`. -/
theorem langevinFPOp_def {d : ℕ} (β : ℝ) (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    langevinFPOp β H lam f z =
      spatialDiv (fun w ↦ f w • spatialGrad (fun x ↦ H x lam) w + β⁻¹ • spatialGrad f w) z := rfl

/-- Evaluation formula for `langevinFPOp`. -/
@[simp, grind =]
theorem langevinFPOp_apply {d : ℕ} (β : ℝ) (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (lam : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    langevinFPOp β H lam f z =
      spatialDiv (fun w ↦ f w • spatialGrad (fun x ↦ H x lam) w + β⁻¹ • spatialGrad f w) z := rfl

/-- Constant scalar homogeneity of `langevinFPOp` (unconditional over `ℝ`). -/
theorem langevinFPOp_const_mul {d : ℕ} (β c lam : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    langevinFPOp β H lam (fun w ↦ c * f w) z = c * langevinFPOp β H lam f z := by
  have hfun : (fun w ↦ (c * f w) • spatialGrad (fun x ↦ H x lam) w +
      β⁻¹ • spatialGrad (fun x ↦ c * f x) w) =
      fun w ↦ c • (f w • spatialGrad (fun x ↦ H x lam) w + β⁻¹ • spatialGrad f w) := by
    ext w
    rw [spatialGrad_const_mul, smul_add, smul_smul, smul_smul, smul_smul, mul_comm β⁻¹ c]
  rw [langevinFPOp_def, hfun, spatialDiv_const_smul, langevinFPOp_def]

/-- For any locally differentiable potential `H` and `β ≠ 0`, `langevinFPOp` annihilates the
Boltzmann factor `w ↦ exp(-β * H w lam)`. -/
theorem langevinFPOp_exp_neg_mul {d : ℕ} {β lam : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {z : EuclideanSpace ℝ (Fin d)} (hβ : β ≠ 0)
    (hH : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ (fun x ↦ H x lam) w) :
    langevinFPOp β H lam (fun w ↦ Real.exp (-β * H w lam)) z = 0 := by
  have heq : (fun w ↦ Real.exp (-β * H w lam) • spatialGrad (fun x ↦ H x lam) w +
      β⁻¹ • spatialGrad (fun x ↦ Real.exp (-β * H x lam)) w) =ᶠ[𝓝 z] fun _ ↦ 0 := by
    filter_upwards [hH] with w hw
    rw [spatialGrad_exp_neg_mul hw, smul_smul]
    have hcoeff : Real.exp (-β * H w lam) + β⁻¹ * (-β * Real.exp (-β * H w lam)) = 0 := by
      field_simp [hβ]
      ring
    rw [← add_smul, hcoeff, zero_smul]
  rw [langevinFPOp_def, spatialDiv_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [heq.fderiv_eq, fderiv_const_apply, zero_apply, inner_zero_right]

private lemma fderiv_comp_finOne (g : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) w (EuclideanSpace.single 0 1) =
      deriv g (w 0) := by
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))
  let q : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 (1 : ℝ))
  have hp_apply : ∀ x : EuclideanSpace ℝ (Fin 1), p x = x 0 := fun x ↦ by
    simp [p, EuclideanSpace.inner_single_left]
  have hpq : ∀ r : ℝ, p (q r) = r := fun r ↦ by
    simp [q, hp_apply]
  have hqp : q (w 0) = w := by
    ext j
    fin_cases j
    simp [q]
  have hcomp : (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) = fun x ↦ g (p x) := by
    ext x
    simp [hp_apply]
  rw [hcomp]
  by_cases hg : DifferentiableAt ℝ g (w 0)
  · have hg' : HasDerivAt g (deriv g (p w)) (p w) := by
      simpa [hp_apply] using hg.hasDerivAt
    have hfd : HasFDerivAt (fun x ↦ g (p x)) ((deriv g (p w)) • p) w :=
      hg'.comp_hasFDerivAt w p.hasFDerivAt
    rw [hfd.fderiv, smul_apply, smul_eq_mul]
    simp [hp_apply]
  · have hnot : ¬DifferentiableAt ℝ (fun x ↦ g (p x)) w := by
      intro hgp
      have hgp' : DifferentiableAt ℝ (fun x ↦ g (p x)) (q (w 0)) := by rwa [hqp]
      have h2 : DifferentiableAt ℝ (fun r ↦ g (p (q r))) (w 0) :=
        hgp'.comp (w 0) q.differentiableAt
      have hs : (fun r ↦ g (p (q r))) = g := funext fun r ↦ by simp [hpq]
      rw [hs] at h2
      exact hg h2
    rw [fderiv_zero_of_not_differentiableAt hnot, zero_apply,
      deriv_zero_of_not_differentiableAt hg]

/-- In one spatial dimension `d = 1`, `langevinFPOp` coincides with `langevinFP`. -/
theorem langevinFPOp_finOne_eq_langevinFP {β lam : ℝ} {H : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin 1)} :
    langevinFPOp β (fun w l ↦ H (w 0) l) lam (fun w ↦ f (w 0)) z =
      langevinFP β H lam f (z 0) := by
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))
  let q : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single 0 (1 : ℝ))
  have hp_apply : ∀ w : EuclideanSpace ℝ (Fin 1), p w = w 0 := fun w ↦ by
    simp [p, EuclideanSpace.inner_single_left]
  have hpq : ∀ r : ℝ, p (q r) = r := fun r ↦ by simp [q, hp_apply]
  have hqp : q (z 0) = z := by
    ext j
    fin_cases j
    simp [q]
  have hgrad : ∀ (g : ℝ → ℝ) (w : EuclideanSpace ℝ (Fin 1)),
      spatialGrad (fun x ↦ g (x 0)) w =
        deriv g (w 0) • EuclideanSpace.single 0 (1 : ℝ) := by
    intro g w
    ext i
    fin_cases i
    simp [spatialGrad_apply, fderiv_comp_finOne]
  let φ : ℝ → ℝ := fun r ↦ f r * deriv (fun x ↦ H x lam) r + β⁻¹ * deriv f r
  let V : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun w ↦
    f (w 0) • spatialGrad (fun x ↦ H (x 0) lam) w + β⁻¹ • spatialGrad (fun x ↦ f (x 0)) w
  have hV_eq : V = fun w ↦ q (φ (p w)) := by
    ext w j
    fin_cases j
    dsimp only [V]
    rw [hgrad (fun r ↦ H r lam) w, hgrad f w]
    simp [φ, q, hp_apply]
  rw [langevinFPOp_def, spatialDiv_apply, Fin.sum_univ_one]
  change (fderiv ℝ V z (EuclideanSpace.single 0 1)) 0 = deriv φ (z 0)
  rw [hV_eq]
  by_cases hφ : DifferentiableAt ℝ φ (z 0)
  · have hφ' : HasDerivAt φ (deriv φ (p z)) (p z) := by
      simpa [hp_apply] using hφ.hasDerivAt
    have h1 : HasFDerivAt (fun w ↦ φ (p w)) ((deriv φ (p z)) • p) z :=
      hφ'.comp_hasFDerivAt z p.hasFDerivAt
    have h2 : HasFDerivAt (fun w ↦ q (φ (p w))) (q.comp ((deriv φ (p z)) • p)) z :=
      q.hasFDerivAt.comp z h1
    rw [h2.fderiv]
    simp [q, hp_apply]
  · have hnot : ¬DifferentiableAt ℝ (fun w ↦ q (φ (p w))) z := by
      intro hdiff
      have hdiff' : DifferentiableAt ℝ (fun w ↦ q (φ (p w))) (q (z 0)) := by rwa [hqp]
      have h1 : DifferentiableAt ℝ (fun r ↦ p (q (φ (p (q r))))) (z 0) :=
        p.differentiableAt.comp (z 0) (hdiff'.comp (z 0) q.differentiableAt)
      have hs : (fun r ↦ p (q (φ (p (q r))))) = φ := funext fun r ↦ by simp [hpq]
      rw [hs] at h1
      exact hφ h1
    rw [fderiv_zero_of_not_differentiableAt hnot, zero_apply,
      deriv_zero_of_not_differentiableAt hφ]
    simp

/-- Tilted quadratic potential `H(z, λ) = z₀^2 / 2 - λ z₀` on `EuclideanSpace ℝ (Fin 1)`. -/
def quadTiltH (z : EuclideanSpace ℝ (Fin 1)) (lam : ℝ) : ℝ :=
  z 0 ^ 2 / 2 - lam * z 0

/-- Constant unit escort flow field `u(z, λ) = e₀` on `EuclideanSpace ℝ (Fin 1)`. -/
def unitEscort (_ : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 1

/-- Zero jump rate `a(z, λ) = 0`. -/
def zeroRate (_ : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) : ℝ := 0

/-- Normalized Gaussian landing density `q(z, λ, z') = exp(-(z'₀)^2) / √π` on
`EuclideanSpace ℝ (Fin 1)`. -/
def gaussLanding (_ : EuclideanSpace ℝ (Fin 1)) (_ : ℝ)
    (z' : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.exp (-(z' 0) ^ 2) / Real.sqrt Real.pi

private lemma mp_finOne_to_real :
    MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
        (MeasurableEquiv.funUnique (Fin 1) ℝ)) volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

/-- The Gaussian landing density `gaussLanding` integrates to `1` over `EuclideanSpace ℝ (Fin 1)`
with respect to Lebesgue `volume`. -/
theorem integral_gaussLanding_eq_one (z : EuclideanSpace ℝ (Fin 1)) (lam : ℝ) :
    ∫ z', gaussLanding z lam z' ∂volume = 1 := by
  let e := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
    (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : ∀ z' : EuclideanSpace ℝ (Fin 1),
      gaussLanding z lam z' = Real.exp (-(e z') ^ 2) / Real.sqrt Real.pi := fun _ ↦ rfl
  simp_rw [he]
  rw [mp_finOne_to_real.integral_comp' (g := fun x : ℝ ↦ Real.exp (-x ^ 2) / Real.sqrt Real.pi)]
  rw [integral_div]
  have hgauss : ∫ x : ℝ, Real.exp (-x ^ 2) ∂volume = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  rw [hgauss, div_self (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- The Gaussian landing density `gaussLanding` is `volume`-integrable on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem integrable_gaussLanding (z : EuclideanSpace ℝ (Fin 1)) (lam : ℝ) :
    Integrable (fun z' ↦ gaussLanding z lam z') volume := by
  let e := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
    (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : (fun z' ↦ gaussLanding z lam z') =
      (fun x : ℝ ↦ Real.exp (-x ^ 2) / Real.sqrt Real.pi) ∘ e := rfl
  rw [he, mp_finOne_to_real.integrable_comp_emb e.measurableEmbedding]
  simpa using (integrable_exp_neg_mul_sq one_pos).div_const (Real.sqrt Real.pi)

/-- Joint satisfiability witness: `boltzmannSink` for the tilted quadratic potential
`quadTiltH`, unit escort `unitEscort`, zero jump rate `zeroRate`, Gaussian landing density
`gaussLanding`, and 1D overdamped Langevin operator `langevinFPOp` solves the sink PDE for every
`β ≠ 0` and `Z_A ≠ 0` under linear driving `lam = id`. -/
theorem boltzmannSink_solves_quadTilt_langevin {β Z_A : ℝ} (hβ : β ≠ 0) (hZ : Z_A ≠ 0)
    (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    HasDerivAt (fun s ↦ boltzmannSink β quadTiltH id Z_A z s)
      (teleportedFPOp volume (langevinFPOp β quadTiltH) unitEscort zeroRate gaussLanding 1 t
          (fun w ↦ boltzmannSink β quadTiltH id Z_A w t) z -
        β * 1 * genDerivH volume β quadTiltH unitEscort zeroRate gaussLanding t z *
          boltzmannSink β quadTiltH id Z_A z t) t := by
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))
  have hp_apply : ∀ w : EuclideanSpace ℝ (Fin 1), p w = w 0 := fun w ↦ by
    simp [p, EuclideanSpace.inner_single_left]
  have hHl : HasDerivAt (fun l ↦ quadTiltH z l) (-z 0) t := by
    have h1 : HasDerivAt (fun l ↦ z 0 ^ 2 / 2 - l * z 0) (0 - 1 * z 0) t :=
      (hasDerivAt_const t (z 0 ^ 2 / 2)).sub ((hasDerivAt_id t).mul_const (z 0))
    simpa [quadTiltH] using h1
  have hHz_all : ∀ (l : ℝ) (w : EuclideanSpace ℝ (Fin 1)),
      DifferentiableAt ℝ (fun x ↦ quadTiltH x l) w := by
    intro l w
    have hfun : (fun x ↦ quadTiltH x l) = fun x ↦ (p x) ^ 2 * (2 : ℝ)⁻¹ - l * p x := by
      ext x
      simp [quadTiltH, hp_apply, div_eq_mul_inv]
    rw [hfun]
    exact (((p.differentiableAt.pow 2).mul_const (2 : ℝ)⁻¹).sub (p.differentiableAt.const_mul l))
  have hL_eq : langevinFPOp β quadTiltH t (fun w ↦ Real.exp (-β * quadTiltH w t)) z = 0 :=
    langevinFPOp_exp_neg_mul hβ (Filter.Eventually.of_forall (hHz_all t))
  have hk_int : Integrable
      (fun z' ↦ jumpKernel zeroRate gaussLanding t z' z *
        Real.exp (-β * quadTiltH z' t)) volume := by
    simp [zeroRate]
  exact boltzmannSink_solves_sinkPDE hβ hZ (hasDerivAt_id t) hHl (hHz_all t z)
    (differentiableAt_const _) hL_eq (fun f ↦ langevinFPOp_const_mul β Z_A⁻¹ t quadTiltH f z)
    (integral_gaussLanding_eq_one z t) (integrable_gaussLanding z t) hk_int

end LangevinWitness

section CanonicalFreeEnergyBridges

variable {d : ℕ}

/-- `partitionFn` coincides with `MeasureTheory.gibbsPartition`. -/
theorem partitionFn_eq_gibbsPartition (ν : Measure (EuclideanSpace ℝ (Fin d))) (β : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (lam : ℝ) :
    partitionFn ν β H lam = MeasureTheory.gibbsPartition ν β (fun w ↦ H w lam) := by
  rw [partitionFn_def, MeasureTheory.gibbsPartition_def]
  refine integral_congr_ae (ae_of_all ν fun w ↦ ?_)
  ring_nf

/-- `freeEnergy` coincides with `MeasureTheory.helmholtzFreeEnergy`. -/
theorem freeEnergy_eq_helmholtzFreeEnergy (ν : Measure (EuclideanSpace ℝ (Fin d))) (β : ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (lam : ℝ) :
    freeEnergy ν β H lam = MeasureTheory.helmholtzFreeEnergy ν β (fun w ↦ H w lam) := by
  rw [freeEnergy_def, MeasureTheory.helmholtzFreeEnergy_def, MeasureTheory.logPartition_def,
    ← partitionFn_eq_gibbsPartition, partitionFn_def]
  ring

end CanonicalFreeEnergyBridges

end Papers.arxiv_2610_40428
