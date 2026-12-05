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

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Analysis.PDE.DirichletSemigroup.Basic
public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import PaperLib.Analysis.Sobolev.IntervalWirtinger
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import PaperLib.NumericalAnalysis.FiniteElement.UnitIntervalP1
public import PaperLib.Optimization.Control.Controllability.OutputFeedback
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.Wkp.Interval
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Core Spaces, Modal Feedback Design, and Solution Concepts for 1D Allen–Cahn Stabilization

This module establishes the foundational spaces, operators, modal pole-placement feedback laws,
Lyapunov functionals, and PDE solution predicates for quantitative rapid boundary stabilization of
the one-dimensional Allen–Cahn equation on $(0, 1)$ under standard Lean axioms:

1. **Spatial Sobolev and coupled state spaces**: `unitIntervalOpen`, `UnitIntervalH1`,
   `UnitIntervalH10`, `UnitIntervalH2`, coupled Banach spaces `StateSpaceH`
   ($\mathcal{H} = L^2(0, 1) \times \mathbb{R}$) and `StateSpaceH1`
   ($\mathcal{H}^1 = H^1_0(0, 1) \times \mathbb{R}$), Wirtinger norm equivalence on $H^1_0(0, 1)$,
   and the continuous injective inclusion `stateSpaceH1ToH`.
2. **Boundary lifting, compatibility, Dirichlet eigenmodes, and cubic Nemytskii operator**:
   boundary profile $\psi(x) = \cos(\pi x / 2)$, continuous linear lift `boundaryLiftOp`
   ($\mathcal{D} a = a \psi$), shift isomorphism `toShiftedStateH` with norm factor $2$,
   compatibility predicate `SatisfiesCompatibility`, $H^1_0$ lifts of the Dirichlet sine basis,
   $D(A) = H^2(0, 1) \cap H^1_0(0, 1)$ characterization, exact modal input coefficients
   $b_n = -4\sqrt{2}n / ((4n^2 - 1)\pi)$, and guarded cubic nonlinearity `cubicNemytskiiL2`.
3. **Finite-dimensional modal pole placement and frequency Lyapunov functional**:
   cutoff $N = \lfloor \sqrt{2\lambda + 1} / \pi \rfloor$, open-loop pair $(A_0, B_0)$,
   Vandermonde factorization and invertibility of $\mathcal{C}(A_0, B_0)$, target poles
   $\hat{\lambda}_n$, Ackermann gain row `ackermannGainVec`, boundary feedback functional
   `modalFeedbackLaw` ($\mathcal{K}_\lambda$), closed-loop matrix $F$, Cauchy eigenvector matrix
   $S = \mathrm{diag}(B_0)\mathcal{S}$, infinite-horizon Lyapunov matrix $P$, and frequency
   Lyapunov functional `frequencyLyapunov` with two-sided Rayleigh sandwich.
4. **Mild, transposition, and strong PDE solution predicates**:
   `IsDirichletHeatMildSolOn`, `IsInhomogHeatTranspositionSolOn`, `IsShiftedMildSolOn`,
   `IsAllenCahnMildSolOn`, `IsAllenCahnMildSolFrom`, `IsControlledStrongSolOn`, and
   `IsTPeriodicFeedback`.

## Source correspondence

Corresponds to `quantitative-rapid-stabilization-s.tex`:
- Section 1: `StateSpaceH`, `IsAllenCahnMildSolOn`,
  `IsAllenCahnMildSolFrom`, `IsTPeriodicFeedback`.
- Section 2:
  `SatisfiesCompatibility`, `boundaryProfileFun`, `boundaryLiftOp`, `modalInputCoeff`,
  `modalCutoffN`, `openLoopMatrix`, `openLoopInputVec`, `targetPole`, `desiredCharPoly`,
  `ackermannGainVec`, `modalFeedbackLaw`, `IsControlledStrongSolOn`.
- Section 3: `closedLoopMatrix`, `lyapunovMatrix`, `frequencyLyapunov`,
  `frequencyLyapunov_sandwich`, `eigenvectorMatrix`, `cauchyModalMatrix`.
- Appendix A: `IsDirichletHeatMildSolOn`, `IsInhomogHeatTranspositionSolOn`,
  `IsShiftedMildSolOn`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix NNReal Real Topology

namespace Papers.arxiv_2607_03031

/-! ### 1. Spatial Domain, Sobolev Spaces, and Coupled State Spaces -/

/-- The open unit interval `(0, 1)` as an open subset of `ℝ`. -/
abbrev unitIntervalOpen : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
/-- Definitional unfolding of `unitIntervalOpen`. -/
theorem unitIntervalOpen_def : unitIntervalOpen = ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ := by rfl
@[simp, grind =]
theorem coe_unitIntervalOpen : (unitIntervalOpen : Set ℝ) = Ioo (0 : ℝ) 1 := by rfl

/-- The Hilbert Sobolev space `H^1(0, 1) = W^{1,2}((0, 1))`. -/
abbrev UnitIntervalH1 : Type := TauCeti.W1p volume unitIntervalOpen 2
/-- The zero-trace Hilbert Sobolev space `H^1_0(0, 1) = W^{1,2}_0((0, 1))`. -/
abbrev UnitIntervalH10 : Type := TauCeti.W1p0 volume unitIntervalOpen 2
/-- The second-order Hilbert Sobolev space `H^2(0, 1) = W^{2,2}((0, 1))`. -/
abbrev UnitIntervalH2 : Type := TauCeti.Wkp volume unitIntervalOpen 2 2

/-- Every element of `UnitIntervalH10` has vanishing endpoint traces at `0` and `1`. -/
@[grind =]
theorem intervalTraceL_unitIntervalH10_eq_zero (w : UnitIntervalH10) :
    TauCeti.W1p.intervalTraceL zero_lt_one (w : UnitIntervalH1) = 0 :=
  TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one w.2

/-- Sharp Dirichlet Wirtinger bound `‖w‖_{L^2}^2 ≤ (1 / π^2) ‖w_x‖_{L^2}^2` on `H^1_0(0, 1)`. -/
theorem norm_value_sq_le_inv_pi_sq_mul_norm_gradient_sq (w : UnitIntervalH10) :
    ‖TauCeti.W1p.value (w : UnitIntervalH1)‖ ^ 2 ≤
      (1 / Real.pi ^ 2) * ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖ ^ 2 := by
  have hw := TauCeti.W1p.integral_value_sq_le_wirtinger zero_lt_one (w : UnitIntervalH1)
    (intervalTraceL_unitIntervalH10_eq_zero w)
  have hv : ∫ x in (0 : ℝ)..1, (TauCeti.W1p.value (w : UnitIntervalH1) : ℝ → ℝ) x ^ 2 =
      ‖TauCeti.W1p.value (w : UnitIntervalH1)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← coe_unitIntervalOpen, TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
  have hg : ∫ x in (0 : ℝ)..1, (TauCeti.W1p.gradient (w : UnitIntervalH1) : ℝ → ℝ) x ^ 2 =
      ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← coe_unitIntervalOpen, ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hc : ((1 - (0 : ℝ)) / Real.pi) ^ 2 = 1 / Real.pi ^ 2 := by ring
  rwa [hv, hg, hc] at hw

/-- The homogeneous `H^1_0` gradient norm is bounded by the `W^{1,2}` graph norm. -/
theorem norm_gradient_le_norm_unitIntervalH10 (w : UnitIntervalH10) :
    ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖ ≤ ‖w‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg w) ?_
  change ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖ ^ 2 ≤ ‖(w : UnitIntervalH1)‖ ^ 2
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  linarith [sq_nonneg ‖TauCeti.W1p.value (w : UnitIntervalH1)‖]

/-- The `W^{1,2}` graph norm squared on `H^1_0(0, 1)` is at most `(1 + 1 / π^2)` times `‖w_x‖^2`. -/
theorem norm_unitIntervalH10_sq_le_mul_norm_gradient_sq (w : UnitIntervalH10) :
    ‖w‖ ^ 2 ≤ (1 + 1 / Real.pi ^ 2) * ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖ ^ 2 := by
  change ‖(w : UnitIntervalH1)‖ ^ 2 ≤ _
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  linarith [norm_value_sq_le_inv_pi_sq_mul_norm_gradient_sq w]

/-- Numerical bound `(1 + 1 / π^2) / 2 < 1` relating full `W^{1,2}_0` and gradient dissipation. -/
theorem one_add_inv_pi_sq_div_two_lt_one : (1 + 1 / Real.pi ^ 2) / 2 < 1 := by
  have hsq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  linarith [one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 9) hsq]

/-- The coupled state space `\mathcal{H} = L^2(0, 1) × ℝ` with sum norm `‖y‖_{L^2(0,1)} + |a|`. -/
abbrev StateSpaceH : Type := WithLp 1 (UnitIntervalL2 × ℝ)
@[simp, grind =]
theorem norm_stateSpaceH (ya : StateSpaceH) : ‖ya‖ = ‖ya.fst‖ + |ya.snd| := by
  rw [WithLp.prod_norm_eq_of_L1, Real.norm_eq_abs]
/-- Sum-norm evaluation on `WithLp.toLp 1 (y, a)` in `StateSpaceH`. -/
@[grind =]
theorem norm_toLp_stateSpaceH (y : UnitIntervalL2) (a : ℝ) :
    ‖(WithLp.toLp 1 (y, a) : StateSpaceH)‖ = ‖y‖ + |a| := by
  rw [norm_stateSpaceH, WithLp.toLp_fst, WithLp.toLp_snd]

/-- Higher-regularity coupled state space `\mathcal{H}^1 = H^1_0(0, 1) × ℝ` with sum norm. -/
abbrev StateSpaceH1 : Type := WithLp 1 (UnitIntervalH10 × ℝ)
@[simp, grind =]
theorem norm_stateSpaceH1 (wa : StateSpaceH1) : ‖wa‖ = ‖wa.fst‖ + |wa.snd| := by
  rw [WithLp.prod_norm_eq_of_L1, Real.norm_eq_abs]
/-- Sum-norm evaluation on `WithLp.toLp 1 (w, a)` in `StateSpaceH1`. -/
@[grind =]
theorem norm_toLp_stateSpaceH1 (w : UnitIntervalH10) (a : ℝ) :
    ‖(WithLp.toLp 1 (w, a) : StateSpaceH1)‖ = ‖w‖ + |a| := by
  rw [norm_stateSpaceH1, WithLp.toLp_fst, WithLp.toLp_snd]

/-- Continuous linear inclusion `StateSpaceH1 →L[ℝ] StateSpaceH` sending `(w, a)` to
`(W1p0.valueL w, a)`. -/
def stateSpaceH1ToH : StateSpaceH1 →L[ℝ] StateSpaceH :=
  LinearMap.mkContinuous
    { toFun := fun wa ↦ WithLp.toLp 1 (TauCeti.W1p0.valueL wa.fst, wa.snd)
      map_add' := fun u v ↦ (WithLp.ofLp_injective 1) (Prod.ext (map_add _ u.fst v.fst) rfl)
      map_smul' := fun c u ↦ (WithLp.ofLp_injective 1) (Prod.ext (map_smul _ c u.fst) rfl) }
    1 fun wa ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, norm_toLp_stateSpaceH, norm_stateSpaceH1, TauCeti.W1p0.valueL_apply]
      have hv : ‖TauCeti.W1p.value (wa.fst : UnitIntervalH1)‖ ≤ ‖wa.fst‖ := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
        change _ ≤ ‖(wa.fst : UnitIntervalH1)‖ ^ 2
        rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
        linarith [sq_nonneg ‖TauCeti.W1p.gradient (wa.fst : UnitIntervalH1)‖]
      linarith
/-- Definitional evaluation of `stateSpaceH1ToH`. -/
theorem stateSpaceH1ToH_def (wa : StateSpaceH1) :
    stateSpaceH1ToH wa = WithLp.toLp 1 (TauCeti.W1p0.valueL wa.fst, wa.snd) := by rfl
@[simp, grind =]
theorem stateSpaceH1ToH_fst (wa : StateSpaceH1) :
    (stateSpaceH1ToH wa).fst = TauCeti.W1p.value (wa.fst : UnitIntervalH1) := by
  rw [stateSpaceH1ToH_def, WithLp.toLp_fst, TauCeti.W1p0.valueL_apply]
@[simp, grind =]
theorem stateSpaceH1ToH_snd (wa : StateSpaceH1) : (stateSpaceH1ToH wa).snd = wa.snd := by rfl

/-- Contraction bound `‖stateSpaceH1ToH wa‖ ≤ ‖wa‖`. -/
theorem norm_stateSpaceH1ToH_le (wa : StateSpaceH1) : ‖stateSpaceH1ToH wa‖ ≤ ‖wa‖ := by
  simpa only [one_mul] using stateSpaceH1ToH.le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ zero_le_one _) wa

/-- Injectivity of the Sobolev-to-`L^2` coupled state inclusion `stateSpaceH1ToH`. -/
theorem stateSpaceH1ToH_injective : Function.Injective stateSpaceH1ToH := by
  intro u v huv
  have hval : TauCeti.W1p.value (u.fst : UnitIntervalH1) =
      TauCeti.W1p.value (v.fst : UnitIntervalH1) := by
    simpa only [stateSpaceH1ToH_fst] using congrArg (WithLp.fst (p := 1)) huv
  have hfst : u.fst = v.fst := Subtype.ext (TauCeti.W1p.ext_value hval)
  have hsnd : u.snd = v.snd := by
    simpa only [stateSpaceH1ToH_snd] using congrArg (WithLp.snd (p := 1)) huv
  exact (WithLp.ofLp_injective 1) (Prod.ext hfst hsnd)

/-! ### 2. Boundary Lifting `\mathcal{D}`, Compatibility Condition, Eigenmodes, and Cubic Map -/

/-- The harmonic-shifted boundary lifting profile `ψ(x) = cos(π x / 2)`. -/
def boundaryProfileFun (x : ℝ) : ℝ := Real.cos (Real.pi / 2 * x)
/-- Definitional unfolding of `boundaryProfileFun`. -/
theorem boundaryProfileFun_def (x : ℝ) : boundaryProfileFun x = Real.cos (Real.pi / 2 * x) := by rfl
@[simp, grind =]
theorem boundaryProfileFun_zero : boundaryProfileFun 0 = 1 := by simp [boundaryProfileFun_def]
@[simp, grind =]
theorem boundaryProfileFun_one : boundaryProfileFun 1 = 0 := by
  simp [boundaryProfileFun_def, Real.cos_pi_div_two]

/-- Pointwise first derivative of `boundaryProfileFun`. -/
theorem hasDerivAt_boundaryProfileFun (x : ℝ) :
    HasDerivAt boundaryProfileFun (-(Real.pi / 2) * Real.sin (Real.pi / 2 * x)) x := by
  unfold boundaryProfileFun
  exact (((hasDerivAt_id' x).const_mul (Real.pi / 2)).cos).congr_deriv (by ring)

/-- Differential equation `ψ''(x) + (π^2 / 4) ψ(x) = 0` satisfied by `boundaryProfileFun`. -/
theorem iteratedDeriv_two_boundaryProfileFun (x : ℝ) :
    iteratedDeriv 2 boundaryProfileFun x + Real.pi ^ 2 / 4 * boundaryProfileFun x = 0 := by
  have hd1 : deriv boundaryProfileFun = fun y ↦ -(Real.pi / 2) * Real.sin (Real.pi / 2 * y) :=
    funext fun y ↦ (hasDerivAt_boundaryProfileFun y).deriv
  have hd2 : HasDerivAt (deriv boundaryProfileFun) (-(Real.pi ^ 2 / 4) * boundaryProfileFun x) x :=
    hd1 ▸ ((((hasDerivAt_id' x).const_mul (Real.pi / 2)).sin).const_mul
      (-(Real.pi / 2))).congr_deriv (by rw [boundaryProfileFun_def]; ring)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv]; ring

/-- Smoothness of `boundaryProfileFun`. -/
theorem contDiff_boundaryProfileFun : ContDiff ℝ ∞ boundaryProfileFun := by
  unfold boundaryProfileFun; fun_prop

/-- `boundaryProfileFun` belongs to `L^2((0, 1))`. -/
theorem memLp_boundaryProfileFun : MemLp boundaryProfileFun 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  memLp_unitInterval_of_continuousOn contDiff_boundaryProfileFun.continuous.continuousOn

/-- The boundary profile `ψ(x) = cos(π x / 2)` as a vector in `UnitIntervalL2`. -/
def boundaryProfileL2 : UnitIntervalL2 := memLp_boundaryProfileFun.toLp boundaryProfileFun
/-- Definitional unfolding of `boundaryProfileL2`. -/
theorem boundaryProfileL2_def :
    boundaryProfileL2 = memLp_boundaryProfileFun.toLp boundaryProfileFun := by rfl

/-- Exact `L^2((0, 1))` norm squared `‖ψ‖_{L^2(0,1)}^2 = 1 / 2`. -/
theorem norm_boundaryProfileL2_sq : ‖boundaryProfileL2‖ ^ 2 = 1 / 2 := by
  rw [← real_inner_self_eq_norm_sq, boundaryProfileL2_def, inner_toLp_unitInterval]
  have hcos : ∀ x : ℝ, boundaryProfileFun x * boundaryProfileFun x =
      (1 + Real.cos (Real.pi * x)) / 2 := fun x ↦ by
    rw [boundaryProfileFun_def, ← sq, Real.cos_sq,
      show 2 * (Real.pi / 2 * x) = Real.pi * x by ring]; ring
  simp_rw [hcos]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t / 2 + Real.sin (Real.pi * t) / (2 * Real.pi))
        ((1 + Real.cos (Real.pi * x)) / 2) x := fun x _ ↦
    (((hasDerivAt_id' x).div_const 2).add
      (((hasDerivAt_id' x).const_mul Real.pi).sin.div_const (2 * Real.pi))).congr_deriv
      (by have := Real.pi_ne_zero; field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦ (1 + Real.cos (Real.pi * x)) / 2).intervalIntegrable
      0 1)]
  simp [Real.sin_pi]

/-- Exact `L^2((0, 1))` norm `‖ψ‖_{L^2(0,1)} = 1 / √2`. -/
theorem norm_boundaryProfileL2 : ‖boundaryProfileL2‖ = 1 / Real.sqrt 2 := by
  have hsq : ‖boundaryProfileL2‖ ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
    rw [norm_boundaryProfileL2_sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]
  nlinarith [norm_nonneg boundaryProfileL2, (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2)]

/-- Norm bound `‖ψ‖_{L^2(0,1)} ≤ 1`. -/
theorem norm_boundaryProfileL2_le_one : ‖boundaryProfileL2‖ ≤ 1 :=
  le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by rw [norm_boundaryProfileL2_sq]; norm_num)

private theorem exists_boundaryProfileH1 :
    ∃ u : UnitIntervalH1,
      (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] boundaryProfileFun ∧
      (TauCeti.W1p.gradient u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        deriv boundaryProfileFun :=
  TauCeti.W1p.exists_of_contDiffOn_Icc zero_lt_one
    (contDiff_boundaryProfileFun.of_le (by simp)).contDiffOn

/-- Canonical `H^1(0, 1)` lift of `boundaryProfileFun`. -/
def boundaryProfileH1 : UnitIntervalH1 := exists_boundaryProfileH1.choose
@[simp, grind =]
theorem value_boundaryProfileH1 : TauCeti.W1p.value boundaryProfileH1 = boundaryProfileL2 :=
  Lp.ext (exists_boundaryProfileH1.choose_spec.1.trans memLp_boundaryProfileFun.coeFn_toLp.symm)
/-- Endpoint traces `(ψ(0), ψ(1)) = (1, 0)` of `boundaryProfileH1`. -/
@[grind =]
theorem intervalTraceL_boundaryProfileH1 :
    TauCeti.W1p.intervalTraceL zero_lt_one boundaryProfileH1 = (1, 0) := by
  have h0 := TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn zero_lt_one
    boundaryProfileH1 contDiff_boundaryProfileFun.continuous.continuousOn
    exists_boundaryProfileH1.choose_spec.1 (left_mem_Icc.mpr zero_le_one)
  have h1 := TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn zero_lt_one
    boundaryProfileH1 contDiff_boundaryProfileFun.continuous.continuousOn
    exists_boundaryProfileH1.choose_spec.1 (right_mem_Icc.mpr zero_le_one)
  rw [TauCeti.W1p.intervalTraceL_apply, h0, h1, boundaryProfileFun_zero, boundaryProfileFun_one]

/-- Continuous linear boundary lift `\mathcal{D} : ℝ →L[ℝ] L^2(0, 1)` with `\mathcal{D} a = a ψ`. -/
def boundaryLiftOp : ℝ →L[ℝ] UnitIntervalL2 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight boundaryProfileL2
/-- Definitional unfolding of `boundaryLiftOp`. -/
theorem boundaryLiftOp_def :
    boundaryLiftOp = (ContinuousLinearMap.id ℝ ℝ).smulRight boundaryProfileL2 := by rfl
@[simp, grind =]
theorem boundaryLiftOp_apply (a : ℝ) : boundaryLiftOp a = a • boundaryProfileL2 := by rfl
/-- Exact `L^2` norm of `boundaryLiftOp a`. -/
theorem norm_boundaryLiftOp_apply (a : ℝ) : ‖boundaryLiftOp a‖ = |a| / Real.sqrt 2 := by
  rw [boundaryLiftOp_apply, norm_smul, Real.norm_eq_abs, norm_boundaryProfileL2, mul_one_div]
/-- Contraction bound `‖\mathcal{D} a‖_{L^2(0,1)} ≤ |a|`. -/
theorem norm_boundaryLiftOp_apply_le (a : ℝ) : ‖boundaryLiftOp a‖ ≤ |a| := by
  rw [boundaryLiftOp_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg a) norm_boundaryProfileL2_le_one

private def shiftedStateCLM (sign : ℝ) : StateSpaceH →L[ℝ] StateSpaceH :=
  LinearMap.mkContinuous
    { toFun := fun ya ↦ WithLp.toLp 1 (ya.fst + sign • boundaryLiftOp ya.snd, ya.snd)
      map_add' := fun u v ↦ (WithLp.ofLp_injective 1) <| Prod.ext (by
        change (u.fst + v.fst) + sign • boundaryLiftOp (u.snd + v.snd) =
          (u.fst + sign • boundaryLiftOp u.snd) + (v.fst + sign • boundaryLiftOp v.snd)
        rw [map_add, smul_add]; abel) rfl
      map_smul' := fun c u ↦ (WithLp.ofLp_injective 1) <| Prod.ext (by
        change c • u.fst + sign • boundaryLiftOp (c • u.snd) =
          c • (u.fst + sign • boundaryLiftOp u.snd)
        rw [map_smul, smul_add, smul_comm]) rfl }
    (1 + |sign|) fun ya ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [norm_toLp_stateSpaceH, norm_stateSpaceH]
      have h1 : ‖ya.fst + sign • boundaryLiftOp ya.snd‖ ≤ ‖ya.fst‖ + |sign| * |ya.snd| :=
        (norm_add_le _ _).trans <| add_le_add_right ((norm_smul sign _).le.trans <| by
          rw [Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_boundaryLiftOp_apply_le _) (abs_nonneg _)) _
      nlinarith [norm_nonneg ya.fst, abs_nonneg sign]

/-- Continuous linear isomorphism `(y, a) ↦ (y - \mathcal{D} a, a)` on `StateSpaceH`. -/
def toShiftedStateH : StateSpaceH ≃L[ℝ] StateSpaceH :=
  ContinuousLinearEquiv.equivOfInverse (shiftedStateCLM (-1)) (shiftedStateCLM 1)
    (fun ya ↦ (WithLp.ofLp_injective 1) <| Prod.ext (by
      change (ya.fst + (-1 : ℝ) • boundaryLiftOp ya.snd) + (1 : ℝ) • boundaryLiftOp ya.snd = ya.fst
      simp) rfl)
    (fun wa ↦ (WithLp.ofLp_injective 1) <| Prod.ext (by
      change (wa.fst + (1 : ℝ) • boundaryLiftOp wa.snd) + (-1 : ℝ) • boundaryLiftOp wa.snd = wa.fst
      simp) rfl)
@[simp, grind =]
theorem toShiftedStateH_apply (ya : StateSpaceH) :
    toShiftedStateH ya = WithLp.toLp 1 (ya.fst - boundaryLiftOp ya.snd, ya.snd) := by
  change shiftedStateCLM (-1) ya = _; refine (WithLp.ofLp_injective 1) (Prod.ext ?_ rfl)
  change ya.fst + (-1 : ℝ) • boundaryLiftOp ya.snd = ya.fst - boundaryLiftOp ya.snd
  rw [neg_one_smul, sub_eq_add_neg]
@[simp, grind =]
theorem toShiftedStateH_symm_apply (wa : StateSpaceH) :
    toShiftedStateH.symm wa = WithLp.toLp 1 (wa.fst + boundaryLiftOp wa.snd, wa.snd) := by
  change shiftedStateCLM 1 wa = _; refine (WithLp.ofLp_injective 1) (Prod.ext ?_ rfl)
  change wa.fst + (1 : ℝ) • boundaryLiftOp wa.snd = wa.fst + boundaryLiftOp wa.snd; rw [one_smul]
/-- Two-factor norm bound `‖(y - \mathcal{D} a, a)‖_{\mathcal{H}} ≤ 2 ‖(y, a)‖_{\mathcal{H}}`. -/
theorem norm_toShiftedStateH_le (ya : StateSpaceH) : ‖toShiftedStateH ya‖ ≤ 2 * ‖ya‖ := by
  rw [toShiftedStateH_apply, norm_toLp_stateSpaceH, norm_stateSpaceH]
  have h1 := (norm_sub_le ya.fst (boundaryLiftOp ya.snd)).trans
    (add_le_add_right (norm_boundaryLiftOp_apply_le ya.snd) _)
  linarith [norm_nonneg ya.fst]
/-- Two-factor norm bound `‖(w + \mathcal{D} a, a)‖_{\mathcal{H}} ≤ 2 ‖(w, a)‖_{\mathcal{H}}`. -/
theorem norm_toShiftedStateH_symm_le (wa : StateSpaceH) : ‖toShiftedStateH.symm wa‖ ≤ 2 * ‖wa‖ := by
  rw [toShiftedStateH_symm_apply, norm_toLp_stateSpaceH, norm_stateSpaceH]
  have h1 := (norm_add_le wa.fst (boundaryLiftOp wa.snd)).trans
    (add_le_add_right (norm_boundaryLiftOp_apply_le wa.snd) _)
  linarith [norm_nonneg wa.fst]

/-- Compatibility condition on `(y₀, a₀) ∈ \mathcal{H}`: `y₀ - a₀ ψ ∈ H^1_0(0, 1)`. -/
def SatisfiesCompatibility (ya : StateSpaceH) : Prop :=
  ∃ w₀ : UnitIntervalH10, TauCeti.W1p.value (w₀ : UnitIntervalH1) = ya.fst - boundaryLiftOp ya.snd
/-- Definitional unfolding of `SatisfiesCompatibility`. -/
theorem satisfiesCompatibility_def (ya : StateSpaceH) : SatisfiesCompatibility ya ↔
    ∃ w₀ : UnitIntervalH10,
      TauCeti.W1p.value (w₀ : UnitIntervalH1) = ya.fst - boundaryLiftOp ya.snd := Iff.rfl

/-- Compatibility holds iff `y₀` lifts to `yW ∈ H^1(0, 1)` with trace `(a₀, 0)`. -/
theorem satisfiesCompatibility_iff_exists_h1_trace (ya : StateSpaceH) :
    SatisfiesCompatibility ya ↔ ∃ yW : UnitIntervalH1,
      TauCeti.W1p.value yW = ya.fst ∧ TauCeti.W1p.intervalTraceL zero_lt_one yW = (ya.snd, 0) := by
  constructor
  · rintro ⟨w₀, hw₀⟩
    refine ⟨(w₀ : UnitIntervalH1) + ya.snd • boundaryProfileH1, ?_, ?_⟩
    · rw [← TauCeti.W1p.valueL_apply, map_add, map_smul, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply, hw₀, value_boundaryProfileH1, boundaryLiftOp_apply,
        sub_add_cancel]
    · rw [map_add, map_smul, intervalTraceL_unitIntervalH10_eq_zero,
        intervalTraceL_boundaryProfileH1, zero_add, Prod.smul_mk, smul_eq_mul, mul_one,
        smul_eq_mul, mul_zero]
  · rintro ⟨yW, hyval, hytr⟩
    have hmem :
        yW - ya.snd • boundaryProfileH1 ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2 := by
      rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (p := 2) ENNReal.ofNat_ne_top
        zero_lt_one, map_sub, map_smul, hytr, intervalTraceL_boundaryProfileH1, Prod.smul_mk,
        smul_eq_mul, mul_one, smul_eq_mul, mul_zero, sub_self]
    refine ⟨⟨yW - ya.snd • boundaryProfileH1, hmem⟩, ?_⟩
    rw [← TauCeti.W1p.valueL_apply, Subtype.coe_mk, map_sub, map_smul, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.valueL_apply, hyval, value_boundaryProfileH1, boundaryLiftOp_apply]

private lemma hasDerivAt_dirichletSineFun (k : ℕ) (x : ℝ) :
    HasDerivAt (MeasureTheory.dirichletSineFun k)
      (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) * Real.cos (((k : ℝ) + 1) * Real.pi * x)) x := by
  rw [show MeasureTheory.dirichletSineFun k =
      fun t ↦ Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * t) from
    funext (MeasureTheory.dirichletSineFun_def k)]
  exact ((((hasDerivAt_id' x).const_mul (((k : ℝ) + 1) * Real.pi)).sin).const_mul
    (Real.sqrt 2)).congr_deriv (by ring)

private lemma exists_dirichletSineH1 (k : ℕ) :
    ∃ u : UnitIntervalH1,
      (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        MeasureTheory.dirichletSineFun k ∧
      (TauCeti.W1p.gradient u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        deriv (MeasureTheory.dirichletSineFun k) := by
  have hc : ContDiff ℝ ∞ (MeasureTheory.dirichletSineFun k) := by
    rw [show MeasureTheory.dirichletSineFun k =
        fun t ↦ Real.sqrt 2 * Real.sin (((k : ℝ) + 1) * Real.pi * t) from
      funext (MeasureTheory.dirichletSineFun_def k)]; fun_prop
  exact TauCeti.W1p.exists_of_contDiffOn_Icc zero_lt_one (hc.of_le (by simp)).contDiffOn

private lemma mem_w1p0_dirichletSineH1 (k : ℕ) :
    (exists_dirichletSineH1 k).choose ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2 := by
  rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (p := 2) ENNReal.ofNat_ne_top
    zero_lt_one]
  have h0 := TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn zero_lt_one
    (exists_dirichletSineH1 k).choose (MeasureTheory.continuous_dirichletSineFun k).continuousOn
    (exists_dirichletSineH1 k).choose_spec.1 (left_mem_Icc.mpr zero_le_one)
  have h1 := TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn zero_lt_one
    (exists_dirichletSineH1 k).choose (MeasureTheory.continuous_dirichletSineFun k).continuousOn
    (exists_dirichletSineH1 k).choose_spec.1 (right_mem_Icc.mpr zero_le_one)
  rw [TauCeti.W1p.intervalTraceL_apply, h0, h1, MeasureTheory.dirichletSineFun_zero,
    MeasureTheory.dirichletSineFun_one]; rfl

/-- Canonical lift of the `k`-th Dirichlet sine eigenfunction into `UnitIntervalH10`. -/
def dirichletSineH10 (k : ℕ) : UnitIntervalH10 :=
  ⟨(exists_dirichletSineH1 k).choose, mem_w1p0_dirichletSineH1 k⟩

@[simp, grind =]
theorem value_dirichletSineH10 (k : ℕ) :
    TauCeti.W1p.value (dirichletSineH10 k : UnitIntervalH1) = MeasureTheory.dirichletSineL2 k := by
  rw [dirichletSineH10, Subtype.coe_mk, MeasureTheory.dirichletSineL2_def]
  exact Lp.ext ((exists_dirichletSineH1 k).choose_spec.1.trans
    (MeasureTheory.memLp_dirichletSineFun k).coeFn_toLp.symm)

/-- Variational eigenvalue identity `⟪(φ_k)_x, v_x⟫_{L^2} = λ_k ⟪φ_k, v⟫_{L^2}` on `H^1_0(0, 1)`. -/
theorem inner_gradient_dirichletSineH10 (k : ℕ) (v : UnitIntervalH10) :
    ⟪TauCeti.W1p.gradient (dirichletSineH10 k : UnitIntervalH1),
        TauCeti.W1p.gradient (v : UnitIntervalH1)⟫_ℝ =
      MeasureTheory.dirichletEigenvalue k *
        ⟪MeasureTheory.dirichletSineL2 k, TauCeti.W1p.value (v : UnitIntervalH1)⟫_ℝ := by
  let gL : UnitIntervalH1 →L[ℝ] Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ)) :=
    TauCeti.W1p.gradientL
  let vL : UnitIntervalH1 →L[ℝ] Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ)) :=
    TauCeti.W1p.valueL
  let S : Set UnitIntervalH1 :=
    { w | ⟪TauCeti.W1p.gradient (dirichletSineH10 k : UnitIntervalH1), gL w⟫_ℝ =
          MeasureTheory.dirichletEigenvalue k * ⟪MeasureTheory.dirichletSineL2 k, vL w⟫_ℝ }
  have hclosed : IsClosed S := isClosed_eq (continuous_const.inner (𝕜 := ℝ) gL.continuous)
    (continuous_const.mul (continuous_const.inner (𝕜 := ℝ) vL.continuous))
  have hmem := TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun phi ↦ ?_) v.2
  · simpa only [S, gL, vL, Set.mem_ofPred_eq, TauCeti.W1p.gradientL_apply,
      TauCeti.W1p.valueL_apply] using hmem
  simp only [S, gL, vL, Set.mem_ofPred_eq, TauCeti.W1p.gradientL_apply, TauCeti.W1p.valueL_apply]
  have hg_ae : (TauCeti.W1p.gradient (dirichletSineH10 k : UnitIntervalH1) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] deriv (MeasureTheory.dirichletSineFun k) :=
    (exists_dirichletSineH1 k).choose_spec.2
  have hphi_val := TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume)
    (Omega := unitIntervalOpen) (p := 2) phi
  have hphi_grad : (TauCeti.W1p.gradient
      (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 phi) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] deriv (phi : ℝ → ℝ) := by
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
      (Omega := unitIntervalOpen) 2 phi] with x hx
    rw [hx, gradient_eq_deriv, starRingEnd_apply, star_trivial]
  have hphi0 : (phi : ℝ → ℝ) 0 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h0 ↦ (phi.tsupport_subset h0).1.ne rfl
  have hphi1 : (phi : ℝ → ℝ) 1 = 0 :=
    image_eq_zero_of_notMem_tsupport fun h1 ↦ (phi.tsupport_subset h1).2.ne rfl
  set freq : ℝ := ((k : ℝ) + 1) * Real.pi
  have hd_sin : deriv (MeasureTheory.dirichletSineFun k) =
      fun x ↦ Real.sqrt 2 * freq * Real.cos (freq * x) :=
    funext fun x ↦ (hasDerivAt_dirichletSineFun k x).deriv
  have hlhs : ⟪TauCeti.W1p.gradient (dirichletSineH10 k : UnitIntervalH1),
      TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 phi)⟫_ℝ =
      ∫ x in (0 : ℝ)..1, (Real.sqrt 2 * freq * Real.cos (freq * x)) * deriv (phi : ℝ → ℝ) x := by
    rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hg_ae, hphi_grad] with x hx1 hx2
    rw [hx1, hx2, hd_sin, RCLike.inner_apply, conj_trivial, mul_comm]
  have hrhs : ⟪MeasureTheory.dirichletSineL2 k,
      TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 phi)⟫_ℝ =
      ∫ x in (0 : ℝ)..1, MeasureTheory.dirichletSineFun k x * (phi : ℝ → ℝ) x := by
    rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [(MeasureTheory.memLp_dirichletSineFun k).coeFn_toLp, hphi_val] with x hx1 hx2
    rw [MeasureTheory.dirichletSineL2_def, hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hibp : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ (Real.sqrt 2 * freq * Real.cos (freq * t)) * (phi : ℝ → ℝ) t)
        ((-MeasureTheory.dirichletEigenvalue k * MeasureTheory.dirichletSineFun k x) *
            (phi : ℝ → ℝ) x +
          (Real.sqrt 2 * freq * Real.cos (freq * x)) * deriv (phi : ℝ → ℝ) x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t ↦ Real.sqrt 2 * freq * Real.cos (freq * t))
        (-MeasureTheory.dirichletEigenvalue k * MeasureTheory.dirichletSineFun k x) x := by
      refine ((((hasDerivAt_id' x).const_mul freq).cos).const_mul
        (Real.sqrt 2 * freq)).congr_deriv ?_
      rw [MeasureTheory.dirichletEigenvalue_def, MeasureTheory.dirichletSineFun_def]
      dsimp only [freq]; ring
    have h2 : HasDerivAt (phi : ℝ → ℝ) (deriv (phi : ℝ → ℝ) x) x :=
      ((phi.contDiff.differentiable (by simp)) x).hasDerivAt
    exact h1.mul h2
  have hint1 : IntervalIntegrable (fun x ↦
      (-MeasureTheory.dirichletEigenvalue k * MeasureTheory.dirichletSineFun k x) *
        (phi : ℝ → ℝ) x) volume 0 1 :=
    (Continuous.mul (continuous_const.mul (MeasureTheory.continuous_dirichletSineFun k))
      phi.contDiff.continuous).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun x ↦
      (Real.sqrt 2 * freq * Real.cos (freq * x)) * deriv (phi : ℝ → ℝ) x) volume 0 1 :=
    (Continuous.mul (by fun_prop)
      (phi.contDiff.continuous_deriv (by simp))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hibp (hint1.add hint2)
  rw [hphi0, hphi1, mul_zero, mul_zero, sub_zero, intervalIntegral.integral_add hint1 hint2] at hftc
  have hpull : ∫ x in (0 : ℝ)..1,
      (-MeasureTheory.dirichletEigenvalue k * MeasureTheory.dirichletSineFun k x) *
        (phi : ℝ → ℝ) x = -MeasureTheory.dirichletEigenvalue k *
        ∫ x in (0 : ℝ)..1, MeasureTheory.dirichletSineFun k x * (phi : ℝ → ℝ) x := by
    simp_rw [mul_assoc (-MeasureTheory.dirichletEigenvalue k)]
    exact intervalIntegral.integral_const_mul _ _
  rw [hlhs, hrhs]; linarith [hftc, hpull]

/-- Identification of the 1D Dirichlet Laplacian semigroup on `(0, 1)` with the sine modal
parabolic semigroup. -/
theorem unitIntervalSemigroup_eq_modal (t : ℝ≥0) :
    (TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen).toFun t =
      TauCeti.PDE.modalParabolicSemigroup MeasureTheory.dirichletSineBasis
        MeasureTheory.dirichletEigenvalue t :=
  TauCeti.PDE.dirichletSemigroupL2_eq_modalParabolicSemigroup unitIntervalOpen
    MeasureTheory.dirichletEigenvalue_strictMono.monotone
    (fun k ↦ by rw [value_dirichletSineH10, MeasureTheory.dirichletSineBasis_apply])
    (fun k v ↦ by rw [value_dirichletSineH10, inner_gradient_dirichletSineH10]) t

/-- Modal action of `dirichletSemigroupL2 unitIntervalOpen` against `dirichletSineL2 k`. -/
@[grind =]
theorem inner_unitIntervalSemigroup_dirichletSineL2 (t : ℝ≥0) (f : MeasureTheory.UnitIntervalL2)
    (k : ℕ) :
    ⟪TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen t f, MeasureTheory.dirichletSineL2 k⟫_ℝ =
      Real.exp (-(t : ℝ) * MeasureTheory.dirichletEigenvalue k) *
        ⟪f, MeasureTheory.dirichletSineL2 k⟫_ℝ := by
  change ⟪(TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen).toFun t f,
      MeasureTheory.dirichletSineL2 k⟫_ℝ = _
  rw [unitIntervalSemigroup_eq_modal t, ← MeasureTheory.dirichletSineBasis_apply, real_inner_comm,
    TauCeti.PDE.inner_basis_modalParabolicSemigroup MeasureTheory.dirichletSineBasis
      MeasureTheory.dirichletEigenvalue_strictMono.monotone t.coe_nonneg f k, real_inner_comm]

private lemma inner_gradient_firstOrder_unitIntervalH2 (u₂ : UnitIntervalH2) (v : UnitIntervalH10) :
    ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₂),
        TauCeti.W1p.gradient (v : UnitIntervalH1)⟫_ℝ =
      -⟪(ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLp (TauCeti.Wkp.iteratedGradient 1 u₂),
          TauCeti.W1p.value (v : UnitIntervalH1)⟫_ℝ := by
  set f : MeasureTheory.UnitIntervalL2 :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLp (TauCeti.Wkp.iteratedGradient 1 u₂)
  let gL : UnitIntervalH1 →L[ℝ] Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ)) :=
    TauCeti.W1p.gradientL
  let vL : UnitIntervalH1 →L[ℝ] Lp ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ)) :=
    TauCeti.W1p.valueL
  let S : Set UnitIntervalH1 :=
    { w | ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₂), gL w⟫_ℝ = -⟪f, vL w⟫_ℝ }
  have hclosed : IsClosed S := isClosed_eq (continuous_const.inner (𝕜 := ℝ) gL.continuous)
    ((continuous_const.inner (𝕜 := ℝ) vL.continuous).neg)
  have hmem := TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun phi ↦ ?_) v.2
  · simpa only [S, gL, vL, Set.mem_ofPred_eq, TauCeti.W1p.gradientL_apply,
      TauCeti.W1p.valueL_apply] using hmem
  simp only [S, gL, vL, Set.mem_ofPred_eq, TauCeti.W1p.gradientL_apply, TauCeti.W1p.valueL_apply]
  have hw := (TauCeti.Wkp.hasWeakLineDerivOn_gradient_lowerOrder u₂)
    |>.integral_lineDeriv_smul_eq_neg_integral_smul phi
  have hphi_val := TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume)
    (Omega := unitIntervalOpen) (p := 2) phi
  have hphi_grad : (TauCeti.W1p.gradient
      (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 phi) : ℝ → ℝ)
      =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)] fun x ↦ lineDeriv ℝ (phi : ℝ → ℝ) x 1 := by
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
      (Omega := unitIntervalOpen) 2 phi] with x hx
    have hd : DifferentiableAt ℝ (phi : ℝ → ℝ) x := (phi.contDiff.differentiable (by simp)) x
    rw [hx, gradient_eq_deriv, starRingEnd_apply, star_trivial, hd.lineDeriv_eq_fderiv]
    exact (hd.hasDerivAt.hasFDerivAt.fderiv ▸ by simp)
  have hf_ae := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).coeFn_compLp
    (TauCeti.Wkp.iteratedGradient 1 u₂)
  have hlhs : ⟪TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₂),
      TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 phi)⟫_ℝ =
      ∫ x, lineDeriv ℝ (phi : ℝ → ℝ) x 1 •
        TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u₂) x ∂volume := by
    rw [TauCeti.Wkp.firstOrder_one u₂, L2.inner_def]
    refine (MeasureTheory.integral_congr_ae (hphi_grad.mono fun x hx ↦ ?_)).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_)
    · rw [hx, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
    · rw [TauCeti.lineDeriv_of_notMem_tsupport fun hm ↦ hx (phi.tsupport_subset hm), zero_smul]
  have hrhs : ⟪f, TauCeti.W1p.value
      (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpen 2 phi)⟫_ℝ =
      ∫ x, (phi : ℝ → ℝ) x • TauCeti.Wkp.iteratedGradient 1 u₂ x 1 ∂volume := by
    rw [L2.inner_def]
    refine (MeasureTheory.integral_congr_ae ?_).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_)
    · filter_upwards [hf_ae, hphi_val] with x hx1 hx2
      rw [hx1, ContinuousLinearMap.apply_apply, hx2, RCLike.inner_apply, conj_trivial,
        smul_eq_mul, mul_comm]
    · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (phi.tsupport_subset hm), zero_smul]
  rw [hlhs, hrhs, hw]

/-- One-dimensional elliptic regularity characterization `D(A) = H^2(0, 1) ∩ H^1_0(0, 1)`. -/
theorem mem_unitIntervalLaplacianDomain_iff (u : MeasureTheory.UnitIntervalL2) :
    u ∈ (TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen).domain ↔
      ∃ u₂ : UnitIntervalH2,
        TauCeti.Wkp.firstOrder 1 u₂ ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2 ∧
          TauCeti.Wkp.value 2 u₂ = u := by
  constructor
  · intro hu
    obtain ⟨uW, huW, hact⟩ :=
      TauCeti.PDE.exists_w1p0_of_mem_dirichletLaplacianL2_domain unitIntervalOpen ⟨u, hu⟩
    set g : MeasureTheory.UnitIntervalL2 :=
      TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen ⟨u, hu⟩
    obtain ⟨u₂, h0, hiter⟩ :=
      TauCeti.Wkp.exists_firstOrder_mem_w1p0Submodule_and_iteratedGradient_ae_eq
        ENNReal.ofNat_ne_top zero_lt_one (Lp.memLp g)
    have hfg : (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLp
        (TauCeti.Wkp.iteratedGradient 1 u₂) = g :=
      Lp.ext (Filter.EventuallyEq.trans
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).coeFn_compLp
          (TauCeti.Wkp.iteratedGradient 1 u₂)) hiter)
    set d : UnitIntervalH10 := uW - ⟨TauCeti.Wkp.firstOrder 1 u₂, h0⟩
    have hd_grad : ‖TauCeti.W1p.gradient (d : UnitIntervalH1)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have h1 := hact d; have h2 := inner_gradient_firstOrder_unitIntervalH2 u₂ d; rw [hfg] at h2
      have hsub : TauCeti.W1p.gradient (d : UnitIntervalH1) =
          TauCeti.W1p.gradient (uW : UnitIntervalH1) -
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₂) := by
        simp only [d, ← TauCeti.W1p.gradientL_apply, Submodule.coe_sub, map_sub]
      rw [hsub, inner_sub_left, ← hsub, h1, h2, sub_self]
    have hd0 : d = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
      le_antisymm ((norm_unitIntervalH10_sq_le_mul_norm_gradient_sq d).trans_eq
        (by rw [hd_grad, mul_zero])) (sq_nonneg _)
    have heq : (uW : UnitIntervalH1) = TauCeti.Wkp.firstOrder 1 u₂ := by
      simpa only [Subtype.coe_mk] using congrArg Subtype.val (sub_eq_zero.mp hd0)
    exact ⟨u₂, h0, by rw [← TauCeti.Wkp.value_firstOrder, ← heq, huW]⟩
  · rintro ⟨u₂, h0, rfl⟩
    rw [TauCeti.PDE.mem_dirichletLaplacianL2_domain_iff]
    exact ⟨⟨TauCeti.Wkp.firstOrder 1 u₂, h0⟩, TauCeti.Wkp.value_firstOrder 1 u₂,
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLp (TauCeti.Wkp.iteratedGradient 1 u₂),
      inner_gradient_firstOrder_unitIntervalH2 u₂⟩

/-- On `u₂ ∈ H^2(0, 1) ∩ H^1_0(0, 1)`, `dirichletLaplacianL2` equals `u_{xx}`. -/
theorem dirichletLaplacianL2_eq_iteratedGradient (u₂ : UnitIntervalH2)
    (h0 : TauCeti.Wkp.firstOrder 1 u₂ ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2) :
    TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen
        ⟨TauCeti.Wkp.value 2 u₂, (mem_unitIntervalLaplacianDomain_iff _).mpr ⟨u₂, h0, rfl⟩⟩ =
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLp (TauCeti.Wkp.iteratedGradient 1 u₂) := by
  set u := TauCeti.Wkp.value 2 u₂
  have hu : u ∈ (TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen).domain :=
    (mem_unitIntervalLaplacianDomain_iff u).mpr ⟨u₂, h0, rfl⟩
  obtain ⟨uW, huW, hact⟩ :=
    TauCeti.PDE.exists_w1p0_of_mem_dirichletLaplacianL2_domain unitIntervalOpen ⟨u, hu⟩
  have huW_eq : uW = ⟨TauCeti.Wkp.firstOrder 1 u₂, h0⟩ :=
    Subtype.ext (TauCeti.W1p.ext_value (huW.trans (TauCeti.Wkp.value_firstOrder 1 u₂).symm))
  set f := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLp (TauCeti.Wkp.iteratedGradient 1 u₂)
  set g := TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen ⟨u, hu⟩
  suffices hdiff : g - f = 0 from sub_eq_zero.mp hdiff
  have horth : ∀ v : UnitIntervalH10,
      ⟪g - f, TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2) v⟫_ℝ = 0 :=
    fun v ↦ by
      rw [inner_sub_left, TauCeti.W1p0.valueL_apply]
      have h1 := hact v; rw [huW_eq] at h1; linarith [inner_gradient_firstOrder_unitIntervalH2 u₂ v]
  have hall : ∀ h : UnitIntervalL2, ⟪g - f, h⟫_ℝ = 0 := fun h ↦
    (TauCeti.W1p0.denseRange_valueL_two (mu := volume) (Omega := unitIntervalOpen)).induction_on h
      (isClosed_eq (continuous_const.inner (𝕜 := ℝ) continuous_id) continuous_const) horth
  exact inner_self_eq_zero.mp (hall (g - f))

/-- The `(k + 1)`-st modal boundary input coefficient `b_{k+1} = -⟪ψ, φ_{k+1}⟫_{L^2(0,1)}`. -/
def modalInputCoeff (k : ℕ) : ℝ := -⟪boundaryProfileL2, MeasureTheory.dirichletSineL2 k⟫_ℝ

/-- Definitional unfolding of `modalInputCoeff`. -/
theorem modalInputCoeff_def (k : ℕ) :
    modalInputCoeff k = -⟪boundaryProfileL2, MeasureTheory.dirichletSineL2 k⟫_ℝ := by rfl

/-- Exact closed-form evaluation `b_{k+1} = -4 √2 (k + 1) / ((4 (k + 1)^2 - 1) π)`. -/
theorem modalInputCoeff_eq (k : ℕ) :
    modalInputCoeff k =
      -4 * Real.sqrt 2 * ((k : ℝ) + 1) / ((4 * ((k : ℝ) + 1) ^ 2 - 1) * Real.pi) := by
  rw [modalInputCoeff_def, boundaryProfileL2_def, MeasureTheory.dirichletSineL2_def,
    MeasureTheory.inner_toLp_unitInterval]
  have hm1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h2m1 : 0 < 2 * ((k : ℝ) + 1) + 1 := by linarith
  have h2m_sub1 : 0 < 2 * ((k : ℝ) + 1) - 1 := by linarith
  set freq₁ : ℝ := (2 * ((k : ℝ) + 1) + 1) / 2 * Real.pi
  set freq₂ : ℝ := (2 * ((k : ℝ) + 1) - 1) / 2 * Real.pi
  have hfreq₁ : freq₁ ≠ 0 := mul_ne_zero (by linarith) Real.pi_ne_zero
  have hfreq₂ : freq₂ ≠ 0 := mul_ne_zero (by linarith) Real.pi_ne_zero
  have hprod : ∀ x : ℝ, boundaryProfileFun x * MeasureTheory.dirichletSineFun k x =
      (Real.sqrt 2 / 2) * (Real.sin (freq₁ * x) + Real.sin (freq₂ * x)) := fun x ↦ by
    rw [boundaryProfileFun_def, MeasureTheory.dirichletSineFun_def,
      show freq₁ * x = ((k : ℝ) + 1) * Real.pi * x + Real.pi / 2 * x by dsimp [freq₁]; ring,
      show freq₂ * x = ((k : ℝ) + 1) * Real.pi * x - Real.pi / 2 * x by dsimp [freq₂]; ring,
      Real.sin_add, Real.sin_sub]; ring
  simp_rw [hprod]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun t ↦ (Real.sqrt 2 / 2) * (-Real.cos (freq₁ * t) / freq₁ - Real.cos (freq₂ * t) / freq₂))
      ((Real.sqrt 2 / 2) * (Real.sin (freq₁ * x) + Real.sin (freq₂ * x))) x := fun x _ ↦
    (((((hasDerivAt_id' x).const_mul freq₁).cos.neg.div_const freq₁).sub
      (((hasDerivAt_id' x).const_mul freq₂).cos.div_const freq₂)).const_mul
      (Real.sqrt 2 / 2)).congr_deriv (by field_simp [hfreq₁, hfreq₂]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦
      (Real.sqrt 2 / 2) * (Real.sin (freq₁ * x) + Real.sin (freq₂ * x))).intervalIntegrable 0 1)]
  have hcos1 : Real.cos (freq₁ * 1) = 0 := by
    rw [mul_one, show freq₁ = ((k + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 by
      dsimp [freq₁]; push_cast; ring, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.sin_nat_mul_pi]; ring
  have hcos2 : Real.cos (freq₂ * 1) = 0 := by
    rw [mul_one, show freq₂ = (k : ℝ) * Real.pi + Real.pi / 2 by dsimp [freq₂]; ring,
      Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_nat_mul_pi]; ring
  rw [hcos1, hcos2, mul_zero, mul_zero, Real.cos_zero]
  have h4m : 4 * ((k : ℝ) + 1) ^ 2 - 1 ≠ 0 := by nlinarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  dsimp only [freq₁, freq₂]; rw [eq_div_iff (mul_ne_zero h4m hpi)]
  field_simp [hpi, h2m1.ne', h2m_sub1.ne']; ring

/-- Every modal boundary input coefficient is strictly negative. -/
theorem modalInputCoeff_neg (k : ℕ) : modalInputCoeff k < 0 := by
  rw [modalInputCoeff_eq]
  have hm : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  exact div_neg_of_neg_of_pos (by nlinarith [Real.sqrt_pos.mpr zero_lt_two])
    (mul_pos (by nlinarith) Real.pi_pos)

/-- Every modal boundary input coefficient is nonzero. -/
theorem modalInputCoeff_ne_zero (k : ℕ) : modalInputCoeff k ≠ 0 := (modalInputCoeff_neg k).ne

/-- Spectral boundary-trace identity `(λ_k - π^2 / 4) ⟪ψ, φ_k⟫ = √2 (k + 1) π`. -/
theorem eigenvalue_sub_pi_sq_div_four_mul_inner_boundaryProfile (k : ℕ) :
    (MeasureTheory.dirichletEigenvalue k - Real.pi ^ 2 / 4) *
        ⟪boundaryProfileL2, MeasureTheory.dirichletSineL2 k⟫_ℝ =
      Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) := by
  have hinner : ⟪boundaryProfileL2, MeasureTheory.dirichletSineL2 k⟫_ℝ = -modalInputCoeff k := by
    rw [modalInputCoeff_def, neg_neg]
  rw [hinner, modalInputCoeff_eq, MeasureTheory.dirichletEigenvalue_def]
  have hm : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hden : (4 * ((k : ℝ) + 1) ^ 2 - 1) * Real.pi ≠ 0 :=
    mul_ne_zero (by nlinarith) Real.pi_ne_zero
  rw [mul_neg, ← neg_mul, mul_div_assoc', div_eq_iff hden]; ring

/-- Guarded cubic Nemytskii operator `u ↦ u^3` on `UnitIntervalL2`. -/
def cubicNemytskiiL2 (u : MeasureTheory.UnitIntervalL2) : MeasureTheory.UnitIntervalL2 := by
  classical
  exact if h : MemLp (fun x ↦ (u x) ^ 3) 2 (volume.restrict (Ioo (0 : ℝ) 1))
    then h.toLp (fun x ↦ (u x) ^ 3) else 0

/-- Definitional unfolding of `cubicNemytskiiL2`. -/
theorem cubicNemytskiiL2_def (u : MeasureTheory.UnitIntervalL2) :
    cubicNemytskiiL2 u = by
      classical
      exact if h : MemLp (fun x ↦ (u x) ^ 3) 2 (volume.restrict (Ioo (0 : ℝ) 1))
        then h.toLp (fun x ↦ (u x) ^ 3) else 0 := by rfl

/-- Evaluation of `cubicNemytskiiL2 u` when `(u ·)^3` belongs to `L^2((0, 1))`. -/
theorem cubicNemytskiiL2_of_memLp {u : MeasureTheory.UnitIntervalL2}
    (h : MemLp (fun x ↦ (u x) ^ 3) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    cubicNemytskiiL2 u = h.toLp (fun x ↦ (u x) ^ 3) := by
  classical rw [cubicNemytskiiL2_def]; split_ifs; rfl

/-- Almost-everywhere pointwise evaluation of `cubicNemytskiiL2 u` under `MemLp`. -/
theorem coeFn_cubicNemytskiiL2 {u : MeasureTheory.UnitIntervalL2}
    (h : MemLp (fun x ↦ (u x) ^ 3) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    (cubicNemytskiiL2 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ (u x) ^ 3 := by
  rw [cubicNemytskiiL2_of_memLp h]; exact h.coeFn_toLp

@[simp, grind =]
theorem cubicNemytskiiL2_zero : cubicNemytskiiL2 0 = 0 := by
  have hae : (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ((0 : MeasureTheory.UnitIntervalL2) x) ^ 3 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with x hx
    rw [hx, Pi.zero_apply, zero_pow (by norm_num : 3 ≠ 0)]
  have h0 : MemLp (fun x ↦ ((0 : MeasureTheory.UnitIntervalL2) x) ^ 3) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (MemLp.zero : MemLp (fun _ : ℝ ↦ (0 : ℝ)) 2 (volume.restrict (Ioo (0 : ℝ) 1))).ae_eq hae
  rw [cubicNemytskiiL2_of_memLp h0]
  exact Lp.ext (h0.coeFn_toLp.trans
    (hae.symm.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))).symm))

/-- Any `u ∈ L^2((0, 1))` with `|u x| ≤ M` a.e. satisfies `(u ·)^3 ∈ L^2((0, 1))`. -/
theorem memLp_cube_of_ae_abs_le {u : MeasureTheory.UnitIntervalL2} {M : ℝ}
    (hu : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), |u x| ≤ M) :
    MemLp (fun x ↦ (u x) ^ 3) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine ((Lp.memLp u).norm.const_mul (M ^ 2)).mono' ((Lp.aestronglyMeasurable u).pow 3) ?_
  filter_upwards [hu] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, show |u x| ^ 3 = |u x| ^ 2 * |u x| by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 2) (abs_nonneg _)

/-- Quantitative `L^2` bound `‖u^3‖_{L^2(0,1)} ≤ M^2 ‖u‖_{L^2(0,1)}` whenever `|u x| ≤ M` a.e. -/
theorem norm_cubicNemytskiiL2_le_of_ae_abs_le {u : MeasureTheory.UnitIntervalL2} {M : ℝ}
    (hu : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), |u x| ≤ M) :
    ‖cubicNemytskiiL2 u‖ ≤ M ^ 2 * ‖u‖ := by
  have hmem := memLp_cube_of_ae_abs_le hu
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (sq_nonneg M) (norm_nonneg u)) ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow, ← real_inner_self_eq_norm_sq,
    L2.inner_def, ← MeasureTheory.integral_const_mul]
  refine integral_mono_ae
    ((Lp.memLp (cubicNemytskiiL2 u)).integrable_sq.congr
      (Eventually.of_forall fun _ ↦ by simp [sq]))
    (((Lp.memLp u).integrable_sq.const_mul ((M ^ 2) ^ 2)).congr
      (Eventually.of_forall fun _ ↦ by simp [sq])) ?_
  filter_upwards [coeFn_cubicNemytskiiL2 hmem, hu] with x hcx hx
  rw [hcx, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
  have h2 : (u x) ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h4 : (u x) ^ 4 ≤ (M ^ 2) ^ 2 := by
    rw [show (u x) ^ 4 = ((u x) ^ 2) ^ 2 by ring]; exact pow_le_pow_left₀ (sq_nonneg _) h2 2
  calc (u x) ^ 3 * (u x) ^ 3 = (u x) ^ 4 * (u x * u x) := by ring
    _ ≤ (M ^ 2) ^ 2 * (u x * u x) := mul_le_mul_of_nonneg_right h4 (mul_self_nonneg _)

/-- Local Lipschitz bound `‖u^3 - v^3‖_{L^2(0,1)} ≤ (3 / 2) (M_u^2 + M_v^2) ‖u - v‖_{L^2(0,1)}`. -/
theorem norm_cubicNemytskiiL2_sub_le_of_ae_abs_le {u v : MeasureTheory.UnitIntervalL2} {Mu Mv : ℝ}
    (hu : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), |u x| ≤ Mu)
    (hv : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), |v x| ≤ Mv) :
    ‖cubicNemytskiiL2 u - cubicNemytskiiL2 v‖ ≤ (3 / 2 : ℝ) * (Mu ^ 2 + Mv ^ 2) * ‖u - v‖ := by
  have hmu := memLp_cube_of_ae_abs_le hu; have hmv := memLp_cube_of_ae_abs_le hv
  set C : ℝ := (3 / 2 : ℝ) * (Mu ^ 2 + Mv ^ 2)
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by positivity) (norm_nonneg _)) ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow, ← real_inner_self_eq_norm_sq,
    L2.inner_def, ← MeasureTheory.integral_const_mul]
  refine integral_mono_ae
    ((Lp.memLp (cubicNemytskiiL2 u - cubicNemytskiiL2 v)).integrable_sq.congr
      (Eventually.of_forall fun _ ↦ by simp [sq]))
    (((Lp.memLp (u - v)).integrable_sq.const_mul (C ^ 2)).congr
      (Eventually.of_forall fun _ ↦ by simp [sq])) ?_
  filter_upwards [Lp.coeFn_sub (cubicNemytskiiL2 u) (cubicNemytskiiL2 v), Lp.coeFn_sub u v,
    coeFn_cubicNemytskiiL2 hmu, coeFn_cubicNemytskiiL2 hmv, hu, hv] with
    x hsub3 hsub hcu hcv hxu hxv
  rw [hsub3, Pi.sub_apply, hcu, hcv, hsub, Pi.sub_apply, RCLike.inner_apply, RCLike.inner_apply,
    conj_trivial, conj_trivial]
  have h2u : (u x) ^ 2 ≤ Mu ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hxu 2
  have h2v : (v x) ^ 2 ≤ Mv ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hxv 2
  have hsq_q : ((u x) ^ 2 + u x * v x + (v x) ^ 2) ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ (by nlinarith [sq_nonneg (u x + v x / 2), sq_nonneg (v x)])
      (by dsimp [C]; nlinarith [sq_nonneg (u x - v x)]) 2
  calc ((u x) ^ 3 - (v x) ^ 3) * ((u x) ^ 3 - (v x) ^ 3)
      = ((u x) ^ 2 + u x * v x + (v x) ^ 2) ^ 2 * ((u x - v x) * (u x - v x)) := by ring
    _ ≤ C ^ 2 * ((u x - v x) * (u x - v x)) := mul_le_mul_of_nonneg_right hsq_q (mul_self_nonneg _)

/-- Every `u ∈ H^1(0, 1)` satisfies `(W1p.value u ·)^3 ∈ L^2((0, 1))`, with
`‖cubicNemytskiiL2 (W1p.value u)‖ ≤ 2 ‖u‖_{H^1}^2 ‖W1p.value u‖_{L^2}`. -/
theorem memLp_cube_of_unitIntervalH1 (u : UnitIntervalH1) :
    MemLp (fun x ↦ (TauCeti.W1p.value u x) ^ 3) 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      ‖cubicNemytskiiL2 (TauCeti.W1p.value u)‖ ≤ 2 * ‖u‖ ^ 2 * ‖TauCeti.W1p.value u‖ := by
  have hae : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      |TauCeti.W1p.value u x| ≤ Real.sqrt 2 * ‖u‖ := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u] with x hx
    rw [hx]; simpa only [sub_zero, TauCeti.sobolevIntervalConst_one] using
      TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst zero_lt_one u
        (projIcc 0 1 zero_le_one x)
  exact ⟨memLp_cube_of_ae_abs_le hae, by
    simpa only [mul_pow, Real.sq_sqrt zero_le_two] using norm_cubicNemytskiiL2_le_of_ae_abs_le hae⟩

/-! ### 3. Modal Truncation, Ackermann Feedback Law, and Frequency Lyapunov Functional -/

/-- Number of controlled low-frequency Dirichlet sine modes `N = ⌊√(2 λ + 1) / π⌋`. -/
def modalCutoffN (lam : ℝ) : ℕ := Nat.floor (Real.sqrt (2 * lam + 1) / Real.pi)
/-- Definitional unfolding of `modalCutoffN`. -/
theorem modalCutoffN_def (lam : ℝ) :
    modalCutoffN lam = Nat.floor (Real.sqrt (2 * lam + 1) / Real.pi) := by rfl

/-- For `λ > 2 π^2`, the modal cutoff satisfies `1 < modalCutoffN lam`. -/
theorem one_lt_modalCutoffN {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam) : 1 < modalCutoffN lam := by
  have hsq : (2 * Real.pi) ^ 2 < 2 * lam + 1 := by nlinarith [Real.pi_pos]
  exact Nat.lt_of_lt_of_le Nat.one_lt_two
    (Nat.le_floor ((le_div_iff₀ Real.pi_pos).mpr (Real.lt_sqrt_of_sq_lt hsq).le))

/-- For `λ > 2 π^2`, the `N`-th Dirichlet eigenvalue satisfies `1 < λ_N`. -/
theorem one_lt_dirichletEigenvalue_modalCutoffN {lam : ℝ} (_hlam : 2 * Real.pi ^ 2 < lam) :
    1 < dirichletEigenvalue (modalCutoffN lam - 1) := by
  have hpi : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  linarith [dirichletEigenvalue_ge_pi_sq (modalCutoffN lam - 1)]

/-- Low-frequency eigenvalue bound `λ_{k+1} ≤ 1 + 2 λ` for `k < modalCutoffN lam`. -/
theorem dirichletEigenvalue_le_of_lt_modalCutoffN {lam : ℝ} (hlam : 0 ≤ 2 * lam + 1)
    {k : ℕ} (hk : k < modalCutoffN lam) : dirichletEigenvalue k ≤ 1 + 2 * lam := by
  have hk1 : ((k : ℝ) + 1) ≤ Real.sqrt (2 * lam + 1) / Real.pi :=
    (by exact_mod_cast Nat.succ_le_of_lt hk : ((k : ℝ) + 1) ≤ modalCutoffN lam).trans
      (Nat.floor_le (by positivity))
  have hmul : ((k : ℝ) + 1) * Real.pi ≤ Real.sqrt (2 * lam + 1) := (le_div_iff₀ Real.pi_pos).mp hk1
  rw [dirichletEigenvalue_def]
  linarith [pow_le_pow_left₀ (by positivity) hmul 2, Real.sq_sqrt hlam]

/-- High-frequency dissipation gap `1 + 2 λ < λ_{k+1}` for `modalCutoffN lam ≤ k`. -/
theorem lt_dirichletEigenvalue_of_modalCutoffN_le {lam : ℝ} (hlam : 0 ≤ 2 * lam + 1)
    {k : ℕ} (hk : modalCutoffN lam ≤ k) : 1 + 2 * lam < dirichletEigenvalue k := by
  have hmul : Real.sqrt (2 * lam + 1) < ((k : ℝ) + 1) * Real.pi :=
    (div_lt_iff₀ Real.pi_pos).mp
      ((Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.add_le_add_right hk 1))
  rw [dirichletEigenvalue_def]
  linarith [pow_lt_pow_left₀ hmul (Real.sqrt_nonneg _) two_ne_zero, Real.sq_sqrt hlam]

/-- Open-loop low-frequency eigenvalue vector `μ = (1 - π^2 / 4, 1 - λ_1, ..., 1 - λ_N)`. -/
def openLoopEigenvalue (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  Fin.cases (1 - Real.pi ^ 2 / 4) (fun j ↦ 1 - dirichletEigenvalue j.1) i
/-- Definitional unfolding of `openLoopEigenvalue`. -/
theorem openLoopEigenvalue_def (N : ℕ) (i : Fin (N + 1)) : openLoopEigenvalue N i =
    Fin.cases (1 - Real.pi ^ 2 / 4) (fun j ↦ 1 - dirichletEigenvalue j.1) i := by rfl
@[simp, grind =]
theorem openLoopEigenvalue_zero (N : ℕ) : openLoopEigenvalue N 0 = 1 - Real.pi ^ 2 / 4 := by rfl
@[simp, grind =]
theorem openLoopEigenvalue_succ (N : ℕ) (j : Fin N) :
    openLoopEigenvalue N j.succ = 1 - dirichletEigenvalue j.1 := by rfl

/-- The open-loop eigenvalues `μ_0 > μ_1 > ... > μ_N` are strictly decreasing. -/
theorem openLoopEigenvalue_strictAnti (N : ℕ) : StrictAnti (openLoopEigenvalue N) := by
  intro i k
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun k' ↦ ?_) k <;> intro hik
  · exact (lt_irrefl 0 hik).elim
  · rw [openLoopEigenvalue_zero, openLoopEigenvalue_succ]
    linarith [dirichletEigenvalue_ge_pi_sq k'.1, sq_pos_of_pos Real.pi_pos]
  · exact (Fin.not_lt_zero i'.succ hik).elim
  · rw [openLoopEigenvalue_succ, openLoopEigenvalue_succ]
    linarith [dirichletEigenvalue_strictMono (Fin.succ_lt_succ_iff.mp hik)]

/-- All open-loop low-frequency eigenvalues `μ_0, ..., μ_N` are pairwise distinct. -/
theorem openLoopEigenvalue_injective (N : ℕ) : Function.Injective (openLoopEigenvalue N) :=
  (openLoopEigenvalue_strictAnti N).injective

/-- Every open-loop eigenvalue `μ_i` satisfies `μ_i ≤ 1 - π^2 / 4 < 0`. -/
theorem openLoopEigenvalue_lt_zero (N : ℕ) (i : Fin (N + 1)) :
    openLoopEigenvalue N i ≤ 1 - Real.pi ^ 2 / 4 ∧ 1 - Real.pi ^ 2 / 4 < 0 := by
  refine ⟨?_, by nlinarith [Real.pi_gt_three]⟩
  rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hpos
  · exact le_rfl
  · exact ((openLoopEigenvalue_strictAnti N) hpos).le

/-- Lower bound `-2 λ ≤ μ_i` for `i : Fin (modalCutoffN lam + 1)` when `λ > 2 π^2`. -/
theorem neg_two_mul_le_openLoopEigenvalue {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam)
    (i : Fin (modalCutoffN lam + 1)) : -2 * lam ≤ openLoopEigenvalue (modalCutoffN lam) i := by
  refine Fin.cases (by rw [openLoopEigenvalue_zero]; nlinarith [Real.pi_gt_three]) (fun j ↦ ?_) i
  rw [openLoopEigenvalue_succ]
  linarith [dirichletEigenvalue_le_of_lt_modalCutoffN (by nlinarith [Real.pi_gt_three]) j.2]

/-- Open-loop diagonal matrix `A_0 = diag(1 - π^2 / 4, 1 - λ_1, ..., 1 - λ_N)`. -/
def openLoopMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal (openLoopEigenvalue N)
/-- Definitional unfolding of `openLoopMatrix`. -/
theorem openLoopMatrix_def (N : ℕ) :
    openLoopMatrix N = Matrix.diagonal (openLoopEigenvalue N) := by rfl

/-- Open-loop modal input vector `B_0 = (1, b_1, ..., b_N)^⊤`. -/
def openLoopInputVec (N : ℕ) (i : Fin (N + 1)) : ℝ := Fin.cases 1 (fun j ↦ modalInputCoeff j.1) i
/-- Definitional unfolding of `openLoopInputVec`. -/
theorem openLoopInputVec_def (N : ℕ) (i : Fin (N + 1)) :
    openLoopInputVec N i = Fin.cases 1 (fun j ↦ modalInputCoeff j.1) i := by rfl
@[simp, grind =]
theorem openLoopInputVec_zero (N : ℕ) : openLoopInputVec N 0 = 1 := by rfl
@[simp, grind =]
theorem openLoopInputVec_succ (N : ℕ) (j : Fin N) :
    openLoopInputVec N j.succ = modalInputCoeff j.1 := by rfl
/-- Every coordinate of `B_0` is nonzero. -/
theorem openLoopInputVec_ne_zero (N : ℕ) (i : Fin (N + 1)) : openLoopInputVec N i ≠ 0 :=
  Fin.cases one_ne_zero (fun j ↦ modalInputCoeff_ne_zero j.1) i

/-- Coordinate vector `(a, ⟨w, φ_1⟩, ..., ⟨w, φ_N⟩)` of the shifted state `(w, a)`. -/
def shiftedLowFreqVec (N : ℕ) (w : UnitIntervalL2) (a : ℝ) : Fin (N + 1) → ℝ :=
  Fin.cases a (fun j ↦ ⟪w, dirichletSineL2 j.1⟫_ℝ)
@[simp, grind =]
theorem shiftedLowFreqVec_zero (N : ℕ) (w : UnitIntervalL2) (a : ℝ) :
    shiftedLowFreqVec N w a 0 = a := by rfl
@[simp, grind =]
theorem shiftedLowFreqVec_succ (N : ℕ) (w : UnitIntervalL2) (a : ℝ) (j : Fin N) :
    shiftedLowFreqVec N w a j.succ = ⟪w, dirichletSineL2 j.1⟫_ℝ := by rfl

/-- Parseval split of `‖w‖_{L^2(0,1)}^2` into its first `N` modes and high-frequency tail. -/
theorem norm_sq_eq_lowFreq_sum_add_highFreq_tsum (N : ℕ) (w : UnitIntervalL2) :
    Summable (fun k : ℕ ↦ ⟪w, dirichletSineL2 k⟫_ℝ ^ 2) ∧
      ‖w‖ ^ 2 = (∑ j : Fin N, ⟪w, dirichletSineL2 j.1⟫_ℝ ^ 2) +
        ∑' k : ℕ, ⟪w, dirichletSineL2 (N + k)⟫_ℝ ^ 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  set c := dirichletSineBasis.repr w
  have hc_sum : Summable (fun k : ℕ ↦ ‖c k‖ ^ 2) := by simpa using (lp.memℓp c).summable h2
  have hterm : (fun k : ℕ ↦ ‖c k‖ ^ 2) = fun k : ℕ ↦ ⟪w, dirichletSineL2 k⟫_ℝ ^ 2 := by
    ext k; rw [Real.norm_eq_abs, sq_abs]; change (dirichletSineBasis.repr w k) ^ 2 = _
    rw [dirichletSineBasis_repr_apply, real_inner_comm]
  rw [hterm] at hc_sum; refine ⟨hc_sum, ?_⟩
  have hc_norm : ‖c‖ = ‖w‖ := dirichletSineBasis.repr.norm_map w
  have hnorm : ‖w‖ ^ 2 = ∑' k : ℕ, ‖c k‖ ^ 2 := by
    rw [← hc_norm]; simpa [Real.norm_eq_abs, sq_abs] using lp.norm_rpow_eq_tsum h2 c
  rw [hnorm, hterm, ← hc_sum.sum_add_tsum_nat_add N,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ ⟪w, dirichletSineL2 j⟫_ℝ ^ 2)]
  congr 1; exact tsum_congr fun k ↦ by rw [add_comm]

/-- Continuous linear map `(w, a) ↦ Y = (a, ⟨w, φ_1⟩, ..., ⟨w, φ_N⟩)^⊤`. -/
def shiftedLowFreqMap (N : ℕ) : StateSpaceH →L[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
  LinearMap.mkContinuous
    { toFun := fun wa ↦ WithLp.toLp 2 (shiftedLowFreqVec N wa.fst wa.snd)
      map_add' := fun u v ↦ by
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [shiftedLowFreqVec, inner_add_left]
      map_smul' := fun c u ↦ by
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [shiftedLowFreqVec, inner_smul_left] }
    1 fun wa ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul]
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg wa) ?_
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, norm_stateSpaceH]
      simp only [shiftedLowFreqVec_zero, shiftedLowFreqVec_succ, Real.norm_eq_abs, sq_abs]
      have ⟨_, hparseval⟩ := norm_sq_eq_lowFreq_sum_add_highFreq_tsum N wa.fst
      have htail : 0 ≤ ∑' k : ℕ, ⟪wa.fst, dirichletSineL2 (N + k)⟫_ℝ ^ 2 :=
        tsum_nonneg fun _ ↦ sq_nonneg _
      nlinarith [sq_abs wa.snd, hparseval, htail,
        mul_nonneg (norm_nonneg wa.fst) (abs_nonneg wa.snd)]
@[simp, grind =]
theorem shiftedLowFreqMap_apply (N : ℕ) (wa : StateSpaceH) (i : Fin (N + 1)) :
    (shiftedLowFreqMap N wa).ofLp i = shiftedLowFreqVec N wa.fst wa.snd i := by rfl
/-- Contraction bound `‖shiftedLowFreqMap N wa‖_2 ≤ ‖wa‖_{\mathcal{H}}`. -/
theorem norm_shiftedLowFreqMap_le (N : ℕ) (wa : StateSpaceH) : ‖shiftedLowFreqMap N wa‖ ≤ ‖wa‖ := by
  simpa only [one_mul] using (shiftedLowFreqMap N).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ zero_le_one _) wa

/-- Exact Parseval split `a^2 + ‖w‖_{L^2}^2 = ‖Y‖_2^2 + ∑'_{k} ⟨w, φ_{N+k+1}⟩^2`. -/
theorem sq_add_norm_sq_eq_lowFreq_add_tsum_highFreq (N : ℕ) (w : UnitIntervalL2) (a : ℝ) :
    a ^ 2 + ‖w‖ ^ 2 = ‖shiftedLowFreqMap N (WithLp.toLp 1 (w, a))‖ ^ 2 +
      ∑' k : ℕ, ⟪w, dirichletSineL2 (N + k)⟫_ℝ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  simp only [shiftedLowFreqMap_apply, WithLp.toLp_fst, WithLp.toLp_snd, shiftedLowFreqVec_zero,
    shiftedLowFreqVec_succ, Real.norm_eq_abs, sq_abs]
  linarith [(norm_sq_eq_lowFreq_sum_add_highFreq_tsum N w).2]

/-- Low-frequency modal projection `(y, a) ↦ Y` of `(y - \mathcal{D} a, a)` on `StateSpaceH`. -/
def lowFreqModeMap (N : ℕ) : StateSpaceH →L[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
  (shiftedLowFreqMap N).comp toShiftedStateH.toContinuousLinearMap
/-- Definitional unfolding of `lowFreqModeMap`. -/
theorem lowFreqModeMap_def (N : ℕ) :
    lowFreqModeMap N = (shiftedLowFreqMap N).comp toShiftedStateH.toContinuousLinearMap := by rfl
@[simp, grind =]
theorem lowFreqModeMap_apply (N : ℕ) (ya : StateSpaceH) :
    lowFreqModeMap N ya = shiftedLowFreqMap N (toShiftedStateH ya) := by rfl

/-- Target pole placement eigenvalues `λ̂_i = -3 λ - (⌊λ⌋ / N) i` for `i : Fin (N + 1)`. -/
def targetPole (lam : ℝ) (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  -3 * lam - (Int.floor lam : ℝ) / (N : ℝ) * (i.1 : ℝ)
/-- Definitional unfolding of `targetPole`. -/
theorem targetPole_def (lam : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    targetPole lam N i = -3 * lam - (Int.floor lam : ℝ) / (N : ℝ) * (i.1 : ℝ) := by rfl

/-- For `λ > 2 π^2` and `N = modalCutoffN lam`, `-4 λ ≤ λ̂_i ≤ -3 λ`. -/
theorem targetPole_bounds {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam)
    (i : Fin (modalCutoffN lam + 1)) :
    -4 * lam ≤ targetPole lam (modalCutoffN lam) i ∧
      targetPole lam (modalCutoffN lam) i ≤ -3 * lam := by
  have hN_pos : (0 : ℝ) < modalCutoffN lam := by
    exact_mod_cast (zero_lt_one.trans (one_lt_modalCutoffN hlam))
  have hfl_nn : (0 : ℝ) ≤ (Int.floor lam : ℝ) := by
    exact_mod_cast Int.floor_nonneg.mpr (by nlinarith [Real.pi_gt_three])
  have hi_le : (i.1 : ℝ) ≤ modalCutoffN lam := by exact_mod_cast Nat.le_of_lt_succ i.2
  rw [targetPole_def]
  have hfrac_nn : 0 ≤ (Int.floor lam : ℝ) / (modalCutoffN lam : ℝ) * (i.1 : ℝ) := by positivity
  have hfrac_le : (Int.floor lam : ℝ) / (modalCutoffN lam : ℝ) * (i.1 : ℝ) ≤ lam :=
    ((mul_le_mul_of_nonneg_left hi_le (div_nonneg hfl_nn hN_pos.le)).trans_eq
      (div_mul_cancel₀ _ hN_pos.ne')).trans (Int.floor_le lam)
  exact ⟨by linarith, by linarith⟩

/-- Strict decrease `λ̂_0 > λ̂_1 > ... > λ̂_N` of target poles for `λ > 2 π^2` and `N > 0`. -/
theorem targetPole_strictAnti {lam : ℝ} (hlam : 2 * Real.pi ^ 2 < lam) {N : ℕ} (hN : 0 < N) :
    StrictAnti (targetPole lam N) := by
  intro i j hij; rw [targetPole_def, targetPole_def]
  have h1 : (1 : ℤ) ≤ Int.floor lam := Int.le_floor.mpr (by norm_num; nlinarith [Real.pi_gt_three])
  have hfl_pos : (0 : ℝ) < (Int.floor lam : ℝ) := by exact_mod_cast (zero_lt_one.trans_le h1)
  have hdiv_pos : 0 < (Int.floor lam : ℝ) / (N : ℝ) := div_pos hfl_pos (Nat.cast_pos.mpr hN)
  linarith [mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij : (i.1 : ℝ) < j.1) hdiv_pos]

/-- Kalman controllability matrix `\mathcal{C}(A_0, B_0) = [B_0, A_0 B_0, ..., A_0^{m-1} B_0]`. -/
def kalmanControllabilityMatrix {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ) (B₀ : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ ((A₀ ^ j.1) *ᵥ B₀) i
/-- Definitional unfolding of `kalmanControllabilityMatrix`. -/
theorem kalmanControllabilityMatrix_def {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ) (B₀ : Fin m → ℝ) :
    kalmanControllabilityMatrix A₀ B₀ = Matrix.of fun i j ↦ ((A₀ ^ j.1) *ᵥ B₀) i := by rfl
@[simp, grind =]
theorem kalmanControllabilityMatrix_apply {m : ℕ} (A₀ : Matrix (Fin m) (Fin m) ℝ) (B₀ : Fin m → ℝ)
    (i j : Fin m) : kalmanControllabilityMatrix A₀ B₀ i j = ((A₀ ^ j.1) *ᵥ B₀) i := by rfl

/-- Exact diagonal-Vandermonde factorization of `\mathcal{C}(A_0, B_0)`. -/
theorem kalmanControllabilityMatrix_openLoop (N : ℕ) :
    kalmanControllabilityMatrix (openLoopMatrix N) (openLoopInputVec N) =
      Matrix.diagonal (openLoopInputVec N) * Matrix.vandermonde (openLoopEigenvalue N) := by
  ext i j; rw [kalmanControllabilityMatrix_apply, openLoopMatrix_def, Matrix.diagonal_pow,
    Matrix.mulVec_diagonal, Pi.pow_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply, mul_comm]

/-- Nonvanishing determinant of `\mathcal{C}(A_0, B_0)` (Kalman rank condition). -/
theorem det_kalmanControllabilityMatrix_openLoop_ne_zero (N : ℕ) :
    (kalmanControllabilityMatrix (openLoopMatrix N) (openLoopInputVec N)).det ≠ 0 := by
  rw [kalmanControllabilityMatrix_openLoop, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_vandermonde]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ openLoopInputVec_ne_zero N i) ?_
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  exact sub_ne_zero.mpr fun heq ↦ (Finset.mem_Ioi.mp hj).ne' (openLoopEigenvalue_injective N heq)

/-- Invertibility (`IsUnit`) of the open-loop Kalman controllability matrix. -/
theorem isUnit_kalmanControllabilityMatrix_openLoop (N : ℕ) :
    IsUnit (kalmanControllabilityMatrix (openLoopMatrix N) (openLoopInputVec N)) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (IsUnit.mk0 _ (det_kalmanControllabilityMatrix_openLoop_ne_zero N))

/-- Target closed-loop characteristic polynomial `\mathcal{X}(X) = ∏_{i} (X - λ̂_i)`. -/
def desiredCharPoly (lam : ℝ) (N : ℕ) : ℝ[X] := ∏ i : Fin (N + 1), (X - C (targetPole lam N i))
/-- Definitional unfolding of `desiredCharPoly`. -/
theorem desiredCharPoly_def (lam : ℝ) (N : ℕ) :
    desiredCharPoly lam N = ∏ i : Fin (N + 1), (X - C (targetPole lam N i)) := by rfl

/-- Target characteristic polynomial evaluated at `A_0`: `\mathcal{X}_{A_0 + B_0 K}(A_0)`. -/
def desiredCharPolyEval (lam : ℝ) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  aeval (openLoopMatrix N) (desiredCharPoly lam N)
/-- Definitional unfolding of `desiredCharPolyEval`. -/
theorem desiredCharPolyEval_def (lam : ℝ) (N : ℕ) :
    desiredCharPolyEval lam N = aeval (openLoopMatrix N) (desiredCharPoly lam N) := by rfl

/-- Controller gain row `K = -e_{N+1}^⊤ \mathcal{C}(A_0, B_0)^{-1} \mathcal{X}(A_0)`. -/
def ackermannGainVec (lam : ℝ) : Fin (modalCutoffN lam + 1) → ℝ :=
  -(Pi.single (Fin.last (modalCutoffN lam)) (1 : ℝ) ᵥ*
      ((kalmanControllabilityMatrix (openLoopMatrix (modalCutoffN lam))
          (openLoopInputVec (modalCutoffN lam)))⁻¹ * desiredCharPolyEval lam (modalCutoffN lam)))
/-- Definitional unfolding of `ackermannGainVec`. -/
theorem ackermannGainVec_def (lam : ℝ) : ackermannGainVec lam =
    -(Pi.single (Fin.last (modalCutoffN lam)) (1 : ℝ) ᵥ*
        ((kalmanControllabilityMatrix (openLoopMatrix (modalCutoffN lam))
            (openLoopInputVec (modalCutoffN lam)))⁻¹ *
          desiredCharPolyEval lam (modalCutoffN lam))) := by rfl

/-- Linear modal boundary feedback functional `\mathcal{K}_λ : \mathcal{H} →L[ℝ] ℝ`. -/
def modalFeedbackLaw (lam : ℝ) : StateSpaceH →L[ℝ] ℝ :=
  (innerSL ℝ (WithLp.toLp 2 (ackermannGainVec lam))).comp (lowFreqModeMap (modalCutoffN lam))
/-- Definitional unfolding of `modalFeedbackLaw`. -/
theorem modalFeedbackLaw_def (lam : ℝ) : modalFeedbackLaw lam =
    (innerSL ℝ (WithLp.toLp 2 (ackermannGainVec lam))).comp
      (lowFreqModeMap (modalCutoffN lam)) := by rfl

/-- Dot-product formula `\mathcal{K}_λ(y, a) = K ⬝ᵥ Y` on `StateSpaceH`. -/
theorem modalFeedbackLaw_apply_eq_dotProduct (lam : ℝ) (ya : StateSpaceH) :
    modalFeedbackLaw lam ya = ackermannGainVec lam ⬝ᵥ
      shiftedLowFreqVec (modalCutoffN lam) (ya.fst - boundaryLiftOp ya.snd) ya.snd := by
  rw [modalFeedbackLaw_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    lowFreqModeMap_apply, toShiftedStateH_apply, PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [shiftedLowFreqMap_apply, WithLp.toLp_fst, WithLp.toLp_snd, RCLike.inner_apply,
    conj_trivial, mul_comm]

/-- Explicit modal sum formula for `\mathcal{K}_λ(y, a)`. -/
theorem modalFeedbackLaw_apply (lam : ℝ) (ya : StateSpaceH) :
    modalFeedbackLaw lam ya = ackermannGainVec lam 0 * ya.snd +
      ∑ j : Fin (modalCutoffN lam), ackermannGainVec lam j.succ *
        ⟪ya.fst - boundaryLiftOp ya.snd, dirichletSineL2 j.1⟫_ℝ := by
  rw [modalFeedbackLaw_apply_eq_dotProduct, dotProduct, Fin.sum_univ_succ]
  simp only [shiftedLowFreqVec_zero, shiftedLowFreqVec_succ]

/-- Closed-loop low-frequency matrix `F = A_0 + B_0 K`. -/
def closedLoopMatrix (lam : ℝ) :
    Matrix (Fin (modalCutoffN lam + 1)) (Fin (modalCutoffN lam + 1)) ℝ :=
  openLoopMatrix (modalCutoffN lam) +
    Matrix.vecMulVec (openLoopInputVec (modalCutoffN lam)) (ackermannGainVec lam)
/-- Definitional unfolding of `closedLoopMatrix`. -/
theorem closedLoopMatrix_def (lam : ℝ) : closedLoopMatrix lam = openLoopMatrix (modalCutoffN lam) +
    Matrix.vecMulVec (openLoopInputVec (modalCutoffN lam)) (ackermannGainVec lam) := by rfl

/-- Candidate closed-loop eigenvector `v_j = (A_0 - λ̂_j I)^{-1} B_0`. -/
def closedLoopEigenvector (lam : ℝ) (j : Fin (modalCutoffN lam + 1)) :
    Fin (modalCutoffN lam + 1) → ℝ :=
  fun k ↦ openLoopInputVec (modalCutoffN lam) k /
    (openLoopEigenvalue (modalCutoffN lam) k - targetPole lam (modalCutoffN lam) j)
/-- Definitional unfolding of `closedLoopEigenvector`. -/
theorem closedLoopEigenvector_def (lam : ℝ) (j k : Fin (modalCutoffN lam + 1)) :
    closedLoopEigenvector lam j k = openLoopInputVec (modalCutoffN lam) k /
      (openLoopEigenvalue (modalCutoffN lam) k - targetPole lam (modalCutoffN lam) j) := by rfl

/-- Closed-loop eigenvector matrix `S = [v_0, v_1, ..., v_N]`. -/
def eigenvectorMatrix (lam : ℝ) :
    Matrix (Fin (modalCutoffN lam + 1)) (Fin (modalCutoffN lam + 1)) ℝ :=
  Matrix.of fun k j ↦ closedLoopEigenvector lam j k
/-- Definitional unfolding of `eigenvectorMatrix`. -/
theorem eigenvectorMatrix_def (lam : ℝ) :
    eigenvectorMatrix lam = Matrix.of fun k j ↦ closedLoopEigenvector lam j k := by rfl

/-- Cauchy matrix `\mathcal{S}_{k j} = 1 / (μ_k - λ̂_j)` underlying `eigenvectorMatrix`. -/
def cauchyModalMatrix (lam : ℝ) :
    Matrix (Fin (modalCutoffN lam + 1)) (Fin (modalCutoffN lam + 1)) ℝ :=
  Matrix.of fun k j ↦
    1 / (openLoopEigenvalue (modalCutoffN lam) k - targetPole lam (modalCutoffN lam) j)
/-- Definitional unfolding of `cauchyModalMatrix`. -/
theorem cauchyModalMatrix_def (lam : ℝ) : cauchyModalMatrix lam = Matrix.of fun k j ↦
    1 / (openLoopEigenvalue (modalCutoffN lam) k - targetPole lam (modalCutoffN lam) j) := by rfl
/-- Diagonal-Cauchy factorization `S = diag(1, b_1, ..., b_N) \mathcal{S}`. -/
theorem eigenvectorMatrix_eq_diagonal_mul_cauchyModalMatrix (lam : ℝ) :
    eigenvectorMatrix lam =
      Matrix.diagonal (openLoopInputVec (modalCutoffN lam)) * cauchyModalMatrix lam := by
  ext k j; rw [eigenvectorMatrix_def, Matrix.of_apply, closedLoopEigenvector_def,
    Matrix.diagonal_mul, cauchyModalMatrix_def, Matrix.of_apply, mul_one_div]

open scoped Matrix.Norms.L2Operator in
/-- Infinite-horizon Lyapunov matrix `P = ∫_0^∞ e^{τ (F + λ I)^⊤} e^{τ (F + λ I)} dτ`. -/
def lyapunovMatrix (lam : ℝ) :
    Matrix (Fin (modalCutoffN lam + 1)) (Fin (modalCutoffN lam + 1)) ℝ :=
  Matrix.infiniteControllabilityGramian
    (closedLoopMatrix lam + lam • (1 : Matrix (Fin (modalCutoffN lam + 1)) _ ℝ))ᵀ
    (1 : Matrix (Fin (modalCutoffN lam + 1)) (Fin (modalCutoffN lam + 1)) ℝ)
open scoped Matrix.Norms.L2Operator in
/-- Definitional unfolding of `lyapunovMatrix`. -/
theorem lyapunovMatrix_def (lam : ℝ) : lyapunovMatrix lam =
    Matrix.infiniteControllabilityGramian
      (closedLoopMatrix lam + lam • (1 : Matrix (Fin (modalCutoffN lam + 1)) _ ℝ))ᵀ
      (1 : Matrix (Fin (modalCutoffN lam + 1)) (Fin (modalCutoffN lam + 1)) ℝ) := by rfl
/-- Positive semidefiniteness of `lyapunovMatrix lam`. -/
theorem posSemidef_lyapunovMatrix (lam : ℝ) : (lyapunovMatrix lam).PosSemidef := by
  rw [lyapunovMatrix_def]; exact Matrix.posSemidef_infiniteControllabilityGramian _ _
/-- Symmetry (`IsHermitian`) of `lyapunovMatrix lam`. -/
theorem isHermitian_lyapunovMatrix (lam : ℝ) : (lyapunovMatrix lam).IsHermitian :=
  (posSemidef_lyapunovMatrix lam).isHermitian
/-- Smallest eigenvalue `σ_min(P)` of `lyapunovMatrix lam`. -/
def lyapunovMinEig (lam : ℝ) : ℝ :=
  (isHermitian_lyapunovMatrix lam).eigenvalues₀
    ⟨Fintype.card (Fin (modalCutoffN lam + 1)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
/-- Definitional unfolding of `lyapunovMinEig`. -/
theorem lyapunovMinEig_def (lam : ℝ) : lyapunovMinEig lam =
    (isHermitian_lyapunovMatrix lam).eigenvalues₀
      ⟨Fintype.card (Fin (modalCutoffN lam + 1)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  by rfl
/-- Largest eigenvalue `σ_max(P)` of `lyapunovMatrix lam`. -/
def lyapunovMaxEig (lam : ℝ) : ℝ :=
  (isHermitian_lyapunovMatrix lam).eigenvalues₀ ⟨0, Fintype.card_pos⟩
/-- Definitional unfolding of `lyapunovMaxEig`. -/
theorem lyapunovMaxEig_def (lam : ℝ) : lyapunovMaxEig lam =
    (isHermitian_lyapunovMatrix lam).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by rfl

/-- Frequency Lyapunov functional `V(w, a) = γ Y^⊤ P Y + ∑'_{k} ⟨w, φ_{N + k + 1}⟩^2`. -/
def frequencyLyapunov (lam γ : ℝ) (w : UnitIntervalL2) (a : ℝ) : ℝ :=
  γ * ⟪shiftedLowFreqMap (modalCutoffN lam) (WithLp.toLp 1 (w, a)),
      (lyapunovMatrix lam).toEuclideanLin
        (shiftedLowFreqMap (modalCutoffN lam) (WithLp.toLp 1 (w, a)))⟫_ℝ +
    ∑' k : ℕ, ⟪w, dirichletSineL2 (modalCutoffN lam + k)⟫_ℝ ^ 2
/-- Definitional unfolding of `frequencyLyapunov`. -/
theorem frequencyLyapunov_def (lam γ : ℝ) (w : UnitIntervalL2) (a : ℝ) :
    frequencyLyapunov lam γ w a =
      γ * ⟪shiftedLowFreqMap (modalCutoffN lam) (WithLp.toLp 1 (w, a)),
          (lyapunovMatrix lam).toEuclideanLin
            (shiftedLowFreqMap (modalCutoffN lam) (WithLp.toLp 1 (w, a)))⟫_ℝ +
        ∑' k : ℕ, ⟪w, dirichletSineL2 (modalCutoffN lam + k)⟫_ℝ ^ 2 := by rfl

/-- Two-sided Rayleigh–Parseval equivalence
`min(σ_min(P), 1) (a^2 + ‖w‖_{L^2}^2) ≤ V(w, a) ≤ max(γ σ_max(P), 1) (a^2 + ‖w‖_{L^2}^2)`
for `1 ≤ γ`. -/
theorem frequencyLyapunov_sandwich (lam : ℝ) {γ : ℝ} (hγ : 1 ≤ γ) (w : UnitIntervalL2) (a : ℝ) :
    min (lyapunovMinEig lam) 1 * (a ^ 2 + ‖w‖ ^ 2) ≤ frequencyLyapunov lam γ w a ∧
      frequencyLyapunov lam γ w a ≤ max (γ * lyapunovMaxEig lam) 1 * (a ^ 2 + ‖w‖ ^ 2) := by
  set N := modalCutoffN lam; set Y := shiftedLowFreqMap N (WithLp.toLp 1 (w, a))
  set tail := ∑' k : ℕ, ⟪w, dirichletSineL2 (N + k)⟫_ℝ ^ 2
  have htail_nn : 0 ≤ tail := tsum_nonneg fun _ ↦ sq_nonneg _
  have ⟨hlow, hhigh⟩ := (isHermitian_lyapunovMatrix lam).rayleigh_sandwich_toEuclideanLin Y
  change lyapunovMinEig lam * ‖Y‖ ^ 2 ≤ _ at hlow; change _ ≤ lyapunovMaxEig lam * ‖Y‖ ^ 2 at hhigh
  have hmin_nn : 0 ≤ lyapunovMinEig lam := by
    let idx : Fin (Fintype.card (Fin (modalCutoffN lam + 1))) :=
      ⟨Fintype.card (Fin (modalCutoffN lam + 1)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have h := (posSemidef_lyapunovMatrix lam).eigenvalues_nonneg
      (Fintype.equivOfCardEq (Fintype.card_fin _) idx)
    simpa only [lyapunovMinEig, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] using h
  have hquad_nn : 0 ≤ ⟪Y, (lyapunovMatrix lam).toEuclideanLin Y⟫_ℝ :=
    (mul_nonneg hmin_nn (sq_nonneg _)).trans hlow
  rw [frequencyLyapunov_def, sq_add_norm_sq_eq_lowFreq_add_tsum_highFreq N w a]
  constructor
  · have h1 : min (lyapunovMinEig lam) 1 * ‖Y‖ ^ 2 ≤
        γ * ⟪Y, (lyapunovMatrix lam).toEuclideanLin Y⟫_ℝ :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans <|
        hlow.trans <| (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hγ hquad_nn)
    have h2 : min (lyapunovMinEig lam) 1 * tail ≤ tail :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) htail_nn).trans_eq (one_mul _)
    linarith
  · have h1 : γ * ⟪Y, (lyapunovMatrix lam).toEuclideanLin Y⟫_ℝ ≤
        max (γ * lyapunovMaxEig lam) 1 * ‖Y‖ ^ 2 :=
      ((mul_le_mul_of_nonneg_left hhigh (zero_le_one.trans hγ)).trans_eq (mul_assoc _ _ _).symm)
        |>.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    have h2 : tail ≤ max (γ * lyapunovMaxEig lam) 1 * tail :=
      (one_mul tail).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) htail_nn)
    linarith

/-! ### 4. Periodic Feedback Predicate and Mild / Strong PDE Solution Concepts -/

/-- Predicate expressing that `U : ℝ → \mathcal{H} → ℝ` is `T`-periodic in time. -/
def IsTPeriodicFeedback (T : ℝ) (U : ℝ → StateSpaceH → ℝ) : Prop :=
  ∀ t : ℝ, ∀ ya : StateSpaceH, U (t + T) ya = U t ya
/-- Definitional unfolding of `IsTPeriodicFeedback`. -/
theorem isTPeriodicFeedback_def (T : ℝ) (U : ℝ → StateSpaceH → ℝ) :
    IsTPeriodicFeedback T U ↔ ∀ t : ℝ, ∀ ya : StateSpaceH, U (t + T) ya = U t ya := Iff.rfl

/-- Semigroup mild solution of the homogeneous-boundary inhomogeneous 1D heat equation
`y_t - y_{xx} = f` on `[t₁, t₂]` with `y ∈ C([t₁, t₂]; L^2(0, 1)) ∩ L^2(t₁, t₂; H^1_0(0, 1))`. -/
def IsDirichletHeatMildSolOn (t₁ t₂ : ℝ) (y₀ : UnitIntervalL2) (f y : ℝ → UnitIntervalL2) : Prop :=
  ContinuousOn y (Icc t₁ t₂) ∧
    (∀ t ∈ Icc t₁ t₂, y t = TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen (t - t₁).toNNReal y₀ +
      ∫ τ in t₁..t, TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen (t - τ).toNNReal (f τ)) ∧
    ∃ yH1 : ℝ → UnitIntervalH10, MemLp yH1 2 (volume.restrict (Ioo t₁ t₂)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂), TauCeti.W1p.value (yH1 t : UnitIntervalH1) = y t
/-- Definitional unfolding of `IsDirichletHeatMildSolOn`. -/
theorem isDirichletHeatMildSolOn_def (t₁ t₂ : ℝ) (y₀ : UnitIntervalL2) (f y : ℝ → UnitIntervalL2) :
    IsDirichletHeatMildSolOn t₁ t₂ y₀ f y ↔ ContinuousOn y (Icc t₁ t₂) ∧
      (∀ t ∈ Icc t₁ t₂,
        y t = TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen (t - t₁).toNNReal y₀ +
          ∫ τ in t₁..t, TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen (t - τ).toNNReal (f τ)) ∧
      ∃ yH1 : ℝ → UnitIntervalH10, MemLp yH1 2 (volume.restrict (Ioo t₁ t₂)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂), TauCeti.W1p.value (yH1 t : UnitIntervalH1) = y t :=
  Iff.rfl

/-- Modal transposition solution of the boundary-inhomogeneous 1D heat equation
`y_t - y_{xx} = f`, `y(t, 0) = γ(t)`, `y(t, 1) = β(t)`, `y(t₁) = y₀` in `C([t₁, t₂]; L^2(0, 1))`. -/
def IsInhomogHeatTranspositionSolOn (t₁ t₂ : ℝ) (y₀ : UnitIntervalL2) (γ β : ℝ → ℝ)
    (f y : ℝ → UnitIntervalL2) : Prop :=
  ContinuousOn y (Icc t₁ t₂) ∧ ∀ t ∈ Icc t₁ t₂, ∀ k : ℕ,
    ⟪y t, dirichletSineL2 k⟫_ℝ = Real.exp (-(t - t₁) * dirichletEigenvalue k) *
        ⟪y₀, dirichletSineL2 k⟫_ℝ + ∫ τ in t₁..t, Real.exp (-(t - τ) * dirichletEigenvalue k) *
        (⟪f τ, dirichletSineL2 k⟫_ℝ +
          Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) * (γ τ - (-1 : ℝ) ^ (k + 1) * β τ))
/-- Definitional unfolding of `IsInhomogHeatTranspositionSolOn`. -/
theorem isInhomogHeatTranspositionSolOn_def (t₁ t₂ : ℝ) (y₀ : UnitIntervalL2) (γ β : ℝ → ℝ)
    (f y : ℝ → UnitIntervalL2) : IsInhomogHeatTranspositionSolOn t₁ t₂ y₀ γ β f y ↔
      ContinuousOn y (Icc t₁ t₂) ∧ ∀ t ∈ Icc t₁ t₂, ∀ k : ℕ,
        ⟪y t, dirichletSineL2 k⟫_ℝ = Real.exp (-(t - t₁) * dirichletEigenvalue k) *
            ⟪y₀, dirichletSineL2 k⟫_ℝ + ∫ τ in t₁..t, Real.exp (-(t - τ) * dirichletEigenvalue k) *
            (⟪f τ, dirichletSineL2 k⟫_ℝ +
              Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) * (γ τ - (-1 : ℝ) ^ (k + 1) * β τ)) := Iff.rfl

/-- Mild solution `(w, a) ∈ C([t₁, t₂]; \mathcal{H}) ∩ L^2(t₁, t₂; \mathcal{H}^1)` of the
boundary-shifted Allen–Cahn system on `[t₁, t₂]`. -/
def IsShiftedMildSolOn (t₁ t₂ : ℝ) (wa₀ : StateSpaceH) (u : ℝ → ℝ) (wa : ℝ → StateSpaceH) : Prop :=
  ContinuousOn wa (Icc t₁ t₂) ∧ IntervalIntegrable u volume t₁ t₂ ∧
    (∀ t ∈ Icc t₁ t₂,
      (wa t).snd = wa₀.snd + ∫ τ in t₁..t, ((1 - Real.pi ^ 2 / 4) * (wa τ).snd + u τ)) ∧
    IsDirichletHeatMildSolOn t₁ t₂ wa₀.fst (fun τ ↦ (wa τ).fst - boundaryLiftOp (u τ) -
      cubicNemytskiiL2 (boundaryLiftOp (wa τ).snd + (wa τ).fst)) (fun t ↦ (wa t).fst)
/-- Definitional unfolding of `IsShiftedMildSolOn`. -/
theorem isShiftedMildSolOn_def (t₁ t₂ : ℝ) (wa₀ : StateSpaceH) (u : ℝ → ℝ) (wa : ℝ → StateSpaceH) :
    IsShiftedMildSolOn t₁ t₂ wa₀ u wa ↔ ContinuousOn wa (Icc t₁ t₂) ∧
      IntervalIntegrable u volume t₁ t₂ ∧
      (∀ t ∈ Icc t₁ t₂,
        (wa t).snd = wa₀.snd + ∫ τ in t₁..t, ((1 - Real.pi ^ 2 / 4) * (wa τ).snd + u τ)) ∧
      IsDirichletHeatMildSolOn t₁ t₂ wa₀.fst (fun τ ↦ (wa τ).fst - boundaryLiftOp (u τ) -
        cubicNemytskiiL2 (boundaryLiftOp (wa τ).snd + (wa τ).fst)) (fun t ↦ (wa t).fst) := Iff.rfl

/-- Mild solution `(y, a) ∈ C([t₁, t₂]; \mathcal{H})` of the boundary-coupled Allen–Cahn system on
`[t₁, t₂]` with `y - \mathcal{D} a ∈ L^2(t₁, t₂; H^1_0(0, 1))`. -/
def IsAllenCahnMildSolOn (t₁ t₂ : ℝ) (ya₀ : StateSpaceH) (u : ℝ → ℝ)
    (ya : ℝ → StateSpaceH) : Prop :=
  ContinuousOn ya (Icc t₁ t₂) ∧ IntervalIntegrable u volume t₁ t₂ ∧
    (∀ t ∈ Icc t₁ t₂,
      (ya t).snd = ya₀.snd + ∫ τ in t₁..t, ((1 - Real.pi ^ 2 / 4) * (ya τ).snd + u τ)) ∧
    IsInhomogHeatTranspositionSolOn t₁ t₂ ya₀.fst (fun τ ↦ (ya τ).snd) 0
      (fun τ ↦ (ya τ).fst - cubicNemytskiiL2 (ya τ).fst) (fun t ↦ (ya t).fst) ∧
    ∃ wH1 : ℝ → UnitIntervalH10, MemLp wH1 2 (volume.restrict (Ioo t₁ t₂)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
        TauCeti.W1p.value (wH1 t : UnitIntervalH1) = (ya t).fst - boundaryLiftOp (ya t).snd
/-- Definitional unfolding of `IsAllenCahnMildSolOn`. -/
theorem isAllenCahnMildSolOn_def (t₁ t₂ : ℝ) (ya₀ : StateSpaceH) (u : ℝ → ℝ)
    (ya : ℝ → StateSpaceH) : IsAllenCahnMildSolOn t₁ t₂ ya₀ u ya ↔
      ContinuousOn ya (Icc t₁ t₂) ∧ IntervalIntegrable u volume t₁ t₂ ∧
        (∀ t ∈ Icc t₁ t₂,
          (ya t).snd = ya₀.snd + ∫ τ in t₁..t, ((1 - Real.pi ^ 2 / 4) * (ya τ).snd + u τ)) ∧
        IsInhomogHeatTranspositionSolOn t₁ t₂ ya₀.fst (fun τ ↦ (ya τ).snd) 0
          (fun τ ↦ (ya τ).fst - cubicNemytskiiL2 (ya τ).fst) (fun t ↦ (ya t).fst) ∧
        ∃ wH1 : ℝ → UnitIntervalH10, MemLp wH1 2 (volume.restrict (Ioo t₁ t₂)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
            TauCeti.W1p.value (wH1 t : UnitIntervalH1) =
              (ya t).fst - boundaryLiftOp (ya t).snd := Iff.rfl

/-- Initial-value evaluation `ya t₁ = ya₀` for any mild solution on `[t₁, t₂]` (`t₁ ≤ t₂`). -/
theorem IsAllenCahnMildSolOn.init {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) {ya₀ : StateSpaceH} {u : ℝ → ℝ}
    {ya : ℝ → StateSpaceH} (hsol : IsAllenCahnMildSolOn t₁ t₂ ya₀ u ya) : ya t₁ = ya₀ := by
  have ht₁ : t₁ ∈ Icc t₁ t₂ := left_mem_Icc.mpr hle
  have hsnd : (ya t₁).snd = ya₀.snd := by simpa using hsol.2.2.1 t₁ ht₁
  have hfst : (ya t₁).fst = ya₀.fst := by
    refine dirichletSineBasis.repr.injective (lp.ext (funext fun k ↦ ?_))
    have hm := hsol.2.2.2.1.2 t₁ ht₁ k
    simp only [sub_self, neg_zero, zero_mul, Real.exp_zero, one_mul, intervalIntegral.integral_same,
      add_zero] at hm
    change dirichletSineBasis.repr (ya t₁).fst k = dirichletSineBasis.repr ya₀.fst k
    rw [dirichletSineBasis_repr_apply, dirichletSineBasis_repr_apply, real_inner_comm, hm,
      real_inner_comm]
  exact (WithLp.ofLp_injective 1) (Prod.ext hfst hsnd)

/-- Control a.e.-congruence invariance of `IsAllenCahnMildSolOn` on `[t₁, t₂]` (`t₁ ≤ t₂`). -/
theorem isAllenCahnMildSolOn_congr_control {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) {ya₀ : StateSpaceH}
    {u₁ u₂ : ℝ → ℝ} {ya : ℝ → StateSpaceH} (hu : u₁ =ᵐ[volume.restrict (Ioo t₁ t₂)] u₂) :
    IsAllenCahnMildSolOn t₁ t₂ ya₀ u₁ ya ↔ IsAllenCahnMildSolOn t₁ t₂ ya₀ u₂ ya := by
  have hu_Ioc : u₁ =ᵐ[volume.restrict (Ioc t₁ t₂)] u₂ := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hint_iff : IntervalIntegrable u₁ volume t₁ t₂ ↔ IntervalIntegrable u₂ volume t₁ t₂ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle,
      intervalIntegrable_iff_integrableOn_Ioo_of_le hle]; exact integrable_congr hu
  have hint_eq : ∀ t ∈ Icc t₁ t₂,
      ∫ τ in t₁..t, ((1 - Real.pi ^ 2 / 4) * (ya τ).snd + u₁ τ) =
        ∫ τ in t₁..t, ((1 - Real.pi ^ 2 / 4) * (ya τ).snd + u₂ τ) := fun t ht ↦ by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae
      ((ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hu_Ioc).mono
        fun τ hτ ↦ congrArg ((1 - Real.pi ^ 2 / 4) * (ya τ).snd + ·) hτ)
  constructor <;> rintro ⟨hc, hi, ha, hy, hw⟩
  · exact ⟨hc, hint_iff.mp hi,
      fun t ht ↦ (ha t ht).trans (congrArg (ya₀.snd + ·) (hint_eq t ht)), hy, hw⟩
  · exact ⟨hc, hint_iff.mpr hi,
      fun t ht ↦ (ha t ht).trans (congrArg (ya₀.snd + ·) (hint_eq t ht).symm), hy, hw⟩

/-- Global mild solution `(y, a) ∈ C([s, +∞); \mathcal{H})` on `[s, +∞)`. -/
def IsAllenCahnMildSolFrom (s : ℝ) (ya₀ : StateSpaceH) (u : ℝ → ℝ) (ya : ℝ → StateSpaceH) : Prop :=
  ∀ T ≥ s, IsAllenCahnMildSolOn s T ya₀ u ya
/-- Definitional unfolding of `IsAllenCahnMildSolFrom`. -/
theorem isAllenCahnMildSolFrom_def (s : ℝ) (ya₀ : StateSpaceH) (u : ℝ → ℝ) (ya : ℝ → StateSpaceH) :
    IsAllenCahnMildSolFrom s ya₀ u ya ↔ ∀ T ≥ s, IsAllenCahnMildSolOn s T ya₀ u ya := Iff.rfl

/-- Global mild solutions satisfy `ya s = ya₀` and are continuous on `[s, +∞)`. -/
theorem IsAllenCahnMildSolFrom.continuousOn_and_init {s : ℝ} {ya₀ : StateSpaceH} {u : ℝ → ℝ}
    {ya : ℝ → StateSpaceH} (hsol : IsAllenCahnMildSolFrom s ya₀ u ya) :
    ContinuousOn ya (Ici s) ∧ ya s = ya₀ := by
  refine ⟨fun t ht ↦ ?_, (hsol s le_rfl).init le_rfl⟩
  have hst : s ≤ t := ht; have hc := (hsol (t + 1) (by linarith)).1
  exact (hc t ⟨hst, by linarith⟩).mono_of_mem_nhdsWithin <|
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio (t + 1), isOpen_Iio.mem_nhds (mem_Iio.mpr (by linarith)), fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩

/-- Half-open maximal existence interval `[s, s + T_H)` (`[s, +∞)` when `T_H = ⊤`). -/
def halfOpenHorizon (s : ℝ) (T_H : ℝ≥0∞) : Set ℝ :=
  { t : ℝ | s ≤ t ∧ ENNReal.ofReal (t - s) < T_H }
/-- Open interior `(s, s + T_H)` (`(s, +∞)` when `T_H = ⊤`) of `halfOpenHorizon s T_H`. -/
def openHorizon (s : ℝ) (T_H : ℝ≥0∞) : Set ℝ :=
  { t : ℝ | s < t ∧ ENNReal.ofReal (t - s) < T_H }
@[simp, grind =]
theorem halfOpenHorizon_top (s : ℝ) : halfOpenHorizon s ⊤ = Ici s := by
  ext t; simp [halfOpenHorizon, ENNReal.ofReal_lt_top]
@[simp, grind =]
theorem openHorizon_top (s : ℝ) : openHorizon s ⊤ = Ioi s := by
  ext t; simp [openHorizon, ENNReal.ofReal_lt_top]
@[simp, grind =]
theorem halfOpenHorizon_ofReal (s : ℝ) {d : ℝ} (hd : 0 < d) :
    halfOpenHorizon s (ENNReal.ofReal d) = Ico s (s + d) := by
  ext t; simp only [halfOpenHorizon, mem_ofPred_eq, mem_Ico]
  exact and_congr_right fun _ ↦
    (ENNReal.ofReal_lt_ofReal_iff hd).trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
@[simp, grind =]
theorem openHorizon_ofReal (s : ℝ) {d : ℝ} (hd : 0 < d) :
    openHorizon s (ENNReal.ofReal d) = Ioo s (s + d) := by
  ext t; simp only [openHorizon, mem_ofPred_eq, mem_Ioo]
  exact and_congr_right fun _ ↦
    (ENNReal.ofReal_lt_ofReal_iff hd).trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Strong solution `(w, a) ∈ C([s, s + T_H); \mathcal{H}^1) ∩ C^1((s, s + T_H); \mathcal{H})` of
the controlled shifted Allen–Cahn system with `w(t) ∈ D(A) = H^2(0, 1) ∩ H^1_0(0, 1)`. -/
def IsControlledStrongSolOn (s : ℝ) (T_H : ℝ≥0∞) (wa₀ : StateSpaceH1)
    (G : StateSpaceH → ℝ) (wa₁ : ℝ → StateSpaceH1) : Prop :=
  wa₁ s = wa₀ ∧ ContinuousOn wa₁ (halfOpenHorizon s T_H) ∧
    ContDiffOn ℝ 1 (fun t ↦ stateSpaceH1ToH (wa₁ t)) (openHorizon s T_H) ∧
    ∃ hwdom : ∀ t ∈ openHorizon s T_H,
        (stateSpaceH1ToH (wa₁ t)).fst ∈ (TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen).domain,
      ∀ t (ht : t ∈ openHorizon s T_H),
        let wa := stateSpaceH1ToH (wa₁ t)
        deriv (fun τ ↦ (stateSpaceH1ToH (wa₁ τ)).fst) t -
            TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen ⟨wa.fst, hwdom t ht⟩ =
          wa.fst - boundaryLiftOp (G wa) - cubicNemytskiiL2 (boundaryLiftOp wa.snd + wa.fst) ∧
          deriv (fun τ ↦ (wa₁ τ).snd) t = (1 - Real.pi ^ 2 / 4) * wa.snd + G wa
/-- Definitional unfolding of `IsControlledStrongSolOn`. -/
theorem isControlledStrongSolOn_def (s : ℝ) (T_H : ℝ≥0∞) (wa₀ : StateSpaceH1)
    (G : StateSpaceH → ℝ) (wa₁ : ℝ → StateSpaceH1) :
    IsControlledStrongSolOn s T_H wa₀ G wa₁ ↔
      wa₁ s = wa₀ ∧ ContinuousOn wa₁ (halfOpenHorizon s T_H) ∧
        ContDiffOn ℝ 1 (fun t ↦ stateSpaceH1ToH (wa₁ t)) (openHorizon s T_H) ∧
        ∃ hwdom : ∀ t ∈ openHorizon s T_H,
            (stateSpaceH1ToH (wa₁ t)).fst ∈
              (TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen).domain,
          ∀ t (ht : t ∈ openHorizon s T_H),
            let wa := stateSpaceH1ToH (wa₁ t)
            deriv (fun τ ↦ (stateSpaceH1ToH (wa₁ τ)).fst) t -
                TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen ⟨wa.fst, hwdom t ht⟩ =
              wa.fst - boundaryLiftOp (G wa) - cubicNemytskiiL2 (boundaryLiftOp wa.snd + wa.fst) ∧
              deriv (fun τ ↦ (wa₁ τ).snd) t = (1 - Real.pi ^ 2 / 4) * wa.snd + G wa := Iff.rfl

end Papers.arxiv_2607_03031
end
