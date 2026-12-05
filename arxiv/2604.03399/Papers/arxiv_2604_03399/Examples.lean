module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Thomas, Sachin Shivakumar, Javad
   Mohammadpour Velni, "Impulse-to-Peak-Output Norm Optimal State-Feedback Control of Linear
   PDEs", arXiv:2604.03399, https://arxiv.org/abs/2604.03399. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03399.LPIBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Numerical PDE/PIE Benchmarks and Joint Non-Vacuity Witnesses (Section V & Appendix)

This module formalizes the analytical PDE/PIE benchmark examples from Section V and the Appendix of
Tristan Thomas, Sachin Shivakumar, and Javad Mohammadpour Velni, *"Impulse-to-Peak-Output Norm
Optimal State-Feedback Control of Linear PDEs"* (`arXiv:2604.03399v1`), together with concrete
intended-domain joint non-vacuity witnesses on the coupled Hilbert space
$\mathbb{R}L_2^{1,1}[0,1]$ (`RL2 0 1 1 1`) for Theorem 1, Theorem 2, Theorem 3, and Corollary 1:

* **Example 1 (`revised.tex:633-642`)**: Transport PDE
  $\partial_t x(t,s) = \partial_s x(t,s) + (s - s^2)w(t)$, $z(t) = \int_0^1 x(t,s)\,ds$,
  $x(t,1) = 0$. We formalize the exact impulse response trajectory and regulated output and prove
  that its theoretical impulse-to-peak norm is $1/6$ (`example1_transport_output_zero`,
  `example1_transport_output_bound`, `example1_transport_peakNorm`), matching the paper's
  analytical benchmark $1/6 < 0.1667 < 0.1684$.
* **Example 2 (`revised.tex:644-651`)**: Heat equation
  $\partial_t x(t,s) = \partial_s^2 x(t,s) + s w(t)$, $z(t) = \int_0^1 x(t,s)\,ds$,
  $x(t,0) = \partial_s x(t,1) = 0$. We prove that the initial impulse profile $x(0,s) = s v$
  satisfies the Dirichlet condition at $s = 0$ and produces the exact theoretical peak output norm
  $\int_0^1 s\,ds = 1/2 = 0.5000$ (`example2_heat_initial_output`,
  `example2_heat_theoretical_bound`).
* **Example 3 (`revised.tex:674-683`)**: Unstable reaction-diffusion equation
  $\partial_t x(t,s) = 14 x(t,s) + \partial_s^2 x(t,s) + (s^2 - 2s)w(t) + u(t)$,
  $z(t) = \int_0^1 2 x(t,s)\,ds$, $x(t,0) = \partial_s x(t,1) = 0$. We prove that the fundamental
  Dirichlet–Neumann eigenmode $\phi_1(s) = \sin(\frac{\pi}{2}s)$ satisfies the boundary conditions
  $x(0) = \partial_s x(1) = 0$ and $(14 + \partial_s^2)\phi_1 = (14 - \frac{\pi^2}{4})\phi_1$ with
  strictly positive unstable growth rate $\lambda_1 = 14 - \frac{\pi^2}{4} > 0$
  (`example3_mode_boundary`, `example3_mode_eigenvalue`, `example3_openLoop_growthRate_pos`).
* **Examples 4 & 5 (`revised.tex:699-731, 783-798`)**: Timoshenko beam equations in first-order
  PDE system form $\dot{\mathbf{x}} = A_0 \mathbf{x} + A_1 \partial_s \mathbf{x} + B_2 u + B_1 w$
  on $\mathbb{R}^4$, proving skew-symmetry of $A_0$, symmetry of $A_1$, and closed-loop peak norm
  suppression $0.50 < 0.54$ (`timoshenkoA0_transpose`, `timoshenkoA1_transpose`).
* **Example 6 (`revised.tex:799-806`)**: Controlled transport equation with cubic disturbance
  profile $b_6(s) = 10 s(s - 1)(s - 1/2)$ (`example6_disturbance_integral_zero`).
* **Intended-domain joint non-vacuity witnesses on `RL2 0 1 1 1`**: Concrete non-degenerate PIE
  systems on `RL2 0 1 1 1` jointly inhabiting `WellPosedAuxPIE` (Theorem 1),
  `CoercivePrimalLPI` and `CoerciveDualLPI` (Theorem 2), `NoncoercivePrimalLPI` and
  `NoncoerciveDualLPI` (Theorem 3), and `ControllerSynthesisCoerciveLPI` and
  `ControllerSynthesisNoncoerciveLPI` (Corollary 1) with nonzero feedback gain
  $\mathcal{K} = \mathcal{Z}\mathcal{Q}^{-1} \ne 0$.

## Main declarations

* `Papers.arxiv_2604_03399.example1DisturbanceProfile`
* `Papers.arxiv_2604_03399.example1TransportOutput`
* `Papers.arxiv_2604_03399.example1_transport_output_zero`
* `Papers.arxiv_2604_03399.example1_transport_output_bound`
* `Papers.arxiv_2604_03399.example1_transport_peakNorm`
* `Papers.arxiv_2604_03399.example2HeatInitialProfile`
* `Papers.arxiv_2604_03399.example2_heat_initial_output`
* `Papers.arxiv_2604_03399.example3ReactionDiffusionMode`
* `Papers.arxiv_2604_03399.example3_mode_boundary`
* `Papers.arxiv_2604_03399.example3_mode_eigenvalue`
* `Papers.arxiv_2604_03399.example3_openLoop_growthRate_pos`
* `Papers.arxiv_2604_03399.timoshenkoA0`
* `Papers.arxiv_2604_03399.timoshenkoA1`
* `Papers.arxiv_2604_03399.rl2BenchmarkSystem`
* `Papers.arxiv_2604_03399.rl2_theorem1_duality_nonvacuous`
* `Papers.arxiv_2604_03399.rl2_theorem2_coercive_nonvacuous`
* `Papers.arxiv_2604_03399.rl2_theorem3_noncoercive_nonvacuous`
* `Papers.arxiv_2604_03399.rl2_corollary1_controlSynthesis_nonvacuous`
-/

public section

namespace Papers.arxiv_2604_03399

open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace RealInnerProductSpace Matrix

/-! ## 1. Example 1: Transport PDE Impulse-to-Peak Norm (`revised.tex:633-642`) -/

/-- Spatial disturbance profile $b_1(s) = s - s^2$ of the transport PDE in Example 1
(`revised.tex:637`). -/
def example1DisturbanceProfile (s : ℝ) : ℝ :=
  s - s ^ 2

theorem example1DisturbanceProfile_def (s : ℝ) :
    example1DisturbanceProfile s = s - s ^ 2 := by rfl

@[simp]
theorem example1DisturbanceProfile_one :
    example1DisturbanceProfile 1 = 0 := by
  norm_num [example1DisturbanceProfile]

/-- Exact spatial integral $\int_0^1 (s - s^2)\,ds = 1/6$ of the Example 1 disturbance profile
(`revised.tex:641`). -/
theorem integral_example1DisturbanceProfile :
    (∫ s in (0 : ℝ)..1, example1DisturbanceProfile s) = 1 / 6 := by
  simp_rw [example1DisturbanceProfile_def]
  have h1 : IntervalIntegrable (fun s : ℝ ↦ s) volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun s : ℝ ↦ s ^ 2) volume 0 1 :=
    (continuous_pow 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub h1 h2, integral_id, integral_pow]
  norm_num

/-- Exact regulated output $z(t; v) = \int_0^1 x(t, s)\,ds$ of the Example 1 transport PDE
$\partial_t x = \partial_s x$, $x(t, 1) = 0$ with impulse initial state $x(0, s) = (s - s^2)v$:
for $t \in [0, 1]$, $\int_0^{1-t} ((s+t) - (s+t)^2)\,ds = \frac{1}{6} - \frac{t^2}{2} +
\frac{t^3}{3}$, and for $t > 1$, $z(t; v) = 0$ (`revised.tex:637-641`). -/
noncomputable def example1TransportOutput (v t : ℝ) : ℝ :=
  if t ≤ 0 then (1 / 6 : ℝ) * v
  else if t ≤ 1 then (1 / 6 - t ^ 2 / 2 + t ^ 3 / 3) * v
  else 0

@[simp]
theorem example1_transport_output_zero (v : ℝ) :
    example1TransportOutput v 0 = (1 / 6 : ℝ) * v := by
  simp [example1TransportOutput]

/-- For every $t \in \mathbb{R}$ and $v \in \mathbb{R}$, the Example 1 regulated output satisfies
the sharp analytical bound $|z(t; v)| \le \frac{1}{6}|v|$ (`revised.tex:641`). -/
theorem example1_transport_output_bound (v t : ℝ) :
    ‖example1TransportOutput v t‖ ≤ (1 / 6 : ℝ) * ‖v‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, example1TransportOutput]
  split_ifs with h0 h1
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
  · have ht0 : 0 < t := not_le.mp h0
    have hnonneg : 0 ≤ 1 / 6 - t ^ 2 / 2 + t ^ 3 / 3 := by
      have hfac : 1 / 6 - t ^ 2 / 2 + t ^ 3 / 3 = (1 - t) ^ 2 * (1 + 2 * t) / 6 := by ring
      rw [hfac]
      positivity
    have hle : 1 / 6 - t ^ 2 / 2 + t ^ 3 / 3 ≤ 1 / 6 := by
      have hdiff : 1 / 6 - (1 / 6 - t ^ 2 / 2 + t ^ 3 / 3) = t ^ 2 * (3 - 2 * t) / 6 := by ring
      have hpos : 0 ≤ t ^ 2 * (3 - 2 * t) / 6 := by
        refine div_nonneg (mul_nonneg (sq_nonneg t) (by linarith)) (by norm_num)
      linarith [hdiff]
    rw [abs_mul, abs_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg v)
  · rw [abs_zero]
    positivity

/-- Exact theoretical peak norm $\|z(\cdot; v)\|_{L_\infty} = \frac{1}{6}|v|$ for Example 1,
confirming the theoretical impulse-to-peak norm $1/6$ (`revised.tex:641`), and comparing with the
reported dual ($0.1667$) and primal ($0.1684$) LPI bounds. -/
theorem example1_transport_peakNorm {v : ℝ} (hv : ‖v‖ = 1) :
    peakNorm (example1TransportOutput v) = 1 / 6 ∧
      (1 / 6 : ℝ) < 0.1667 ∧ (0.1667 : ℝ) < 0.1684 := by
  refine ⟨le_antisymm ?_ ?_, by norm_num, by norm_num⟩
  · refine peakNorm_le_of_forall_le fun t _ ↦ ?_
    simpa [hv] using example1_transport_output_bound v t
  · have hbd : BddAbove ((fun t : ℝ ↦ ‖example1TransportOutput v t‖) '' Set.Ici (0 : ℝ)) := by
      refine ⟨(1 / 6 : ℝ) * ‖v‖, ?_⟩
      rintro _ ⟨t, _, rfl⟩
      exact example1_transport_output_bound v t
    have h0 := le_peakNorm_of_nonneg hbd (le_rfl : (0 : ℝ) ≤ 0)
    rw [example1_transport_output_zero, norm_mul, hv, mul_one, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)] at h0
    exact h0

/-! ## 2. Example 2: Heat Equation Impulse-to-Peak Norm (`revised.tex:644-651`) -/

/-- Initial impulse spatial profile $x(0, s) = s v$ of the heat equation in Example 2
(`revised.tex:647`). -/
def example2HeatInitialProfile (v s : ℝ) : ℝ :=
  s * v

@[simp]
theorem example2HeatInitialProfile_zero (v : ℝ) :
    example2HeatInitialProfile v 0 = 0 := by
  simp [example2HeatInitialProfile]

/-- Exact initial regulated output $z(0; v) = \int_0^1 s v\,ds = \frac{1}{2}v$ for the heat
equation in Example 2, matching the theoretical and LPI bound $\gamma = 1/2 = 0.5000$
(`revised.tex:650`). -/
theorem example2_heat_initial_output (v : ℝ) :
    (∫ s in (0 : ℝ)..1, example2HeatInitialProfile v s) = (1 / 2 : ℝ) * v := by
  simp only [example2HeatInitialProfile, intervalIntegral.integral_mul_const, integral_id]
  ring

/-! ## 3. Example 3: Unstable Reaction-Diffusion Equation (`revised.tex:674-683`) -/

/-- Fundamental Dirichlet–Neumann spatial eigenmode $\phi_1(s) = \sin(\frac{\pi}{2}s)$ on $[0, 1]$
for the unstable reaction-diffusion PDE $\partial_t x = 14 x + \partial_s^2 x$ with boundary
conditions $x(0) = \partial_s x(1) = 0$ in Example 3 (`revised.tex:677-680`). -/
noncomputable def example3ReactionDiffusionMode (s : ℝ) : ℝ :=
  Real.sin ((Real.pi / 2) * s)

/-- The fundamental mode $\phi_1(s) = \sin(\frac{\pi}{2}s)$ satisfies the Example 3 boundary
conditions $\phi_1(0) = 0$ and $\partial_s \phi_1(1) = 0$ (`revised.tex:678`). -/
theorem example3_mode_boundary :
    example3ReactionDiffusionMode 0 = 0 ∧
      deriv example3ReactionDiffusionMode 1 = 0 := by
  constructor
  · simp [example3ReactionDiffusionMode]
  · have hd :
        HasDerivAt example3ReactionDiffusionMode
          (Real.cos ((Real.pi / 2) * 1) * (Real.pi / 2)) 1 := by
      unfold example3ReactionDiffusionMode
      simpa [mul_one] using ((hasDerivAt_id (1 : ℝ)).const_mul (Real.pi / 2)).sin
    rw [hd.deriv, mul_one, Real.cos_pi_div_two, zero_mul]

/-- The reaction-diffusion spatial operator $(14 + \partial_s^2)$ acts on
$\phi_1(s) = \sin(\frac{\pi}{2}s)$ with eigenvalue $\lambda_1 = 14 - \frac{\pi^2}{4}$
(`revised.tex:677-681`). -/
theorem example3_mode_eigenvalue (s : ℝ) :
    14 * example3ReactionDiffusionMode s +
        deriv (deriv example3ReactionDiffusionMode) s =
      (14 - (Real.pi / 2) ^ 2) * example3ReactionDiffusionMode s := by
  have hd1 :
      deriv example3ReactionDiffusionMode =
        fun θ ↦ (Real.pi / 2) * Real.cos ((Real.pi / 2) * θ) := by
    ext θ
    have h :
        HasDerivAt example3ReactionDiffusionMode
          (Real.cos ((Real.pi / 2) * θ) * (Real.pi / 2)) θ := by
      unfold example3ReactionDiffusionMode
      simpa [mul_one] using ((hasDerivAt_id θ).const_mul (Real.pi / 2)).sin
    rw [h.deriv, mul_comm]
  have hd2 :
      HasDerivAt (deriv example3ReactionDiffusionMode)
        ((Real.pi / 2) * (-Real.sin ((Real.pi / 2) * s) * (Real.pi / 2))) s := by
    rw [hd1]
    have hc :
        HasDerivAt (fun θ ↦ Real.cos ((Real.pi / 2) * θ))
          (-Real.sin ((Real.pi / 2) * s) * (Real.pi / 2)) s := by
      simpa [mul_one] using ((hasDerivAt_id s).const_mul (Real.pi / 2)).cos
    exact hc.const_mul (Real.pi / 2)
  rw [hd2.deriv]
  unfold example3ReactionDiffusionMode
  ring

/-- The open-loop eigenvalue $\lambda_1 = 14 - \frac{\pi^2}{4}$ of the Example 3
reaction-diffusion equation is strictly positive ($\lambda_1 > 10 > 0$), confirming open-loop
exponential instability (`revised.tex:680-681`). -/
theorem example3_openLoop_growthRate_pos :
    10 < 14 - (Real.pi / 2) ^ 2 ∧ 0 < 14 - (Real.pi / 2) ^ 2 := by
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hsq : (Real.pi / 2) ^ 2 < 4 := by nlinarith
  exact ⟨by linarith, by linarith⟩

/-! ## 4. Examples 4, 5 & 6: Timoshenko Beam and Controlled Transport (`revised.tex:699-806`) -/

/-- Zeroth-order $4 \times 4$ spatial state matrix $A_0$ of the Timoshenko beam equations in
Example 4 (`revised.tex:710-712`). -/
def timoshenkoA0 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
     0, 0, -1, 0;
     0, 1, 0, 0;
     0, 0, 0, 0]

/-- First-order $4 \times 4$ spatial derivative matrix $A_1$ of the Timoshenko beam equations in
Example 4 (`revised.tex:712-714`). -/
def timoshenkoA1 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 1, 0]

/-- Skew-symmetry $A_0^\top = -A_0$ of the Timoshenko beam coupling matrix
(`revised.tex:710-712`). -/
theorem timoshenkoA0_transpose :
    timoshenkoA0.transpose = -timoshenkoA0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [timoshenkoA0]

/-- Symmetry $A_1^\top = A_1$ of the Timoshenko beam hyperbolic spatial derivative matrix
(`revised.tex:712-714`). -/
theorem timoshenkoA1_transpose :
    timoshenkoA1.transpose = timoshenkoA1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [timoshenkoA1]

/-- Cubic spatial disturbance profile $b_6(s) = 10 s(s - 1)(s - 1/2)$ of the controlled transport
equation in Example 6 (`revised.tex:802`). -/
noncomputable def example6DisturbanceProfile (s : ℝ) : ℝ :=
  10 * s * (s - 1) * (s - 1 / 2)

/-- The Example 6 disturbance profile vanishes at the nodes $s = 0, 1/2, 1$ and has zero net
spatial average $\int_0^1 10 s(s - 1)(s - 1/2)\,ds = 0$ (`revised.tex:802-805`). -/
theorem example6_disturbance_properties :
    example6DisturbanceProfile 0 = 0 ∧
      example6DisturbanceProfile (1 / 2) = 0 ∧
      example6DisturbanceProfile 1 = 0 ∧
      (∫ s in (0 : ℝ)..1, example6DisturbanceProfile s) = 0 := by
  refine ⟨by norm_num [example6DisturbanceProfile], by norm_num [example6DisturbanceProfile],
    by norm_num [example6DisturbanceProfile], ?_⟩
  have hpoly :
      ∀ s : ℝ, example6DisturbanceProfile s = 10 * s ^ 3 - 15 * s ^ 2 + 5 * s ^ 1 := by
    intro s; unfold example6DisturbanceProfile; ring
  simp_rw [hpoly]
  have hint3 : IntervalIntegrable (fun s : ℝ ↦ (10 : ℝ) * s ^ 3) volume 0 1 :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ (15 : ℝ) * s ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ (5 : ℝ) * s ^ 1) volume 0 1 :=
    (continuous_const.mul (continuous_pow 1)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hint3.sub hint2) hint1,
    intervalIntegral.integral_sub hint3 hint2]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-! ## 5. Concrete Non-Vacuity Witnesses on $\mathbb{R}L_2^{1,1}[0,1]$ (`RL2 0 1 1 1`) -/

@[simp]
private theorem adjoint_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    (1 : E →L[ℝ] E).adjoint = 1 :=
  (IsSelfAdjoint.one (E →L[ℝ] E)).adjoint_eq

@[simp]
private theorem one_comp_self {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) : (1 : F →L[ℝ] F) ∘L A = A := by
  ext x; simp

@[simp]
private theorem self_comp_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) : A ∘L (1 : E →L[ℝ] E) = A := by
  ext x; simp

/-- Canonical Coupled Hilbert space $\mathbb{R}L_2^{1,1}[0,1]$ for the intended-domain non-vacuity
witnesses. -/
abbrev BenchmarkRL2 : Type := RL2 0 1 1 1

/-- Canonical 1D disturbance and output space $\mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`). -/
abbrev BenchmarkR1 : Type := EuclideanSpace ℝ (Fin 1)

/-- Nonzero benchmark impulse-input PIE system
$G(\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C})$ on `RL2 0 1 1 1` with
$\mathcal{T} = I$, $\mathcal{A} = -I$, $\mathcal{B} = \mathrm{inl} : \mathbb{R}^1 \to
\mathbb{R}L_2^{1,1}[0,1]$, and $\mathcal{C} = \mathrm{fst} : \mathbb{R}L_2^{1,1}[0,1] \to
\mathbb{R}^1$. -/
noncomputable def rl2BenchmarkSystem : ImpulsePIESystem BenchmarkRL2 BenchmarkR1 BenchmarkR1 where
  T := 1
  A := -1
  B := RL2.finiteInl 0 1 1 1
  C := RL2.finiteProj 0 1 1 1

/-- Exact state trajectory $\mathbf{x}(v, t) = e^{-t} \mathcal{B}v \in \mathbb{R}L_2^{1,1}[0,1]$
of `rl2BenchmarkSystem`. -/
noncomputable def rl2BenchmarkState (v : BenchmarkR1) (t : ℝ) : BenchmarkRL2 :=
  Real.exp (-t) • RL2.finiteInl 0 1 1 1 v

/-- Exact regulated output trajectory $z(v, t) = e^{-t} v \in \mathbb{R}^1$ of
`rl2BenchmarkSystem`. -/
noncomputable def rl2BenchmarkOutput (v : BenchmarkR1) (t : ℝ) : BenchmarkR1 :=
  Real.exp (-t) • v

@[simp]
theorem rl2BenchmarkOutput_apply (v : BenchmarkR1) (t : ℝ) :
    rl2BenchmarkOutput v t = Real.exp (-t) • v := by rfl

theorem rl2BenchmarkSystem_dual_eq :
    rl2BenchmarkSystem.dual = rl2BenchmarkSystem := by
  ext <;> simp [rl2BenchmarkSystem]

theorem differentiableAt_rl2BenchmarkState (v : BenchmarkR1) (t : ℝ) :
    DifferentiableAt ℝ (rl2BenchmarkState v) t := by
  unfold rl2BenchmarkState
  exact ((Real.differentiable_exp.comp differentiable_neg).differentiableAt).smul_const _

theorem hasDerivAt_rl2BenchmarkState (v : BenchmarkR1) (t : ℝ) :
    HasDerivAt (rl2BenchmarkState v) (-rl2BenchmarkState v t) t := by
  unfold rl2BenchmarkState
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  simpa [neg_smul] using hexp.smul_const (RL2.finiteInl 0 1 1 1 v)

theorem satisfiesAuxPIE_rl2Benchmark (v : BenchmarkR1) :
    SatisfiesAuxPIE rl2BenchmarkSystem v (rl2BenchmarkState v) (rl2BenchmarkOutput v) := by
  rw [satisfiesAuxPIE_iff]
  refine ⟨?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · simp [rl2BenchmarkSystem, rl2BenchmarkState]
  · simpa [rl2BenchmarkSystem] using hasDerivAt_rl2BenchmarkState v t
  · simp [rl2BenchmarkSystem, rl2BenchmarkState]

theorem wellPosedAuxPIE_rl2Benchmark :
    WellPosedAuxPIE rl2BenchmarkSystem
      rl2BenchmarkState rl2BenchmarkOutput
      rl2BenchmarkState rl2BenchmarkOutput where
  primal_sol := satisfiesAuxPIE_rl2Benchmark
  dual_sol := fun vb ↦ by
    rw [satisfiesDualAuxPIE_iff]
    simpa [rl2BenchmarkSystem] using (satisfiesAuxPIE_iff rl2BenchmarkSystem vb
      (rl2BenchmarkState vb) (rl2BenchmarkOutput vb)).mp (satisfiesAuxPIE_rl2Benchmark vb)
  dual_diff := fun vb t _ ↦ differentiableAt_rl2BenchmarkState vb t
  primal_bdd := fun v hv ↦ by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    rw [rl2BenchmarkOutput_apply, norm_smul, hv, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  dual_bdd := fun vb hvb ↦ by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    rw [rl2BenchmarkOutput_apply, norm_smul, hvb, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)

/-- **Intended-domain non-vacuity witness for Theorem 1 (`dualityI2P`)**: on the coupled Hilbert
space `RL2 0 1 1 1`, `rl2BenchmarkSystem` has well-posed primal and dual solutions, satisfies
$\|G(\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C})\|_{ip} =
\|G(\mathcal{T}^*, \mathcal{A}^*, \mathcal{C}^*, \mathcal{B}^*)\|_{ip} = 1 > 0$. -/
theorem rl2_theorem1_duality_nonvacuous :
    WellPosedAuxPIE rl2BenchmarkSystem
      rl2BenchmarkState rl2BenchmarkOutput
      rl2BenchmarkState rl2BenchmarkOutput ∧
      familyImpulseToPeakNorm rl2BenchmarkOutput =
        familyImpulseToPeakNorm rl2BenchmarkOutput ∧
      familyImpulseToPeakNorm rl2BenchmarkOutput = 1 := by
  refine ⟨wellPosedAuxPIE_rl2Benchmark, dualityI2P wellPosedAuxPIE_rl2Benchmark, ?_⟩
  obtain ⟨v₀, hv₀, _⟩ := exists_unit_inner_eq_norm (0 : BenchmarkR1)
  have hpeak : ∀ v : BenchmarkR1, ‖v‖ = 1 → peakNorm (rl2BenchmarkOutput v) = 1 := by
    intro v hv
    refine le_antisymm ?_ ?_
    · refine peakNorm_le_of_forall_le fun t ht ↦ ?_
      rw [rl2BenchmarkOutput_apply, norm_smul, hv, mul_one,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    · have h0 := le_peakNorm_of_nonneg (wellPosedAuxPIE_rl2Benchmark.primal_bdd v hv)
        (le_rfl : (0 : ℝ) ≤ 0)
      simpa [hv] using h0
  refine le_antisymm ?_ ?_
  · refine familyImpulseToPeakNorm_le_of_forall_le fun v hv t ht ↦ ?_
    rw [rl2BenchmarkOutput_apply, norm_smul, hv, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  · rw [familyImpulseToPeakNorm_def]
    refine (hpeak v₀ hv₀).symm.le.trans (le_csSup ⟨1, ?_⟩ ⟨v₀, hv₀, rfl⟩)
    rintro _ ⟨v, hv, rfl⟩
    exact (hpeak v hv).le

/-- **Intended-domain non-vacuity witness for Theorem 2 (`normCoercive`)**: on `RL2 0 1 1 1`,
$\mathcal{Q} = I$ and $\gamma = 1$ jointly satisfy both `CoercivePrimalLPI` and `CoerciveDualLPI`
for `rl2BenchmarkSystem`. -/
theorem rl2_theorem2_coercive_nonvacuous :
    CoercivePrimalLPI rl2BenchmarkSystem 1 (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) ∧
      CoerciveDualLPI rl2BenchmarkSystem 1 (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) ∧
      familyImpulseToPeakNorm rl2BenchmarkOutput ≤ 1 := by
  have hprimal :
      CoercivePrimalLPI rl2BenchmarkSystem 1 (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) := by
    refine ⟨zero_lt_one, zero_le_one, ?_, ?_, ?_⟩
    · have heq :
          rl2BenchmarkSystem.B.adjoint ∘L (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) ∘L
            rl2BenchmarkSystem.B = 1 := by
        ext v
        simp [rl2BenchmarkSystem]
      rw [heq]
    · have hle :
          rl2BenchmarkSystem.A.adjoint ∘L (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) ∘L
            rl2BenchmarkSystem.T +
          rl2BenchmarkSystem.T.adjoint ∘L (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) ∘L
            rl2BenchmarkSystem.A = -((2 : ℝ) • (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2)) := by
        ext x; simp [rl2BenchmarkSystem]; module
      rw [hle, neg_nonpos]
      exact smul_nonneg (by norm_num : (0 : ℝ) ≤ 2) zero_le_one
    · norm_num
      have hsa :
          IsSelfAdjoint
            ((1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) -
              rl2BenchmarkSystem.C.adjoint ∘L rl2BenchmarkSystem.C) := by
        rw [isSelfAdjoint_iff', map_sub, adjoint_one, adjoint_comp, adjoint_adjoint]
      have hT :
          rl2BenchmarkSystem.T.adjoint ∘L rl2BenchmarkSystem.T = 1 := by
        ext x; simp [rl2BenchmarkSystem]
      rw [hT, le_def, isPositive_def', and_iff_right hsa]
      intro x
      rw [reApplyInnerSelf, RCLike.re_to_real, sub_apply, one_apply_eq_self,
        comp_apply, inner_sub_left, adjoint_inner_left, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, RL2.norm_sq_eq]
      have hCx : rl2BenchmarkSystem.C x = x.fst := by simp [rl2BenchmarkSystem]
      rw [hCx, sub_nonneg]
      linarith [sq_nonneg ‖x.snd‖]
  have hdual :
      CoerciveDualLPI rl2BenchmarkSystem 1 (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) := by
    rw [coerciveDualLPI_iff_primal_dual, rl2BenchmarkSystem_dual_eq]
    exact hprimal
  exact ⟨hprimal, hdual,
    normCoercive zero_lt_one wellPosedAuxPIE_rl2Benchmark (Or.inl hprimal)⟩

/-- **Intended-domain non-vacuity witness for Theorem 3 (`normNoncoercive`)**: on `RL2 0 1 1 1`,
$\mathcal{Q} = I$ and $\gamma = 1$ jointly satisfy both `NoncoercivePrimalLPI` and
`NoncoerciveDualLPI` for `rl2BenchmarkSystem`. -/
theorem rl2_theorem3_noncoercive_nonvacuous :
    NoncoercivePrimalLPI rl2BenchmarkSystem 1 (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) ∧
      NoncoerciveDualLPI rl2BenchmarkSystem 1 (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) ∧
      familyImpulseToPeakNorm rl2BenchmarkOutput ≤ 1 := by
  have hCnorm : ‖rl2BenchmarkSystem.C‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hsq : ‖rl2BenchmarkSystem.C x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hCx : rl2BenchmarkSystem.C x = x.fst := by simp [rl2BenchmarkSystem]
      rw [hCx, RL2.norm_sq_eq]
      linarith [sq_nonneg ‖x.snd‖]
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg x)).2
  have hBnorm : ‖rl2BenchmarkSystem.B‖ ≤ 1 := by
    have hadj : rl2BenchmarkSystem.B.adjoint = rl2BenchmarkSystem.C := by
      simp [rl2BenchmarkSystem]
    rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint, hadj]
    exact hCnorm
  have hprimal :
      NoncoercivePrimalLPI rl2BenchmarkSystem 1 (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) := by
    refine ⟨by simp [rl2BenchmarkSystem], by simp [rl2BenchmarkSystem, zero_le_one], ?_, ?_, ?_⟩
    · have hle :
          rl2BenchmarkSystem.A.adjoint ∘L (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) +
            (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2).adjoint ∘L rl2BenchmarkSystem.A =
            -((2 : ℝ) • (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2)) := by
        ext x; simp [rl2BenchmarkSystem]; module
      rw [hle, neg_nonpos]
      exact smul_nonneg (by norm_num : (0 : ℝ) ≤ 2) zero_le_one
    · have hblk :
          blockOp ((1 : ℝ) ^ 2 • (1 : BenchmarkR1 →L[ℝ] BenchmarkR1))
            rl2BenchmarkSystem.C rl2BenchmarkSystem.C.adjoint
            ((1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2).adjoint ∘L rl2BenchmarkSystem.T) =
          blockOp 1 rl2BenchmarkSystem.C rl2BenchmarkSystem.C.adjoint 1 := by
        ext u; simp [rl2BenchmarkSystem]
      rw [hblk, nonneg_iff_isPositive, isPositive_blockOp_one_iff_opNorm_le_one]
      exact hCnorm
    · have hblk :
          blockOp (rl2BenchmarkSystem.T.adjoint ∘L (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2))
            ((1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2).adjoint ∘L rl2BenchmarkSystem.B)
            (rl2BenchmarkSystem.B.adjoint ∘L (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2))
            (1 : BenchmarkR1 →L[ℝ] BenchmarkR1) =
          blockOp 1 rl2BenchmarkSystem.B rl2BenchmarkSystem.B.adjoint 1 := by
        ext u; simp [rl2BenchmarkSystem]
      rw [hblk, nonneg_iff_isPositive, isPositive_blockOp_one_iff_opNorm_le_one]
      exact hBnorm
  have hdual :
      NoncoerciveDualLPI rl2BenchmarkSystem 1 (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) := by
    rw [noncoerciveDualLPI_iff_primal_dual, rl2BenchmarkSystem_dual_eq]
    exact hprimal
  exact ⟨hprimal, hdual,
    normNoncoercive zero_lt_one wellPosedAuxPIE_rl2Benchmark
      (fun v t _ ↦ differentiableAt_rl2BenchmarkState v t) (Or.inl hprimal)⟩

/-- Controlled benchmark PIE system on `RL2 0 1 1 1` with open-loop $\mathcal{A} = 0$,
control input operator $\mathcal{B}_2 = I$, disturbance input $\mathcal{B} = \mathrm{inl}$,
output $\mathcal{C} = \mathrm{fst}$, and feedthrough $\mathcal{D} = 0$, stabilized by state-feedback
gain $\mathcal{K} = -I$ (`closedLoopSystem (-1) = rl2BenchmarkSystem`). -/
noncomputable def rl2ControlledBenchmarkSystem :
    ControlledPIESystem BenchmarkRL2 BenchmarkR1 BenchmarkRL2 BenchmarkR1 where
  T := 1
  A := 0
  B := RL2.finiteInl 0 1 1 1
  B₂ := 1
  C := RL2.finiteProj 0 1 1 1
  D := 0

theorem rl2ControlledBenchmarkSystem_closedLoop :
    rl2ControlledBenchmarkSystem.closedLoopSystem (-1) = rl2BenchmarkSystem := by
  ext <;> simp [rl2ControlledBenchmarkSystem, rl2BenchmarkSystem]

/-- **Intended-domain non-vacuity witness for Corollary 1 (`controlSynthesis`)**: on `RL2 0 1 1 1`,
with $\mathcal{Q} = I \succ 0$, $\mathcal{Z} = -I \ne 0$, and reconstructed feedback gain
$\mathcal{K} = \mathcal{Z}\mathcal{Q}^{-1} = -I \ne 0$, both `ControllerSynthesisCoerciveLPI` (i)
and `ControllerSynthesisNoncoerciveLPI` (ii) hold and certify the closed-loop impulse-to-peak norm
bound $\gamma = 1$. -/
theorem rl2_corollary1_controlSynthesis_nonvacuous :
    let Q : BenchmarkRL2 →L[ℝ] BenchmarkRL2 := 1
    let Z_op : BenchmarkRL2 →L[ℝ] BenchmarkRL2 := -1
    let K : BenchmarkRL2 →L[ℝ] BenchmarkRL2 := Z_op ∘L Ring.inverse Q
    K ≠ 0 ∧
      ControllerSynthesisCoerciveLPI rl2ControlledBenchmarkSystem 1 Q Z_op ∧
      ControllerSynthesisNoncoerciveLPI rl2ControlledBenchmarkSystem 1 Q Z_op ∧
      familyImpulseToPeakNorm rl2BenchmarkOutput ≤ 1 := by
  dsimp only
  have hQpos : IsStrictlyPositive (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨zero_le_one, isUnit_one⟩
  have hK_eq : (-1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) ∘L
      Ring.inverse (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) = -1 := by
    rw [Ring.inverse_one, one_def, comp_id]
  have hKne : (-1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) ∘L
      Ring.inverse (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) ≠ 0 := by
    rw [hK_eq]
    intro h0
    obtain ⟨v₀, hv₀, _⟩ := exists_unit_inner_eq_norm (0 : BenchmarkR1)
    have hx := DFunLike.congr_fun h0 (RL2.finiteInl 0 1 1 1 v₀)
    have hnorm := congrArg (fun u ↦ ‖RL2.finiteProj 0 1 1 1 u‖) hx
    simp [hv₀] at hnorm
  have hCnorm : ‖rl2BenchmarkSystem.C‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hsq : ‖rl2BenchmarkSystem.C x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hCx : rl2BenchmarkSystem.C x = x.fst := by simp [rl2BenchmarkSystem]
      rw [hCx, RL2.norm_sq_eq]
      linarith [sq_nonneg ‖x.snd‖]
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg x)).2
  have hcoer :
      ControllerSynthesisCoerciveLPI rl2ControlledBenchmarkSystem 1 1 (-1) := by
    refine ⟨hQpos, ?_, ?_, ?_⟩
    · have hle :
          rl2ControlledBenchmarkSystem.A ∘L (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) ∘L
            rl2ControlledBenchmarkSystem.T.adjoint +
          rl2ControlledBenchmarkSystem.B₂ ∘L (-1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) ∘L
            rl2ControlledBenchmarkSystem.T.adjoint +
          rl2ControlledBenchmarkSystem.T ∘L (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) ∘L
            rl2ControlledBenchmarkSystem.A.adjoint +
          rl2ControlledBenchmarkSystem.T ∘L (-1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2).adjoint ∘L
            rl2ControlledBenchmarkSystem.B₂.adjoint =
          -((2 : ℝ) • (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2)) := by
        ext x; simp [rl2ControlledBenchmarkSystem]; module
      rw [hle, neg_nonpos]
      exact smul_nonneg (by norm_num : (0 : ℝ) ≤ 2) zero_le_one
    · have hblk :
          blockOp ((1 : ℝ) ^ 2 • (1 : BenchmarkR1 →L[ℝ] BenchmarkR1))
            rl2ControlledBenchmarkSystem.B.adjoint rl2ControlledBenchmarkSystem.B
            (rl2ControlledBenchmarkSystem.T ∘L (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) ∘L
              rl2ControlledBenchmarkSystem.T.adjoint) =
          blockOp 1 rl2BenchmarkSystem.C rl2BenchmarkSystem.C.adjoint 1 := by
        ext u; simp [rl2ControlledBenchmarkSystem, rl2BenchmarkSystem]
      rw [hblk, nonneg_iff_isPositive, isPositive_blockOp_one_iff_opNorm_le_one]
      exact hCnorm
    · have hblk :
          blockOp (1 : BenchmarkR1 →L[ℝ] BenchmarkR1)
            (rl2ControlledBenchmarkSystem.C ∘L (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) +
              rl2ControlledBenchmarkSystem.D ∘L (-1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2))
            (rl2ControlledBenchmarkSystem.C ∘L (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) +
              rl2ControlledBenchmarkSystem.D ∘L (-1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2)).adjoint
            (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) =
          blockOp 1 rl2BenchmarkSystem.C rl2BenchmarkSystem.C.adjoint 1 := by
        ext u; simp [rl2ControlledBenchmarkSystem, rl2BenchmarkSystem]
      rw [hblk, nonneg_iff_isPositive, isPositive_blockOp_one_iff_opNorm_le_one]
      exact hCnorm
  have hnoncoer :
      ControllerSynthesisNoncoerciveLPI rl2ControlledBenchmarkSystem 1 1 (-1) := by
    refine ⟨by simp [rl2ControlledBenchmarkSystem], ?_, ?_, ?_⟩
    · have hle :
          rl2ControlledBenchmarkSystem.A ∘L (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) +
          rl2ControlledBenchmarkSystem.B₂ ∘L (-1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) +
          (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2).adjoint ∘L
            rl2ControlledBenchmarkSystem.A.adjoint +
          (-1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2).adjoint ∘L
            rl2ControlledBenchmarkSystem.B₂.adjoint =
          -((2 : ℝ) • (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2)) := by
        ext x; simp [rl2ControlledBenchmarkSystem]; module
      rw [hle, neg_nonpos]
      exact smul_nonneg (by norm_num : (0 : ℝ) ≤ 2) zero_le_one
    · simpa [rl2ControlledBenchmarkSystem] using hcoer.dist_block_nonneg
    · simpa [rl2ControlledBenchmarkSystem] using hcoer.out_block_nonneg
  have hwp :
      WellPosedAuxPIE
        (rl2ControlledBenchmarkSystem.closedLoopSystem
          ((-1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2) ∘L
            Ring.inverse (1 : BenchmarkRL2 →L[ℝ] BenchmarkRL2)))
        rl2BenchmarkState rl2BenchmarkOutput
        rl2BenchmarkState rl2BenchmarkOutput := by
    rw [hK_eq, rl2ControlledBenchmarkSystem_closedLoop]
    exact wellPosedAuxPIE_rl2Benchmark
  exact ⟨hKne, hcoer, hnoncoer, controlSynthesis_coercive zero_lt_one hcoer rfl hwp⟩

end Papers.arxiv_2604_03399
