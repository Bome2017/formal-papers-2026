module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengbo Ma, Luhao Xue, Zhiwen Zhang,
   "Parametric Sensitivity of POD Reduced-Order Models for Semilinear Evolution Equations with
   Applications to G-Equations", arXiv:2607.23212, https://arxiv.org/abs/2607.23212. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.RightEndpoint
public import TauCeti.Analysis.Sobolev.EvolutionSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Problem Settings for Parametric POD-ROM of Semilinear Evolution Equations

This module formalizes the abstract functional-analytic and time-discretization framework for
parametric semilinear parabolic evolution equations in a Gelfand triple $V \hookrightarrow H \cong
H^* \hookrightarrow V^*$, including uniform time grids, continuity moduli, parametric
continuity/coercivity/Lipschitz assumptions on the bilinear form and nonlinearity, compactness
bounds on the admissible parameter set, weak evolution solutions in $W(0, T; V)$, regular
solutions in $W^{2,2}(0, T; H) \cap C([0, T]; V)$, and analytic bridge identities.

## Main declarations

- **Time grids and backward differences**: `Papers.arxiv_2607_23212.timeStep`,
  `Papers.arxiv_2607_23212.timeNode`,
  `Papers.arxiv_2607_23212.discreteBackwardDiff`, `Papers.arxiv_2607_23212.timeStep_pos`,
  `Papers.arxiv_2607_23212.timeNode_zero`,
  `Papers.arxiv_2607_23212.timeNode_self`, `Papers.arxiv_2607_23212.timeNode_mem_Icc`,
  `Papers.arxiv_2607_23212.timeNode_sub_prev`, `Papers.arxiv_2607_23212.timeNode_lt_succ`,
  `Papers.arxiv_2607_23212.discreteBackwardDiff_add`,
  `Papers.arxiv_2607_23212.discreteBackwardDiff_sub`,
  `Papers.arxiv_2607_23212.discreteBackwardDiff_smul`.
- **Continuity moduli**: `Papers.arxiv_2607_23212.IsContinuityModulus`,
  `Papers.arxiv_2607_23212.combinedModulus`,
  `Papers.arxiv_2607_23212.IsContinuityModulus.combined`,
  `Papers.arxiv_2607_23212.combinedModulus_nonneg`,
  `Papers.arxiv_2607_23212.sq_add_sq_le_sq_combinedModulus`.
- **Parametric assumptions**: `Papers.arxiv_2607_23212.IsBilinearCont`,
  `Papers.arxiv_2607_23212.IsBilinearCoercive`,
  `Papers.arxiv_2607_23212.IsBilinearParamCont`,
  `Papers.arxiv_2607_23212.IsCrossSpaceLipschitz`,
  `Papers.arxiv_2607_23212.IsNonlinearParamCont`,
  `Papers.arxiv_2607_23212.norm_nonlinear_sub_le_combined`.
- **Compactness bounds and stability constants**: `Papers.arxiv_2607_23212.kappaMin`,
  `Papers.arxiv_2607_23212.lipschitzMax`, `Papers.arxiv_2607_23212.nonlinearZeroSup`,
  `Papers.arxiv_2607_23212.forcingSup`,
  `Papers.arxiv_2607_23212.paramDataBound`, `Papers.arxiv_2607_23212.expRate`,
  `Papers.arxiv_2607_23212.stabCoeff`,
  `Papers.arxiv_2607_23212.kappaMin_pos`, `Papers.arxiv_2607_23212.kappaMin_le`,
  `Papers.arxiv_2607_23212.lipschitzMax_nonneg`,
  `Papers.arxiv_2607_23212.le_lipschitzMax`, `Papers.arxiv_2607_23212.nonlinearZeroSup_nonneg`,
  `Papers.arxiv_2607_23212.norm_nonlinear_zero_le`, `Papers.arxiv_2607_23212.forcingSup_nonneg`,
  `Papers.arxiv_2607_23212.norm_forcing_le`, `Papers.arxiv_2607_23212.norm_nonlinear_apply_le`,
  `Papers.arxiv_2607_23212.norm_nonlinear_apply_le_paramDataBound`,
  `Papers.arxiv_2607_23212.expRate_nonneg`,
  `Papers.arxiv_2607_23212.stabCoeff_pos`.
- **Weak and regular PDE solutions and bridges**: `Papers.arxiv_2607_23212.IsWeakEvolutionSol`,
  `Papers.arxiv_2607_23212.IsRegularPdeSol`,
  `Papers.arxiv_2607_23212.IsRegularPdeSol.evolutionSpace`,
  `Papers.arxiv_2607_23212.IsRegularPdeSol.isWeakEvolutionSol`,
  `Papers.arxiv_2607_23212.IsRegularPdeSol.pde_eq_everywhere`,
  `Papers.arxiv_2607_23212.IsRegularPdeSol.pde_eq_everywhere_of_lip`,
  `Papers.arxiv_2607_23212.IsRegularPdeSol.norm_sq_sub_norm_sq_eq`,
  `Papers.arxiv_2607_23212.IsRegularPdeSol.norm_sq_sub_norm_sq_eq_self`,
  `Papers.arxiv_2607_23212.IsRegularPdeSol.taylor_backward_diff_eq`,
  `Papers.arxiv_2607_23212.IsRegularPdeSol.norm_sub_backward_diff_sq_le`,
  `Papers.arxiv_2607_23212.continuousOn_memLp_two_Ioo`.

## Source correspondence

- `ex_article_V5_26pages.tex` (`arXiv:2607.23212`):
  - `\label{Problem Settings}`, `\label{subsec:problem_formulation}`: Gelfand triple setup,
    weak evolution formulation (`\eqref{PDE:nonlinear}`), bilinear and nonlinear assumptions,
    continuity moduli, and higher regularity assumptions.
  - `\label{subsection:general PODconstruction}` and `\label{sec:error_and_sensitivity}`:
    uniform time grid, backward differences, compactness bounds (`\eqref{kappauniform}`),
    combined parameter modulus, and stability/growth constants.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23212

open MeasureTheory Filter Set TopologicalSpace intervalIntegral
open scoped Topology InnerProductSpace ENNReal

/-! ### Time Discretization Grids and Backward Differences -/

section TimeGrid

/-- Uniform time step $\Delta t = T / m$ for an $m$-step partition of $[0, T]$, vanishing at
$m = 0$. -/
def timeStep (T : ℝ) (m : ℕ) : ℝ := Quadrature.uniformTimeStep T m

/-- Defining formula for `Papers.arxiv_2607_23212.timeStep`. -/
theorem timeStep_def (T : ℝ) (m : ℕ) : timeStep T m = Quadrature.uniformTimeStep T m := by rfl

/-- The uniform time step vanishes when $m = 0$. -/
@[simp, grind =]
theorem timeStep_zero_steps (T : ℝ) : timeStep T 0 = 0 := by
  rw [timeStep_def, Quadrature.uniformTimeStep_zero_steps]

/-- The uniform time step vanishes when $T = 0$. -/
@[simp, grind =]
theorem timeStep_zero (m : ℕ) : timeStep 0 m = 0 := by
  rw [timeStep_def, Quadrature.uniformTimeStep_zero]

/-- For a single time step ($m = 1$), the step size equals $T$. -/
@[simp, grind =]
theorem timeStep_one (T : ℝ) : timeStep T 1 = T := by
  rw [timeStep_def, Quadrature.uniformTimeStep_one]

/-- The uniform time step is nonnegative whenever $0 \le T$. -/
theorem timeStep_nonneg {T : ℝ} {m : ℕ} (hT : 0 ≤ T) : 0 ≤ timeStep T m :=
  Quadrature.uniformTimeStep_nonneg hT

/-- The uniform time step is strictly positive whenever $0 < T$ and $0 < m$. -/
theorem timeStep_pos {T : ℝ} {m : ℕ} (hT : 0 < T) (hm : 0 < m) : 0 < timeStep T m :=
  Quadrature.uniformTimeStep_pos hT hm

/-- Multiplying the uniform time step by $m > 0$ recovers $T$. -/
theorem natCast_mul_timeStep {T : ℝ} {m : ℕ} (hm : 0 < m) : (m : ℝ) * timeStep T m = T :=
  Quadrature.natCast_mul_uniformTimeStep hm

/-- The $k$-th uniform time grid node $t_k = k \Delta t$ on $[0, T]$. -/
def timeNode (T : ℝ) (m k : ℕ) : ℝ := Quadrature.uniformGridPoint T m k

/-- Defining formula for `Papers.arxiv_2607_23212.timeNode`. -/
theorem timeNode_def (T : ℝ) (m k : ℕ) :
    timeNode T m k = Quadrature.uniformGridPoint T m k := by rfl

/-- The initial uniform time grid node is $0$. -/
@[simp, grind =]
theorem timeNode_zero (T : ℝ) (m : ℕ) : timeNode T m 0 = 0 := by
  rw [timeNode_def, Quadrature.uniformGridPoint_zero]

/-- For $m > 0$, the terminal uniform time grid node $t_m$ equals $T$. -/
theorem timeNode_self {T : ℝ} {m : ℕ} (hm : 0 < m) : timeNode T m m = T :=
  Quadrature.uniformGridPoint_self hm

/-- Every grid node $t_k$ with $k \le m$ lies in $[0, T]$ whenever $0 \le T$ and $0 < m$. -/
theorem timeNode_mem_Icc {T : ℝ} {m k : ℕ} (hT : 0 ≤ T) (hm : 0 < m) (hk : k ≤ m) :
    timeNode T m k ∈ Icc 0 T :=
  Quadrature.uniformGridPoint_mem_Icc hT hm hk

/-- Advancing by one step increases the uniform time node by `timeStep T m`. -/
theorem timeNode_succ (T : ℝ) (m k : ℕ) :
    timeNode T m (k + 1) = timeNode T m k + timeStep T m :=
  Quadrature.uniformGridPoint_succ T m k

/-- Adjacent uniform time nodes differ by `timeStep T m`. -/
theorem timeNode_sub_prev (T : ℝ) (m k : ℕ) :
    timeNode T m (k + 1) - timeNode T m k = timeStep T m := by
  rw [timeNode_succ, add_sub_cancel_left]

/-- Uniform time nodes are monotone in the step index when $0 \le T$. -/
theorem timeNode_mono {T : ℝ} {m : ℕ} (hT : 0 ≤ T) : Monotone (timeNode T m) :=
  Quadrature.uniformGridPoint_mono hT

/-- Uniform time nodes are strictly monotone in the step index when $0 < T$ and $0 < m$. -/
theorem timeNode_strictMono {T : ℝ} {m : ℕ} (hT : 0 < T) (hm : 0 < m) :
    StrictMono (timeNode T m) :=
  Quadrature.uniformGridPoint_strictMono hT hm

/-- Each grid node is strictly smaller than its successor when $0 < T$ and $0 < m$. -/
theorem timeNode_lt_succ {T : ℝ} {m : ℕ} (hT : 0 < T) (hm : 0 < m) (k : ℕ) :
    timeNode T m k < timeNode T m (k + 1) :=
  timeNode_strictMono hT hm (Nat.lt_succ_self k)

/-- Discrete backward difference $\overline{\partial} U_k = (U_k - U_{k-1}) / \Delta t$. -/
def discreteBackwardDiff (Δt : ℝ) {X : Type*} [AddCommGroup X] [Module ℝ X]
    (U : ℕ → X) (k : ℕ) : X :=
  Δt⁻¹ • (U k - U (k - 1))

/-- Defining formula for `Papers.arxiv_2607_23212.discreteBackwardDiff`. -/
theorem discreteBackwardDiff_def (Δt : ℝ) {X : Type*} [AddCommGroup X] [Module ℝ X]
    (U : ℕ → X) (k : ℕ) :
    discreteBackwardDiff Δt U k = Δt⁻¹ • (U k - U (k - 1)) := by rfl

/-- The discrete backward difference of the zero sequence vanishes. -/
@[simp, grind =]
theorem discreteBackwardDiff_zero (Δt : ℝ) {X : Type*} [AddCommGroup X] [Module ℝ X] (k : ℕ) :
    discreteBackwardDiff Δt (fun _ ↦ (0 : X)) k = 0 := by
  simp [discreteBackwardDiff_def]

/-- The discrete backward difference of a constant sequence vanishes. -/
@[simp]
theorem discreteBackwardDiff_const (Δt : ℝ) {X : Type*} [AddCommGroup X] [Module ℝ X]
    (c : X) (k : ℕ) :
    discreteBackwardDiff Δt (fun _ ↦ c) k = 0 := by
  simp [discreteBackwardDiff_def]

/-- The discrete backward difference commutes with negation. -/
@[simp]
theorem discreteBackwardDiff_neg (Δt : ℝ) {X : Type*} [AddCommGroup X] [Module ℝ X]
    (U : ℕ → X) (k : ℕ) :
    discreteBackwardDiff Δt (fun j ↦ -U j) k = -discreteBackwardDiff Δt U k := by
  simp only [discreteBackwardDiff_def, neg_sub_neg, ← smul_neg]
  congr 1
  abel

/-- Additivity of the discrete backward difference operator. -/
theorem discreteBackwardDiff_add (Δt : ℝ) {X : Type*} [AddCommGroup X] [Module ℝ X]
    (U W : ℕ → X) (k : ℕ) :
    discreteBackwardDiff Δt (fun j ↦ U j + W j) k =
      discreteBackwardDiff Δt U k + discreteBackwardDiff Δt W k := by
  simp only [discreteBackwardDiff_def, ← smul_add]
  congr 1
  abel

/-- Compatibility of the discrete backward difference operator with subtraction. -/
theorem discreteBackwardDiff_sub (Δt : ℝ) {X : Type*} [AddCommGroup X] [Module ℝ X]
    (U W : ℕ → X) (k : ℕ) :
    discreteBackwardDiff Δt (fun j ↦ U j - W j) k =
      discreteBackwardDiff Δt U k - discreteBackwardDiff Δt W k := by
  simp only [discreteBackwardDiff_def, ← smul_sub]
  congr 1
  abel

/-- Homogeneity of the discrete backward difference operator under scalar multiplication. -/
theorem discreteBackwardDiff_smul (Δt : ℝ) {X : Type*} [AddCommGroup X] [Module ℝ X]
    (c : ℝ) (U : ℕ → X) (k : ℕ) :
    discreteBackwardDiff Δt (fun j ↦ c • U j) k = c • discreteBackwardDiff Δt U k := by
  simp only [discreteBackwardDiff_def, ← smul_sub, smul_comm Δt⁻¹ c]

/-- A linear map commutes with the discrete backward difference operator. -/
theorem map_discreteBackwardDiff (Δt : ℝ) {X Y F : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FunLike F X Y] [LinearMapClass F ℝ X Y]
    (L : F) (U : ℕ → X) (k : ℕ) :
    L (discreteBackwardDiff Δt U k) = discreteBackwardDiff Δt (fun j ↦ L (U j)) k := by
  simp [discreteBackwardDiff_def]

end TimeGrid

/-! ### Continuity Moduli -/

section Modulus

/-- A function $\omega : \mathbb{R} \to \mathbb{R}$ is a modulus of continuity if it is
nonnegative on $[0, \infty)$, vanishes at $0$, is monotone on $[0, \infty)$, and tends to $0$
as $r \to 0^+$. -/
def IsContinuityModulus (ω : ℝ → ℝ) : Prop :=
  (∀ r, 0 ≤ r → 0 ≤ ω r) ∧ ω 0 = 0 ∧ MonotoneOn ω (Ici 0) ∧ Tendsto ω (𝓝[≥] 0) (𝓝 0)

/-- Defining equality for `Papers.arxiv_2607_23212.IsContinuityModulus`. -/
theorem isContinuityModulus_def (ω : ℝ → ℝ) :
    IsContinuityModulus ω =
      ((∀ r, 0 ≤ r → 0 ≤ ω r) ∧ ω 0 = 0 ∧ MonotoneOn ω (Ici 0) ∧ Tendsto ω (𝓝[≥] 0) (𝓝 0)) := by
  rfl

/-- Characterization of `Papers.arxiv_2607_23212.IsContinuityModulus`. -/
@[simp, grind =]
theorem isContinuityModulus_iff (ω : ℝ → ℝ) :
    IsContinuityModulus ω ↔
      (∀ r, 0 ≤ r → 0 ≤ ω r) ∧ ω 0 = 0 ∧ MonotoneOn ω (Ici 0) ∧ Tendsto ω (𝓝[≥] 0) (𝓝 0) := by
  exact Iff.rfl

/-- Nonnegativity on $[0, \infty)$ of a continuity modulus. -/
theorem IsContinuityModulus.nonneg {ω : ℝ → ℝ} (hω : IsContinuityModulus ω) :
    ∀ r, 0 ≤ r → 0 ≤ ω r :=
  hω.1

/-- Vanishing at $0$ of a continuity modulus. -/
theorem IsContinuityModulus.map_zero {ω : ℝ → ℝ} (hω : IsContinuityModulus ω) : ω 0 = 0 :=
  hω.2.1

/-- Monotonicity on $[0, \infty)$ of a continuity modulus. -/
theorem IsContinuityModulus.monotoneOn {ω : ℝ → ℝ} (hω : IsContinuityModulus ω) :
    MonotoneOn ω (Ici 0) :=
  hω.2.2.1

/-- Right-hand limit at $0$ of a continuity modulus. -/
theorem IsContinuityModulus.tendsto_zero {ω : ℝ → ℝ} (hω : IsContinuityModulus ω) :
    Tendsto ω (𝓝[≥] 0) (𝓝 0) :=
  hω.2.2.2

/-- Monotonicity evaluation of a continuity modulus on $0 \le r \le s$. -/
theorem IsContinuityModulus.mono {ω : ℝ → ℝ} (hω : IsContinuityModulus ω)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) : ω r ≤ ω s :=
  hω.monotoneOn hr (hr.trans hrs) hrs

/-- Combined parameter continuity modulus $\rho(s) = \omega_a(s) + \omega_F(s)$. -/
def combinedModulus (ωa ωF : ℝ → ℝ) (s : ℝ) : ℝ := ωa s + ωF s

/-- Defining formula for `Papers.arxiv_2607_23212.combinedModulus`. -/
theorem combinedModulus_def (ωa ωF : ℝ → ℝ) (s : ℝ) :
    combinedModulus ωa ωF s = ωa s + ωF s := by rfl

/-- The sum of two continuity moduli is a continuity modulus. -/
theorem IsContinuityModulus.combined {ωa ωF : ℝ → ℝ}
    (ha : IsContinuityModulus ωa) (hF : IsContinuityModulus ωF) :
    IsContinuityModulus (combinedModulus ωa ωF) := by
  refine ⟨fun r hr ↦ add_nonneg (ha.nonneg r hr) (hF.nonneg r hr), ?_, ?_, ?_⟩
  · simp only [combinedModulus_def, ha.map_zero, hF.map_zero, add_zero]
  · exact ha.monotoneOn.add hF.monotoneOn
  · have hfun : combinedModulus ωa ωF = fun s ↦ ωa s + ωF s :=
      funext (combinedModulus_def ωa ωF)
    rw [hfun]
    simpa only [add_zero] using ha.tendsto_zero.add hF.tendsto_zero

/-- The combined continuity modulus is nonnegative on $[0, \infty)$. -/
theorem combinedModulus_nonneg {ωa ωF : ℝ → ℝ}
    (ha : IsContinuityModulus ωa) (hF : IsContinuityModulus ωF) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ combinedModulus ωa ωF s :=
  (ha.combined hF).nonneg s hs

/-- The left summand modulus is bounded above by the combined modulus on $[0, \infty)$. -/
theorem le_combinedModulus_left {ωa ωF : ℝ → ℝ} (hF : IsContinuityModulus ωF)
    {s : ℝ} (hs : 0 ≤ s) : ωa s ≤ combinedModulus ωa ωF s := by
  rw [combinedModulus_def]
  exact le_add_of_nonneg_right (hF.nonneg s hs)

/-- The right summand modulus is bounded above by the combined modulus on $[0, \infty)$. -/
theorem le_combinedModulus_right {ωa ωF : ℝ → ℝ} (ha : IsContinuityModulus ωa)
    {s : ℝ} (hs : 0 ≤ s) : ωF s ≤ combinedModulus ωa ωF s := by
  rw [combinedModulus_def]
  exact le_add_of_nonneg_left (ha.nonneg s hs)

/-- For $s \ge 0$, $\omega_a(s)^2 + \omega_F(s)^2 \le (\omega_a(s) + \omega_F(s))^2$. -/
theorem sq_add_sq_le_sq_combinedModulus {ωa ωF : ℝ → ℝ}
    (ha : IsContinuityModulus ωa) (hF : IsContinuityModulus ωF) {s : ℝ} (hs : 0 ≤ s) :
    ωa s ^ 2 + ωF s ^ 2 ≤ combinedModulus ωa ωF s ^ 2 := by
  rw [combinedModulus_def]
  nlinarith [mul_nonneg (ha.nonneg s hs) (hF.nonneg s hs)]

end Modulus

/-! ### Assumptions on the Bilinear Form and Nonlinear Operator -/

section BilinearAssumptions

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Continuity hypothesis on $P$ for a parametric continuous bilinear form $a$ with continuous
strictly positive bound $\beta$. -/
def IsBilinearCont (P : Set ℝ) (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (β : ℝ → ℝ) : Prop :=
  ContinuousOn β P ∧ (∀ μ ∈ P, 0 < β μ) ∧ ∀ μ ∈ P, ∀ φ ψ : V, |a μ φ ψ| ≤ β μ * ‖φ‖ * ‖ψ‖

/-- Defining equality for `Papers.arxiv_2607_23212.IsBilinearCont`. -/
theorem isBilinearCont_def (P : Set ℝ) (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (β : ℝ → ℝ) :
    IsBilinearCont P a β =
      (ContinuousOn β P ∧ (∀ μ ∈ P, 0 < β μ) ∧
        ∀ μ ∈ P, ∀ φ ψ : V, |a μ φ ψ| ≤ β μ * ‖φ‖ * ‖ψ‖) := by
  rfl

/-- Characterization of `Papers.arxiv_2607_23212.IsBilinearCont`. -/
@[simp, grind =]
theorem isBilinearCont_iff (P : Set ℝ) (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (β : ℝ → ℝ) :
    IsBilinearCont P a β ↔
      ContinuousOn β P ∧ (∀ μ ∈ P, 0 < β μ) ∧
        ∀ μ ∈ P, ∀ φ ψ : V, |a μ φ ψ| ≤ β μ * ‖φ‖ * ‖ψ‖ := by
  exact Iff.rfl

/-- Continuity of the bilinear continuity bound $\beta$ on $P$. -/
theorem IsBilinearCont.continuousOn {P : Set ℝ} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {β : ℝ → ℝ}
    (h : IsBilinearCont P a β) : ContinuousOn β P := h.1

/-- Strict positivity of the bilinear continuity bound $\beta$ on $P$. -/
theorem IsBilinearCont.pos {P : Set ℝ} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {β : ℝ → ℝ}
    (h : IsBilinearCont P a β) {μ : ℝ} (hμ : μ ∈ P) : 0 < β μ := h.2.1 μ hμ

/-- Pointwise bilinear boundedness $|a(\varphi, \psi; \mu)| \le \beta(\mu)\|\varphi\|\|\psi\|$. -/
theorem IsBilinearCont.bound {P : Set ℝ} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {β : ℝ → ℝ}
    (h : IsBilinearCont P a β) {μ : ℝ} (hμ : μ ∈ P) (φ ψ : V) :
    |a μ φ ψ| ≤ β μ * ‖φ‖ * ‖ψ‖ := h.2.2 μ hμ φ ψ

/-- Coercivity hypothesis on $P$ for a parametric bilinear form $a$ with continuous strictly
positive coercivity coefficient $\kappa$. -/
def IsBilinearCoercive (P : Set ℝ) (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (κ : ℝ → ℝ) : Prop :=
  ContinuousOn κ P ∧ (∀ μ ∈ P, 0 < κ μ) ∧ ∀ μ ∈ P, ∀ φ : V, κ μ * ‖φ‖ ^ 2 ≤ a μ φ φ

/-- Defining equality for `Papers.arxiv_2607_23212.IsBilinearCoercive`. -/
theorem isBilinearCoercive_def (P : Set ℝ) (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (κ : ℝ → ℝ) :
    IsBilinearCoercive P a κ =
      (ContinuousOn κ P ∧ (∀ μ ∈ P, 0 < κ μ) ∧
        ∀ μ ∈ P, ∀ φ : V, κ μ * ‖φ‖ ^ 2 ≤ a μ φ φ) := by
  rfl

/-- Characterization of `Papers.arxiv_2607_23212.IsBilinearCoercive`. -/
@[simp, grind =]
theorem isBilinearCoercive_iff (P : Set ℝ) (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (κ : ℝ → ℝ) :
    IsBilinearCoercive P a κ ↔
      ContinuousOn κ P ∧ (∀ μ ∈ P, 0 < κ μ) ∧
        ∀ μ ∈ P, ∀ φ : V, κ μ * ‖φ‖ ^ 2 ≤ a μ φ φ := by
  exact Iff.rfl

/-- Continuity of the coercivity coefficient $\kappa$ on $P$. -/
theorem IsBilinearCoercive.continuousOn {P : Set ℝ} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {κ : ℝ → ℝ}
    (h : IsBilinearCoercive P a κ) : ContinuousOn κ P := h.1

/-- Strict positivity of the coercivity coefficient $\kappa$ on $P$. -/
theorem IsBilinearCoercive.pos {P : Set ℝ} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {κ : ℝ → ℝ}
    (h : IsBilinearCoercive P a κ) {μ : ℝ} (hμ : μ ∈ P) : 0 < κ μ := h.2.1 μ hμ

/-- Pointwise coercivity estimate $\kappa(\mu) \|\varphi\|^2 \le a(\varphi, \varphi; \mu)$. -/
theorem IsBilinearCoercive.coercive {P : Set ℝ} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {κ : ℝ → ℝ}
    (h : IsBilinearCoercive P a κ) {μ : ℝ} (hμ : μ ∈ P) (φ : V) :
    κ μ * ‖φ‖ ^ 2 ≤ a μ φ φ := h.2.2 μ hμ φ

/-- Parameter continuity hypothesis on $P$ for a bilinear form $a$ governed by a continuity
modulus $\omega_a$. -/
def IsBilinearParamCont (P : Set ℝ) (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (ωa : ℝ → ℝ) : Prop :=
  IsContinuityModulus ωa ∧
    ∀ μ ∈ P, ∀ ν ∈ P, ∀ φ ψ : V, |a μ φ ψ - a ν φ ψ| ≤ ωa |μ - ν| * ‖φ‖ * ‖ψ‖

/-- Defining equality for `Papers.arxiv_2607_23212.IsBilinearParamCont`. -/
theorem isBilinearParamCont_def (P : Set ℝ) (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (ωa : ℝ → ℝ) :
    IsBilinearParamCont P a ωa =
      (IsContinuityModulus ωa ∧
        ∀ μ ∈ P, ∀ ν ∈ P, ∀ φ ψ : V, |a μ φ ψ - a ν φ ψ| ≤ ωa |μ - ν| * ‖φ‖ * ‖ψ‖) := by
  rfl

/-- Characterization of `Papers.arxiv_2607_23212.IsBilinearParamCont`. -/
@[simp, grind =]
theorem isBilinearParamCont_iff (P : Set ℝ) (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (ωa : ℝ → ℝ) :
    IsBilinearParamCont P a ωa ↔
      IsContinuityModulus ωa ∧
        ∀ μ ∈ P, ∀ ν ∈ P, ∀ φ ψ : V, |a μ φ ψ - a ν φ ψ| ≤ ωa |μ - ν| * ‖φ‖ * ‖ψ‖ := by
  exact Iff.rfl

/-- The modulus governing bilinear parameter continuity is a continuity modulus. -/
theorem IsBilinearParamCont.isContinuityModulus {P : Set ℝ} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ}
    {ωa : ℝ → ℝ} (h : IsBilinearParamCont P a ωa) : IsContinuityModulus ωa := h.1

/-- Bilinear parameter variation bound
$|a(\varphi, \psi; \mu) - a(\varphi, \psi; \nu)| \le \omega_a(|\mu - \nu|)\|\varphi\|\|\psi\|$. -/
theorem IsBilinearParamCont.bound {P : Set ℝ} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {ωa : ℝ → ℝ}
    (h : IsBilinearParamCont P a ωa) {μ ν : ℝ} (hμ : μ ∈ P) (hν : ν ∈ P) (φ ψ : V) :
    |a μ φ ψ - a ν φ ψ| ≤ ωa |μ - ν| * ‖φ‖ * ‖ψ‖ := h.2 μ hμ ν hν φ ψ

end BilinearAssumptions

section NonlinearAssumptions

variable {V H : Type*} [SeminormedAddCommGroup V] [SeminormedAddCommGroup H]

/-- Cross-space Lipschitz continuity hypothesis in the state variable for $F : \mathbb{R} \to
V \to H$ on $P$ with continuous nonnegative Lipschitz constant $L_F$. -/
def IsCrossSpaceLipschitz (P : Set ℝ) (F : ℝ → V → H) (L_F : ℝ → ℝ) : Prop :=
  ContinuousOn L_F P ∧ (∀ μ ∈ P, 0 ≤ L_F μ) ∧ ∀ μ ∈ P, ∀ u v : V, ‖F μ u - F μ v‖ ≤ L_F μ * ‖u - v‖

/-- Defining equality for `Papers.arxiv_2607_23212.IsCrossSpaceLipschitz`. -/
theorem isCrossSpaceLipschitz_def (P : Set ℝ) (F : ℝ → V → H) (L_F : ℝ → ℝ) :
    IsCrossSpaceLipschitz P F L_F =
      (ContinuousOn L_F P ∧ (∀ μ ∈ P, 0 ≤ L_F μ) ∧
        ∀ μ ∈ P, ∀ u v : V, ‖F μ u - F μ v‖ ≤ L_F μ * ‖u - v‖) := by
  rfl

/-- Characterization of `Papers.arxiv_2607_23212.IsCrossSpaceLipschitz`. -/
@[simp, grind =]
theorem isCrossSpaceLipschitz_iff (P : Set ℝ) (F : ℝ → V → H) (L_F : ℝ → ℝ) :
    IsCrossSpaceLipschitz P F L_F ↔
      ContinuousOn L_F P ∧ (∀ μ ∈ P, 0 ≤ L_F μ) ∧
        ∀ μ ∈ P, ∀ u v : V, ‖F μ u - F μ v‖ ≤ L_F μ * ‖u - v‖ := by
  exact Iff.rfl

/-- Continuity of the cross-space Lipschitz constant $L_F$ on $P$. -/
theorem IsCrossSpaceLipschitz.continuousOn {P : Set ℝ} {F : ℝ → V → H} {L_F : ℝ → ℝ}
    (h : IsCrossSpaceLipschitz P F L_F) : ContinuousOn L_F P := h.1

/-- Nonnegativity of the cross-space Lipschitz constant $L_F$ on $P$. -/
theorem IsCrossSpaceLipschitz.nonneg {P : Set ℝ} {F : ℝ → V → H} {L_F : ℝ → ℝ}
    (h : IsCrossSpaceLipschitz P F L_F) {μ : ℝ} (hμ : μ ∈ P) : 0 ≤ L_F μ := h.2.1 μ hμ

/-- Pointwise cross-space Lipschitz bound $\|F(\mu, u) - F(\mu, v)\|_H \le L_F(\mu)\|u - v\|_V$.
-/
theorem IsCrossSpaceLipschitz.bound {P : Set ℝ} {F : ℝ → V → H} {L_F : ℝ → ℝ}
    (h : IsCrossSpaceLipschitz P F L_F) {μ : ℝ} (hμ : μ ∈ P) (u v : V) :
    ‖F μ u - F μ v‖ ≤ L_F μ * ‖u - v‖ := h.2.2 μ hμ u v

/-- A cross-space Lipschitz nonlinearity $F(\mu, \cdot) : V \to H$ is continuous for every
$\mu \in P$. -/
theorem IsCrossSpaceLipschitz.continuous {P : Set ℝ} {F : ℝ → V → H} {L_F : ℝ → ℝ}
    (h : IsCrossSpaceLipschitz P F L_F) {μ : ℝ} (hμ : μ ∈ P) : Continuous (F μ) := by
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
  refine ⟨ε / (L_F μ + 1), div_pos hε (by linarith [h.nonneg hμ]), fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  calc ‖F μ y - F μ x‖ ≤ L_F μ * ‖y - x‖ := h.bound hμ y x
    _ ≤ L_F μ * (ε / (L_F μ + 1)) := mul_le_mul_of_nonneg_left hy.le (h.nonneg hμ)
    _ < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith [h.nonneg hμ])]
      nlinarith [h.nonneg hμ]

/-- Parameter continuity hypothesis on $P$ for $F : \mathbb{R} \to V \to H$ governed by a
continuity modulus $\omega_F$. -/
def IsNonlinearParamCont (P : Set ℝ) (F : ℝ → V → H) (ωF : ℝ → ℝ) : Prop :=
  IsContinuityModulus ωF ∧
    ∀ μ ∈ P, ∀ ν ∈ P, ∀ u : V, ‖F μ u - F ν u‖ ≤ ωF |μ - ν| * (‖u‖ + 1)

/-- Defining equality for `Papers.arxiv_2607_23212.IsNonlinearParamCont`. -/
theorem isNonlinearParamCont_def (P : Set ℝ) (F : ℝ → V → H) (ωF : ℝ → ℝ) :
    IsNonlinearParamCont P F ωF =
      (IsContinuityModulus ωF ∧
        ∀ μ ∈ P, ∀ ν ∈ P, ∀ u : V, ‖F μ u - F ν u‖ ≤ ωF |μ - ν| * (‖u‖ + 1)) := by
  rfl

/-- Characterization of `Papers.arxiv_2607_23212.IsNonlinearParamCont`. -/
@[simp, grind =]
theorem isNonlinearParamCont_iff (P : Set ℝ) (F : ℝ → V → H) (ωF : ℝ → ℝ) :
    IsNonlinearParamCont P F ωF ↔
      IsContinuityModulus ωF ∧
        ∀ μ ∈ P, ∀ ν ∈ P, ∀ u : V, ‖F μ u - F ν u‖ ≤ ωF |μ - ν| * (‖u‖ + 1) := by
  exact Iff.rfl

/-- The modulus governing nonlinear parameter continuity is a continuity modulus. -/
theorem IsNonlinearParamCont.isContinuityModulus {P : Set ℝ} {F : ℝ → V → H} {ωF : ℝ → ℝ}
    (h : IsNonlinearParamCont P F ωF) : IsContinuityModulus ωF := h.1

/-- Nonlinear parameter variation bound
$\|F(\mu, u) - F(\nu, u)\|_H \le \omega_F(|\mu - \nu|)(\|u\|_V + 1)$. -/
theorem IsNonlinearParamCont.bound {P : Set ℝ} {F : ℝ → V → H} {ωF : ℝ → ℝ}
    (h : IsNonlinearParamCont P F ωF) {μ ν : ℝ} (hμ : μ ∈ P) (hν : ν ∈ P) (u : V) :
    ‖F μ u - F ν u‖ ≤ ωF |μ - ν| * (‖u‖ + 1) := h.2 μ hμ ν hν u

/-- Combined state-and-parameter bound for the nonlinear operator:
$\|F(\mu, u) - F(\nu, v)\|_H \le \omega_F(|\mu - \nu|)(\|u\|_V + 1) + L_F(\nu)\|u - v\|_V$. -/
theorem norm_nonlinear_sub_le_combined {P : Set ℝ} {F : ℝ → V → H} {L_F ωF : ℝ → ℝ}
    (hF1 : IsCrossSpaceLipschitz P F L_F) (hF2 : IsNonlinearParamCont P F ωF)
    {μ ν : ℝ} (hμ : μ ∈ P) (hν : ν ∈ P) (u v : V) :
    ‖F μ u - F ν v‖ ≤ ωF |μ - ν| * (‖u‖ + 1) + L_F ν * ‖u - v‖ :=
  calc ‖F μ u - F ν v‖
      = ‖(F μ u - F ν u) + (F ν u - F ν v)‖ := by simp only [sub_add_sub_cancel]
    _ ≤ ‖F μ u - F ν u‖ + ‖F ν u - F ν v‖ := norm_add_le _ _
    _ ≤ ωF |μ - ν| * (‖u‖ + 1) + L_F ν * ‖u - v‖ :=
      add_le_add (hF2.bound hμ hν u) (hF1.bound hν u v)

end NonlinearAssumptions

/-! ### Compactness Bounds and Stability Constants on the Parameter Set -/

section ParameterBounds

/-- Uniform coercivity lower bound $\underline{\kappa}_P = \inf_{\mu \in P} \kappa(\mu)$. -/
def kappaMin (P : Set ℝ) (κ : ℝ → ℝ) : ℝ := sInf (κ '' P)

/-- Defining formula for `Papers.arxiv_2607_23212.kappaMin`. -/
theorem kappaMin_def (P : Set ℝ) (κ : ℝ → ℝ) : kappaMin P κ = sInf (κ '' P) := by rfl

/-- On a compact nonempty set $P$, a continuous strictly positive coercivity function has
strictly positive infimum $\underline{\kappa}_P > 0$. -/
theorem kappaMin_pos {P : Set ℝ} {κ : ℝ → ℝ} (hP_cpt : IsCompact P) (hP_ne : P.Nonempty)
    (hκ_cont : ContinuousOn κ P) (hκ_pos : ∀ μ ∈ P, 0 < κ μ) :
    0 < kappaMin P κ := by
  obtain ⟨μ₀, hμ₀, hmin⟩ := hP_cpt.exists_isMinOn hP_ne hκ_cont
  have hle : kappaMin P κ = κ μ₀ := by
    rw [kappaMin_def]
    refine IsLeast.csInf_eq ⟨⟨μ₀, hμ₀, rfl⟩, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    exact hmin hμ
  rw [hle]
  exact hκ_pos μ₀ hμ₀

/-- For every $\mu \in P$, $\underline{\kappa}_P \le \kappa(\mu)$ when $P$ is compact and
$\kappa$ is continuous on $P$. -/
theorem kappaMin_le {P : Set ℝ} {κ : ℝ → ℝ} (hP_cpt : IsCompact P)
    (hκ_cont : ContinuousOn κ P) {μ : ℝ} (hμ : μ ∈ P) :
    kappaMin P κ ≤ κ μ := by
  rw [kappaMin_def]
  exact csInf_le (hP_cpt.image_of_continuousOn hκ_cont).bddBelow ⟨μ, hμ, rfl⟩

/-- Uniform coercivity positivity from `Papers.arxiv_2607_23212.IsBilinearCoercive`. -/
theorem IsBilinearCoercive.kappaMin_pos {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Set ℝ} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {κ : ℝ → ℝ}
    (h : IsBilinearCoercive P a κ) (hP_cpt : IsCompact P) (hP_ne : P.Nonempty) :
    0 < kappaMin P κ :=
  _root_.Papers.arxiv_2607_23212.kappaMin_pos hP_cpt hP_ne h.continuousOn fun _ hμ ↦ h.pos hμ

/-- Uniform coercivity lower bound from `Papers.arxiv_2607_23212.IsBilinearCoercive`. -/
theorem IsBilinearCoercive.kappaMin_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Set ℝ} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {κ : ℝ → ℝ}
    (h : IsBilinearCoercive P a κ) (hP_cpt : IsCompact P) {μ : ℝ} (hμ : μ ∈ P) :
    kappaMin P κ ≤ κ μ :=
  _root_.Papers.arxiv_2607_23212.kappaMin_le hP_cpt h.continuousOn hμ

/-- Uniform cross-space Lipschitz upper bound $\overline{L}_{F,P} = \sup_{\mu \in P} L_F(\mu)$.
-/
def lipschitzMax (P : Set ℝ) (L_F : ℝ → ℝ) : ℝ := sSup (L_F '' P)

/-- Defining formula for `Papers.arxiv_2607_23212.lipschitzMax`. -/
theorem lipschitzMax_def (P : Set ℝ) (L_F : ℝ → ℝ) :
    lipschitzMax P L_F = sSup (L_F '' P) := by rfl

/-- Nonnegativity of $\overline{L}_{F,P}$ when $L_F \ge 0$ on $P$. -/
theorem lipschitzMax_nonneg {P : Set ℝ} {L_F : ℝ → ℝ} (hL_nonneg : ∀ μ ∈ P, 0 ≤ L_F μ) :
    0 ≤ lipschitzMax P L_F := by
  rw [lipschitzMax_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact hL_nonneg μ hμ

/-- For every $\mu \in P$, $L_F(\mu) \le \overline{L}_{F,P}$ when $P$ is compact and $L_F$ is
continuous on $P$. -/
theorem le_lipschitzMax {P : Set ℝ} {L_F : ℝ → ℝ} (hP_cpt : IsCompact P)
    (hL_cont : ContinuousOn L_F P) {μ : ℝ} (hμ : μ ∈ P) :
    L_F μ ≤ lipschitzMax P L_F := by
  rw [lipschitzMax_def]
  exact le_csSup (hP_cpt.image_of_continuousOn hL_cont).bddAbove ⟨μ, hμ, rfl⟩

/-- Nonnegativity of $\overline{L}_{F,P}$ from `Papers.arxiv_2607_23212.IsCrossSpaceLipschitz`. -/
theorem IsCrossSpaceLipschitz.lipschitzMax_nonneg {V H : Type*} [SeminormedAddCommGroup V]
    [SeminormedAddCommGroup H] {P : Set ℝ} {F : ℝ → V → H} {L_F : ℝ → ℝ}
    (h : IsCrossSpaceLipschitz P F L_F) : 0 ≤ lipschitzMax P L_F :=
  _root_.Papers.arxiv_2607_23212.lipschitzMax_nonneg fun _ hμ ↦ h.nonneg hμ

/-- Upper bound $L_F(\mu) \le \overline{L}_{F,P}$ from
`Papers.arxiv_2607_23212.IsCrossSpaceLipschitz`. -/
theorem IsCrossSpaceLipschitz.le_lipschitzMax {V H : Type*} [SeminormedAddCommGroup V]
    [SeminormedAddCommGroup H] {P : Set ℝ} {F : ℝ → V → H} {L_F : ℝ → ℝ}
    (h : IsCrossSpaceLipschitz P F L_F) (hP_cpt : IsCompact P) {μ : ℝ} (hμ : μ ∈ P) :
    L_F μ ≤ lipschitzMax P L_F :=
  _root_.Papers.arxiv_2607_23212.le_lipschitzMax hP_cpt h.continuousOn hμ

/-- Supremum of the zero-state nonlinearity norm $\sup_{\mu \in P} \|F(\mu, 0)\|_H$. -/
def nonlinearZeroSup {V H : Type*} [Zero V] [Norm H] (P : Set ℝ) (F : ℝ → V → H) : ℝ :=
  sSup ((fun μ ↦ ‖F μ 0‖) '' P)

/-- Defining formula for `Papers.arxiv_2607_23212.nonlinearZeroSup`. -/
theorem nonlinearZeroSup_def {V H : Type*} [Zero V] [Norm H] (P : Set ℝ) (F : ℝ → V → H) :
    nonlinearZeroSup P F = sSup ((fun μ ↦ ‖F μ 0‖) '' P) := by rfl

/-- Nonnegativity of $\sup_{\mu \in P} \|F(\mu, 0)\|_H$. -/
theorem nonlinearZeroSup_nonneg {V H : Type*} [Zero V] [SeminormedAddCommGroup H]
    (P : Set ℝ) (F : ℝ → V → H) : 0 ≤ nonlinearZeroSup P F := by
  rw [nonlinearZeroSup_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨μ, _, rfl⟩
  exact norm_nonneg _

/-- Boundedness above of $\{\|F(\mu, 0)\|_H : \mu \in P\}$ on a bounded parameter set under
nonlinear parameter continuity. -/
theorem bddAbove_nonlinearZeroSup {V H : Type*} [SeminormedAddCommGroup V]
    [SeminormedAddCommGroup H] {P : Set ℝ} {F : ℝ → V → H} {ωF : ℝ → ℝ}
    (hP_bdd : Bornology.IsBounded P) (hF2 : IsNonlinearParamCont P F ωF) :
    BddAbove ((fun μ ↦ ‖F μ 0‖) '' P) := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨μ₀, hμ₀⟩
  · simp
  · refine ⟨‖F μ₀ 0‖ + ωF (Metric.diam P), ?_⟩
    rintro _ ⟨ν, hν, rfl⟩
    have hdist : |ν - μ₀| ≤ Metric.diam P := by
      simpa [Real.dist_eq] using Metric.dist_le_diam_of_mem hP_bdd hν hμ₀
    have hω : ωF |ν - μ₀| ≤ ωF (Metric.diam P) :=
      hF2.isContinuityModulus.mono (abs_nonneg _) hdist
    have hstep : ‖F ν 0 - F μ₀ 0‖ ≤ ωF |ν - μ₀| := by
      simpa [norm_zero, zero_add, mul_one] using hF2.bound hν hμ₀ 0
    calc ‖F ν 0‖ = ‖F μ₀ 0 + (F ν 0 - F μ₀ 0)‖ := by simp only [add_sub_cancel]
      _ ≤ ‖F μ₀ 0‖ + ‖F ν 0 - F μ₀ 0‖ := norm_add_le _ _
      _ ≤ ‖F μ₀ 0‖ + ωF |ν - μ₀| := by linarith
      _ ≤ ‖F μ₀ 0‖ + ωF (Metric.diam P) := by linarith

/-- For every $\mu \in P$, $\|F(\mu, 0)\|_H \le \sup_{\nu \in P} \|F(\nu, 0)\|_H$ whenever $P$
is compact and $F$ satisfies parameter continuity. -/
theorem norm_nonlinear_zero_le {V H : Type*} [SeminormedAddCommGroup V] [SeminormedAddCommGroup H]
    {P : Set ℝ} {F : ℝ → V → H} {ωF : ℝ → ℝ}
    (hP_cpt : IsCompact P) (hF2 : IsNonlinearParamCont P F ωF) {μ : ℝ} (hμ : μ ∈ P) :
    ‖F μ 0‖ ≤ nonlinearZeroSup P F := by
  rw [nonlinearZeroSup_def]
  exact le_csSup (bddAbove_nonlinearZeroSup hP_cpt.isBounded hF2) ⟨μ, hμ, rfl⟩

/-- The forcing supremum $\|f\|_{L^\infty(0, T; H)} = \sup_{t \in [0, T]} \|f(t)\|_H$. -/
def forcingSup {H : Type*} [Norm H] (T : ℝ) (f : ℝ → H) : ℝ :=
  sSup ((fun t ↦ ‖f t‖) '' Icc 0 T)

/-- Defining formula for `Papers.arxiv_2607_23212.forcingSup`. -/
theorem forcingSup_def {H : Type*} [Norm H] (T : ℝ) (f : ℝ → H) :
    forcingSup T f = sSup ((fun t ↦ ‖f t‖) '' Icc 0 T) := by rfl

/-- Nonnegativity of the forcing supremum. -/
theorem forcingSup_nonneg {H : Type*} [SeminormedAddCommGroup H] (T : ℝ) (f : ℝ → H) :
    0 ≤ forcingSup T f := by
  rw [forcingSup_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨t, _, rfl⟩
  exact norm_nonneg _

/-- Pointwise forcing bound $\|f(t)\|_H \le \|f\|_{L^\infty(0, T; H)}$ for continuous forcing on
$[0, T]$. -/
theorem norm_forcing_le {H : Type*} [SeminormedAddCommGroup H] {T : ℝ} {f : ℝ → H}
    (hf : ContinuousOn f (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖f t‖ ≤ forcingSup T f := by
  rw [forcingSup_def]
  exact le_csSup (isCompact_Icc.image_of_continuousOn hf.norm).bddAbove ⟨t, ht, rfl⟩

/-- Combined data bound $M_P = \|f\|_{L^\infty(0, T; H)} + \sup_{\mu \in P} \|F(\mu, 0)\|_H$. -/
def paramDataBound {V H : Type*} [Zero V] [Norm H] (P : Set ℝ) (T : ℝ) (F : ℝ → V → H)
    (f : ℝ → H) : ℝ :=
  forcingSup T f + nonlinearZeroSup P F

/-- Defining formula for `Papers.arxiv_2607_23212.paramDataBound`. -/
theorem paramDataBound_def {V H : Type*} [Zero V] [Norm H] (P : Set ℝ) (T : ℝ)
    (F : ℝ → V → H) (f : ℝ → H) :
    paramDataBound P T F f = forcingSup T f + nonlinearZeroSup P F := by rfl

/-- Nonnegativity of $M_P$. -/
theorem paramDataBound_nonneg {V H : Type*} [Zero V] [SeminormedAddCommGroup H]
    (P : Set ℝ) (T : ℝ) (F : ℝ → V → H) (f : ℝ → H) :
    0 ≤ paramDataBound P T F f :=
  add_nonneg (forcingSup_nonneg T f) (nonlinearZeroSup_nonneg P F)

/-- Affine growth bound on the nonlinear operator using the zero-state supremum. -/
theorem norm_nonlinear_apply_le {V H : Type*} [SeminormedAddCommGroup V]
    [SeminormedAddCommGroup H] {P : Set ℝ} {F : ℝ → V → H} {L_F ωF : ℝ → ℝ}
    (hP_cpt : IsCompact P) (hF1 : IsCrossSpaceLipschitz P F L_F)
    (hF2 : IsNonlinearParamCont P F ωF) {μ : ℝ} (hμ : μ ∈ P) (u : V) :
    ‖F μ u‖ ≤ nonlinearZeroSup P F + lipschitzMax P L_F * ‖u‖ := by
  have h1 : ‖F μ 0‖ ≤ nonlinearZeroSup P F := norm_nonlinear_zero_le hP_cpt hF2 hμ
  have h2 : ‖F μ u - F μ 0‖ ≤ lipschitzMax P L_F * ‖u‖ := by
    have hL := hF1.le_lipschitzMax hP_cpt hμ
    calc ‖F μ u - F μ 0‖ ≤ L_F μ * ‖u - 0‖ := hF1.bound hμ u 0
      _ = L_F μ * ‖u‖ := by rw [sub_zero]
      _ ≤ lipschitzMax P L_F * ‖u‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg u)
  calc ‖F μ u‖ = ‖F μ 0 + (F μ u - F μ 0)‖ := by simp only [add_sub_cancel]
    _ ≤ ‖F μ 0‖ + ‖F μ u - F μ 0‖ := norm_add_le _ _
    _ ≤ nonlinearZeroSup P F + lipschitzMax P L_F * ‖u‖ := add_le_add h1 h2

/-- Affine growth bound on the nonlinear operator using $M_P$. -/
theorem norm_nonlinear_apply_le_paramDataBound {V H : Type*} [SeminormedAddCommGroup V]
    [SeminormedAddCommGroup H] {P : Set ℝ} {F : ℝ → V → H} {L_F ωF : ℝ → ℝ}
    (T : ℝ) (f : ℝ → H) (hP_cpt : IsCompact P) (hF1 : IsCrossSpaceLipschitz P F L_F)
    (hF2 : IsNonlinearParamCont P F ωF) {μ : ℝ} (hμ : μ ∈ P) (u : V) :
    ‖F μ u‖ ≤ paramDataBound P T F f + lipschitzMax P L_F * ‖u‖ := by
  rw [paramDataBound_def]
  exact (norm_nonlinear_apply_le hP_cpt hF1 hF2 hμ u).trans
    (by linarith [forcingSup_nonneg T f])

/-- Combined forcing and nonlinear operator bound:
$\|f(t)\|_H + \|F(\mu, u)\|_H \le M_P + \overline{L}_{F,P} \|u\|_V$. -/
theorem norm_forcing_add_nonlinear_le {V H : Type*} [SeminormedAddCommGroup V]
    [SeminormedAddCommGroup H] {P : Set ℝ} {T : ℝ} {F : ℝ → V → H} {L_F ωF : ℝ → ℝ}
    {f : ℝ → H} (hP_cpt : IsCompact P) (hF1 : IsCrossSpaceLipschitz P F L_F)
    (hF2 : IsNonlinearParamCont P F ωF) (hf : ContinuousOn f (Icc 0 T))
    {μ : ℝ} (hμ : μ ∈ P) {t : ℝ} (ht : t ∈ Icc 0 T) (u : V) :
    ‖f t‖ + ‖F μ u‖ ≤ paramDataBound P T F f + lipschitzMax P L_F * ‖u‖ := by
  rw [paramDataBound_def]
  have h1 := norm_forcing_le hf ht
  have h2 := norm_nonlinear_apply_le hP_cpt hF1 hF2 hμ u
  linarith

/-- Exponential Grönwall rate $E_P = \overline{L}_{F,P}^2 / \underline{\kappa}_P$. -/
def expRate (P : Set ℝ) (κ L_F : ℝ → ℝ) : ℝ := lipschitzMax P L_F ^ 2 / kappaMin P κ

/-- Defining formula for `Papers.arxiv_2607_23212.expRate`. -/
theorem expRate_def (P : Set ℝ) (κ L_F : ℝ → ℝ) :
    expRate P κ L_F = lipschitzMax P L_F ^ 2 / kappaMin P κ := by rfl

/-- Nonnegativity of $E_P$ when $P$ is compact and nonempty and $\kappa$ is continuous and
strictly positive on $P$. -/
theorem expRate_nonneg {P : Set ℝ} {κ : ℝ → ℝ} (L_F : ℝ → ℝ)
    (hP_cpt : IsCompact P) (hP_ne : P.Nonempty)
    (hκ_cont : ContinuousOn κ P) (hκ_pos : ∀ μ ∈ P, 0 < κ μ) :
    0 ≤ expRate P κ L_F := by
  rw [expRate_def]
  exact div_nonneg (sq_nonneg _) (kappaMin_pos hP_cpt hP_ne hκ_cont hκ_pos).le

/-- Sensitivity stability coefficient $\Lambda_P = (2 + 4\alpha) / \underline{\kappa}_P$. -/
def stabCoeff (P : Set ℝ) (α : ℝ) (κ : ℝ → ℝ) : ℝ := (2 + 4 * α) / kappaMin P κ

/-- Defining formula for `Papers.arxiv_2607_23212.stabCoeff`. -/
theorem stabCoeff_def (P : Set ℝ) (α : ℝ) (κ : ℝ → ℝ) :
    stabCoeff P α κ = (2 + 4 * α) / kappaMin P κ := by rfl

/-- Strict positivity of $\Lambda_P$ when $\alpha \ge 0$, $P$ is compact and nonempty, and
$\kappa$ is continuous and strictly positive on $P$. -/
theorem stabCoeff_pos {P : Set ℝ} {α : ℝ} {κ : ℝ → ℝ} (hα : 0 ≤ α)
    (hP_cpt : IsCompact P) (hP_ne : P.Nonempty)
    (hκ_cont : ContinuousOn κ P) (hκ_pos : ∀ μ ∈ P, 0 < κ μ) :
    0 < stabCoeff P α κ := by
  rw [stabCoeff_def]
  exact div_pos (by linarith) (kappaMin_pos hP_cpt hP_ne hκ_cont hκ_pos)

end ParameterBounds

/-! ### Weak and Regular PDE Solutions and Bridge Identities -/

section PdeSolutions

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An element $u \in W(0, T; V)$ is a weak evolution solution of the semilinear evolution
problem with initial datum $\varphi \in V$ and forcing $f$ if the weak PDE identity holds for
every $\psi \in V$ and a.e. $t \in (0, T)$, and its continuous trace satisfies
$u(0) = \iota\varphi$. -/
def IsWeakEvolutionSol [CompleteSpace V] [CompleteSpace H]
    (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ) (F : V → H) (f : ℝ → H)
    (φ : V) (T : ℝ) (u : TauCeti.EvolutionSpace ι 0 T) (hT : 0 < T) : Prop :=
  (∀ ψ : V, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
    TauCeti.EvolutionSpace.timeDeriv u t ψ +
        a (TauCeti.EvolutionSpace.value u t) ψ +
        ⟪F (TauCeti.EvolutionSpace.value u t), ι ψ⟫_ℝ =
      ⟪f t, ι ψ⟫_ℝ) ∧
    TauCeti.EvolutionSpace.toContinuousMap hT u ⟨0, left_mem_Icc.2 hT.le⟩ = ι φ

/-- Defining equality for `Papers.arxiv_2607_23212.IsWeakEvolutionSol`. -/
theorem isWeakEvolutionSol_def [CompleteSpace V] [CompleteSpace H]
    (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ) (F : V → H) (f : ℝ → H)
    (φ : V) (T : ℝ) (u : TauCeti.EvolutionSpace ι 0 T) (hT : 0 < T) :
    IsWeakEvolutionSol ι a F f φ T u hT =
      ((∀ ψ : V, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        TauCeti.EvolutionSpace.timeDeriv u t ψ +
            a (TauCeti.EvolutionSpace.value u t) ψ +
            ⟪F (TauCeti.EvolutionSpace.value u t), ι ψ⟫_ℝ =
          ⟪f t, ι ψ⟫_ℝ) ∧
        TauCeti.EvolutionSpace.toContinuousMap hT u ⟨0, left_mem_Icc.2 hT.le⟩ = ι φ) := by
  rfl

/-- Characterization of `Papers.arxiv_2607_23212.IsWeakEvolutionSol`. -/
@[simp, grind =]
theorem isWeakEvolutionSol_iff [CompleteSpace V] [CompleteSpace H]
    (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ) (F : V → H) (f : ℝ → H)
    (φ : V) (T : ℝ) (u : TauCeti.EvolutionSpace ι 0 T) (hT : 0 < T) :
    IsWeakEvolutionSol ι a F f φ T u hT ↔
      (∀ ψ : V, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        TauCeti.EvolutionSpace.timeDeriv u t ψ +
            a (TauCeti.EvolutionSpace.value u t) ψ +
            ⟪F (TauCeti.EvolutionSpace.value u t), ι ψ⟫_ℝ =
          ⟪f t, ι ψ⟫_ℝ) ∧
        TauCeti.EvolutionSpace.toContinuousMap hT u ⟨0, left_mem_Icc.2 hT.le⟩ = ι φ := by
  exact Iff.rfl

/-- Almost-everywhere weak evolution identity for a weak evolution solution. -/
theorem IsWeakEvolutionSol.pde_ae [CompleteSpace V] [CompleteSpace H]
    {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {F : V → H} {f : ℝ → H}
    {φ : V} {T : ℝ} {u : TauCeti.EvolutionSpace ι 0 T} {hT : 0 < T}
    (h : IsWeakEvolutionSol ι a F f φ T u hT) (ψ : V) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      TauCeti.EvolutionSpace.timeDeriv u t ψ +
          a (TauCeti.EvolutionSpace.value u t) ψ +
          ⟪F (TauCeti.EvolutionSpace.value u t), ι ψ⟫_ℝ =
        ⟪f t, ι ψ⟫_ℝ := h.1 ψ

/-- Initial condition in $H$ for a weak evolution solution. -/
theorem IsWeakEvolutionSol.init [CompleteSpace V] [CompleteSpace H]
    {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {F : V → H} {f : ℝ → H}
    {φ : V} {T : ℝ} {u : TauCeti.EvolutionSpace ι 0 T} {hT : 0 < T}
    (h : IsWeakEvolutionSol ι a F f φ T u hT) :
    TauCeti.EvolutionSpace.toContinuousMap hT u ⟨0, left_mem_Icc.2 hT.le⟩ = ι φ := h.2

/-- A triple $(u, u_t, u_{tt})$ is a regular solution in $W^{2,2}(0, T; H) \cap C([0, T]; V)$
with initial datum $\varphi \in V$ and forcing $f$ if $u, u_t$ are continuous on $[0, T]$ with
$u(0) = \varphi$, $u_{tt} \in L^2(0, T; H)$, $u_t$ and $u_{tt}$ are the weak time derivatives of
$\iota \circ u$ and $u_t$ on $(0, T)$, and the PDE holds a.e. on $(0, T)$ for all $\psi \in V$. -/
def IsRegularPdeSol (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ) (F : V → H) (f : ℝ → H)
    (φ : V) (T : ℝ) (u : ℝ → V) (ut utt : ℝ → H) : Prop :=
  ContinuousOn u (Icc 0 T) ∧ u 0 = φ ∧ ContinuousOn ut (Icc 0 T) ∧
    MemLp utt 2 (volume.restrict (Ioo 0 T)) ∧
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t ↦ ι (u t)) ut 1 ∧
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ut utt 1 ∧
    ∀ ψ : V, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ⟪ut t, ι ψ⟫_ℝ + a (u t) ψ + ⟪F (u t), ι ψ⟫_ℝ = ⟪f t, ι ψ⟫_ℝ

/-- Defining equality for `Papers.arxiv_2607_23212.IsRegularPdeSol`. -/
theorem isRegularPdeSol_def (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ) (F : V → H) (f : ℝ → H)
    (φ : V) (T : ℝ) (u : ℝ → V) (ut utt : ℝ → H) :
    IsRegularPdeSol ι a F f φ T u ut utt =
      (ContinuousOn u (Icc 0 T) ∧ u 0 = φ ∧ ContinuousOn ut (Icc 0 T) ∧
        MemLp utt 2 (volume.restrict (Ioo 0 T)) ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t ↦ ι (u t)) ut 1 ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ut utt 1 ∧
        ∀ ψ : V, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
          ⟪ut t, ι ψ⟫_ℝ + a (u t) ψ + ⟪F (u t), ι ψ⟫_ℝ = ⟪f t, ι ψ⟫_ℝ) := by
  rfl

/-- Characterization of `Papers.arxiv_2607_23212.IsRegularPdeSol`. -/
@[simp, grind =]
theorem isRegularPdeSol_iff (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ) (F : V → H) (f : ℝ → H)
    (φ : V) (T : ℝ) (u : ℝ → V) (ut utt : ℝ → H) :
    IsRegularPdeSol ι a F f φ T u ut utt ↔
      ContinuousOn u (Icc 0 T) ∧ u 0 = φ ∧ ContinuousOn ut (Icc 0 T) ∧
        MemLp utt 2 (volume.restrict (Ioo 0 T)) ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t ↦ ι (u t)) ut 1 ∧
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ut utt 1 ∧
        ∀ ψ : V, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
          ⟪ut t, ι ψ⟫_ℝ + a (u t) ψ + ⟪F (u t), ι ψ⟫_ℝ = ⟪f t, ι ψ⟫_ℝ := by
  exact Iff.rfl

/-- Continuity of the regular solution $u$ on $[0, T]$. -/
theorem IsRegularPdeSol.continuousOn {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {F : V → H}
    {f : ℝ → H} {φ : V} {T : ℝ} {u : ℝ → V} {ut utt : ℝ → H}
    (h : IsRegularPdeSol ι a F f φ T u ut utt) : ContinuousOn u (Icc 0 T) := h.1

/-- Initial value condition $u(0) = \varphi$ for a regular solution. -/
theorem IsRegularPdeSol.init {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {F : V → H}
    {f : ℝ → H} {φ : V} {T : ℝ} {u : ℝ → V} {ut utt : ℝ → H}
    (h : IsRegularPdeSol ι a F f φ T u ut utt) : u 0 = φ := h.2.1

/-- Continuity of the first time derivative $u_t$ on $[0, T]$. -/
theorem IsRegularPdeSol.continuousOn_deriv {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {F : V → H}
    {f : ℝ → H} {φ : V} {T : ℝ} {u : ℝ → V} {ut utt : ℝ → H}
    (h : IsRegularPdeSol ι a F f φ T u ut utt) : ContinuousOn ut (Icc 0 T) := h.2.2.1

/-- Square integrability of the second weak time derivative $u_{tt}$ on $(0, T)$. -/
theorem IsRegularPdeSol.memLp_sndDeriv {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {F : V → H}
    {f : ℝ → H} {φ : V} {T : ℝ} {u : ℝ → V} {ut utt : ℝ → H}
    (h : IsRegularPdeSol ι a F f φ T u ut utt) :
    MemLp utt 2 (volume.restrict (Ioo 0 T)) := h.2.2.2.1

/-- First weak time derivative of $\iota \circ u$ on $(0, T)$. -/
theorem IsRegularPdeSol.weakDeriv_u {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {F : V → H}
    {f : ℝ → H} {φ : V} {T : ℝ} {u : ℝ → V} {ut utt : ℝ → H}
    (h : IsRegularPdeSol ι a F f φ T u ut utt) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t ↦ ι (u t)) ut 1 :=
  h.2.2.2.2.1

/-- Second weak time derivative relation between $u_t$ and $u_{tt}$ on $(0, T)$. -/
theorem IsRegularPdeSol.weakDeriv_ut {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {F : V → H}
    {f : ℝ → H} {φ : V} {T : ℝ} {u : ℝ → V} {ut utt : ℝ → H}
    (h : IsRegularPdeSol ι a F f φ T u ut utt) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ ut utt 1 := h.2.2.2.2.2.1

/-- Almost-everywhere weak PDE equation for a regular solution. -/
theorem IsRegularPdeSol.pde_ae {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {F : V → H}
    {f : ℝ → H} {φ : V} {T : ℝ} {u : ℝ → V} {ut utt : ℝ → H}
    (h : IsRegularPdeSol ι a F f φ T u ut utt) (ψ : V) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ⟪ut t, ι ψ⟫_ℝ + a (u t) ψ + ⟪F (u t), ι ψ⟫_ℝ = ⟪f t, ι ψ⟫_ℝ := h.2.2.2.2.2.2 ψ

/-- Any function continuous on $[0, T]$ belongs to $L^2(0, T)$. -/
theorem continuousOn_memLp_two_Ioo {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) :
    MemLp g 2 (volume.restrict (Ioo 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hm : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)) :=
    (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine MemLp.of_bound hm C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

/-- Lift a regular solution $(u, u_t, u_{tt})$ into `TauCeti.EvolutionSpace ι 0 T`. -/
def IsRegularPdeSol.evolutionSpace {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {F : V → H}
    {f : ℝ → H} {φ : V} {T : ℝ} {u : ℝ → V} {ut utt : ℝ → H}
    (h : IsRegularPdeSol ι a F f φ T u ut utt) : TauCeti.EvolutionSpace ι 0 T :=
  let hu : MemLp u 2 (volume.restrict (Ioo 0 T)) := continuousOn_memLp_two_Ioo h.continuousOn
  let hd : MemLp (fun t ↦ ι.gelfandDual (ut t)) 2 (volume.restrict (Ioo 0 T)) :=
    continuousOn_memLp_two_Ioo (ι.gelfandDual.continuous.comp_continuousOn h.continuousOn_deriv)
  let uLp := hu.toLp u
  let dLp := hd.toLp (fun t ↦ ι.gelfandDual (ut t))
  have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (uLp t))) dLp 1 := by
    have hcomp : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (fun t ↦ ι.gelfandDual (ι (u t))) (fun t ↦ ι.gelfandDual (ut t)) 1 :=
      h.weakDeriv_u.clm_comp ι.gelfandDual
    refine (hcomp.congr_ae ?_).congr_ae_deriv hd.coeFn_toLp.symm
    filter_upwards [hu.coeFn_toLp] with t ht
    rw [ht]
  TauCeti.EvolutionSpace.mk uLp dLp hweak

/-- Defining formula for `Papers.arxiv_2607_23212.IsRegularPdeSol.evolutionSpace`. -/
theorem IsRegularPdeSol.evolutionSpace_def {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {F : V → H}
    {f : ℝ → H} {φ : V} {T : ℝ} {u : ℝ → V} {ut utt : ℝ → H}
    (h : IsRegularPdeSol ι a F f φ T u ut utt) :
    h.evolutionSpace =
      TauCeti.EvolutionSpace.mk
        ((continuousOn_memLp_two_Ioo h.continuousOn).toLp u)
        ((continuousOn_memLp_two_Ioo
          (ι.gelfandDual.continuous.comp_continuousOn h.continuousOn_deriv)).toLp
          (fun t ↦ ι.gelfandDual (ut t)))
        ((((h.weakDeriv_u.clm_comp ι.gelfandDual).congr_ae
          ((continuousOn_memLp_two_Ioo h.continuousOn).coeFn_toLp.mono fun t ht ↦ by
            rw [ht])).congr_ae_deriv
          (continuousOn_memLp_two_Ioo
            (ι.gelfandDual.continuous.comp_continuousOn h.continuousOn_deriv)).coeFn_toLp.symm)) :=
  by rfl

/-- The `value` field of `h.evolutionSpace` agrees almost everywhere on $(0, T)$ with $u$. -/
theorem IsRegularPdeSol.value_evolutionSpace_ae_eq {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ}
    {F : V → H} {f : ℝ → H} {φ : V} {T : ℝ} {u : ℝ → V} {ut utt : ℝ → H}
    (h : IsRegularPdeSol ι a F f φ T u ut utt) :
    (TauCeti.EvolutionSpace.value h.evolutionSpace : ℝ → V) =ᵐ[volume.restrict (Ioo 0 T)] u := by
  rw [h.evolutionSpace_def, TauCeti.EvolutionSpace.value_mk]
  exact (continuousOn_memLp_two_Ioo h.continuousOn).coeFn_toLp

/-- The `timeDeriv` field of `h.evolutionSpace` agrees almost everywhere on $(0, T)$ with
`t ↦ ι.gelfandDual (ut t)`. -/
theorem IsRegularPdeSol.timeDeriv_evolutionSpace_ae_eq {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ}
    {F : V → H} {f : ℝ → H} {φ : V} {T : ℝ} {u : ℝ → V} {ut utt : ℝ → H}
    (h : IsRegularPdeSol ι a F f φ T u ut utt) :
    (TauCeti.EvolutionSpace.timeDeriv h.evolutionSpace : ℝ → StrongDual ℝ V)
      =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ ι.gelfandDual (ut t) := by
  rw [h.evolutionSpace_def, TauCeti.EvolutionSpace.timeDeriv_mk]
  exact (continuousOn_memLp_two_Ioo
    (ι.gelfandDual.continuous.comp_continuousOn h.continuousOn_deriv)).coeFn_toLp

/-- The canonical continuous pivot representative of `h.evolutionSpace` evaluates to $\iota(u(t))$
at every $t \in [0, T]$. -/
theorem IsRegularPdeSol.toContinuousMap_evolutionSpace [CompleteSpace V] [CompleteSpace H]
    {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {F : V → H} {f : ℝ → H} {φ : V} {T : ℝ}
    {u : ℝ → V} {ut utt : ℝ → H} (h : IsRegularPdeSol ι a F f φ T u ut utt)
    (hT : 0 < T) (t : Icc 0 T) :
    TauCeti.EvolutionSpace.toContinuousMap hT h.evolutionSpace t = ι (u t) := by
  let w : C(Icc 0 T, H) :=
    ⟨fun s ↦ ι (u s.1), (ι.continuous.comp_continuousOn h.continuousOn).domRestrict⟩
  have hw : TauCeti.EvolutionSpace.toContinuousMap hT h.evolutionSpace = w := by
    rw [TauCeti.EvolutionSpace.toContinuousMap_eq_iff]
    filter_upwards [h.value_evolutionSpace_ae_eq, ae_restrict_mem measurableSet_Ioo] with s hs hmem
    rw [hs, projIcc_of_mem hT.le (Ioo_subset_Icc_self hmem)]
    rfl
  rw [hw]
  rfl

/-- Every regular PDE solution lifts to a weak evolution solution in `TauCeti.EvolutionSpace`. -/
theorem IsRegularPdeSol.isWeakEvolutionSol [CompleteSpace V] [CompleteSpace H]
    {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {F : V → H} {f : ℝ → H} {φ : V} {T : ℝ}
    {u : ℝ → V} {ut utt : ℝ → H} (h : IsRegularPdeSol ι a F f φ T u ut utt) (hT : 0 < T) :
    IsWeakEvolutionSol ι a F f φ T h.evolutionSpace hT := by
  refine ⟨fun ψ ↦ ?_, ?_⟩
  · filter_upwards [h.value_evolutionSpace_ae_eq, h.timeDeriv_evolutionSpace_ae_eq,
      h.pde_ae ψ] with t hval htd hpde
    rw [hval, htd, ContinuousLinearMap.gelfandDual_apply]
    exact hpde
  · rw [h.toContinuousMap_evolutionSpace hT ⟨0, left_mem_Icc.2 hT.le⟩, h.init]

/-- For a regular PDE solution with continuous forcing $f$ on $[0, T]$ and continuous nonlinearity
$F$, the weak PDE equation holds at every point $t \in [0, T]$ and every $\psi \in V$. -/
theorem IsRegularPdeSol.pde_eq_everywhere
    {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {F : V → H} {f : ℝ → H} {φ : V} {T : ℝ}
    {u : ℝ → V} {ut utt : ℝ → H} (h : IsRegularPdeSol ι a F f φ T u ut utt)
    (hT : 0 < T) (hf : ContinuousOn f (Icc 0 T)) (hF : Continuous F)
    {t : ℝ} (ht : t ∈ Icc 0 T) (ψ : V) :
    ⟪ut t, ι ψ⟫_ℝ + a (u t) ψ + ⟪F (u t), ι ψ⟫_ℝ = ⟪f t, ι ψ⟫_ℝ := by
  let lhs : ℝ → ℝ := fun s ↦ ⟪ut s, ι ψ⟫_ℝ + a (u s) ψ + ⟪F (u s), ι ψ⟫_ℝ
  let rhs : ℝ → ℝ := fun s ↦ ⟪f s, ι ψ⟫_ℝ
  have hlhs : ContinuousOn lhs (Icc 0 T) := by
    have h1 : ContinuousOn (fun s ↦ ⟪ut s, ι ψ⟫_ℝ) (Icc 0 T) :=
      h.continuousOn_deriv.inner continuousOn_const
    have h2 : ContinuousOn (fun s ↦ a (u s) ψ) (Icc 0 T) :=
      ((ContinuousLinearMap.apply ℝ ℝ ψ).comp a).continuous.comp_continuousOn h.continuousOn
    have h3 : ContinuousOn (fun s ↦ ⟪F (u s), ι ψ⟫_ℝ) (Icc 0 T) :=
      (hF.comp_continuousOn h.continuousOn).inner continuousOn_const
    exact (h1.add h2).add h3
  have hrhs : ContinuousOn rhs (Icc 0 T) := hf.inner continuousOn_const
  have hae : lhs =ᵐ[volume.restrict (Icc 0 T)] rhs := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact h.pde_ae ψ
  exact Measure.eqOn_Icc_of_ae_eq volume hT.ne hae hlhs hrhs ht

/-- Pointwise PDE identity on $[0, T]$ for a regular PDE solution with continuous forcing and a
Lipschitz nonlinearity. -/
theorem IsRegularPdeSol.pde_eq_everywhere_of_lip
    {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {F : V → H} {f : ℝ → H} {φ : V} {T : ℝ}
    {u : ℝ → V} {ut utt : ℝ → H} (h : IsRegularPdeSol ι a F f φ T u ut utt)
    (hT : 0 < T) (hf : ContinuousOn f (Icc 0 T))
    {L : ℝ} (hF : ∀ x y : V, ‖F x - F y‖ ≤ L * ‖x - y‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) (ψ : V) :
    ⟪ut t, ι ψ⟫_ℝ + a (u t) ψ + ⟪F (u t), ι ψ⟫_ℝ = ⟪f t, ι ψ⟫_ℝ := by
  have hFcont : Continuous F := by
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
    let M : ℝ := max L 0 + 1
    have hM_pos : 0 < M := by linarith [le_max_right L 0]
    refine ⟨ε / M, div_pos hε hM_pos, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    calc ‖F y - F x‖ ≤ L * ‖y - x‖ := hF y x
      _ ≤ max L 0 * ‖y - x‖ := mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _)
      _ ≤ max L 0 * (ε / M) := mul_le_mul_of_nonneg_left hy.le (le_max_right L 0)
      _ < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ hM_pos]
        nlinarith [le_max_right L 0]
  exact h.pde_eq_everywhere hT hf hFcont ht ψ

private lemma norm_sq_sub_norm_sq_eq_of_weakDeriv {T : ℝ} {w wt : ℝ → H}
    (hw_cont : ContinuousOn w (Icc 0 T)) (hwt_cont : ContinuousOn wt (Icc 0 T))
    (hw : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ w wt 1)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖w t‖ ^ 2 - ‖w s‖ ^ 2 = 2 * ∫ r in s..t, ⟪wt r, w r⟫_ℝ := by
  have := hw.completeSpace
  let idH : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
  have h_gd : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
      (fun r ↦ idH.gelfandDual (idH (w r))) (fun r ↦ idH.gelfandDual (wt r)) 1 :=
    hw.clm_comp idH.gelfandDual
  have h_w_mem : MemLp w 2 (volume.restrict (Ioo 0 T)) := continuousOn_memLp_two_Ioo hw_cont
  have h_wt_mem : MemLp (fun r ↦ idH.gelfandDual (wt r)) 2 (volume.restrict (Ioo 0 T)) :=
    continuousOn_memLp_two_Ioo (idH.gelfandDual.continuous.comp_continuousOn hwt_cont)
  simpa [idH] using
    h_gd.norm_sq_sub_norm_sq_eq_of_gelfandDual h_w_mem h_wt_mem hw_cont EventuallyEq.rfl hs ht

/-- Fundamental energy identity for the difference of two regular PDE solutions on $[0, T]$. -/
theorem IsRegularPdeSol.norm_sq_sub_norm_sq_eq
    {ι : V →L[ℝ] H} {a₀ a₁ : V →L[ℝ] V →L[ℝ] ℝ} {F₀ F₁ : V → H} {f₀ f₁ : ℝ → H} {φ₀ φ₁ : V}
    {T : ℝ} {u₀ u₁ : ℝ → V} {ut₀ ut₁ utt₀ utt₁ : ℝ → H}
    (h₀ : IsRegularPdeSol ι a₀ F₀ f₀ φ₀ T u₀ ut₀ utt₀)
    (h₁ : IsRegularPdeSol ι a₁ F₁ f₁ φ₁ T u₁ ut₁ utt₁)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖ι (u₀ t - u₁ t)‖ ^ 2 - ‖ι (u₀ s - u₁ s)‖ ^ 2 =
      2 * ∫ r in s..t, ⟪ut₀ r - ut₁ r, ι (u₀ r - u₁ r)⟫_ℝ := by
  let w : ℝ → H := fun r ↦ ι (u₀ r - u₁ r)
  let wt : ℝ → H := fun r ↦ ut₀ r - ut₁ r
  have hw_cont : ContinuousOn w (Icc 0 T) :=
    ι.continuous.comp_continuousOn (h₀.continuousOn.sub h₁.continuousOn)
  have hwt_cont : ContinuousOn wt (Icc 0 T) := h₀.continuousOn_deriv.sub h₁.continuousOn_deriv
  have hw_weak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ w wt 1 := by
    refine (h₀.weakDeriv_u.sub h₁.weakDeriv_u).congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp [w, map_sub]
  exact norm_sq_sub_norm_sq_eq_of_weakDeriv hw_cont hwt_cont hw_weak hs ht

/-- Fundamental energy identity for a single regular PDE solution on $[0, T]$. -/
theorem IsRegularPdeSol.norm_sq_sub_norm_sq_eq_self
    {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {F : V → H} {f : ℝ → H} {φ : V} {T : ℝ}
    {u : ℝ → V} {ut utt : ℝ → H}
    (h : IsRegularPdeSol ι a F f φ T u ut utt)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖ι (u t)‖ ^ 2 - ‖ι (u s)‖ ^ 2 = 2 * ∫ r in s..t, ⟪ut r, ι (u r)⟫_ℝ :=
  norm_sq_sub_norm_sq_eq_of_weakDeriv (ι.continuous.comp_continuousOn h.continuousOn)
    h.continuousOn_deriv h.weakDeriv_u hs ht

/-- Integral remainder Taylor identity for a regular PDE solution on $0 \le s < t \le T$:
$u_t(t) - (t - s)^{-1}(\iota(u(t) - u(s))) = (t - s)^{-1} \int_s^t (r - s) u_{tt}(r)\,dr$. -/
theorem IsRegularPdeSol.taylor_backward_diff_eq
    {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {F : V → H} {f : ℝ → H} {φ : V} {T : ℝ}
    {u : ℝ → V} {ut utt : ℝ → H} (h : IsRegularPdeSol ι a F f φ T u ut utt)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t) (htT : t ≤ T) :
    ut t - (t - s)⁻¹ • ι (u t - u s) = (t - s)⁻¹ • ∫ r in s..t, (r - s) • utt r := by
  have h_ut_int : IntegrableOn ut (Ioo 0 T) :=
    (h.continuousOn_deriv.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have h_u_int : ∫ r in s..t, ut r = ι (u t - u s) := by
    have hftc := h.weakDeriv_u.integral_eq_sub h_ut_int
      (ι.continuous.comp_continuousOn h.continuousOn) EventuallyEq.rfl
      ⟨hs0, hst.le.trans htT⟩ ⟨hs0.trans hst.le, htT⟩
    simpa [map_sub] using hftc
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have h_utt_int : IntegrableOn utt (Ioo s t) :=
    IntegrableOn.mono_set (h.memLp_sndDeriv.integrable one_le_two) (Ioo_subset_Ioo hs0 htT)
  have h_wut_st : TauCeti.HasWeakLineDerivOn volume ⟨Ioo s t, isOpen_Ioo⟩ ut utt 1 :=
    h.weakDeriv_ut.mono (Ioo_subset_Ioo hs0 htT)
  have hφ : ContDiff ℝ 1 (fun r : ℝ ↦ r - s) := contDiff_id.sub contDiff_const
  have hibp := h_wut_st.integral_deriv_smul_eq_sub h_utt_int
    (h.continuousOn_deriv.mono (Icc_subset_Icc hs0 htT)) EventuallyEq.rfl hst.le hφ
  have hderiv : ∀ r : ℝ, deriv (fun x : ℝ ↦ x - s) r = 1 := fun r ↦
    ((hasDerivAt_id r).sub_const s).deriv
  simp only [hderiv, one_smul, sub_self, zero_smul, sub_zero, h_u_int] at hibp
  have hmul : (t - s) • ut t - ι (u t - u s) = ∫ r in s..t, (r - s) • utt r := by
    rw [hibp]
    abel
  have hts_ne : t - s ≠ 0 := (sub_pos.mpr hst).ne'
  calc ut t - (t - s)⁻¹ • ι (u t - u s)
      = (t - s)⁻¹ • ((t - s) • ut t - ι (u t - u s)) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hts_ne, one_smul]
    _ = (t - s)⁻¹ • ∫ r in s..t, (r - s) • utt r := by rw [hmul]

/-- $L^2$-remainder bound for the discrete backward time derivative of a regular PDE solution
on $0 \le s < t \le T$:
$\|u_t(t) - (t - s)^{-1}(\iota(u(t) - u(s)))\|_H^2 \le
\frac{t - s}{3} \int_s^t \|u_{tt}(r)\|_H^2\,dr$. -/
theorem IsRegularPdeSol.norm_sub_backward_diff_sq_le
    {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {F : V → H} {f : ℝ → H} {φ : V} {T : ℝ}
    {u : ℝ → V} {ut utt : ℝ → H} (h : IsRegularPdeSol ι a F f φ T u ut utt)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t) (htT : t ≤ T) :
    ‖ut t - (t - s)⁻¹ • ι (u t - u s)‖ ^ 2 ≤ ((t - s) / 3) * ∫ r in s..t, ‖utt r‖ ^ 2 := by
  have hts_pos : 0 < t - s := sub_pos.mpr hst
  have hmem_Ioo : MemLp utt 2 (volume.restrict (Ioo s t)) :=
    h.memLp_sndDeriv.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo hs0 htT) le_rfl)
  have hmem_Ioc : MemLp utt 2 (volume.restrict (Ioc s t)) := by
    rwa [← restrict_Ioo_eq_restrict_Ioc]
  have hnorm_mem : MemLp (fun r ↦ ‖utt r‖) (ENNReal.ofReal 2) (volume.restrict (Ioc s t)) := by
    rw [ENNReal.ofReal_ofNat]
    exact hmem_Ioc.norm
  have hf_mem : MemLp (fun r : ℝ ↦ r - s) (ENNReal.ofReal 2) (volume.restrict (Ioc s t)) := by
    rw [ENNReal.ofReal_ofNat]
    have hf_cont : ContinuousOn (fun r : ℝ ↦ r - s) (Icc s t) :=
      (continuous_id.sub continuous_const).continuousOn
    have hm : AEStronglyMeasurable (fun r : ℝ ↦ r - s) (volume.restrict (Ioc s t)) :=
      (hf_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    refine MemLp.of_bound hm (t - s) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hr.1.le)]
    exact sub_le_sub_right hr.2 s
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Ioc s t))
    Real.HolderConjugate.two_two
    ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun r hr ↦ sub_nonneg.mpr hr.1.le))
    (Eventually.of_forall fun r ↦ norm_nonneg (utt r)) hf_mem hnorm_mem
  have h_norm_int_le : ‖∫ r in s..t, (r - s) • utt r‖ ≤ ∫ r in s..t, (r - s) * ‖utt r‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hst.le).trans_eq ?_
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hst.le] at hr
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr.1)]
  have h_wt_sq : ∫ r in s..t, (r - s) ^ 2 = (t - s) ^ 3 / 3 := by
    have hcomp := intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ 2) s (a := s) (b := t)
    rw [sub_self, integral_pow] at hcomp
    linarith
  have h_int_nonneg : 0 ≤ ∫ r in s..t, (r - s) * ‖utt r‖ :=
    intervalIntegral.integral_nonneg hst.le fun r hr ↦
      mul_nonneg (sub_nonneg.mpr hr.1) (norm_nonneg _)
  have h_sq1 : 0 ≤ ∫ r in s..t, (r - s) ^ 2 :=
    intervalIntegral.integral_nonneg hst.le fun r _ ↦ sq_nonneg _
  have h_sq2 : 0 ≤ ∫ r in s..t, ‖utt r‖ ^ 2 :=
    intervalIntegral.integral_nonneg hst.le fun r _ ↦ sq_nonneg _
  have hcs_iv : ∫ r in s..t, (r - s) * ‖utt r‖ ≤
      (∫ r in s..t, (r - s) ^ 2) ^ (1 / 2 : ℝ) * (∫ r in s..t, ‖utt r‖ ^ 2) ^ (1 / 2 : ℝ) := by
    simpa only [← intervalIntegral.integral_of_le hst.le, Real.rpow_two, one_div] using hcs
  have h_sq_cs :
      (∫ r in s..t, (r - s) * ‖utt r‖) ^ 2 ≤ ((t - s) ^ 3 / 3) * ∫ r in s..t, ‖utt r‖ ^ 2 := by
    calc (∫ r in s..t, (r - s) * ‖utt r‖) ^ 2
        ≤ ((∫ r in s..t, (r - s) ^ 2) ^ (1 / 2 : ℝ) *
            (∫ r in s..t, ‖utt r‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ h_int_nonneg hcs_iv 2
      _ = ((∫ r in s..t, (r - s) ^ 2) ^ (1 / 2 : ℝ)) ^ 2 *
            ((∫ r in s..t, ‖utt r‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by ring
      _ = (∫ r in s..t, (r - s) ^ 2) * ∫ r in s..t, ‖utt r‖ ^ 2 := by
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt h_sq1, Real.sq_sqrt h_sq2]
      _ = ((t - s) ^ 3 / 3) * ∫ r in s..t, ‖utt r‖ ^ 2 := by rw [h_wt_sq]
  rw [h.taylor_backward_diff_eq hs0 hst htT, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hts_pos.le), mul_pow]
  calc ((t - s)⁻¹) ^ 2 * ‖∫ r in s..t, (r - s) • utt r‖ ^ 2
      ≤ ((t - s)⁻¹) ^ 2 * (∫ r in s..t, (r - s) * ‖utt r‖) ^ 2 := by gcongr
    _ ≤ ((t - s)⁻¹) ^ 2 * (((t - s) ^ 3 / 3) * ∫ r in s..t, ‖utt r‖ ^ 2) := by gcongr
    _ = ((t - s) / 3) * ∫ r in s..t, ‖utt r‖ ^ 2 := by
        have hts_ne : t - s ≠ 0 := hts_pos.ne'
        field_simp

end PdeSolutions

end Papers.arxiv_2607_23212

end
