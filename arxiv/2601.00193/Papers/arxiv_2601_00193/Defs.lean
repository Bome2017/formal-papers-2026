module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisen Ding, Xiangyi Peng, Dongling Wang,
   "Temporal Two-Grid Compact Difference Scheme for Benjamin-Bona-Mahony-Burgers Equation",
   arXiv:2601.00193, https://arxiv.org/abs/2601.00193. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for the Temporal Two-Grid Compact Difference Scheme for BBMB

This module defines the periodic spatial grid, temporal coarse and fine meshes, discrete finite
difference and nonlinear advection operators, discrete inner products and norms, the continuous
Benjamin-Bona-Mahony-Burgers (BBMB) initial-boundary value problem and its order-reduced system,
the Nonlinear Compact Difference (NCD) scheme, the three-step Temporal Two-Grid Compact Difference
(TTCD) scheme, discrete conservation functionals, perturbation systems, and numerical benchmark
quantities, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_00193.spatialStep`, `coarseTimeStep`, `fineGridCount`, `fineTimeStep`,
  `spatialNode`, `timeNode`, `timeMidNode`: mesh step sizes and stencil nodes.
- `Papers.arxiv_2601_00193.IsPeriodicGridSeq`, `toPeriodicGridSeq`, `ofPeriodicGridSeq`:
  correspondence between `ZMod M → ℝ` and `M`-periodic sequences on `ℤ`.
- `Papers.arxiv_2601_00193.timeAvg`, `timeDiff`, `backwardDiffX`, `forwardDiffX`, `secondDiffX`,
  `centerDiffX`, `advectionPsi`, `padeOperator`: discrete temporal and spatial operators.
- `Papers.arxiv_2601_00193.gridInner`, `gridH1Inner`, `gridL2Norm`, `gridH1Seminorm`,
  `gridMaxNorm`, `gridMean`: discrete inner products, norms, and spatial average on `ZMod M → ℝ`.
- `Papers.arxiv_2601_00193.IsBBMBSolution`, `IsBBMBSystemSolution`, `continuousEnergy`:
  continuous periodic BBMB equation, order-reduced system, and energy functional.
- `Papers.arxiv_2601_00193.IsNCDSolution`, `IsStep1Solution`, `step2Interp`, `IsStep2Solution`,
  `IsStep3Solution`: NCD and three-step TTCD numerical schemes.
- `Papers.arxiv_2601_00193.coarseEnergy`, `fineEnergy`, `fineEnergyLiteral`: discrete
  conservation invariants for Step I and Step III.
- `Papers.arxiv_2601_00193.IsPerturbedStep1Solution`, `IsStep1PerturbationDiff`,
  `IsPerturbedStep3Solution`, `IsStep3PerturbationDiff`: coarse and fine perturbation systems.
- `Papers.arxiv_2601_00193.exm1ExactSolution`, `exm1Source`, `exm2Initial`: manufactured and
  solitary-like benchmark configurations.

## Source correspondence

- `V2.tex` (`arXiv:2601.00193`), Sections 1–3, Section 4, Section 5.4, and
  Section 6.

## Formalization Notes

See `README.md#formalization-notes` (`fineEnergy` uses the summation index `n` in the first
dissipation term, while `fineEnergyLiteral` records the literal printed index `k` for comparison).
-/

public section

namespace Papers.arxiv_2601_00193

/-! ### Spatial and temporal grid geometry -/

/-- Spatial step size $h = L / M$ on a periodic interval of length $L$ with $M$ grid points. -/
noncomputable def spatialStep (L : ℝ) (M : ℕ) : ℝ :=
  L / (M : ℝ)

theorem spatialStep_def : spatialStep = fun (L : ℝ) (M : ℕ) ↦ L / (M : ℝ) := by rfl

@[simp]
theorem spatialStep_apply (L : ℝ) (M : ℕ) : spatialStep L M = L / (M : ℝ) := by rfl

/-- Coarse temporal step size $\tau_c = T / N_c$. -/
noncomputable def coarseTimeStep (T : ℝ) (N_c : ℕ) : ℝ :=
  T / (N_c : ℝ)

theorem coarseTimeStep_def : coarseTimeStep = fun (T : ℝ) (N_c : ℕ) ↦ T / (N_c : ℝ) := by rfl

@[simp]
theorem coarseTimeStep_apply (T : ℝ) (N_c : ℕ) : coarseTimeStep T N_c = T / (N_c : ℝ) := by rfl

/-- Number of fine temporal subintervals $N_f = \beta_\tau N_c$. -/
def fineGridCount (N_c β_τ : ℕ) : ℕ :=
  β_τ * N_c

theorem fineGridCount_def : fineGridCount = fun (N_c β_τ : ℕ) ↦ β_τ * N_c := by rfl

@[simp]
theorem fineGridCount_apply (N_c β_τ : ℕ) : fineGridCount N_c β_τ = β_τ * N_c := by rfl

/-- Fine temporal step size $\tau_f = T / (\beta_\tau N_c)$. -/
noncomputable def fineTimeStep (T : ℝ) (N_c β_τ : ℕ) : ℝ :=
  T / ((fineGridCount N_c β_τ : ℕ) : ℝ)

theorem fineTimeStep_def :
    fineTimeStep = fun (T : ℝ) (N_c β_τ : ℕ) ↦ T / ((fineGridCount N_c β_τ : ℕ) : ℝ) := by rfl

@[simp]
theorem fineTimeStep_apply (T : ℝ) (N_c β_τ : ℕ) :
    fineTimeStep T N_c β_τ = T / ((β_τ * N_c : ℕ) : ℝ) := by rfl

/-- Canonical representative index in $\{1, \dots, M\}$ associated with `p : ZMod M`. -/
def periodicRepNat {M : ℕ} (p : ZMod M) : ℕ :=
  if p.val = 0 then M else p.val

theorem periodicRepNat_def (M : ℕ) :
    periodicRepNat (M := M) = fun p : ZMod M ↦ if p.val = 0 then M else p.val := by rfl

@[simp]
theorem periodicRepNat_apply {M : ℕ} (p : ZMod M) :
    periodicRepNat p = if p.val = 0 then M else p.val := by rfl

/-- Spatial grid node $x_p = a + p h$ over one period $(a, a + L]$ for $1 \le p \le M$. -/
noncomputable def spatialNode (a L : ℝ) (M : ℕ) (p : ZMod M) : ℝ :=
  a + (periodicRepNat p : ℝ) * spatialStep L M

theorem spatialNode_def (a L : ℝ) (M : ℕ) :
    spatialNode a L M = fun p ↦ a + (periodicRepNat p : ℝ) * spatialStep L M := by rfl

@[simp]
theorem spatialNode_apply (a L : ℝ) (M : ℕ) (p : ZMod M) :
    spatialNode a L M p =
      a + ((if p.val = 0 then M else p.val : ℕ) : ℝ) * (L / (M : ℝ)) := by rfl

/-- Temporal grid node $t_l = l \tau$. -/
noncomputable def timeNode (τ : ℝ) (l : ℕ) : ℝ :=
  (l : ℝ) * τ

theorem timeNode_def (τ : ℝ) : timeNode τ = fun l : ℕ ↦ (l : ℝ) * τ := by rfl

@[simp]
theorem timeNode_apply (τ : ℝ) (l : ℕ) : timeNode τ l = (l : ℝ) * τ := by rfl

/-- Midpoint temporal stencil node $t_{l - 1/2} = (l - 1/2) \tau$. -/
noncomputable def timeMidNode (τ : ℝ) (l : ℕ) : ℝ :=
  ((l : ℝ) - 1 / 2) * τ

theorem timeMidNode_def (τ : ℝ) : timeMidNode τ = fun l : ℕ ↦ ((l : ℝ) - 1 / 2) * τ := by rfl

@[simp]
theorem timeMidNode_apply (τ : ℝ) (l : ℕ) : timeMidNode τ l = ((l : ℝ) - 1 / 2) * τ := by rfl

/-- Predicate that a bi-infinite real grid sequence `w : ℤ → ℝ` is periodic of period `M`. -/
def IsPeriodicGridSeq (M : ℕ) (w : ℤ → ℝ) : Prop :=
  ∀ p : ℤ, w (p + (M : ℤ)) = w p

theorem isPeriodicGridSeq_def (M : ℕ) (w : ℤ → ℝ) :
    IsPeriodicGridSeq M w = ∀ p : ℤ, w (p + (M : ℤ)) = w p := by rfl

@[simp]
theorem isPeriodicGridSeq_iff (M : ℕ) (w : ℤ → ℝ) :
    IsPeriodicGridSeq M w ↔ ∀ p : ℤ, w (p + (M : ℤ)) = w p := by rfl

/-- Extension of a periodic grid function `w : ZMod M → ℝ` to a periodic sequence on `ℤ`. -/
def toPeriodicGridSeq {M : ℕ} (w : ZMod M → ℝ) : ℤ → ℝ :=
  fun p ↦ w (p : ZMod M)

theorem toPeriodicGridSeq_def {M : ℕ} (w : ZMod M → ℝ) :
    toPeriodicGridSeq w = fun p : ℤ ↦ w (p : ZMod M) := by rfl

@[simp]
theorem toPeriodicGridSeq_apply {M : ℕ} (w : ZMod M → ℝ) (p : ℤ) :
    toPeriodicGridSeq w p = w (p : ZMod M) := by rfl

/-- Restriction of a sequence `w : ℤ → ℝ` on $\{1, \dots, M\}$ to `ZMod M → ℝ`. -/
def ofPeriodicGridSeq (M : ℕ) (w : ℤ → ℝ) : ZMod M → ℝ :=
  fun p ↦ w (periodicRepNat p : ℤ)

theorem ofPeriodicGridSeq_def (M : ℕ) (w : ℤ → ℝ) :
    ofPeriodicGridSeq M w = fun p ↦ w (periodicRepNat p : ℤ) := by rfl

@[simp]
theorem ofPeriodicGridSeq_apply (M : ℕ) (w : ℤ → ℝ) (p : ZMod M) :
    ofPeriodicGridSeq M w p = w ((if p.val = 0 then M else p.val : ℕ) : ℤ) := by rfl

/-- Spatial sampling of a real function `f : ℝ → ℝ` on the periodic grid $\Omega_h$. -/
noncomputable def sampleSpatial (a L : ℝ) (M : ℕ) (f : ℝ → ℝ) : ZMod M → ℝ :=
  fun p ↦ f (spatialNode a L M p)

theorem sampleSpatial_def (a L : ℝ) (M : ℕ) (f : ℝ → ℝ) :
    sampleSpatial a L M f = fun p ↦ f (spatialNode a L M p) := by rfl

@[simp]
theorem sampleSpatial_apply (a L : ℝ) (M : ℕ) (f : ℝ → ℝ) (p : ZMod M) :
    sampleSpatial a L M f p = f (spatialNode a L M p) := by rfl

/-- Space-time sampling $U_p^l = u(x_p, t_l)$ on $\Omega_h \times \Omega_\tau$. -/
noncomputable def sampleSpaceTime (a L τ : ℝ) (M : ℕ) (u : ℝ × ℝ → ℝ) (l : ℕ) : ZMod M → ℝ :=
  fun p ↦ u (spatialNode a L M p, timeNode τ l)

theorem sampleSpaceTime_def (a L τ : ℝ) (M : ℕ) (u : ℝ × ℝ → ℝ) (l : ℕ) :
    sampleSpaceTime a L τ M u l = fun p ↦ u (spatialNode a L M p, timeNode τ l) := by rfl

@[simp]
theorem sampleSpaceTime_apply (a L τ : ℝ) (M : ℕ) (u : ℝ × ℝ → ℝ) (l : ℕ) (p : ZMod M) :
    sampleSpaceTime a L τ M u l p = u (spatialNode a L M p, timeNode τ l) := by rfl

/-! ### Discrete temporal and spatial operators -/

/-- Crank-Nicolson temporal average $w_p^{l - 1/2} = \frac{1}{2}(w_p^l + w_p^{l-1})$. -/
noncomputable def timeAvg {M : ℕ} (w : ℕ → ZMod M → ℝ) (l : ℕ) : ZMod M → ℝ :=
  fun p ↦ (1 / 2 : ℝ) * (w l p + w (l - 1) p)

theorem timeAvg_def {M : ℕ} (w : ℕ → ZMod M → ℝ) (l : ℕ) :
    timeAvg w l = fun p ↦ (1 / 2 : ℝ) * (w l p + w (l - 1) p) := by rfl

@[simp]
theorem timeAvg_apply {M : ℕ} (w : ℕ → ZMod M → ℝ) (l : ℕ) (p : ZMod M) :
    timeAvg w l p = (1 / 2 : ℝ) * (w l p + w (l - 1) p) := by rfl

/-- Backward temporal difference quotient $\delta_t^\eta w_p^{l - 1/2} = (w_p^l - w_p^{l-1})/\tau$.
-/
noncomputable def timeDiff (τ : ℝ) {M : ℕ} (w : ℕ → ZMod M → ℝ) (l : ℕ) : ZMod M → ℝ :=
  fun p ↦ (1 / τ) * (w l p - w (l - 1) p)

theorem timeDiff_def (τ : ℝ) {M : ℕ} (w : ℕ → ZMod M → ℝ) (l : ℕ) :
    timeDiff τ w l = fun p ↦ (1 / τ) * (w l p - w (l - 1) p) := by rfl

@[simp]
theorem timeDiff_apply (τ : ℝ) {M : ℕ} (w : ℕ → ZMod M → ℝ) (l : ℕ) (p : ZMod M) :
    timeDiff τ w l p = (1 / τ) * (w l p - w (l - 1) p) := by rfl

/-- Forward spatial shift operator $(D_+ w)_p = w_{p+1}$ on `ZMod M → ℝ`. -/
def shiftPlus {M : ℕ} (w : ZMod M → ℝ) : ZMod M → ℝ :=
  fun p ↦ w (p + 1)

theorem shiftPlus_def {M : ℕ} (w : ZMod M → ℝ) : shiftPlus w = fun p ↦ w (p + 1) := by rfl

@[simp]
theorem shiftPlus_apply {M : ℕ} (w : ZMod M → ℝ) (p : ZMod M) :
    shiftPlus w p = w (p + 1) := by rfl

/-- Backward spatial shift operator $(D_- w)_p = w_{p-1}$ on `ZMod M → ℝ`. -/
def shiftMinus {M : ℕ} (w : ZMod M → ℝ) : ZMod M → ℝ :=
  fun p ↦ w (p - 1)

theorem shiftMinus_def {M : ℕ} (w : ZMod M → ℝ) : shiftMinus w = fun p ↦ w (p - 1) := by rfl

@[simp]
theorem shiftMinus_apply {M : ℕ} (w : ZMod M → ℝ) (p : ZMod M) :
    shiftMinus w p = w (p - 1) := by rfl

/-- Backward spatial first difference $\delta_x w_{p - 1/2} = (w_p - w_{p-1}) / h$. -/
noncomputable def backwardDiffX (h : ℝ) {M : ℕ} (w : ZMod M → ℝ) : ZMod M → ℝ :=
  fun p ↦ (1 / h) * (w p - w (p - 1))

theorem backwardDiffX_def (h : ℝ) {M : ℕ} (w : ZMod M → ℝ) :
    backwardDiffX h w = fun p ↦ (1 / h) * (w p - w (p - 1)) := by rfl

@[simp]
theorem backwardDiffX_apply (h : ℝ) {M : ℕ} (w : ZMod M → ℝ) (p : ZMod M) :
    backwardDiffX h w p = (1 / h) * (w p - w (p - 1)) := by rfl

/-- Forward spatial first difference $\delta_x w_{p + 1/2} = (w_{p+1} - w_p) / h$. -/
noncomputable def forwardDiffX (h : ℝ) {M : ℕ} (w : ZMod M → ℝ) : ZMod M → ℝ :=
  fun p ↦ (1 / h) * (w (p + 1) - w p)

theorem forwardDiffX_def (h : ℝ) {M : ℕ} (w : ZMod M → ℝ) :
    forwardDiffX h w = fun p ↦ (1 / h) * (w (p + 1) - w p) := by rfl

@[simp]
theorem forwardDiffX_apply (h : ℝ) {M : ℕ} (w : ZMod M → ℝ) (p : ZMod M) :
    forwardDiffX h w p = (1 / h) * (w (p + 1) - w p) := by rfl

/-- Second-order centered spatial difference
$\delta_{xx} w_p = (\delta_x w_{p+1/2} - \delta_x w_{p-1/2}) / h$. -/
noncomputable def secondDiffX (h : ℝ) {M : ℕ} (w : ZMod M → ℝ) : ZMod M → ℝ :=
  fun p ↦ (1 / h) * (forwardDiffX h w p - backwardDiffX h w p)

theorem secondDiffX_def (h : ℝ) {M : ℕ} (w : ZMod M → ℝ) :
    secondDiffX h w = fun p ↦ (1 / h) * (forwardDiffX h w p - backwardDiffX h w p) := by rfl

@[simp]
theorem secondDiffX_apply (h : ℝ) {M : ℕ} (w : ZMod M → ℝ) (p : ZMod M) :
    secondDiffX h w p = (1 / h) * (forwardDiffX h w p - backwardDiffX h w p) := by rfl

/-- Centered first-order spatial difference $\Delta_x w_p = (w_{p+1} - w_{p-1}) / (2h)$. -/
noncomputable def centerDiffX (h : ℝ) {M : ℕ} (w : ZMod M → ℝ) : ZMod M → ℝ :=
  fun p ↦ (1 / (2 * h)) * (w (p + 1) - w (p - 1))

theorem centerDiffX_def (h : ℝ) {M : ℕ} (w : ZMod M → ℝ) :
    centerDiffX h w = fun p ↦ (1 / (2 * h)) * (w (p + 1) - w (p - 1)) := by rfl

@[simp]
theorem centerDiffX_apply (h : ℝ) {M : ℕ} (w : ZMod M → ℝ) (p : ZMod M) :
    centerDiffX h w p = (1 / (2 * h)) * (w (p + 1) - w (p - 1)) := by rfl

/-- Energy-conserving bilinear Burgers advection operator
$\Psi(v, w)_p = \frac{1}{3}[v_p \Delta_x w_p + \Delta_x (v w)_p]$. -/
noncomputable def advectionPsi (h : ℝ) {M : ℕ} (v w : ZMod M → ℝ) : ZMod M → ℝ :=
  fun p ↦ (1 / 3 : ℝ) * (v p * centerDiffX h w p + centerDiffX h (fun j ↦ v j * w j) p)

theorem advectionPsi_def (h : ℝ) {M : ℕ} (v w : ZMod M → ℝ) :
    advectionPsi h v w =
      fun p ↦ (1 / 3 : ℝ) * (v p * centerDiffX h w p + centerDiffX h (fun j ↦ v j * w j) p) := by
  rfl

@[simp]
theorem advectionPsi_apply (h : ℝ) {M : ℕ} (v w : ZMod M → ℝ) (p : ZMod M) :
    advectionPsi h v w p =
      (1 / 3 : ℝ) * (v p * centerDiffX h w p + centerDiffX h (fun j ↦ v j * w j) p) := by rfl

/-- Fourth-order Padé compact mass operator $(\mathcal{I} + \frac{h^2}{12}\delta_{xx}) w$. -/
noncomputable def padeOperator (h : ℝ) {M : ℕ} (w : ZMod M → ℝ) : ZMod M → ℝ :=
  fun p ↦ w p + (h ^ 2 / 12) * secondDiffX h w p

theorem padeOperator_def (h : ℝ) {M : ℕ} (w : ZMod M → ℝ) :
    padeOperator h w = fun p ↦ w p + (h ^ 2 / 12) * secondDiffX h w p := by rfl

@[simp]
theorem padeOperator_apply (h : ℝ) {M : ℕ} (w : ZMod M → ℝ) (p : ZMod M) :
    padeOperator h w p = w p + (h ^ 2 / 12) * secondDiffX h w p := by rfl

/-! ### Discrete inner products, norms, and spatial average -/

/-- Discrete $L^2$ inner product $\langle v, w \rangle = h \sum_{p=1}^M v_p w_p$. -/
noncomputable def gridInner (h : ℝ) {M : ℕ} [NeZero M] (v w : ZMod M → ℝ) : ℝ :=
  h * ∑ p : ZMod M, v p * w p

theorem gridInner_def (h : ℝ) (M : ℕ) [NeZero M] :
    gridInner h (M := M) = fun v w ↦ h * ∑ p : ZMod M, v p * w p := by rfl

@[simp]
theorem gridInner_apply (h : ℝ) {M : ℕ} [NeZero M] (v w : ZMod M → ℝ) :
    gridInner h v w = h * ∑ p : ZMod M, v p * w p := by rfl

/-- Discrete $H^1$-seminorm inner product
$(v, w) = h \sum_{p=1}^M (\delta_x v_{p-1/2})(\delta_x w_{p-1/2})$. -/
noncomputable def gridH1Inner (h : ℝ) {M : ℕ} [NeZero M] (v w : ZMod M → ℝ) : ℝ :=
  h * ∑ p : ZMod M, backwardDiffX h v p * backwardDiffX h w p

theorem gridH1Inner_def (h : ℝ) (M : ℕ) [NeZero M] :
    gridH1Inner h (M := M) =
      fun v w ↦ h * ∑ p : ZMod M, backwardDiffX h v p * backwardDiffX h w p := by rfl

@[simp]
theorem gridH1Inner_apply (h : ℝ) {M : ℕ} [NeZero M] (v w : ZMod M → ℝ) :
    gridH1Inner h v w = h * ∑ p : ZMod M, backwardDiffX h v p * backwardDiffX h w p := by rfl

/-- Discrete $L^2$ norm $\|w\| = \sqrt{\langle w, w \rangle}$. -/
noncomputable def gridL2Norm (h : ℝ) {M : ℕ} [NeZero M] (w : ZMod M → ℝ) : ℝ :=
  Real.sqrt (gridInner h w w)

theorem gridL2Norm_def (h : ℝ) (M : ℕ) [NeZero M] :
    gridL2Norm h (M := M) = fun w ↦ Real.sqrt (gridInner h w w) := by rfl

@[simp]
theorem gridL2Norm_apply (h : ℝ) {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    gridL2Norm h w = Real.sqrt (gridInner h w w) := by rfl

/-- Discrete $H^1$ seminorm $|w|_1 = \sqrt{(w, w)}$. -/
noncomputable def gridH1Seminorm (h : ℝ) {M : ℕ} [NeZero M] (w : ZMod M → ℝ) : ℝ :=
  Real.sqrt (gridH1Inner h w w)

theorem gridH1Seminorm_def (h : ℝ) (M : ℕ) [NeZero M] :
    gridH1Seminorm h (M := M) = fun w ↦ Real.sqrt (gridH1Inner h w w) := by rfl

@[simp]
theorem gridH1Seminorm_apply (h : ℝ) {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    gridH1Seminorm h w = Real.sqrt (gridH1Inner h w w) := by rfl

/-- Discrete maximum norm $\|w\|_\infty = \max_{1 \le p \le M} |w_p|$. -/
noncomputable def gridMaxNorm {M : ℕ} [NeZero M] (w : ZMod M → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p ↦ |w p|)

theorem gridMaxNorm_def (M : ℕ) [NeZero M] :
    gridMaxNorm (M := M) = fun w ↦ Finset.univ.sup' Finset.univ_nonempty (fun p ↦ |w p|) := by rfl

@[simp]
theorem gridMaxNorm_apply {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    gridMaxNorm w = Finset.univ.sup' Finset.univ_nonempty (fun p ↦ |w p|) := by rfl

/-- Arithmetic mean $\frac{1}{M}\sum_{p=1}^M w_p$ of a periodic grid function. -/
noncomputable def gridMean {M : ℕ} [NeZero M] (w : ZMod M → ℝ) : ℝ :=
  (∑ p : ZMod M, w p) / (M : ℝ)

theorem gridMean_def (M : ℕ) [NeZero M] :
    gridMean (M := M) = fun w ↦ (∑ p : ZMod M, w p) / (M : ℝ) := by rfl

@[simp]
theorem gridMean_apply {M : ℕ} [NeZero M] (w : ZMod M → ℝ) :
    gridMean w = (∑ p : ZMod M, w p) / (M : ℝ) := by rfl

/-! ### Continuous BBMB equation, order-reduced system, and continuous energy -/

/-- Spatial first partial derivative $u_x(x, t)$. -/
noncomputable def partialX (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun ξ ↦ u (ξ, t)) x

theorem partialX_def (u : ℝ × ℝ → ℝ) :
    partialX u = fun x t ↦ deriv (fun ξ ↦ u (ξ, t)) x := by rfl

@[simp]
theorem partialX_apply (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialX u x t = deriv (fun ξ ↦ u (ξ, t)) x := by rfl

/-- Temporal first partial derivative $u_t(x, t)$. -/
noncomputable def partialT (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun τ ↦ u (x, τ)) t

theorem partialT_def (u : ℝ × ℝ → ℝ) :
    partialT u = fun x t ↦ deriv (fun τ ↦ u (x, τ)) t := by rfl

@[simp]
theorem partialT_apply (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialT u x t = deriv (fun τ ↦ u (x, τ)) t := by rfl

/-- Spatial second partial derivative $u_{xx}(x, t)$. -/
noncomputable def partialXX (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  iteratedDeriv 2 (fun ξ ↦ u (ξ, t)) x

theorem partialXX_def (u : ℝ × ℝ → ℝ) :
    partialXX u = fun x t ↦ iteratedDeriv 2 (fun ξ ↦ u (ξ, t)) x := by rfl

@[simp]
theorem partialXX_apply (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialXX u x t = iteratedDeriv 2 (fun ξ ↦ u (ξ, t)) x := by rfl

/-- Mixed third partial derivative $u_{xxt}(x, t) = \partial_t (u_{xx})(x, t)$. -/
noncomputable def partialXXT (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun τ ↦ partialXX u x τ) t

theorem partialXXT_def (u : ℝ × ℝ → ℝ) :
    partialXXT u = fun x t ↦ deriv (fun τ ↦ partialXX u x τ) t := by rfl

@[simp]
theorem partialXXT_apply (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialXXT u x t = deriv (fun τ ↦ partialXX u x τ) t := by rfl

/-- Nonlinear Benjamin-Bona-Mahony-Burgers differential operator
$u_t - \mu u_{xxt} + u u_x + u_x - \lambda u_{xx}$. -/
noncomputable def bbmbOperator (μ lam : ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  partialT u x t - μ * partialXXT u x t + u (x, t) * partialX u x t + partialX u x t -
    lam * partialXX u x t

theorem bbmbOperator_def (μ lam : ℝ) (u : ℝ × ℝ → ℝ) :
    bbmbOperator μ lam u =
      fun x t ↦
        partialT u x t - μ * partialXXT u x t + u (x, t) * partialX u x t + partialX u x t -
          lam * partialXX u x t := by rfl

@[simp]
theorem bbmbOperator_apply (μ lam : ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    bbmbOperator μ lam u x t =
      partialT u x t - μ * partialXXT u x t + u (x, t) * partialX u x t + partialX u x t -
        lam * partialXX u x t := by rfl

/-- Classical solution of the periodic BBMB initial-boundary value problem with source term `f`. -/
def IsBBMBSolutionWithSource (μ lam L T : ℝ) (φ : ℝ → ℝ) (f u : ℝ × ℝ → ℝ) : Prop :=
  (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, bbmbOperator μ lam u x t = f (x, t)) ∧
    (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, u (x + L, t) = u (x, t)) ∧
    (∀ x : ℝ, u (x, 0) = φ x)

theorem isBBMBSolutionWithSource_def (μ lam L T : ℝ) (φ : ℝ → ℝ) (f u : ℝ × ℝ → ℝ) :
    IsBBMBSolutionWithSource μ lam L T φ f u =
      ((∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, bbmbOperator μ lam u x t = f (x, t)) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, u (x + L, t) = u (x, t)) ∧
        (∀ x : ℝ, u (x, 0) = φ x)) := by rfl

@[simp]
theorem isBBMBSolutionWithSource_iff (μ lam L T : ℝ) (φ : ℝ → ℝ) (f u : ℝ × ℝ → ℝ) :
    IsBBMBSolutionWithSource μ lam L T φ f u ↔
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, bbmbOperator μ lam u x t = f (x, t)) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, u (x + L, t) = u (x, t)) ∧
        (∀ x : ℝ, u (x, 0) = φ x) := by rfl

/-- Classical solution of the homogeneous periodic BBMB initial-boundary value problem. -/
def IsBBMBSolution (μ lam L T : ℝ) (φ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  IsBBMBSolutionWithSource μ lam L T φ (fun _ ↦ 0) u

theorem isBBMBSolution_def (μ lam L T : ℝ) (φ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    IsBBMBSolution μ lam L T φ u = IsBBMBSolutionWithSource μ lam L T φ (fun _ ↦ 0) u := by rfl

@[simp]
theorem isBBMBSolution_iff (μ lam L T : ℝ) (φ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    IsBBMBSolution μ lam L T φ u ↔
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, bbmbOperator μ lam u x t = 0) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, u (x + L, t) = u (x, t)) ∧
        (∀ x : ℝ, u (x, 0) = φ x) := by rfl

/-- Order-reduced periodic BBMB system $u_t - \mu w_t + u u_x + u_x - \lambda w = f$, $w = u_{xx}$
with source `f`. -/
def IsBBMBSystemWithSource (μ lam L T : ℝ) (φ : ℝ → ℝ) (f u w : ℝ × ℝ → ℝ) : Prop :=
  (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
    partialT u x t - μ * partialT w x t + u (x, t) * partialX u x t + partialX u x t -
      lam * w (x, t) = f (x, t)) ∧
    (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, w (x, t) = partialXX u x t) ∧
    (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, u (x + L, t) = u (x, t)) ∧
    (∀ x : ℝ, u (x, 0) = φ x)

theorem isBBMBSystemWithSource_def (μ lam L T : ℝ) (φ : ℝ → ℝ) (f u w : ℝ × ℝ → ℝ) :
    IsBBMBSystemWithSource μ lam L T φ f u w =
      ((∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        partialT u x t - μ * partialT w x t + u (x, t) * partialX u x t + partialX u x t -
          lam * w (x, t) = f (x, t)) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, w (x, t) = partialXX u x t) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, u (x + L, t) = u (x, t)) ∧
        (∀ x : ℝ, u (x, 0) = φ x)) := by rfl

@[simp]
theorem isBBMBSystemWithSource_iff (μ lam L T : ℝ) (φ : ℝ → ℝ) (f u w : ℝ × ℝ → ℝ) :
    IsBBMBSystemWithSource μ lam L T φ f u w ↔
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        partialT u x t - μ * partialT w x t + u (x, t) * partialX u x t + partialX u x t -
          lam * w (x, t) = f (x, t)) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, w (x, t) = partialXX u x t) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, u (x + L, t) = u (x, t)) ∧
        (∀ x : ℝ, u (x, 0) = φ x) := by rfl

/-- Order-reduced homogeneous periodic BBMB system
$u_t - \mu w_t + u u_x + u_x - \lambda w = 0$, $w = u_{xx}$. -/
def IsBBMBSystemSolution (μ lam L T : ℝ) (φ : ℝ → ℝ) (u w : ℝ × ℝ → ℝ) : Prop :=
  IsBBMBSystemWithSource μ lam L T φ (fun _ ↦ 0) u w

theorem isBBMBSystemSolution_def (μ lam L T : ℝ) (φ : ℝ → ℝ) (u w : ℝ × ℝ → ℝ) :
    IsBBMBSystemSolution μ lam L T φ u w =
      IsBBMBSystemWithSource μ lam L T φ (fun _ ↦ 0) u w := by rfl

@[simp]
theorem isBBMBSystemSolution_iff (μ lam L T : ℝ) (φ : ℝ → ℝ) (u w : ℝ × ℝ → ℝ) :
    IsBBMBSystemSolution μ lam L T φ u w ↔
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        partialT u x t - μ * partialT w x t + u (x, t) * partialX u x t + partialX u x t -
          lam * w (x, t) = 0) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, w (x, t) = partialXX u x t) ∧
        (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, u (x + L, t) = u (x, t)) ∧
        (∀ x : ℝ, u (x, 0) = φ x) := by rfl

/-- Continuous energy functional
$E(t) = \int_y^{y+L} (u^2 + \mu u_x^2)\,\mathrm{d}x + 2\lambda\int_0^t\int_y^{y+L} u_x^2$. -/
noncomputable def continuousEnergy (μ lam L y : ℝ) (u : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in y..(y + L), (u (x, t) ^ 2 + μ * partialX u x t ^ 2)) +
    2 * lam * ∫ s in (0 : ℝ)..t, ∫ x in y..(y + L), partialX u x s ^ 2

theorem continuousEnergy_def (μ lam L y : ℝ) (u : ℝ × ℝ → ℝ) :
    continuousEnergy μ lam L y u =
      fun t ↦
        (∫ x in y..(y + L), (u (x, t) ^ 2 + μ * partialX u x t ^ 2)) +
          2 * lam * ∫ s in (0 : ℝ)..t, ∫ x in y..(y + L), partialX u x s ^ 2 := by rfl

@[simp]
theorem continuousEnergy_apply (μ lam L y : ℝ) (u : ℝ × ℝ → ℝ) (t : ℝ) :
    continuousEnergy μ lam L y u t =
      (∫ x in y..(y + L), (u (x, t) ^ 2 + μ * partialX u x t ^ 2)) +
        2 * lam * ∫ s in (0 : ℝ)..t, ∫ x in y..(y + L), partialX u x s ^ 2 := by rfl

/-! ### NCD and three-step TTCD numerical schemes -/

/-- Nonlinear Crank-Nicolson compact spatial residual at midpoint step `l`. -/
noncomputable def ncdStepResidual (μ lam h τ : ℝ) {M : ℕ}
    (u w : ℕ → ZMod M → ℝ) (l : ℕ) : ZMod M → ℝ :=
  fun p ↦
    timeDiff τ u l p - μ * timeDiff τ w l p +
      advectionPsi h (timeAvg u l) (timeAvg u l) p -
      (h ^ 2 / 2) * advectionPsi h (timeAvg w l) (timeAvg u l) p +
      centerDiffX h (timeAvg u l) p -
      (h ^ 2 / 6) * centerDiffX h (timeAvg w l) p -
      lam * timeAvg w l p

theorem ncdStepResidual_def (μ lam h τ : ℝ) {M : ℕ}
    (u w : ℕ → ZMod M → ℝ) (l : ℕ) :
    ncdStepResidual μ lam h τ u w l =
      fun p ↦
        timeDiff τ u l p - μ * timeDiff τ w l p +
          advectionPsi h (timeAvg u l) (timeAvg u l) p -
          (h ^ 2 / 2) * advectionPsi h (timeAvg w l) (timeAvg u l) p +
          centerDiffX h (timeAvg u l) p -
          (h ^ 2 / 6) * centerDiffX h (timeAvg w l) p -
          lam * timeAvg w l p := by rfl

@[simp]
theorem ncdStepResidual_apply (μ lam h τ : ℝ) {M : ℕ}
    (u w : ℕ → ZMod M → ℝ) (l : ℕ) (p : ZMod M) :
    ncdStepResidual μ lam h τ u w l p =
      timeDiff τ u l p - μ * timeDiff τ w l p +
        advectionPsi h (timeAvg u l) (timeAvg u l) p -
        (h ^ 2 / 2) * advectionPsi h (timeAvg w l) (timeAvg u l) p +
        centerDiffX h (timeAvg u l) p -
        (h ^ 2 / 6) * centerDiffX h (timeAvg w l) p -
        lam * timeAvg w l p := by rfl

/-- Linearized Step III Crank-Nicolson compact spatial residual at fine step `k`. -/
noncomputable def linearStepResidual (μ lam h τ : ℝ) {M : ℕ}
    (u_f w_f u w : ℕ → ZMod M → ℝ) (k : ℕ) : ZMod M → ℝ :=
  fun p ↦
    timeDiff τ u k p - μ * timeDiff τ w k p +
      advectionPsi h (timeAvg u_f k) (timeAvg u k) p -
      (h ^ 2 / 2) * advectionPsi h (timeAvg w_f k) (timeAvg u k) p +
      centerDiffX h (timeAvg u k) p -
      (h ^ 2 / 6) * centerDiffX h (timeAvg w k) p -
      lam * timeAvg w k p

theorem linearStepResidual_def (μ lam h τ : ℝ) {M : ℕ}
    (u_f w_f u w : ℕ → ZMod M → ℝ) (k : ℕ) :
    linearStepResidual μ lam h τ u_f w_f u w k =
      fun p ↦
        timeDiff τ u k p - μ * timeDiff τ w k p +
          advectionPsi h (timeAvg u_f k) (timeAvg u k) p -
          (h ^ 2 / 2) * advectionPsi h (timeAvg w_f k) (timeAvg u k) p +
          centerDiffX h (timeAvg u k) p -
          (h ^ 2 / 6) * centerDiffX h (timeAvg w k) p -
          lam * timeAvg w k p := by rfl

@[simp]
theorem linearStepResidual_apply (μ lam h τ : ℝ) {M : ℕ}
    (u_f w_f u w : ℕ → ZMod M → ℝ) (k : ℕ) (p : ZMod M) :
    linearStepResidual μ lam h τ u_f w_f u w k p =
      timeDiff τ u k p - μ * timeDiff τ w k p +
        advectionPsi h (timeAvg u_f k) (timeAvg u k) p -
        (h ^ 2 / 2) * advectionPsi h (timeAvg w_f k) (timeAvg u k) p +
        centerDiffX h (timeAvg u k) p -
        (h ^ 2 / 6) * centerDiffX h (timeAvg w k) p -
        lam * timeAvg w k p := by rfl

/-- Compact Padé second-derivative residual $w_p - \delta_{xx} u_p + \frac{h^2}{12}\delta_{xx} w_p$.
-/
noncomputable def compactAuxResidual (h : ℝ) {M : ℕ} (u w : ZMod M → ℝ) : ZMod M → ℝ :=
  fun p ↦ w p - secondDiffX h u p + (h ^ 2 / 12) * secondDiffX h w p

theorem compactAuxResidual_def (h : ℝ) {M : ℕ} (u w : ZMod M → ℝ) :
    compactAuxResidual h u w =
      fun p ↦ w p - secondDiffX h u p + (h ^ 2 / 12) * secondDiffX h w p := by rfl

@[simp]
theorem compactAuxResidual_apply (h : ℝ) {M : ℕ} (u w : ZMod M → ℝ) (p : ZMod M) :
    compactAuxResidual h u w p =
      w p - secondDiffX h u p + (h ^ 2 / 12) * secondDiffX h w p := by rfl

/-- Nonlinear Compact Difference (NCD) solution with discrete midpoint forcing `src`. -/
def IsNCDSolutionWithSource (μ lam a L τ : ℝ) (M N : ℕ) (φ : ℝ → ℝ)
    (src : ℕ → ZMod M → ℝ) (u w : ℕ → ZMod M → ℝ) : Prop :=
  (∀ l ∈ Finset.Icc 1 N, ∀ p : ZMod M,
    ncdStepResidual μ lam (spatialStep L M) τ u w l p = src l p) ∧
    (∀ l ∈ Finset.Icc 0 N, ∀ p : ZMod M,
      w l p = secondDiffX (spatialStep L M) (u l) p -
        (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (w l) p) ∧
    (∀ p : ZMod M, u 0 p = φ (spatialNode a L M p))

theorem isNCDSolutionWithSource_def (μ lam a L τ : ℝ) (M N : ℕ) (φ : ℝ → ℝ)
    (src u w : ℕ → ZMod M → ℝ) :
    IsNCDSolutionWithSource μ lam a L τ M N φ src u w =
      ((∀ l ∈ Finset.Icc 1 N, ∀ p : ZMod M,
        ncdStepResidual μ lam (spatialStep L M) τ u w l p = src l p) ∧
        (∀ l ∈ Finset.Icc 0 N, ∀ p : ZMod M,
          w l p = secondDiffX (spatialStep L M) (u l) p -
            (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (w l) p) ∧
        (∀ p : ZMod M, u 0 p = φ (spatialNode a L M p))) := by rfl

@[simp]
theorem isNCDSolutionWithSource_iff (μ lam a L τ : ℝ) (M N : ℕ) (φ : ℝ → ℝ)
    (src u w : ℕ → ZMod M → ℝ) :
    IsNCDSolutionWithSource μ lam a L τ M N φ src u w ↔
      (∀ l ∈ Finset.Icc 1 N, ∀ p : ZMod M,
        ncdStepResidual μ lam (spatialStep L M) τ u w l p = src l p) ∧
        (∀ l ∈ Finset.Icc 0 N, ∀ p : ZMod M,
          w l p = secondDiffX (spatialStep L M) (u l) p -
            (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (w l) p) ∧
        (∀ p : ZMod M, u 0 p = φ (spatialNode a L M p)) := by rfl

/-- Homogeneous Nonlinear Compact Difference (NCD) solution on $\Omega_h \times \Omega_\tau$. -/
def IsNCDSolution (μ lam a L τ : ℝ) (M N : ℕ) (φ : ℝ → ℝ)
    (u w : ℕ → ZMod M → ℝ) : Prop :=
  IsNCDSolutionWithSource μ lam a L τ M N φ (fun _ _ ↦ 0) u w

theorem isNCDSolution_def (μ lam a L τ : ℝ) (M N : ℕ) (φ : ℝ → ℝ)
    (u w : ℕ → ZMod M → ℝ) :
    IsNCDSolution μ lam a L τ M N φ u w =
      IsNCDSolutionWithSource μ lam a L τ M N φ (fun _ _ ↦ 0) u w := by rfl

@[simp]
theorem isNCDSolution_iff (μ lam a L τ : ℝ) (M N : ℕ) (φ : ℝ → ℝ)
    (u w : ℕ → ZMod M → ℝ) :
    IsNCDSolution μ lam a L τ M N φ u w ↔
      (∀ l ∈ Finset.Icc 1 N, ∀ p : ZMod M,
        ncdStepResidual μ lam (spatialStep L M) τ u w l p = 0) ∧
        (∀ l ∈ Finset.Icc 0 N, ∀ p : ZMod M,
          w l p = secondDiffX (spatialStep L M) (u l) p -
            (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (w l) p) ∧
        (∀ p : ZMod M, u 0 p = φ (spatialNode a L M p)) := by rfl

/-- Step I of the TTCD scheme with discrete coarse midpoint forcing `src`. -/
def IsStep1SolutionWithSource (μ lam a L T : ℝ) (M N_c : ℕ) (φ : ℝ → ℝ)
    (src u_c w_c : ℕ → ZMod M → ℝ) : Prop :=
  IsNCDSolutionWithSource μ lam a L (coarseTimeStep T N_c) M N_c φ src u_c w_c

theorem isStep1SolutionWithSource_def (μ lam a L T : ℝ) (M N_c : ℕ) (φ : ℝ → ℝ)
    (src u_c w_c : ℕ → ZMod M → ℝ) :
    IsStep1SolutionWithSource μ lam a L T M N_c φ src u_c w_c =
      IsNCDSolutionWithSource μ lam a L (coarseTimeStep T N_c) M N_c φ src u_c w_c := by rfl

@[simp]
theorem isStep1SolutionWithSource_iff (μ lam a L T : ℝ) (M N_c : ℕ) (φ : ℝ → ℝ)
    (src u_c w_c : ℕ → ZMod M → ℝ) :
    IsStep1SolutionWithSource μ lam a L T M N_c φ src u_c w_c ↔
      IsNCDSolutionWithSource μ lam a L (coarseTimeStep T N_c) M N_c φ src u_c w_c := by rfl

/-- Step I of the TTCD scheme: homogeneous coarse-grid NCD system on
$\Omega_h \times \Omega_\tau^c$. -/
def IsStep1Solution (μ lam a L T : ℝ) (M N_c : ℕ) (φ : ℝ → ℝ)
    (u_c w_c : ℕ → ZMod M → ℝ) : Prop :=
  IsNCDSolution μ lam a L (coarseTimeStep T N_c) M N_c φ u_c w_c

theorem isStep1Solution_def (μ lam a L T : ℝ) (M N_c : ℕ) (φ : ℝ → ℝ)
    (u_c w_c : ℕ → ZMod M → ℝ) :
    IsStep1Solution μ lam a L T M N_c φ u_c w_c =
      IsNCDSolution μ lam a L (coarseTimeStep T N_c) M N_c φ u_c w_c := by rfl

@[simp]
theorem isStep1Solution_iff (μ lam a L T : ℝ) (M N_c : ℕ) (φ : ℝ → ℝ)
    (u_c w_c : ℕ → ZMod M → ℝ) :
    IsStep1Solution μ lam a L T M N_c φ u_c w_c ↔
      IsNCDSolution μ lam a L (coarseTimeStep T N_c) M N_c φ u_c w_c := by rfl

/-- Step II piecewise linear Lagrange temporal interpolant
$(u_f)_p^{(q-1)\beta_\tau + r} = (1 - r/\beta_\tau)(u_c)_p^{q-1} + (r/\beta_\tau)(u_c)_p^q$. -/
noncomputable def step2Interp (β_τ : ℕ) {M : ℕ} (u_c : ℕ → ZMod M → ℝ) (k : ℕ) : ZMod M → ℝ :=
  fun p ↦
    (1 - ((k % β_τ : ℕ) : ℝ) / (β_τ : ℝ)) * u_c (k / β_τ) p +
      (((k % β_τ : ℕ) : ℝ) / (β_τ : ℝ)) * u_c (k / β_τ + 1) p

theorem step2Interp_def (β_τ : ℕ) {M : ℕ} (u_c : ℕ → ZMod M → ℝ) (k : ℕ) :
    step2Interp β_τ u_c k =
      fun p ↦
        (1 - ((k % β_τ : ℕ) : ℝ) / (β_τ : ℝ)) * u_c (k / β_τ) p +
          (((k % β_τ : ℕ) : ℝ) / (β_τ : ℝ)) * u_c (k / β_τ + 1) p := by rfl

@[simp]
theorem step2Interp_apply (β_τ : ℕ) {M : ℕ} (u_c : ℕ → ZMod M → ℝ) (k : ℕ) (p : ZMod M) :
    step2Interp β_τ u_c k p =
      (1 - ((k % β_τ : ℕ) : ℝ) / (β_τ : ℝ)) * u_c (k / β_τ) p +
        (((k % β_τ : ℕ) : ℝ) / (β_τ : ℝ)) * u_c (k / β_τ + 1) p := by rfl

/-- Step II of the TTCD scheme: temporal linear Lagrange interpolation `u_f` paired with its
fourth-order compact second difference `w_f` on the fine grid. -/
def IsStep2Solution (L : ℝ) (M N_c β_τ : ℕ)
    (u_c u_f w_f : ℕ → ZMod M → ℝ) : Prop :=
  (∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ), ∀ p : ZMod M,
    u_f k p = step2Interp β_τ u_c k p) ∧
    (∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ), ∀ p : ZMod M,
      w_f k p = secondDiffX (spatialStep L M) (u_f k) p -
        (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (w_f k) p)

theorem isStep2Solution_def (L : ℝ) (M N_c β_τ : ℕ)
    (u_c u_f w_f : ℕ → ZMod M → ℝ) :
    IsStep2Solution L M N_c β_τ u_c u_f w_f =
      ((∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ), ∀ p : ZMod M,
        u_f k p = step2Interp β_τ u_c k p) ∧
        (∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ), ∀ p : ZMod M,
          w_f k p = secondDiffX (spatialStep L M) (u_f k) p -
            (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (w_f k) p)) := by rfl

@[simp]
theorem isStep2Solution_iff (L : ℝ) (M N_c β_τ : ℕ)
    (u_c u_f w_f : ℕ → ZMod M → ℝ) :
    IsStep2Solution L M N_c β_τ u_c u_f w_f ↔
      (∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ), ∀ p : ZMod M,
        u_f k p = step2Interp β_τ u_c k p) ∧
        (∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ), ∀ p : ZMod M,
          w_f k p = secondDiffX (spatialStep L M) (u_f k) p -
            (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (w_f k) p) := by rfl

/-- Step III of the TTCD scheme with discrete fine midpoint forcing `src`. -/
def IsStep3SolutionWithSource (μ lam a L T : ℝ) (M N_c β_τ : ℕ) (φ : ℝ → ℝ)
    (src u_f w_f u w : ℕ → ZMod M → ℝ) : Prop :=
  (∀ k ∈ Finset.Icc 1 (fineGridCount N_c β_τ), ∀ p : ZMod M,
    linearStepResidual μ lam (spatialStep L M) (fineTimeStep T N_c β_τ) u_f w_f u w k p =
      src k p) ∧
    (∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ), ∀ p : ZMod M,
      w k p = secondDiffX (spatialStep L M) (u k) p -
        (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (w k) p) ∧
    (∀ p : ZMod M, u 0 p = φ (spatialNode a L M p))

theorem isStep3SolutionWithSource_def (μ lam a L T : ℝ) (M N_c β_τ : ℕ) (φ : ℝ → ℝ)
    (src u_f w_f u w : ℕ → ZMod M → ℝ) :
    IsStep3SolutionWithSource μ lam a L T M N_c β_τ φ src u_f w_f u w =
      ((∀ k ∈ Finset.Icc 1 (fineGridCount N_c β_τ), ∀ p : ZMod M,
        linearStepResidual μ lam (spatialStep L M) (fineTimeStep T N_c β_τ) u_f w_f u w k p =
          src k p) ∧
        (∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ), ∀ p : ZMod M,
          w k p = secondDiffX (spatialStep L M) (u k) p -
            (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (w k) p) ∧
        (∀ p : ZMod M, u 0 p = φ (spatialNode a L M p))) := by rfl

@[simp]
theorem isStep3SolutionWithSource_iff (μ lam a L T : ℝ) (M N_c β_τ : ℕ) (φ : ℝ → ℝ)
    (src u_f w_f u w : ℕ → ZMod M → ℝ) :
    IsStep3SolutionWithSource μ lam a L T M N_c β_τ φ src u_f w_f u w ↔
      (∀ k ∈ Finset.Icc 1 (fineGridCount N_c β_τ), ∀ p : ZMod M,
        linearStepResidual μ lam (spatialStep L M) (fineTimeStep T N_c β_τ) u_f w_f u w k p =
          src k p) ∧
        (∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ), ∀ p : ZMod M,
          w k p = secondDiffX (spatialStep L M) (u k) p -
            (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (w k) p) ∧
        (∀ p : ZMod M, u 0 p = φ (spatialNode a L M p)) := by rfl

/-- Step III of the TTCD scheme: homogeneous linearized compact difference system on the fine grid.
-/
def IsStep3Solution (μ lam a L T : ℝ) (M N_c β_τ : ℕ) (φ : ℝ → ℝ)
    (u_f w_f u w : ℕ → ZMod M → ℝ) : Prop :=
  IsStep3SolutionWithSource μ lam a L T M N_c β_τ φ (fun _ _ ↦ 0) u_f w_f u w

theorem isStep3Solution_def (μ lam a L T : ℝ) (M N_c β_τ : ℕ) (φ : ℝ → ℝ)
    (u_f w_f u w : ℕ → ZMod M → ℝ) :
    IsStep3Solution μ lam a L T M N_c β_τ φ u_f w_f u w =
      IsStep3SolutionWithSource μ lam a L T M N_c β_τ φ (fun _ _ ↦ 0) u_f w_f u w := by rfl

@[simp]
theorem isStep3Solution_iff (μ lam a L T : ℝ) (M N_c β_τ : ℕ) (φ : ℝ → ℝ)
    (u_f w_f u w : ℕ → ZMod M → ℝ) :
    IsStep3Solution μ lam a L T M N_c β_τ φ u_f w_f u w ↔
      (∀ k ∈ Finset.Icc 1 (fineGridCount N_c β_τ), ∀ p : ZMod M,
        linearStepResidual μ lam (spatialStep L M) (fineTimeStep T N_c β_τ) u_f w_f u w k p = 0) ∧
        (∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ), ∀ p : ZMod M,
          w k p = secondDiffX (spatialStep L M) (u k) p -
            (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (w k) p) ∧
        (∀ p : ZMod M, u 0 p = φ (spatialNode a L M p)) := by rfl

/-! ### Discrete conservation functionals -/

/-- Quadratic compact Padé slice functional
$|u|_1^2 + \frac{h^2}{12}\|w\|^2 - \frac{h^4}{144}|w|_1^2$. -/
noncomputable def compactSliceEnergy (h : ℝ) {M : ℕ} [NeZero M] (u w : ZMod M → ℝ) : ℝ :=
  gridH1Seminorm h u ^ 2 + (h ^ 2 / 12) * gridL2Norm h w ^ 2 -
    (h ^ 4 / 144) * gridH1Seminorm h w ^ 2

theorem compactSliceEnergy_def (h : ℝ) (M : ℕ) [NeZero M] :
    compactSliceEnergy h (M := M) =
      fun u w ↦
        gridH1Seminorm h u ^ 2 + (h ^ 2 / 12) * gridL2Norm h w ^ 2 -
          (h ^ 4 / 144) * gridH1Seminorm h w ^ 2 := by rfl

@[simp]
theorem compactSliceEnergy_apply (h : ℝ) {M : ℕ} [NeZero M] (u w : ZMod M → ℝ) :
    compactSliceEnergy h u w =
      gridH1Seminorm h u ^ 2 + (h ^ 2 / 12) * gridL2Norm h w ^ 2 -
        (h ^ 4 / 144) * gridH1Seminorm h w ^ 2 := by rfl

/-- Coarse-grid discrete energy $\mathring{E}^q$ for Step I. -/
noncomputable def coarseEnergy (μ lam L T : ℝ) {M : ℕ} [NeZero M] (N_c : ℕ)
    (u_c w_c : ℕ → ZMod M → ℝ) (q : ℕ) : ℝ :=
  let h := spatialStep L M
  let τ_c := coarseTimeStep T N_c
  gridL2Norm h (u_c q) ^ 2 + μ * compactSliceEnergy h (u_c q) (w_c q) +
    2 * lam * τ_c * ∑ n ∈ Finset.Icc 1 q, compactSliceEnergy h (timeAvg u_c n) (timeAvg w_c n)

theorem coarseEnergy_def (μ lam L T : ℝ) {M : ℕ} [NeZero M] (N_c : ℕ)
    (u_c w_c : ℕ → ZMod M → ℝ) :
    coarseEnergy μ lam L T N_c u_c w_c =
      fun q ↦
        gridL2Norm (spatialStep L M) (u_c q) ^ 2 +
          μ * compactSliceEnergy (spatialStep L M) (u_c q) (w_c q) +
          2 * lam * coarseTimeStep T N_c *
            ∑ n ∈ Finset.Icc 1 q,
              compactSliceEnergy (spatialStep L M) (timeAvg u_c n) (timeAvg w_c n) := by rfl

@[simp]
theorem coarseEnergy_apply (μ lam L T : ℝ) {M : ℕ} [NeZero M] (N_c : ℕ)
    (u_c w_c : ℕ → ZMod M → ℝ) (q : ℕ) :
    coarseEnergy μ lam L T N_c u_c w_c q =
      gridL2Norm (spatialStep L M) (u_c q) ^ 2 +
        μ * compactSliceEnergy (spatialStep L M) (u_c q) (w_c q) +
        2 * lam * coarseTimeStep T N_c *
          ∑ n ∈ Finset.Icc 1 q,
            compactSliceEnergy (spatialStep L M) (timeAvg u_c n) (timeAvg w_c n) := by rfl

/-- Fine-grid discrete energy $E^k$ for Step III (summing $|u^{n-1/2}|_1^2$ over $1 \le n \le k$).
-/
noncomputable def fineEnergy (μ lam L T : ℝ) {M : ℕ} [NeZero M] (N_c β_τ : ℕ)
    (u w : ℕ → ZMod M → ℝ) (k : ℕ) : ℝ :=
  let h := spatialStep L M
  let τ_f := fineTimeStep T N_c β_τ
  gridL2Norm h (u k) ^ 2 + μ * compactSliceEnergy h (u k) (w k) +
    2 * lam * τ_f * ∑ n ∈ Finset.Icc 1 k, compactSliceEnergy h (timeAvg u n) (timeAvg w n)

theorem fineEnergy_def (μ lam L T : ℝ) {M : ℕ} [NeZero M] (N_c β_τ : ℕ)
    (u w : ℕ → ZMod M → ℝ) :
    fineEnergy μ lam L T N_c β_τ u w =
      fun k ↦
        gridL2Norm (spatialStep L M) (u k) ^ 2 +
          μ * compactSliceEnergy (spatialStep L M) (u k) (w k) +
          2 * lam * fineTimeStep T N_c β_τ *
            ∑ n ∈ Finset.Icc 1 k,
              compactSliceEnergy (spatialStep L M) (timeAvg u n) (timeAvg w n) := by rfl

@[simp]
theorem fineEnergy_apply (μ lam L T : ℝ) {M : ℕ} [NeZero M] (N_c β_τ : ℕ)
    (u w : ℕ → ZMod M → ℝ) (k : ℕ) :
    fineEnergy μ lam L T N_c β_τ u w k =
      gridL2Norm (spatialStep L M) (u k) ^ 2 +
        μ * compactSliceEnergy (spatialStep L M) (u k) (w k) +
        2 * lam * fineTimeStep T N_c β_τ *
          ∑ n ∈ Finset.Icc 1 k,
            compactSliceEnergy (spatialStep L M) (timeAvg u n) (timeAvg w n) := by rfl

/-- Literal printed expression for the fine-grid functional with $|u^{k-1/2}|_1^2$ inside the sum
over $1 \le n \le k$, retained for comparison with `fineEnergy`. -/
noncomputable def fineEnergyLiteral (μ lam L T : ℝ) {M : ℕ} [NeZero M] (N_c β_τ : ℕ)
    (u w : ℕ → ZMod M → ℝ) (k : ℕ) : ℝ :=
  let h := spatialStep L M
  let τ_f := fineTimeStep T N_c β_τ
  gridL2Norm h (u k) ^ 2 + μ * compactSliceEnergy h (u k) (w k) +
    2 * lam * τ_f * ∑ n ∈ Finset.Icc 1 k,
      (gridH1Seminorm h (timeAvg u k) ^ 2 +
        (h ^ 2 / 12) * gridL2Norm h (timeAvg w n) ^ 2 -
        (h ^ 4 / 144) * gridH1Seminorm h (timeAvg w n) ^ 2)

theorem fineEnergyLiteral_def (μ lam L T : ℝ) {M : ℕ} [NeZero M] (N_c β_τ : ℕ)
    (u w : ℕ → ZMod M → ℝ) :
    fineEnergyLiteral μ lam L T N_c β_τ u w =
      fun k ↦
        gridL2Norm (spatialStep L M) (u k) ^ 2 +
          μ * compactSliceEnergy (spatialStep L M) (u k) (w k) +
          2 * lam * fineTimeStep T N_c β_τ * ∑ n ∈ Finset.Icc 1 k,
            (gridH1Seminorm (spatialStep L M) (timeAvg u k) ^ 2 +
              (spatialStep L M ^ 2 / 12) * gridL2Norm (spatialStep L M) (timeAvg w n) ^ 2 -
              (spatialStep L M ^ 4 / 144) *
                gridH1Seminorm (spatialStep L M) (timeAvg w n) ^ 2) := by rfl

@[simp]
theorem fineEnergyLiteral_apply (μ lam L T : ℝ) {M : ℕ} [NeZero M] (N_c β_τ : ℕ)
    (u w : ℕ → ZMod M → ℝ) (k : ℕ) :
    fineEnergyLiteral μ lam L T N_c β_τ u w k =
      gridL2Norm (spatialStep L M) (u k) ^ 2 +
        μ * compactSliceEnergy (spatialStep L M) (u k) (w k) +
        2 * lam * fineTimeStep T N_c β_τ * ∑ n ∈ Finset.Icc 1 k,
          (gridH1Seminorm (spatialStep L M) (timeAvg u k) ^ 2 +
            (spatialStep L M ^ 2 / 12) * gridL2Norm (spatialStep L M) (timeAvg w n) ^ 2 -
            (spatialStep L M ^ 4 / 144) *
              gridH1Seminorm (spatialStep L M) (timeAvg w n) ^ 2) := by rfl

/-! ### Perturbation systems for stability analysis -/

/-- Perturbed Step I coarse-grid system with initial perturbation `ζ` and midpoint source `r`. -/
def IsPerturbedStep1Solution (μ lam a L T : ℝ) (M N_c : ℕ) (φ : ℝ → ℝ)
    (ζ : ZMod M → ℝ) (r u_tilde w_tilde : ℕ → ZMod M → ℝ) : Prop :=
  (∀ q ∈ Finset.Icc 1 N_c, ∀ p : ZMod M,
    ncdStepResidual μ lam (spatialStep L M) (coarseTimeStep T N_c) u_tilde w_tilde q p = r q p) ∧
    (∀ q ∈ Finset.Icc 0 N_c, ∀ p : ZMod M,
      w_tilde q p = secondDiffX (spatialStep L M) (u_tilde q) p -
        (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (w_tilde q) p) ∧
    (∀ p : ZMod M, u_tilde 0 p = φ (spatialNode a L M p) + ζ p)

theorem isPerturbedStep1Solution_def (μ lam a L T : ℝ) (M N_c : ℕ) (φ : ℝ → ℝ)
    (ζ : ZMod M → ℝ) (r u_tilde w_tilde : ℕ → ZMod M → ℝ) :
    IsPerturbedStep1Solution μ lam a L T M N_c φ ζ r u_tilde w_tilde =
      ((∀ q ∈ Finset.Icc 1 N_c, ∀ p : ZMod M,
        ncdStepResidual μ lam (spatialStep L M) (coarseTimeStep T N_c) u_tilde w_tilde q p =
          r q p) ∧
        (∀ q ∈ Finset.Icc 0 N_c, ∀ p : ZMod M,
          w_tilde q p = secondDiffX (spatialStep L M) (u_tilde q) p -
            (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (w_tilde q) p) ∧
        (∀ p : ZMod M, u_tilde 0 p = φ (spatialNode a L M p) + ζ p)) := by rfl

@[simp]
theorem isPerturbedStep1Solution_iff (μ lam a L T : ℝ) (M N_c : ℕ) (φ : ℝ → ℝ)
    (ζ : ZMod M → ℝ) (r u_tilde w_tilde : ℕ → ZMod M → ℝ) :
    IsPerturbedStep1Solution μ lam a L T M N_c φ ζ r u_tilde w_tilde ↔
      (∀ q ∈ Finset.Icc 1 N_c, ∀ p : ZMod M,
        ncdStepResidual μ lam (spatialStep L M) (coarseTimeStep T N_c) u_tilde w_tilde q p =
          r q p) ∧
        (∀ q ∈ Finset.Icc 0 N_c, ∀ p : ZMod M,
          w_tilde q p = secondDiffX (spatialStep L M) (u_tilde q) p -
            (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (w_tilde q) p) ∧
        (∀ p : ZMod M, u_tilde 0 p = φ (spatialNode a L M p) + ζ p) := by rfl

/-- Coarse perturbation difference system $(\tilde{\varepsilon}_c, \tilde{\sigma}_c)$ relative to
a Step I solution $(u_c, w_c)$. -/
def IsStep1PerturbationDiff (μ lam L T : ℝ) (M N_c : ℕ)
    (u_c w_c : ℕ → ZMod M → ℝ) (ζ : ZMod M → ℝ)
    (r ε_c σ_c : ℕ → ZMod M → ℝ) : Prop :=
  let h := spatialStep L M
  let τ_c := coarseTimeStep T N_c
  (∀ q ∈ Finset.Icc 1 N_c, ∀ p : ZMod M,
    timeDiff τ_c ε_c q p - μ * timeDiff τ_c σ_c q p +
      (advectionPsi h (timeAvg (fun n j ↦ u_c n j + ε_c n j) q)
          (timeAvg (fun n j ↦ u_c n j + ε_c n j) q) p -
        advectionPsi h (timeAvg u_c q) (timeAvg u_c q) p) -
      (h ^ 2 / 2) *
        (advectionPsi h (timeAvg (fun n j ↦ w_c n j + σ_c n j) q)
            (timeAvg (fun n j ↦ u_c n j + ε_c n j) q) p -
          advectionPsi h (timeAvg w_c q) (timeAvg u_c q) p) +
      centerDiffX h (timeAvg ε_c q) p - (h ^ 2 / 6) * centerDiffX h (timeAvg σ_c q) p -
      lam * timeAvg σ_c q p = r q p) ∧
    (∀ q ∈ Finset.Icc 0 N_c, ∀ p : ZMod M,
      σ_c q p = secondDiffX h (ε_c q) p - (h ^ 2 / 12) * secondDiffX h (σ_c q) p) ∧
    (∀ p : ZMod M, ε_c 0 p = ζ p)

theorem isStep1PerturbationDiff_def (μ lam L T : ℝ) (M N_c : ℕ)
    (u_c w_c : ℕ → ZMod M → ℝ) (ζ : ZMod M → ℝ)
    (r ε_c σ_c : ℕ → ZMod M → ℝ) :
    IsStep1PerturbationDiff μ lam L T M N_c u_c w_c ζ r ε_c σ_c =
      ((∀ q ∈ Finset.Icc 1 N_c, ∀ p : ZMod M,
        timeDiff (coarseTimeStep T N_c) ε_c q p -
          μ * timeDiff (coarseTimeStep T N_c) σ_c q p +
          (advectionPsi (spatialStep L M) (timeAvg (fun n j ↦ u_c n j + ε_c n j) q)
              (timeAvg (fun n j ↦ u_c n j + ε_c n j) q) p -
            advectionPsi (spatialStep L M) (timeAvg u_c q) (timeAvg u_c q) p) -
          (spatialStep L M ^ 2 / 2) *
            (advectionPsi (spatialStep L M) (timeAvg (fun n j ↦ w_c n j + σ_c n j) q)
                (timeAvg (fun n j ↦ u_c n j + ε_c n j) q) p -
              advectionPsi (spatialStep L M) (timeAvg w_c q) (timeAvg u_c q) p) +
          centerDiffX (spatialStep L M) (timeAvg ε_c q) p -
          (spatialStep L M ^ 2 / 6) * centerDiffX (spatialStep L M) (timeAvg σ_c q) p -
          lam * timeAvg σ_c q p = r q p) ∧
        (∀ q ∈ Finset.Icc 0 N_c, ∀ p : ZMod M,
          σ_c q p = secondDiffX (spatialStep L M) (ε_c q) p -
            (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (σ_c q) p) ∧
        (∀ p : ZMod M, ε_c 0 p = ζ p)) := by rfl

@[simp]
theorem isStep1PerturbationDiff_iff (μ lam L T : ℝ) (M N_c : ℕ)
    (u_c w_c : ℕ → ZMod M → ℝ) (ζ : ZMod M → ℝ)
    (r ε_c σ_c : ℕ → ZMod M → ℝ) :
    IsStep1PerturbationDiff μ lam L T M N_c u_c w_c ζ r ε_c σ_c ↔
      (∀ q ∈ Finset.Icc 1 N_c, ∀ p : ZMod M,
        timeDiff (coarseTimeStep T N_c) ε_c q p -
          μ * timeDiff (coarseTimeStep T N_c) σ_c q p +
          (advectionPsi (spatialStep L M) (timeAvg (fun n j ↦ u_c n j + ε_c n j) q)
              (timeAvg (fun n j ↦ u_c n j + ε_c n j) q) p -
            advectionPsi (spatialStep L M) (timeAvg u_c q) (timeAvg u_c q) p) -
          (spatialStep L M ^ 2 / 2) *
            (advectionPsi (spatialStep L M) (timeAvg (fun n j ↦ w_c n j + σ_c n j) q)
                (timeAvg (fun n j ↦ u_c n j + ε_c n j) q) p -
              advectionPsi (spatialStep L M) (timeAvg w_c q) (timeAvg u_c q) p) +
          centerDiffX (spatialStep L M) (timeAvg ε_c q) p -
          (spatialStep L M ^ 2 / 6) * centerDiffX (spatialStep L M) (timeAvg σ_c q) p -
          lam * timeAvg σ_c q p = r q p) ∧
        (∀ q ∈ Finset.Icc 0 N_c, ∀ p : ZMod M,
          σ_c q p = secondDiffX (spatialStep L M) (ε_c q) p -
            (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (σ_c q) p) ∧
        (∀ p : ZMod M, ε_c 0 p = ζ p) := by rfl

/-- Perturbed Step III fine-grid system with initial perturbation `ζ` and midpoint source `r_hat`.
-/
def IsPerturbedStep3Solution (μ lam a L T : ℝ) (M N_c β_τ : ℕ) (φ : ℝ → ℝ)
    (ζ : ZMod M → ℝ) (r_hat u_f w_f u_tilde w_tilde : ℕ → ZMod M → ℝ) : Prop :=
  (∀ k ∈ Finset.Icc 1 (fineGridCount N_c β_τ), ∀ p : ZMod M,
    linearStepResidual μ lam (spatialStep L M) (fineTimeStep T N_c β_τ)
      u_f w_f u_tilde w_tilde k p = r_hat k p) ∧
    (∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ), ∀ p : ZMod M,
      w_tilde k p = secondDiffX (spatialStep L M) (u_tilde k) p -
        (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (w_tilde k) p) ∧
    (∀ p : ZMod M, u_tilde 0 p = φ (spatialNode a L M p) + ζ p)

theorem isPerturbedStep3Solution_def (μ lam a L T : ℝ) (M N_c β_τ : ℕ) (φ : ℝ → ℝ)
    (ζ : ZMod M → ℝ) (r_hat u_f w_f u_tilde w_tilde : ℕ → ZMod M → ℝ) :
    IsPerturbedStep3Solution μ lam a L T M N_c β_τ φ ζ r_hat u_f w_f u_tilde w_tilde =
      ((∀ k ∈ Finset.Icc 1 (fineGridCount N_c β_τ), ∀ p : ZMod M,
        linearStepResidual μ lam (spatialStep L M) (fineTimeStep T N_c β_τ)
          u_f w_f u_tilde w_tilde k p = r_hat k p) ∧
        (∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ), ∀ p : ZMod M,
          w_tilde k p = secondDiffX (spatialStep L M) (u_tilde k) p -
            (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (w_tilde k) p) ∧
        (∀ p : ZMod M, u_tilde 0 p = φ (spatialNode a L M p) + ζ p)) := by rfl

@[simp]
theorem isPerturbedStep3Solution_iff (μ lam a L T : ℝ) (M N_c β_τ : ℕ) (φ : ℝ → ℝ)
    (ζ : ZMod M → ℝ) (r_hat u_f w_f u_tilde w_tilde : ℕ → ZMod M → ℝ) :
    IsPerturbedStep3Solution μ lam a L T M N_c β_τ φ ζ r_hat u_f w_f u_tilde w_tilde ↔
      (∀ k ∈ Finset.Icc 1 (fineGridCount N_c β_τ), ∀ p : ZMod M,
        linearStepResidual μ lam (spatialStep L M) (fineTimeStep T N_c β_τ)
          u_f w_f u_tilde w_tilde k p = r_hat k p) ∧
        (∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ), ∀ p : ZMod M,
          w_tilde k p = secondDiffX (spatialStep L M) (u_tilde k) p -
            (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (w_tilde k) p) ∧
        (∀ p : ZMod M, u_tilde 0 p = φ (spatialNode a L M p) + ζ p) := by rfl

/-- Fine-grid Step III perturbation difference system $(\tilde{\varepsilon}, \tilde{\sigma})$ with
fixed coarse interpolants `(u_f, w_f)`. -/
def IsStep3PerturbationDiff (μ lam L T : ℝ) (M N_c β_τ : ℕ)
    (u_f w_f : ℕ → ZMod M → ℝ) (ζ : ZMod M → ℝ)
    (r_hat ε σ : ℕ → ZMod M → ℝ) : Prop :=
  (∀ k ∈ Finset.Icc 1 (fineGridCount N_c β_τ), ∀ p : ZMod M,
    linearStepResidual μ lam (spatialStep L M) (fineTimeStep T N_c β_τ) u_f w_f ε σ k p =
      r_hat k p) ∧
    (∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ), ∀ p : ZMod M,
      σ k p = secondDiffX (spatialStep L M) (ε k) p -
        (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (σ k) p) ∧
    (∀ p : ZMod M, ε 0 p = ζ p)

theorem isStep3PerturbationDiff_def (μ lam L T : ℝ) (M N_c β_τ : ℕ)
    (u_f w_f : ℕ → ZMod M → ℝ) (ζ : ZMod M → ℝ)
    (r_hat ε σ : ℕ → ZMod M → ℝ) :
    IsStep3PerturbationDiff μ lam L T M N_c β_τ u_f w_f ζ r_hat ε σ =
      ((∀ k ∈ Finset.Icc 1 (fineGridCount N_c β_τ), ∀ p : ZMod M,
        linearStepResidual μ lam (spatialStep L M) (fineTimeStep T N_c β_τ) u_f w_f ε σ k p =
          r_hat k p) ∧
        (∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ), ∀ p : ZMod M,
          σ k p = secondDiffX (spatialStep L M) (ε k) p -
            (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (σ k) p) ∧
        (∀ p : ZMod M, ε 0 p = ζ p)) := by rfl

@[simp]
theorem isStep3PerturbationDiff_iff (μ lam L T : ℝ) (M N_c β_τ : ℕ)
    (u_f w_f : ℕ → ZMod M → ℝ) (ζ : ZMod M → ℝ)
    (r_hat ε σ : ℕ → ZMod M → ℝ) :
    IsStep3PerturbationDiff μ lam L T M N_c β_τ u_f w_f ζ r_hat ε σ ↔
      (∀ k ∈ Finset.Icc 1 (fineGridCount N_c β_τ), ∀ p : ZMod M,
        linearStepResidual μ lam (spatialStep L M) (fineTimeStep T N_c β_τ) u_f w_f ε σ k p =
          r_hat k p) ∧
        (∀ k ∈ Finset.Icc 0 (fineGridCount N_c β_τ), ∀ p : ZMod M,
          σ k p = secondDiffX (spatialStep L M) (ε k) p -
            (spatialStep L M ^ 2 / 12) * secondDiffX (spatialStep L M) (σ k) p) ∧
        (∀ p : ZMod M, ε 0 p = ζ p) := by rfl

/-! ### Numerical experiment error metrics and benchmark configurations -/

/-- Space-time maximum norm error $\max_{0 \le k \le N_f,\, 1 \le p \le M} |u_p^k - U_p^k|$. -/
noncomputable def maxSpaceTimeError {M : ℕ} [NeZero M] (N_f : ℕ)
    (u U : ℕ → ZMod M → ℝ) : ℝ :=
  (Finset.Icc 0 N_f).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le N_f))
    (fun k ↦ gridMaxNorm (fun p ↦ u k p - U k p))

theorem maxSpaceTimeError_def (M : ℕ) [NeZero M] (N_f : ℕ) :
    maxSpaceTimeError (M := M) N_f =
      fun u U ↦
        (Finset.Icc 0 N_f).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le N_f))
          (fun k ↦ gridMaxNorm (fun p ↦ u k p - U k p)) := by rfl

@[simp]
theorem maxSpaceTimeError_apply {M : ℕ} [NeZero M] (N_f : ℕ)
    (u U : ℕ → ZMod M → ℝ) :
    maxSpaceTimeError N_f u U =
      (Finset.Icc 0 N_f).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le N_f))
        (fun k ↦ gridMaxNorm (fun p ↦ u k p - U k p)) := by rfl

/-- Empirical base-2 convergence rate $\log_2 (E_{\mathrm{coarse}} / E_{\mathrm{fine}})$. -/
noncomputable def empiricalConvRate (errCoarse errFine : ℝ) : ℝ :=
  Real.logb 2 (errCoarse / errFine)

theorem empiricalConvRate_def :
    empiricalConvRate = fun errCoarse errFine ↦ Real.logb 2 (errCoarse / errFine) := by rfl

@[simp]
theorem empiricalConvRate_apply (errCoarse errFine : ℝ) :
    empiricalConvRate errCoarse errFine = Real.logb 2 (errCoarse / errFine) := by rfl

/-- Manufactured exact solution $u(x, t) = e^t \sin(\pi x)$ on $[0, 2] \times [0, 1]$ with period
$L = 2$. -/
noncomputable def exm1ExactSolution (xt : ℝ × ℝ) : ℝ :=
  Real.exp xt.2 * Real.sin (Real.pi * xt.1)

theorem exm1ExactSolution_def :
    exm1ExactSolution = fun xt : ℝ × ℝ ↦ Real.exp xt.2 * Real.sin (Real.pi * xt.1) := by rfl

@[simp]
theorem exm1ExactSolution_apply (x t : ℝ) :
    exm1ExactSolution (x, t) = Real.exp t * Real.sin (Real.pi * x) := by rfl

/-- Manufactured source term
$f(x, t) = [1 + (\mu + \lambda)\pi^2] e^t \sin(\pi x) + \frac{\pi}{2} e^{2t}\sin(2\pi x) +
\pi e^t \cos(\pi x)$. -/
noncomputable def exm1Source (μ lam : ℝ) (xt : ℝ × ℝ) : ℝ :=
  (1 + (μ + lam) * Real.pi ^ 2) * Real.exp xt.2 * Real.sin (Real.pi * xt.1) +
    (Real.pi / 2) * Real.exp (2 * xt.2) * Real.sin (2 * Real.pi * xt.1) +
    Real.pi * Real.exp xt.2 * Real.cos (Real.pi * xt.1)

theorem exm1Source_def (μ lam : ℝ) :
    exm1Source μ lam =
      fun xt : ℝ × ℝ ↦
        (1 + (μ + lam) * Real.pi ^ 2) * Real.exp xt.2 * Real.sin (Real.pi * xt.1) +
          (Real.pi / 2) * Real.exp (2 * xt.2) * Real.sin (2 * Real.pi * xt.1) +
          Real.pi * Real.exp xt.2 * Real.cos (Real.pi * xt.1) := by rfl

@[simp]
theorem exm1Source_apply (μ lam x t : ℝ) :
    exm1Source μ lam (x, t) =
      (1 + (μ + lam) * Real.pi ^ 2) * Real.exp t * Real.sin (Real.pi * x) +
        (Real.pi / 2) * Real.exp (2 * t) * Real.sin (2 * Real.pi * x) +
        Real.pi * Real.exp t * Real.cos (Real.pi * x) := by rfl

/-- Solitary-wave-type initial profile $u(x, 0) = \frac{\sqrt{6}}{3}\mathrm{sech}^2(x / 3)$. -/
noncomputable def exm2Initial (x : ℝ) : ℝ :=
  (Real.sqrt 6 / 3) * (Real.cosh (x / 3))⁻¹ ^ 2

theorem exm2Initial_def :
    exm2Initial = fun x : ℝ ↦ (Real.sqrt 6 / 3) * (Real.cosh (x / 3))⁻¹ ^ 2 := by rfl

@[simp]
theorem exm2Initial_apply (x : ℝ) :
    exm2Initial x = (Real.sqrt 6 / 3) * (Real.cosh (x / 3))⁻¹ ^ 2 := by rfl

end Papers.arxiv_2601_00193
