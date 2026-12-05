module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nangao Zhang, "Stability threshold of the
   Poiseuille flow in 2D Navier-Stokes Boussinesq equations", arXiv:2610.07598,
   https://arxiv.org/abs/2610.07598. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.07598/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Domains, Differential Operators, Steady States, and Horizontal Fourier Modes

Foundational domain, differential-operator, steady-state, and horizontal Fourier-mode definitions
for the formalization of Nangao Zhang,
*Stability threshold of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations*
(`arXiv:2610.07598`, `arXiv:2610.07598v1`), under standard Lean axioms.

## Main declarations

* `VerticalDomain`, `Torus2Pi`: canonical horizontal torus `AddCircle (2 * Real.pi)` and the three
  vertical domains `ℝ`, `[0, ∞)`, and `[-1, 1]` with their restricted Lebesgue measures,
  boundary sets, and channel boundary trace `VerticalDomain.channelBdrySq`.
* `japBracket`, `kappaMin`, `omegaThreshold`, `thetaThreshold`: Japanese bracket, effective
  diffusivity minimum `κ = min ν μ`, and transition-threshold scales.
* `yInner`, `yInnerRe`, `yNormSq`, `yNorm`, `ySupNorm`: vertical `L²(D)` inner product, squared
  norm, norm, and `L^∞(D)` supremum norm.
* `dxFun`, `dxxFun`, `dyFun`, `dyyFun`, `lap2D`, `gradPerp`, `div2D`, `curl2D`, `advect2D`:
  horizontal, vertical, and planar differential operators on `Torus2Pi × ℝ`.
* `IsFullNSBSolution`, `IsVorticityStreamNSBSolution`, `poiseuilleVelocity`, `poiseuillePressure`,
  `poiseuilleTemperature`, `poiseuilleStream`, `poiseuilleVorticity`,
  `isFullNSBSolution_poiseuille`, `isVorticityStreamNSBSolution_poiseuille`: full system `(1.1)`,
  vorticity-stream system `(1.2)`, and exact Poiseuille steady-state verification.
* `xMode`, `zeroModeReal`, `nonzeroPart`, `modeGradSq`, `weightedModeGradSq`, `modeLap`,
  `modeAdvectTerm`, `modeAdvect`, `InFreqA1`, `InFreqA2`: horizontal Fourier mode decomposition via
  `fourierCoeff`, convective Fourier series, and `A₁ / A₂` frequency partition `\eqref{A1}`.

## Source correspondence

Corresponds to `arXiv:2610.07598` (`arXiv:2610.07598v1`):
* Section 1, `\eqref{1.1}`–`\eqref{1.2}`, steady-state equations, and transition-threshold scales.
* Section 4, `\eqref{A1}`.
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Complex

/-- The horizontal periodic domain `𝕋 = ℝ / (2πℤ)` modeled by `AddCircle (2 * Real.pi)`. -/
abbrev Torus2Pi : Type := AddCircle (2 * Real.pi)

/-- Fact instance witnessing `0 < 2 * Real.pi` for `fourierCoeff` and `haarAddCircle`. -/
local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) :=
  ⟨by positivity⟩

/-- Japanese bracket `⟨a⟩ = √(1 + a²)` on `ℝ`. -/
noncomputable def japBracket (a : ℝ) : ℝ :=
  Real.sqrt (1 + a ^ 2)

theorem japBracket_def (a : ℝ) : japBracket a = Real.sqrt (1 + a ^ 2) := by rfl

@[simp]
theorem japBracket_zero : japBracket 0 = 1 := by
  simp [japBracket]

theorem one_le_japBracket (a : ℝ) : 1 ≤ japBracket a := by
  rw [japBracket]
  calc
    (1 : ℝ) = Real.sqrt 1 := by simp
    _ ≤ Real.sqrt (1 + a ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg a])

theorem japBracket_pos (a : ℝ) : 0 < japBracket a :=
  lt_of_lt_of_le zero_lt_one (one_le_japBracket a)

theorem abs_le_japBracket (a : ℝ) : |a| ≤ japBracket a := by
  rw [japBracket, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

theorem japBracket_le_sqrt_two_mul_abs {k : ℤ} (hk : k ≠ 0) :
    japBracket (k : ℝ) ≤ Real.sqrt 2 * |(k : ℝ)| := by
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    exact_mod_cast Int.one_le_abs hk
  have hsq : 1 + (k : ℝ) ^ 2 ≤ 2 * |(k : ℝ)| ^ 2 := by
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| ^ 2 := by nlinarith
    rw [sq_abs] at h1 ⊢
    linarith
  rw [japBracket, ← Real.sqrt_sq (abs_nonneg (k : ℝ)), ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt hsq

/-- Effective diffusivity minimum `κ = min ν μ`. -/
def kappaMin (ν μ : ℝ) : ℝ :=
  min ν μ

@[simp]
theorem kappaMin_apply (ν μ : ℝ) : kappaMin ν μ = min ν μ := by rfl

/-- Vorticity transition-threshold scale `min(ν^(3/4), min(μ^(3/4), ν^(-1/4) * μ))`. -/
noncomputable def omegaThreshold (ν μ : ℝ) : ℝ :=
  min (ν ^ (3 / 4 : ℝ)) (min (μ ^ (3 / 4 : ℝ)) (ν ^ (-(1 / 4 : ℝ)) * μ))

theorem omegaThreshold_def (ν μ : ℝ) :
    omegaThreshold ν μ =
      min (ν ^ (3 / 4 : ℝ)) (min (μ ^ (3 / 4 : ℝ)) (ν ^ (-(1 / 4 : ℝ)) * μ)) := by rfl

/-- Temperature transition-threshold scale `min(ν^(9/4), μ^(9/4))`. -/
noncomputable def thetaThreshold (ν μ : ℝ) : ℝ :=
  min (ν ^ (9 / 4 : ℝ)) (μ ^ (9 / 4 : ℝ))

theorem thetaThreshold_def (ν μ : ℝ) :
    thetaThreshold ν μ = min (ν ^ (9 / 4 : ℝ)) (μ ^ (9 / 4 : ℝ)) := by rfl

/-- The three vertical domains studied in the paper: whole line `ℝ`, half-line `[0, ∞)`, and
finite channel `[-1, 1]`. -/
inductive VerticalDomain : Type
  /-- Unbounded vertical line `D = ℝ`. -/
  | wholeLine : VerticalDomain
  /-- Half-line `D = [0, ∞)`. -/
  | halfLine : VerticalDomain
  /-- Finite channel `D = [-1, 1]`. -/
  | channel : VerticalDomain
  deriving DecidableEq, Repr

namespace VerticalDomain

/-- Underlying subset `D ⊆ ℝ` of a vertical domain. -/
def domainSet : VerticalDomain → Set ℝ
  | .wholeLine => Set.univ
  | .halfLine => Set.Ici 0
  | .channel => Set.Icc (-1) 1

@[simp] theorem domainSet_wholeLine : wholeLine.domainSet = Set.univ := by rfl
@[simp] theorem domainSet_halfLine : halfLine.domainSet = Set.Ici 0 := by rfl
@[simp] theorem domainSet_channel : channel.domainSet = Set.Icc (-1) 1 := by rfl

/-- Boundary subset `∂D ⊆ ℝ` of a vertical domain (`∅`, `{0}`, or `{-1, 1}`). -/
def boundarySet : VerticalDomain → Set ℝ
  | .wholeLine => ∅
  | .halfLine => {0}
  | .channel => {-1, 1}

@[simp] theorem boundarySet_wholeLine : wholeLine.boundarySet = ∅ := by rfl
@[simp] theorem boundarySet_halfLine : halfLine.boundarySet = {0} := by rfl
@[simp] theorem boundarySet_channel : channel.boundarySet = {-1, 1} := by rfl

theorem boundarySet_subset_domainSet (D : VerticalDomain) : D.boundarySet ⊆ D.domainSet := by
  cases D with
  | wholeLine => simp
  | halfLine =>
    intro y hy
    simp only [boundarySet_halfLine, mem_singleton_iff] at hy
    simp [hy]
  | channel =>
    intro y hy
    simp only [boundarySet_channel, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl <;> norm_num [domainSet_channel]

/-- Open interior `(−∞, ∞)`, `(0, ∞)`, or `(−1, 1)` of a vertical domain. -/
def interiorSet : VerticalDomain → Set ℝ
  | .wholeLine => Set.univ
  | .halfLine => Set.Ioi 0
  | .channel => Set.Ioo (-1) 1

@[simp] theorem interiorSet_wholeLine : wholeLine.interiorSet = Set.univ := by rfl
@[simp] theorem interiorSet_halfLine : halfLine.interiorSet = Set.Ioi 0 := by rfl
@[simp] theorem interiorSet_channel : channel.interiorSet = Set.Ioo (-1) 1 := by rfl

/-- Restricted Lebesgue measure on `D`. -/
noncomputable def measure (D : VerticalDomain) : Measure ℝ :=
  volume.restrict D.domainSet

theorem measure_def (D : VerticalDomain) : D.measure = volume.restrict D.domainSet := by rfl

/-- Predicate selecting the two unbounded vertical domains `ℝ` and `[0, ∞)`. -/
def IsUnbounded : VerticalDomain → Prop
  | .wholeLine => True
  | .halfLine => True
  | .channel => False

@[simp] theorem isUnbounded_wholeLine : wholeLine.IsUnbounded := trivial
@[simp] theorem isUnbounded_halfLine : halfLine.IsUnbounded := trivial
@[simp] theorem not_isUnbounded_channel : ¬ channel.IsUnbounded := id

theorem measurableSet_domainSet (D : VerticalDomain) : MeasurableSet D.domainSet := by
  cases D with
  | wholeLine => exact MeasurableSet.univ
  | halfLine => exact measurableSet_Ici
  | channel => exact measurableSet_Icc

/-- Squared boundary norm `[y ‖g(y)‖²]_{∂D}` arising in integration by parts on `D`: zero on
`wholeLine` and `halfLine` (since `y = 0` at `∂[0, ∞)`), and `‖g 1‖² + ‖g (-1)‖²` on `channel`. -/
noncomputable def channelBdrySq {F : Type*} [NormedAddCommGroup F] :
    VerticalDomain → (ℝ → F) → ℝ
  | .wholeLine, _ => 0
  | .halfLine, _ => 0
  | .channel, g => ‖g 1‖ ^ 2 + ‖g (-1)‖ ^ 2

@[simp]
theorem channelBdrySq_wholeLine {F : Type*} [NormedAddCommGroup F] (g : ℝ → F) :
    wholeLine.channelBdrySq g = 0 := by rfl

@[simp]
theorem channelBdrySq_halfLine {F : Type*} [NormedAddCommGroup F] (g : ℝ → F) :
    halfLine.channelBdrySq g = 0 := by rfl

@[simp]
theorem channelBdrySq_channel {F : Type*} [NormedAddCommGroup F] (g : ℝ → F) :
    channel.channelBdrySq g = ‖g 1‖ ^ 2 + ‖g (-1)‖ ^ 2 := by rfl

theorem channelBdrySq_nonneg {F : Type*} [NormedAddCommGroup F] (D : VerticalDomain)
    (g : ℝ → F) : 0 ≤ D.channelBdrySq g := by
  cases D
  · exact le_rfl
  · exact le_rfl
  · rw [channelBdrySq_channel]
    positivity

theorem channelBdrySq_eq_zero_of_isUnbounded {F : Type*} [NormedAddCommGroup F]
    {D : VerticalDomain} (hD : D.IsUnbounded) (g : ℝ → F) : D.channelBdrySq g = 0 := by
  cases D with
  | wholeLine => rfl
  | halfLine => rfl
  | channel => exact False.elim hD

end VerticalDomain

/-! ### Vertical `L²(D)` and `L^∞(D)` Functional Calculus -/

/-- Complex `L²(D)` inner product `⟨f, g⟩ = ∫_D f(y) conj(g(y)) dy`, linear in `f` and
conjugate-linear in `g`. -/
noncomputable def yInner (D : VerticalDomain) (f g : ℝ → ℂ) : ℂ :=
  ∫ y, f y * starRingEnd ℂ (g y) ∂D.measure

theorem yInner_def (D : VerticalDomain) (f g : ℝ → ℂ) :
    yInner D f g = ∫ y, f y * starRingEnd ℂ (g y) ∂D.measure := by rfl

/-- Real part `ℜ⟨f, g⟩` of the `L²(D)` inner product. -/
noncomputable def yInnerRe (D : VerticalDomain) (f g : ℝ → ℂ) : ℝ :=
  (yInner D f g).re

@[simp]
theorem yInnerRe_apply (D : VerticalDomain) (f g : ℝ → ℂ) :
    yInnerRe D f g = (yInner D f g).re := by rfl

/-- Squared `L²(D)` norm `∫_D ‖f(y)‖² dy` for `F`-valued profiles on `D`. -/
noncomputable def yNormSq {F : Type*} [NormedAddCommGroup F] (D : VerticalDomain)
    (f : ℝ → F) : ℝ :=
  ∫ y, ‖f y‖ ^ 2 ∂D.measure

theorem yNormSq_def {F : Type*} [NormedAddCommGroup F] (D : VerticalDomain) (f : ℝ → F) :
    yNormSq D f = ∫ y, ‖f y‖ ^ 2 ∂D.measure := by rfl

/-- `L²(D)` norm `√(∫_D ‖f(y)‖² dy)` on `D`. -/
noncomputable def yNorm {F : Type*} [NormedAddCommGroup F] (D : VerticalDomain)
    (f : ℝ → F) : ℝ :=
  Real.sqrt (yNormSq D f)

theorem yNorm_def {F : Type*} [NormedAddCommGroup F] (D : VerticalDomain) (f : ℝ → F) :
    yNorm D f = Real.sqrt (yNormSq D f) := by rfl

theorem yNormSq_nonneg {F : Type*} [NormedAddCommGroup F] (D : VerticalDomain) (f : ℝ → F) :
    0 ≤ yNormSq D f :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem yNorm_nonneg {F : Type*} [NormedAddCommGroup F] (D : VerticalDomain) (f : ℝ → F) :
    0 ≤ yNorm D f :=
  Real.sqrt_nonneg _

@[simp]
theorem sq_yNorm {F : Type*} [NormedAddCommGroup F] (D : VerticalDomain) (f : ℝ → F) :
    yNorm D f ^ 2 = yNormSq D f :=
  Real.sq_sqrt (yNormSq_nonneg D f)

/-- Essential supremum norm `‖f‖_{L^∞(D)} = (eLpNorm f ∞ D.measure).toReal` on `D`. -/
noncomputable def ySupNorm {F : Type*} [NormedAddCommGroup F] (D : VerticalDomain)
    (f : ℝ → F) : ℝ :=
  (eLpNorm f (⊤ : ENNReal) D.measure).toReal

theorem ySupNorm_def {F : Type*} [NormedAddCommGroup F] (D : VerticalDomain) (f : ℝ → F) :
    ySupNorm D f = (eLpNorm f (⊤ : ENNReal) D.measure).toReal := by rfl

theorem ySupNorm_nonneg {F : Type*} [NormedAddCommGroup F] (D : VerticalDomain) (f : ℝ → F) :
    0 ≤ ySupNorm D f :=
  ENNReal.toReal_nonneg

/-! ### Differential Operators on `𝕋 × ℝ` -/

/-- Horizontal derivative `∂_x g(x)` on `Torus2Pi = AddCircle (2 * Real.pi)` defined via
translation along the canonical quotient map `ℝ → Torus2Pi`. -/
noncomputable def dxFun {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Torus2Pi → F) (x : Torus2Pi) : F :=
  deriv (fun s : ℝ ↦ g (x + (s : Torus2Pi))) 0

theorem dxFun_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Torus2Pi → F) (x : Torus2Pi) :
    dxFun g x = deriv (fun s : ℝ ↦ g (x + (s : Torus2Pi))) 0 := by rfl

/-- Second horizontal derivative `∂_{xx} g(x)` on `Torus2Pi`. -/
noncomputable def dxxFun {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Torus2Pi → F) (x : Torus2Pi) : F :=
  dxFun (dxFun g) x

theorem dxxFun_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Torus2Pi → F) (x : Torus2Pi) :
    dxxFun g x = dxFun (dxFun g) x := by rfl

/-- Vertical derivative `∂_y h(y)` on `ℝ`. -/
noncomputable def dyFun {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : ℝ → F) (y : ℝ) : F :=
  deriv h y

@[simp]
theorem dyFun_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : ℝ → F) (y : ℝ) : dyFun h y = deriv h y := by rfl

/-- Second vertical derivative `∂_{yy} h(y)` on `ℝ`. -/
noncomputable def dyyFun {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : ℝ → F) (y : ℝ) : F :=
  deriv (deriv h) y

@[simp]
theorem dyyFun_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : ℝ → F) (y : ℝ) : dyyFun h y = deriv (deriv h) y := by rfl

/-- Planar Laplacian `Δf(x, y) = ∂_{xx} f(x, y) + ∂_{yy} f(x, y)` on `Torus2Pi × ℝ`. -/
noncomputable def lap2D (f : Torus2Pi → ℝ → ℝ) (x : Torus2Pi) (y : ℝ) : ℝ :=
  dxxFun (fun x' ↦ f x' y) x + dyyFun (fun y' ↦ f x y') y

theorem lap2D_apply (f : Torus2Pi → ℝ → ℝ) (x : Torus2Pi) (y : ℝ) :
    lap2D f x y = dxxFun (fun x' ↦ f x' y) x + dyyFun (fun y' ↦ f x y') y := by rfl

/-- Perpendicular gradient `∇^⊥ φ(x, y) = (-∂_y φ(x, y), ∂_x φ(x, y))`. -/
noncomputable def gradPerp (φ : Torus2Pi → ℝ → ℝ) (x : Torus2Pi) (y : ℝ) : ℝ × ℝ :=
  (-dyFun (fun y' ↦ φ x y') y, dxFun (fun x' ↦ φ x' y) x)

theorem gradPerp_apply (φ : Torus2Pi → ℝ → ℝ) (x : Torus2Pi) (y : ℝ) :
    gradPerp φ x y = (-dyFun (fun y' ↦ φ x y') y, dxFun (fun x' ↦ φ x' y) x) := by rfl

/-- Planar divergence `div v(x, y) = ∂_x v¹(x, y) + ∂_y v²(x, y)`. -/
noncomputable def div2D (v : Torus2Pi → ℝ → ℝ × ℝ) (x : Torus2Pi) (y : ℝ) : ℝ :=
  dxFun (fun x' ↦ (v x' y).1) x + dyFun (fun y' ↦ (v x y').2) y

theorem div2D_apply (v : Torus2Pi → ℝ → ℝ × ℝ) (x : Torus2Pi) (y : ℝ) :
    div2D v x y = dxFun (fun x' ↦ (v x' y).1) x + dyFun (fun y' ↦ (v x y').2) y := by rfl

/-- Scalar vorticity `∇^⊥ · v(x, y) = -∂_y v¹(x, y) + ∂_x v²(x, y)`. -/
noncomputable def curl2D (v : Torus2Pi → ℝ → ℝ × ℝ) (x : Torus2Pi) (y : ℝ) : ℝ :=
  -dyFun (fun y' ↦ (v x y').1) y + dxFun (fun x' ↦ (v x' y).2) x

theorem curl2D_apply (v : Torus2Pi → ℝ → ℝ × ℝ) (x : Torus2Pi) (y : ℝ) :
    curl2D v x y = -dyFun (fun y' ↦ (v x y').1) y + dxFun (fun x' ↦ (v x' y).2) x := by rfl

/-- Scalar advection `(v · ∇f)(x, y) = v¹(x, y) ∂_x f(x, y) + v²(x, y) ∂_y f(x, y)`. -/
noncomputable def advect2D (v : Torus2Pi → ℝ → ℝ × ℝ) (f : Torus2Pi → ℝ → ℝ)
    (x : Torus2Pi) (y : ℝ) : ℝ :=
  (v x y).1 * dxFun (fun x' ↦ f x' y) x + (v x y).2 * dyFun (fun y' ↦ f x y') y

theorem advect2D_apply (v : Torus2Pi → ℝ → ℝ × ℝ) (f : Torus2Pi → ℝ → ℝ)
    (x : Torus2Pi) (y : ℝ) :
    advect2D v f x y =
      (v x y).1 * dxFun (fun x' ↦ f x' y) x + (v x y).2 * dyFun (fun y' ↦ f x y') y := by rfl

/-! ### Full 2D NSB System `(1.1)`, Vorticity-Stream System `(1.2)`, and Poiseuille Steady State -/

/-- Classical solution predicate for the full 2D Navier-Stokes Boussinesq system on `ℝ × D`
(lifted horizontally to `2π`-periodic coordinates `x ∈ ℝ` so the linear pressure term `2νx` of the
Poiseuille steady state is globally represented without quotient discontinuity, with `g = 1`). -/
structure IsFullNSBSolution (D : VerticalDomain) (ν μ a : ℝ)
    (v : ℝ → ℝ → ℝ → ℝ × ℝ) (p ϑ : ℝ → ℝ → ℝ → ℝ) : Prop where
  /-- Horizontal `2π`-periodicity of velocity and temperature. -/
  periodic_v : ∀ t x y, v t (x + 2 * Real.pi) y = v t x y
  periodic_ϑ : ∀ t x y, ϑ t (x + 2 * Real.pi) y = ϑ t x y
  /-- Horizontal `2π`-periodicity of the pressure gradient `∇Π`. -/
  periodic_gradP_x : ∀ t x y,
    deriv (fun x' ↦ p t x' y) (x + 2 * Real.pi) = deriv (fun x' ↦ p t x' y) x
  periodic_gradP_y : ∀ t x y,
    deriv (fun y' ↦ p t x y') (y) = deriv (fun y' ↦ p t (x + 2 * Real.pi) y') y
  /-- First momentum equation `∂_t v¹ + v · ∇v¹ + ∂_x Π - ν Δv¹ = 0` on `t ≥ 0, y ∈ D`. -/
  mom1_eq : ∀ t ≥ 0, ∀ x : ℝ, ∀ y ∈ D.domainSet,
    deriv (fun s ↦ (v s x y).1) t +
      ((v t x y).1 * deriv (fun x' ↦ (v t x' y).1) x +
        (v t x y).2 * deriv (fun y' ↦ (v t x y').1) y) +
      deriv (fun x' ↦ p t x' y) x -
      ν * (deriv (deriv fun x' ↦ (v t x' y).1) x +
        deriv (deriv fun y' ↦ (v t x y').1) y) = 0
  /-- Second momentum equation `∂_t v² + v · ∇v² + ∂_y Π - ν Δv² = ϑ` on `t ≥ 0, y ∈ D`. -/
  mom2_eq : ∀ t ≥ 0, ∀ x : ℝ, ∀ y ∈ D.domainSet,
    deriv (fun s ↦ (v s x y).2) t +
      ((v t x y).1 * deriv (fun x' ↦ (v t x' y).2) x +
        (v t x y).2 * deriv (fun y' ↦ (v t x y').2) y) +
      deriv (fun y' ↦ p t x y') y -
      ν * (deriv (deriv fun x' ↦ (v t x' y).2) x +
        deriv (deriv fun y' ↦ (v t x y').2) y) = ϑ t x y
  /-- Temperature advection-diffusion equation `∂_t ϑ + v · ∇ϑ - μ Δϑ = 0` on `t ≥ 0, y ∈ D`. -/
  temp_eq : ∀ t ≥ 0, ∀ x : ℝ, ∀ y ∈ D.domainSet,
    deriv (fun s ↦ ϑ s x y) t +
      ((v t x y).1 * deriv (fun x' ↦ ϑ t x' y) x +
        (v t x y).2 * deriv (fun y' ↦ ϑ t x y') y) -
      μ * (deriv (deriv fun x' ↦ ϑ t x' y) x +
        deriv (deriv fun y' ↦ ϑ t x y') y) = 0
  /-- Incompressibility `div v = 0` on `t ≥ 0, y ∈ D`. -/
  div_eq_zero : ∀ t ≥ 0, ∀ x : ℝ, ∀ y ∈ D.domainSet,
    deriv (fun x' ↦ (v t x' y).1) x + deriv (fun y' ↦ (v t x y').2) y = 0
  /-- Navier-slip and isothermal boundary conditions on `y ∈ ∂D`. -/
  bdry_dy_v1 : ∀ t ≥ 0, ∀ x : ℝ, ∀ y ∈ D.boundarySet,
    deriv (fun y' ↦ (v t x y').1) y = 2 * y
  bdry_v2 : ∀ t ≥ 0, ∀ x : ℝ, ∀ y ∈ D.boundarySet, (v t x y).2 = 0
  bdry_ϑ : ∀ t ≥ 0, ∀ x : ℝ, ∀ y ∈ D.boundarySet, ϑ t x y = a

/-- Poiseuille steady-state velocity field `v_s(x, y) = (y², 0)`. -/
def poiseuilleVelocity (_x y : ℝ) : ℝ × ℝ :=
  (y ^ 2, 0)

@[simp]
theorem poiseuilleVelocity_apply (x y : ℝ) : poiseuilleVelocity x y = (y ^ 2, 0) := by rfl

/-- Poiseuille steady-state pressure `Π_s(x, y) = 2νx + ay + b`. -/
def poiseuillePressure (ν a b x y : ℝ) : ℝ :=
  2 * ν * x + a * y + b

@[simp]
theorem poiseuillePressure_apply (ν a b x y : ℝ) :
    poiseuillePressure ν a b x y = 2 * ν * x + a * y + b := by rfl

/-- Poiseuille steady-state constant temperature `ϑ_s(x, y) = a`. -/
def poiseuilleTemperature (a _x _y : ℝ) : ℝ :=
  a

@[simp]
theorem poiseuilleTemperature_apply (a x y : ℝ) : poiseuilleTemperature a x y = a := by rfl

/-- Poiseuille steady-state stream function `Φ_s(y) = -y³ / 3` (`∇^⊥ Φ_s = (y², 0)`). -/
noncomputable def poiseuilleStream (y : ℝ) : ℝ :=
  -(y ^ 3 / 3)

@[simp]
theorem poiseuilleStream_apply (y : ℝ) : poiseuilleStream y = -(y ^ 3 / 3) := by rfl

/-- Poiseuille steady-state vorticity `Ω_s(y) = -2y`. -/
def poiseuilleVorticity (y : ℝ) : ℝ :=
  -2 * y

@[simp]
theorem poiseuilleVorticity_apply (y : ℝ) : poiseuilleVorticity y = -2 * y := by rfl

/-- Exact verification that `(v_s, Π_s, ϑ_s) = ((y², 0), 2νx + ay + b, a)` solves the full 2D
Navier-Stokes Boussinesq system on all three vertical domains `D` and all `ν, μ, a, b`. -/
theorem isFullNSBSolution_poiseuille (D : VerticalDomain) (ν μ a b : ℝ) :
    IsFullNSBSolution D ν μ a
      (fun _ x y ↦ poiseuilleVelocity x y)
      (fun _ x y ↦ poiseuillePressure ν a b x y)
      (fun _ x y ↦ poiseuilleTemperature a x y) where
  periodic_v _ _ _ := by rfl
  periodic_ϑ _ _ _ := rfl
  periodic_gradP_x _ x y := by
    have h : (fun x' : ℝ ↦ 2 * ν * x' + a * y + b) = fun x' ↦ (2 * ν) * x' + (a * y + b) := by
      ext x'; ring
    simp [poiseuillePressure, h]
  periodic_gradP_y _ x y := by
    have h1 : (fun y' : ℝ ↦ 2 * ν * x + a * y' + b) = fun y' ↦ a * y' + (2 * ν * x + b) := by
      ext y'; ring
    have h2 : (fun y' : ℝ ↦ 2 * ν * (x + 2 * Real.pi) + a * y' + b) =
        fun y' ↦ a * y' + (2 * ν * (x + 2 * Real.pi) + b) := by
      ext y'; ring
    simp [poiseuillePressure, h1, h2]
  mom1_eq _ _ x y _ := by
    have hp : deriv (fun x' : ℝ ↦ poiseuillePressure ν a b x' y) x = 2 * ν := by
      have hfn : (fun x' : ℝ ↦ poiseuillePressure ν a b x' y) =
          fun x' : ℝ ↦ (2 * ν) * id x' + (a * y + b) := by
        ext x'; simp [poiseuillePressure]; ring
      rw [hfn, ((hasDerivAt_id x).const_mul (2 * ν) |>.add_const (a * y + b)).deriv, mul_one]
    have hy2 : deriv (deriv fun y' : ℝ ↦ y' ^ 2) y = 2 := by
      have h1 : (deriv fun y' : ℝ ↦ y' ^ 2) = fun y' : ℝ ↦ 2 * id y' := by
        ext y'; simp
      rw [h1, ((hasDerivAt_id y).const_mul (2 : ℝ)).deriv, mul_one]
    simp only [poiseuilleVelocity, deriv_const, deriv_const']
    rw [hp, hy2]
    ring
  mom2_eq _ _ x y _ := by
    have hp : deriv (fun y' : ℝ ↦ poiseuillePressure ν a b x y') y = a := by
      have hfn : (fun y' : ℝ ↦ poiseuillePressure ν a b x y') =
          fun y' : ℝ ↦ a * id y' + (2 * ν * x + b) := by
        ext y'; simp [poiseuillePressure]; ring
      rw [hfn, ((hasDerivAt_id y).const_mul a |>.add_const (2 * ν * x + b)).deriv, mul_one]
    simp only [poiseuilleVelocity, poiseuilleTemperature, deriv_const, deriv_const']
    rw [hp]
    ring
  temp_eq _ _ _ _ _ := by
    simp [poiseuilleVelocity, poiseuilleTemperature]
  div_eq_zero _ _ _ _ _ := by
    simp [poiseuilleVelocity]
  bdry_dy_v1 _ _ _ y _ := by
    simp [poiseuilleVelocity]
  bdry_v2 _ _ _ _ _ := rfl
  bdry_ϑ _ _ _ _ _ := rfl

/-- Vorticity-stream formulation of the 2D Navier-Stokes Boussinesq equations on
`Torus2Pi × D`. -/
structure IsVorticityStreamNSBSolution (D : VerticalDomain) (ν μ a : ℝ)
    (v : ℝ → Torus2Pi → ℝ → ℝ × ℝ) (Ω Φ ϑ : ℝ → Torus2Pi → ℝ → ℝ) : Prop where
  /-- Vorticity transport-diffusion equation `∂_t Ω + v · ∇Ω - ν ΔΩ = ∂_x ϑ` on `t ≥ 0, y ∈ D`. -/
  vort_eq : ∀ t ≥ 0, ∀ x : Torus2Pi, ∀ y ∈ D.domainSet,
    deriv (fun s ↦ Ω s x y) t + advect2D (v t) (Ω t) x y - ν * lap2D (Ω t) x y =
      dxFun (fun x' ↦ ϑ t x' y) x
  /-- Temperature equation `∂_t ϑ + v · ∇ϑ - μ Δϑ = 0` on `t ≥ 0, y ∈ D`. -/
  temp_eq : ∀ t ≥ 0, ∀ x : Torus2Pi, ∀ y ∈ D.domainSet,
    deriv (fun s ↦ ϑ s x y) t + advect2D (v t) (ϑ t) x y - μ * lap2D (ϑ t) x y = 0
  /-- Biot-Savart velocity relation `v = ∇^⊥ Φ`. -/
  vel_eq : ∀ t ≥ 0, ∀ x : Torus2Pi, ∀ y ∈ D.domainSet, v t x y = gradPerp (Φ t) x y
  /-- Stream-function Poisson equation `ΔΦ = Ω`. -/
  stream_eq : ∀ t ≥ 0, ∀ x : Torus2Pi, ∀ y ∈ D.domainSet, lap2D (Φ t) x y = Ω t x y
  /-- Boundary conditions `Ω = -2y` and `ϑ = a` on `∂D`. -/
  bdry_Ω : ∀ t ≥ 0, ∀ x : Torus2Pi, ∀ y ∈ D.boundarySet, Ω t x y = -2 * y
  bdry_ϑ : ∀ t ≥ 0, ∀ x : Torus2Pi, ∀ y ∈ D.boundarySet, ϑ t x y = a

/-- Exact verification that the Poiseuille steady state `(v_s, Ω_s, Φ_s, ϑ_s)` solves the
vorticity-stream 2D Navier-Stokes Boussinesq system `(1.2)` on all three vertical domains `D`. -/
theorem isVorticityStreamNSBSolution_poiseuille (D : VerticalDomain) (ν μ a : ℝ) :
    IsVorticityStreamNSBSolution D ν μ a
      (fun _ _ y ↦ poiseuilleVelocity 0 y)
      (fun _ _ y ↦ poiseuilleVorticity y)
      (fun _ _ y ↦ poiseuilleStream y)
      (fun _ _ y ↦ poiseuilleTemperature a 0 y) where
  vort_eq _ _ _ y _ := by
    have h1 : dyyFun poiseuilleVorticity y = 0 := by
      have hd : deriv poiseuilleVorticity = fun _ ↦ (-2 : ℝ) := by
        ext z
        have hfn : poiseuilleVorticity = fun w : ℝ ↦ (-2 : ℝ) * id w := by
          ext w; simp [poiseuilleVorticity]
        rw [hfn, ((hasDerivAt_id z).const_mul (-2 : ℝ)).deriv, mul_one]
      simp [dyyFun, hd]
    rw [advect2D_apply, lap2D_apply, h1]
    simp [dxxFun_apply, dxFun_apply, dyFun_apply, poiseuilleVelocity, poiseuilleTemperature]
  temp_eq _ _ _ _ _ := by
    simp [advect2D_apply, lap2D_apply, dxxFun_apply, dxFun_apply, dyFun_apply,
      poiseuilleVelocity, poiseuilleTemperature]
  vel_eq _ _ _ y _ := by
    have hstream : deriv poiseuilleStream y = -(y ^ 2) := by
      have hfn : poiseuilleStream = fun w : ℝ ↦ (-1 / 3 : ℝ) * w ^ 3 := by
        ext w; simp [poiseuilleStream]; ring
      rw [hfn, ((hasDerivAt_pow 3 y).const_mul (-1 / 3 : ℝ)).deriv]
      ring
    ext
    · rw [poiseuilleVelocity_apply, gradPerp_apply, dyFun_apply, hstream, neg_neg]
    · simp [poiseuilleVelocity, gradPerp_apply, dxFun_apply]
  stream_eq _ _ _ y _ := by
    have h1 : deriv poiseuilleStream = fun z : ℝ ↦ -(z ^ 2) := by
      ext z
      have hfn : poiseuilleStream = fun w : ℝ ↦ (-1 / 3 : ℝ) * w ^ 3 := by
        ext w; simp [poiseuilleStream]; ring
      rw [hfn, ((hasDerivAt_pow 3 z).const_mul (-1 / 3 : ℝ)).deriv]
      ring
    have h2 : deriv (fun z : ℝ ↦ -(z ^ 2)) y = -2 * y := by
      have hfn2 : (fun z : ℝ ↦ -(z ^ 2)) = fun z : ℝ ↦ (-1 : ℝ) * z ^ 2 := by
        ext z; ring
      rw [hfn2, ((hasDerivAt_pow 2 y).const_mul (-1 : ℝ)).deriv]
      ring
    rw [lap2D_apply, dyyFun_apply, h1, h2]
    simp [dxxFun_apply, dxFun_apply, poiseuilleVorticity]
  bdry_Ω _ _ _ _ _ := rfl
  bdry_ϑ _ _ _ _ _ := rfl

/-! ### Horizontal Fourier Modes on `𝕋` -/

/-- Complex `k`-th horizontal Fourier mode
`f_k(y) = (1 / 2π) ∫_𝕋 e^{-ikx} f(x, y) dx = fourierCoeff (fun x ↦ (f x y : ℂ)) k`. -/
noncomputable def xMode (f : Torus2Pi → ℝ → ℝ) (k : ℤ) (y : ℝ) : ℂ :=
  fourierCoeff (fun x : Torus2Pi ↦ (f x y : ℂ)) k

theorem xMode_def (f : Torus2Pi → ℝ → ℝ) (k : ℤ) (y : ℝ) :
    xMode f k y = fourierCoeff (fun x : Torus2Pi ↦ (f x y : ℂ)) k := by rfl

/-- Real zero horizontal Fourier mode `f_0(y) = ∫_𝕋 f(x, y) dμ_{Haar}(x)`. -/
noncomputable def zeroModeReal (f : Torus2Pi → ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x : Torus2Pi, f x y ∂AddCircle.haarAddCircle

theorem zeroModeReal_def (f : Torus2Pi → ℝ → ℝ) (y : ℝ) :
    zeroModeReal f y = ∫ x : Torus2Pi, f x y ∂AddCircle.haarAddCircle := by rfl

@[simp]
theorem xMode_zero_eq_zeroModeReal (f : Torus2Pi → ℝ → ℝ) (y : ℝ) :
    xMode f 0 y = (zeroModeReal f y : ℂ) := by
  rw [xMode_def, fourierCoeff, neg_zero, zeroModeReal_def, ← integral_complex_ofReal]
  congr 1
  ext x
  simp

theorem xMode_eq_zero_of_forall_zero {f : Torus2Pi → ℝ → ℝ} {y : ℝ}
    (hf : ∀ x : Torus2Pi, f x y = 0) (k : ℤ) :
    xMode f k y = 0 := by
  have hfn : (fun x : Torus2Pi ↦ (f x y : ℂ)) = fun _ ↦ 0 := by
    ext x; simp [hf x]
  rw [xMode_def, hfn, fourierCoeff_const]
  simp

theorem zeroModeReal_eq_zero_of_forall_zero {f : Torus2Pi → ℝ → ℝ} {y : ℝ}
    (hf : ∀ x : Torus2Pi, f x y = 0) :
    zeroModeReal f y = 0 := by
  simp [zeroModeReal_def, hf]

theorem xMode_neg (f : Torus2Pi → ℝ → ℝ) (k : ℤ) (y : ℝ) :
    xMode f (-k) y = starRingEnd ℂ (xMode f k y) := by
  rw [xMode_def, xMode_def, fourierCoeff, fourierCoeff, neg_neg]
  change (∫ x : Torus2Pi, fourier k x • (f x y : ℂ) ∂AddCircle.haarAddCircle) =
    Complex.conjCLE (∫ x : Torus2Pi, fourier (-k) x • (f x y : ℂ) ∂AddCircle.haarAddCircle)
  rw [← Complex.conjCLE.integral_comp_comm]
  congr 1
  ext x
  change (fourier k x : ℂ) * (f x y : ℂ) =
    starRingEnd ℂ ((fourier (-k) x : ℂ) * (f x y : ℂ))
  rw [map_mul, Complex.conj_ofReal, fourier_neg, Complex.conj_conj]

theorem dyFun_xMode_neg (f : Torus2Pi → ℝ → ℝ) (k : ℤ) (y : ℝ) :
    dyFun (xMode f (-k)) y = starRingEnd ℂ (dyFun (xMode f k) y) := by
  have hfn : xMode f (-k) = fun z ↦ Complex.conjCLE (xMode f k z) := by
    ext z; exact xMode_neg f k z
  rw [dyFun_apply, dyFun_apply, hfn]
  by_cases hd : DifferentiableAt ℝ (xMode f k) y
  · exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y hd.hasDerivAt).deriv
  · have hd' : ¬ DifferentiableAt ℝ (fun z ↦ Complex.conjCLE (xMode f k z)) y := by
      intro hc
      apply hd
      have hsymm :=
        Complex.conjCLE.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y hc.hasDerivAt
      have heq : (⇑Complex.conjCLE.symm ∘ fun z ↦ Complex.conjCLE (xMode f k z)) = xMode f k := by
        ext z; exact Complex.conjCLE.symm_apply_apply (xMode f k z)
      exact heq ▸ hsymm.differentiableAt
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd', map_zero]

/-- Nonzero horizontal projection `f_≠(x, y) = f(x, y) - f_0(y)`. -/
noncomputable def nonzeroPart (f : Torus2Pi → ℝ → ℝ) (x : Torus2Pi) (y : ℝ) : ℝ :=
  f x y - zeroModeReal f y

@[simp]
theorem nonzeroPart_apply (f : Torus2Pi → ℝ → ℝ) (x : Torus2Pi) (y : ℝ) :
    nonzeroPart f x y = f x y - zeroModeReal f y := by rfl

/-- Squared `L²(D)` norm of the `k`-mode gradient `‖∇_k g‖² = ‖∂_y g‖² + |k|² ‖g‖²`. -/
noncomputable def modeGradSq (D : VerticalDomain) (k : ℤ) (g : ℝ → ℂ) : ℝ :=
  yNormSq D (dyFun g) + (k : ℝ) ^ 2 * yNormSq D g

theorem modeGradSq_def (D : VerticalDomain) (k : ℤ) (g : ℝ → ℂ) :
    modeGradSq D k g = yNormSq D (dyFun g) + (k : ℝ) ^ 2 * yNormSq D g := by rfl

theorem modeGradSq_nonneg (D : VerticalDomain) (k : ℤ) (g : ℝ → ℂ) :
    0 ≤ modeGradSq D k g := by
  unfold modeGradSq
  positivity [yNormSq_nonneg D (dyFun g), yNormSq_nonneg D g]

/-- Squared `L²(D)` norm of `y ∇_k g`: `‖y ∇_k g‖² = ‖y ∂_y g‖² + |k|² ‖y g‖²`. -/
noncomputable def weightedModeGradSq (D : VerticalDomain) (k : ℤ) (g : ℝ → ℂ) : ℝ :=
  yNormSq D (fun y ↦ (y : ℂ) * dyFun g y) + (k : ℝ) ^ 2 * yNormSq D (fun y ↦ (y : ℂ) * g y)

theorem weightedModeGradSq_def (D : VerticalDomain) (k : ℤ) (g : ℝ → ℂ) :
    weightedModeGradSq D k g =
      yNormSq D (fun y ↦ (y : ℂ) * dyFun g y) +
        (k : ℝ) ^ 2 * yNormSq D (fun y ↦ (y : ℂ) * g y) := by rfl

theorem weightedModeGradSq_nonneg (D : VerticalDomain) (k : ℤ) (g : ℝ → ℂ) :
    0 ≤ weightedModeGradSq D k g := by
  unfold weightedModeGradSq
  positivity [yNormSq_nonneg D fun y ↦ (y : ℂ) * dyFun g y,
    yNormSq_nonneg D fun y ↦ (y : ℂ) * g y]

/-- `k`-mode Laplacian `(Δ_k g)(y) = ∂_{yy} g(y) - k² g(y)`. -/
noncomputable def modeLap (k : ℤ) (g : ℝ → ℂ) (y : ℝ) : ℂ :=
  dyyFun g y - ((k : ℝ) ^ 2 : ℂ) * g y

@[simp]
theorem modeLap_apply (k : ℤ) (g : ℝ → ℂ) (y : ℝ) :
    modeLap k g y = dyyFun g y - ((k : ℝ) ^ 2 : ℂ) * g y := by rfl

/-- Single `(k, l)` Fourier convolution summand
`-∂_y φ_{k-l}(y) (il f_l(y)) + i(k-l) φ_{k-l}(y) ∂_y f_l(y)` of `(∇^⊥ φ · ∇f)_k`. -/
noncomputable def modeAdvectTerm (φk fk : ℤ → ℝ → ℂ) (k l : ℤ) (y : ℝ) : ℂ :=
  -dyFun (φk (k - l)) y * (Complex.I * (l : ℂ) * fk l y) +
    (Complex.I * ((k - l : ℤ) : ℂ) * φk (k - l) y) * dyFun (fk l) y

@[simp]
theorem modeAdvectTerm_apply (φk fk : ℤ → ℝ → ℂ) (k l : ℤ) (y : ℝ) :
    modeAdvectTerm φk fk k l y =
      -dyFun (φk (k - l)) y * (Complex.I * (l : ℂ) * fk l y) +
        (Complex.I * ((k - l : ℤ) : ℂ) * φk (k - l) y) * dyFun (fk l) y := by rfl

/-- Fourier convolution
`(u · ∇f)_k(y) = ∑'_{l : ℤ} (-∂_y φ_{k-l}(y) (il f_l(y)) + i(k-l) φ_{k-l}(y) ∂_y f_l(y))`
of the advection term `∇^⊥ φ · ∇f` at horizontal frequency `k ∈ ℤ`. -/
noncomputable def modeAdvect (φk fk : ℤ → ℝ → ℂ) (k : ℤ) (y : ℝ) : ℂ :=
  ∑' l : ℤ, modeAdvectTerm φk fk k l y

theorem modeAdvect_def (φk fk : ℤ → ℝ → ℂ) (k : ℤ) (y : ℝ) :
    modeAdvect φk fk k y = ∑' l : ℤ, modeAdvectTerm φk fk k l y := by rfl

/-! ### Frequency Partition `A₁ / A₂` (`\eqref{A1}`) -/

/-- Frequency region `A₁ = {(k, l) : k ≠ 0, l ≠ 0, k ≠ l, |k - l| ≤ |l| / 2}`. -/
def InFreqA1 (k l : ℤ) : Prop :=
  k ≠ 0 ∧ l ≠ 0 ∧ k ≠ l ∧ 2 * |k - l| ≤ |l|

@[simp]
theorem inFreqA1_iff (k l : ℤ) :
    InFreqA1 k l ↔ k ≠ 0 ∧ l ≠ 0 ∧ k ≠ l ∧ 2 * |k - l| ≤ |l| := Iff.rfl

/-- Frequency region `A₂ = {(k, l) : k ≠ 0, l ≠ 0, k ≠ l, |k - l| > |l| / 2}`. -/
def InFreqA2 (k l : ℤ) : Prop :=
  k ≠ 0 ∧ l ≠ 0 ∧ k ≠ l ∧ |l| < 2 * |k - l|

@[simp]
theorem inFreqA2_iff (k l : ℤ) :
    InFreqA2 k l ↔ k ≠ 0 ∧ l ≠ 0 ∧ k ≠ l ∧ |l| < 2 * |k - l| := Iff.rfl


end Papers.arxiv_2610_07598
