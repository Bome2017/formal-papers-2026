module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastien Andre-Sloan, Dibyakanti Kumar,
   Alejandro F Frangi, Anirbit Mukherjee, "Generalization Bounds for Physics-Informed Neural
   Networks for the Incompressible Navier-Stokes Equations", arXiv:2603.23072 (v1),
   https://arxiv.org/abs/2603.23072. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Basic
public import PaperLib.Probability.EmpiricalProcess.Symmetrization
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Mathematical Setup for PINN Generalization on Incompressible Navier–Stokes

Formalizes Section 2 (`\label{sec:NSmathsetup}`) of Andre-Sloan, Kumar, Frangi, and Mukherjee
(`arXiv:2603.23072v1`): the Huber loss, classical differential operators for the
$(d+1)$-dimensional incompressible Navier–Stokes system on Euclidean space-time, the depth-2
physics-informed neural network architecture predicting velocity and pressure, collocation
second-moment bounds, empirical and population PINN risks, and constrained weight classes.

## Main declarations

- `Papers.«arxiv-2603.23072».huberLoss`: Huber loss $\ell_{H,\delta}$ and its nonnegativity and
  $\delta$-Lipschitz regularity.
- `Papers.«arxiv-2603.23072».toSpaceTime`, `Papers.«arxiv-2603.23072».timeDerivVel`,
  `Papers.«arxiv-2603.23072».convectiveDeriv`, `Papers.«arxiv-2603.23072».pressureGrad`,
  `Papers.«arxiv-2603.23072».spatialLaplacianVel`, `Papers.«arxiv-2603.23072».spatialDiv`,
  `Papers.«arxiv-2603.23072».nsMomentumResidual`,
  `Papers.«arxiv-2603.23072».SolvesIncompressibleNavierStokes`: $(d+1)$-dimensional
  incompressible Navier–Stokes operators and classical PDE satisfaction predicate.
- `Papers.«arxiv-2603.23072».rowVec`, `Papers.«arxiv-2603.23072».hiddenAct`,
  `Papers.«arxiv-2603.23072».netVel`, `Papers.«arxiv-2603.23072».netPress`,
  `Papers.«arxiv-2603.23072».pinnNet`: depth-2 neural network architecture.
- `Papers.«arxiv-2603.23072».HasInteriorMomentBound`,
  `Papers.«arxiv-2603.23072».HasInitialMomentBound`,
  `Papers.«arxiv-2603.23072».residualLoss`, `Papers.«arxiv-2603.23072».initialLoss`,
  `Papers.«arxiv-2603.23072».pinnEmpiricalRisk`, `Papers.«arxiv-2603.23072».pinnPopulationRisk`,
  `Papers.«arxiv-2603.23072».pinnExpectedGeneralizationError`,
  `Papers.«arxiv-2603.23072».residualRademacherComplexity`,
  `Papers.«arxiv-2603.23072».initialRademacherComplexity`: collocation moment bounds, pointwise
  PINN losses, empirical/population risks, generalization error, and Rademacher complexities.
- `Papers.«arxiv-2603.23072».weightFun1`, `Papers.«arxiv-2603.23072».weightFun2`,
  `Papers.«arxiv-2603.23072».weightFun3`, `Papers.«arxiv-2603.23072».weightFun4`,
  `Papers.«arxiv-2603.23072».weightFun5`, `Papers.«arxiv-2603.23072».weightClass`,
  `Papers.«arxiv-2603.23072».coordWeightClass`, `Papers.«arxiv-2603.23072».rowSpace`:
  signed-sum and coordinatewise weight classes and row space $\mathrm{RS}(\mathcal{C})$.

## Source correspondence

- `Sections/MathBackground.tex` `\label{def:huber}`: `huberLoss`, `huberLoss_nonneg`,
  `abs_huberLoss_sub_le`, `lipschitzWith_huberLoss`.
- `Sections/MathBackground.tex` `\label{eq:dNS}`: `timeDerivVel`, `convectiveDeriv`,
  `pressureGrad`, `spatialLaplacianVel`, `spatialDiv`, `nsMomentumResidual`,
  `SolvesIncompressibleNavierStokes`.
- `Sections/MathBackground.tex` `\label{def:nn}`: `rowVec`, `hiddenAct`, `velRow`, `netVel`,
  `netPress`, `pinnNet`.
- `Sections/MathBackground.tex` `\label{def:collocation}`: `HasInteriorMomentBound`,
  `HasInitialMomentBound`.
- `Sections/MathBackground.tex` `\label{def:erisk}`, `\label{def:lossclass}`,
  `\label{eq:genpinn}`: `residualLoss`, `initialLoss`, `pinnEmpiricalRisk`,
  `pinnEmpiricalRisk_eq_sum_empiricalExpectation`, `pinnPopulationRisk`,
  `pinnExpectedGeneralizationError`, `residualRademacherComplexity`,
  `initialRademacherComplexity`.
- `Sections/MathBackground.tex` `\label{def:Wspace}`, `\label{eq:fbounds}`: `hadamard`,
  `timeWeightCol`, `spatialWeightCol`, `spatialWeightSum`, `velRowSum`, `weightFun1`,
  `weightFun2`, `weightFun3`, `weightFun4`, `weightFun5`, `weightClass`, `coordWeightFun1`,
  `coordWeightFun2`, `coordWeightFun3`, `coordWeightFun4`, `coordWeightClass`, `rowSpace`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2603_23072

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Gradient Laplacian NNReal RealInnerProductSpace

/-! ### 1. Huber Loss -/

/-- The Huber loss $\ell_{H,\delta}(x)$ (`\label{def:huber}`), quadratic on $|x| \le \delta$ and
linear with slope $\delta$ outside $[-\delta, \delta]$. -/
def huberLoss (δ x : ℝ) : ℝ :=
  if |x| ≤ δ then (1 / 2 : ℝ) * x ^ 2 else δ * (|x| - (1 / 2 : ℝ) * δ)

lemma huberLoss_def (δ x : ℝ) :
    huberLoss δ x =
      if |x| ≤ δ then (1 / 2 : ℝ) * x ^ 2 else δ * (|x| - (1 / 2 : ℝ) * δ) := rfl

/-- On $|x| \le \delta$, `huberLoss δ x` equals $\frac{1}{2} x^2$. -/
theorem huberLoss_of_abs_le {δ x : ℝ} (hx : |x| ≤ δ) :
    huberLoss δ x = (1 / 2 : ℝ) * x ^ 2 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- On $\delta < |x|$, `huberLoss δ x` equals $\delta (|x| - \frac{1}{2} \delta)$. -/
theorem huberLoss_of_lt_abs {δ x : ℝ} (hx : δ < |x|) :
    huberLoss δ x = δ * (|x| - (1 / 2 : ℝ) * δ) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)

/-- For $\delta \ge 0$, the Huber loss vanishes at $0$. -/
theorem huberLoss_zero {δ : ℝ} (hδ : 0 ≤ δ) : huberLoss δ 0 = 0 := by
  rw [huberLoss_of_abs_le (by simpa using hδ)]; ring

/-- At threshold $\delta = 0$, the Huber loss is identically $0$. -/
@[simp] theorem huberLoss_zero_left (x : ℝ) : huberLoss 0 x = 0 := by
  rw [huberLoss_def]
  split_ifs with h
  · have hx : x = 0 := abs_nonpos_iff.mp h
    simp [hx]
  · ring

/-- Evenness of the Huber loss: $\ell_{H,\delta}(-x) = \ell_{H,\delta}(x)$. -/
@[simp] theorem huberLoss_neg (δ x : ℝ) : huberLoss δ (-x) = huberLoss δ x := by
  simp [huberLoss_def]

/-- Dependence of the Huber loss solely on $|x|$. -/
@[simp] theorem huberLoss_abs (δ x : ℝ) : huberLoss δ |x| = huberLoss δ x := by
  simp [huberLoss_def]

/-- At the transition point $x = \delta \ge 0$, `huberLoss δ δ = \frac{1}{2} \delta^2`. -/
theorem huberLoss_self {δ : ℝ} (hδ : 0 ≤ δ) : huberLoss δ δ = (1 / 2 : ℝ) * δ ^ 2 := by
  rw [huberLoss_of_abs_le (by rw [abs_of_nonneg hδ])]

/-- Nonnegativity $\ell_{H,\delta}(x) \ge 0$ for $\delta \ge 0$. -/
theorem huberLoss_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) : 0 ≤ huberLoss δ x := by
  rw [huberLoss_def]
  split_ifs with h
  · positivity
  · have hlt : δ < |x| := not_le.mp h
    nlinarith

private lemma huberLoss_sub_bounds_nonneg {δ a b : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ huberLoss δ b - huberLoss δ a ∧ huberLoss δ b - huberLoss δ a ≤ δ * (b - a) := by
  have hb : 0 ≤ b := ha.trans hab
  have ha_abs : |a| = a := abs_of_nonneg ha
  have hb_abs : |b| = b := abs_of_nonneg hb
  by_cases hbδ : b ≤ δ
  · have hb' : |b| ≤ δ := by rwa [hb_abs]
    have ha' : |a| ≤ δ := by rw [ha_abs]; exact hab.trans hbδ
    rw [huberLoss_of_abs_le hb', huberLoss_of_abs_le ha']
    constructor <;> nlinarith
  · have hδb : δ < b := not_le.mp hbδ
    have hb' : δ < |b| := by rwa [hb_abs]
    by_cases haδ : a ≤ δ
    · have ha' : |a| ≤ δ := by rwa [ha_abs]
      rw [huberLoss_of_lt_abs hb', huberLoss_of_abs_le ha', hb_abs]
      constructor
      · have hsq : 0 ≤ (a - δ) ^ 2 := sq_nonneg (a - δ)
        nlinarith
      · have hsq : 0 ≤ (δ - a) ^ 2 := sq_nonneg (δ - a)
        nlinarith
    · have hδa : δ < a := not_le.mp haδ
      have ha' : δ < |a| := by rwa [ha_abs]
      rw [huberLoss_of_lt_abs hb', huberLoss_of_lt_abs ha', hb_abs, ha_abs]
      constructor <;> nlinarith

/-- Global $\delta$-Lipschitz bound $|\ell_{H,\delta}(x) - \ell_{H,\delta}(y)| \le \delta |x - y|$
for $\delta \ge 0$. -/
theorem abs_huberLoss_sub_le {δ : ℝ} (hδ : 0 ≤ δ) (x y : ℝ) :
    |huberLoss δ x - huberLoss δ y| ≤ δ * |x - y| := by
  rw [← huberLoss_abs δ x, ← huberLoss_abs δ y]
  have h1 : abs (huberLoss δ |x| - huberLoss δ |y|) ≤ δ * abs (|x| - |y|) := by
    rcases le_total |x| |y| with hxy | hyx
    · obtain ⟨h0, hle⟩ := huberLoss_sub_bounds_nonneg hδ (abs_nonneg x) hxy
      rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hle
    · obtain ⟨h0, hle⟩ := huberLoss_sub_bounds_nonneg hδ (abs_nonneg y) hyx
      rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hle
  exact h1.trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) hδ)

/-- `LipschitzWith` formulation of the $\delta$-Lipschitz property of `huberLoss δ`. -/
theorem lipschitzWith_huberLoss {δ : ℝ} (hδ : 0 ≤ δ) :
    LipschitzWith δ.toNNReal (huberLoss δ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa [Real.dist_eq, Real.coe_toNNReal δ hδ] using abs_huberLoss_sub_le hδ x y

/-- Continuity of `huberLoss δ` on $\mathbb{R}$ for $\delta \ge 0$. -/
theorem continuous_huberLoss {δ : ℝ} (hδ : 0 ≤ δ) : Continuous (huberLoss δ) :=
  (lipschitzWith_huberLoss hδ).continuous

/-- Borel measurability of `huberLoss δ` on $\mathbb{R}$ for $\delta \ge 0$. -/
theorem measurable_huberLoss {δ : ℝ} (hδ : 0 ≤ δ) : Measurable (huberLoss δ) :=
  (continuous_huberLoss hδ).measurable

/-! ### 2. Euclidean Space-Time Carriers and Navier–Stokes Differential Operators -/

/-- Spatial Euclidean domain $\mathbb{R}^d$ equipped with the $L^2$ inner-product norm. -/
abbrev SpacePoint (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Space-time Euclidean vector space $\mathbb{R}^{d+1}$ equipped with the $L^2$ norm. -/
abbrev SpaceTimeVec (d : ℕ) : Type := EuclideanSpace ℝ (Fin (d + 1))

/-- Hidden-layer Euclidean vector space $\mathbb{R}^p$ of width $p$. -/
abbrev HiddenVec (p : ℕ) : Type := EuclideanSpace ℝ (Fin p)

/-- Space-time embedding $(\bm{x}, t) \mapsto \bm{z} \in \mathbb{R}^{d+1}$ placing spatial
coordinates in `Fin.castSucc m` and time in `Fin.last d`. -/
def toSpaceTime {d : ℕ} (x : SpacePoint d) (t : ℝ) : SpaceTimeVec d :=
  WithLp.toLp 2 (Fin.snoc x.ofLp t)

lemma toSpaceTime_def {d : ℕ} (x : SpacePoint d) (t : ℝ) :
    toSpaceTime x t = WithLp.toLp 2 (Fin.snoc x.ofLp t) := rfl

@[simp] theorem toSpaceTime_castSucc {d : ℕ} (x : SpacePoint d) (t : ℝ) (m : Fin d) :
    toSpaceTime x t (Fin.castSucc m) = x m := by
  simp [toSpaceTime_def]

@[simp] theorem toSpaceTime_last {d : ℕ} (x : SpacePoint d) (t : ℝ) :
    toSpaceTime x t (Fin.last d) = t := by
  simp [toSpaceTime_def]

@[simp] theorem toSpaceTime_zero_zero {d : ℕ} :
    toSpaceTime (0 : SpacePoint d) 0 = 0 := by
  ext i
  refine Fin.lastCases ?_ ?_ i <;> simp

/-- Squared Euclidean norm identity $\|\bm{z}\|_2^2 = \|\bm{x}\|_2^2 + t^2$ for
$\bm{z} = (\bm{x}, t)$. -/
theorem norm_sq_toSpaceTime {d : ℕ} (x : SpacePoint d) (t : ℝ) :
    ‖toSpaceTime x t‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [Real.norm_eq_abs, sq_abs]

@[simp] theorem norm_toSpaceTime_zero {d : ℕ} (x : SpacePoint d) :
    ‖toSpaceTime x 0‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_toSpaceTime]; ring

/-- Inner-product decomposition $\langle \bm{w}, (\bm{x}, t) \rangle =
\sum_{m=1}^d w_m x_m + w_{d+1} t$. -/
theorem inner_toSpaceTime {d : ℕ} (w : SpaceTimeVec d) (x : SpacePoint d) (t : ℝ) :
    ⟪w, toSpaceTime x t⟫ =
      (∑ m : Fin d, w (Fin.castSucc m) * x m) + w (Fin.last d) * t := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp [mul_comm]

/-- Joint continuity of $(\bm{x}, t) \mapsto \mathrm{toSpaceTime}\,\bm{x}\,t$. -/
theorem continuous_toSpaceTime {d : ℕ} :
    Continuous (fun xt : SpacePoint d × ℝ ↦ toSpaceTime xt.1 xt.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  refine Fin.lastCases ?_ ?_ i
  · simpa using continuous_snd
  · intro m
    have hc : Continuous (fun a : SpacePoint d × ℝ ↦ a.1.ofLp m) :=
      (EuclideanSpace.proj m : SpacePoint d →L[ℝ] ℝ).continuous.comp continuous_fst
    simpa only [Fin.snoc_castSucc] using hc

/-- Borel measurability of $(\bm{x}, t) \mapsto \mathrm{toSpaceTime}\,\bm{x}\,t$. -/
theorem measurable_toSpaceTime {d : ℕ} :
    Measurable (fun xt : SpacePoint d × ℝ ↦ toSpaceTime xt.1 xt.2) :=
  continuous_toSpaceTime.measurable

/-- Componentwise temporal partial derivative $\partial_t \bm{u}(\bm{x}, t)$ (`\label{eq:dNS}`). -/
def timeDerivVel {d : ℕ} (u : SpacePoint d × ℝ → SpacePoint d) (xt : SpacePoint d × ℝ) :
    SpacePoint d :=
  WithLp.toLp 2 (fun k ↦ deriv (fun s ↦ u (xt.1, s) k) xt.2)

lemma timeDerivVel_def {d : ℕ} (u : SpacePoint d × ℝ → SpacePoint d) (xt : SpacePoint d × ℝ) :
    timeDerivVel u xt = WithLp.toLp 2 (fun k ↦ deriv (fun s ↦ u (xt.1, s) k) xt.2) := rfl

@[simp] theorem timeDerivVel_apply {d : ℕ} (u : SpacePoint d × ℝ → SpacePoint d)
    (xt : SpacePoint d × ℝ) (k : Fin d) :
    timeDerivVel u xt k = deriv (fun s ↦ u (xt.1, s) k) xt.2 := rfl

/-- Nonlinear convective derivative $((\bm{u} \cdot \nabla) \bm{u})(\bm{x}, t)$
(`\label{eq:dNS}`). -/
def convectiveDeriv {d : ℕ} (u : SpacePoint d × ℝ → SpacePoint d) (xt : SpacePoint d × ℝ) :
    SpacePoint d :=
  WithLp.toLp 2 (fun k ↦ ⟪u xt, ∇ (fun y ↦ u (y, xt.2) k) xt.1⟫)

lemma convectiveDeriv_def {d : ℕ} (u : SpacePoint d × ℝ → SpacePoint d) (xt : SpacePoint d × ℝ) :
    convectiveDeriv u xt =
      WithLp.toLp 2 (fun k ↦ ⟪u xt, ∇ (fun y ↦ u (y, xt.2) k) xt.1⟫) := rfl

@[simp] theorem convectiveDeriv_apply {d : ℕ} (u : SpacePoint d × ℝ → SpacePoint d)
    (xt : SpacePoint d × ℝ) (k : Fin d) :
    convectiveDeriv u xt k = ⟪u xt, ∇ (fun y ↦ u (y, xt.2) k) xt.1⟫ := rfl

/-- Spatial pressure gradient $\nabla p(\bm{x}, t)$ (`\label{eq:dNS}`). -/
def pressureGrad {d : ℕ} (press : SpacePoint d × ℝ → ℝ) (xt : SpacePoint d × ℝ) : SpacePoint d :=
  ∇ (fun y ↦ press (y, xt.2)) xt.1

lemma pressureGrad_def {d : ℕ} (press : SpacePoint d × ℝ → ℝ) (xt : SpacePoint d × ℝ) :
    pressureGrad press xt = ∇ (fun y ↦ press (y, xt.2)) xt.1 := rfl

@[simp] theorem pressureGrad_apply {d : ℕ} (press : SpacePoint d × ℝ → ℝ)
    (xt : SpacePoint d × ℝ) (k : Fin d) :
    pressureGrad press xt k = ∇ (fun y ↦ press (y, xt.2)) xt.1 k := rfl

/-- Componentwise spatial Laplacian $\nabla^2 \bm{u}(\bm{x}, t)$ built from Mathlib's `Δ`
(`\label{eq:dNS}`). -/
def spatialLaplacianVel {d : ℕ} (u : SpacePoint d × ℝ → SpacePoint d) (xt : SpacePoint d × ℝ) :
    SpacePoint d :=
  WithLp.toLp 2 (fun k ↦ Δ (fun y ↦ u (y, xt.2) k) xt.1)

lemma spatialLaplacianVel_def {d : ℕ} (u : SpacePoint d × ℝ → SpacePoint d)
    (xt : SpacePoint d × ℝ) :
    spatialLaplacianVel u xt = WithLp.toLp 2 (fun k ↦ Δ (fun y ↦ u (y, xt.2) k) xt.1) := rfl

@[simp] theorem spatialLaplacianVel_apply {d : ℕ} (u : SpacePoint d × ℝ → SpacePoint d)
    (xt : SpacePoint d × ℝ) (k : Fin d) :
    spatialLaplacianVel u xt k = Δ (fun y ↦ u (y, xt.2) k) xt.1 := rfl

/-- Spatial velocity divergence $(\nabla \cdot \bm{u})(\bm{x}, t) =
\sum_{m=1}^d \partial_{x_m} u_m(\bm{x}, t)$ (`\label{eq:dNS}`). -/
def spatialDiv {d : ℕ} (u : SpacePoint d × ℝ → SpacePoint d) (xt : SpacePoint d × ℝ) : ℝ :=
  ∑ m : Fin d, fderiv ℝ (fun y ↦ u (y, xt.2) m) xt.1 (EuclideanSpace.single m 1)

lemma spatialDiv_def {d : ℕ} (u : SpacePoint d × ℝ → SpacePoint d) (xt : SpacePoint d × ℝ) :
    spatialDiv u xt =
      ∑ m : Fin d, fderiv ℝ (fun y ↦ u (y, xt.2) m) xt.1 (EuclideanSpace.single m 1) := rfl

/-- Incompressible Navier–Stokes momentum residual
$\partial_t \bm{u} + (\bm{u} \cdot \nabla) \bm{u} + \nabla p - \nu \nabla^2 \bm{u}$
(`\label{eq:dNS}`). -/
def nsMomentumResidual {d : ℕ} (ν : ℝ) (u : SpacePoint d × ℝ → SpacePoint d)
    (press : SpacePoint d × ℝ → ℝ) (xt : SpacePoint d × ℝ) : SpacePoint d :=
  timeDerivVel u xt + convectiveDeriv u xt + pressureGrad press xt - ν • spatialLaplacianVel u xt

lemma nsMomentumResidual_def {d : ℕ} (ν : ℝ) (u : SpacePoint d × ℝ → SpacePoint d)
    (press : SpacePoint d × ℝ → ℝ) (xt : SpacePoint d × ℝ) :
    nsMomentumResidual ν u press xt =
      timeDerivVel u xt + convectiveDeriv u xt + pressureGrad press xt -
        ν • spatialLaplacianVel u xt := rfl

@[simp] theorem nsMomentumResidual_apply {d : ℕ} (ν : ℝ) (u : SpacePoint d × ℝ → SpacePoint d)
    (press : SpacePoint d × ℝ → ℝ) (xt : SpacePoint d × ℝ) (k : Fin d) :
    nsMomentumResidual ν u press xt k =
      timeDerivVel u xt k + convectiveDeriv u xt k + pressureGrad press xt k -
        ν * spatialLaplacianVel u xt k := rfl

/-- Classical pointwise satisfaction of the $(d+1)$-dimensional incompressible Navier–Stokes
system with viscosity $\nu$, unit density $\rho = 1$, and initial velocity $\bm{f}_0$
(`\label{eq:dNS}`), including genuine temporal and spatial differentiability of velocity and
pressure so totalized derivatives cannot satisfy the PDE vacuously. -/
def SolvesIncompressibleNavierStokes {d : ℕ} (ν : ℝ) (f₀ : SpacePoint d → SpacePoint d)
    (u : SpacePoint d × ℝ → SpacePoint d) (press : SpacePoint d × ℝ → ℝ) : Prop :=
  (∀ (x : SpacePoint d) (t : ℝ) (k : Fin d), DifferentiableAt ℝ (fun s ↦ u (x, s) k) t) ∧
    (∀ (x : SpacePoint d) (t : ℝ) (k : Fin d), DifferentiableAt ℝ (fun y ↦ u (y, t) k) x) ∧
    (∀ (x : SpacePoint d) (t : ℝ) (k : Fin d),
      DifferentiableAt ℝ (fderiv ℝ (fun y ↦ u (y, t) k)) x) ∧
    (∀ (x : SpacePoint d) (t : ℝ), DifferentiableAt ℝ (fun y ↦ press (y, t)) x) ∧
    (∀ xt, nsMomentumResidual ν u press xt = 0) ∧
    (∀ x, u (x, 0) = f₀ x) ∧
    (∀ xt, spatialDiv u xt = 0)

lemma solvesIncompressibleNavierStokes_def {d : ℕ} (ν : ℝ) (f₀ : SpacePoint d → SpacePoint d)
    (u : SpacePoint d × ℝ → SpacePoint d) (press : SpacePoint d × ℝ → ℝ) :
    SolvesIncompressibleNavierStokes ν f₀ u press =
      ((∀ (x : SpacePoint d) (t : ℝ) (k : Fin d), DifferentiableAt ℝ (fun s ↦ u (x, s) k) t) ∧
        (∀ (x : SpacePoint d) (t : ℝ) (k : Fin d), DifferentiableAt ℝ (fun y ↦ u (y, t) k) x) ∧
        (∀ (x : SpacePoint d) (t : ℝ) (k : Fin d),
          DifferentiableAt ℝ (fderiv ℝ (fun y ↦ u (y, t) k)) x) ∧
        (∀ (x : SpacePoint d) (t : ℝ), DifferentiableAt ℝ (fun y ↦ press (y, t)) x) ∧
        (∀ xt, nsMomentumResidual ν u press xt = 0) ∧
        (∀ x, u (x, 0) = f₀ x) ∧
        (∀ xt, spatialDiv u xt = 0)) := rfl

@[simp] theorem solvesIncompressibleNavierStokes_iff {d : ℕ} {ν : ℝ}
    {f₀ : SpacePoint d → SpacePoint d} {u : SpacePoint d × ℝ → SpacePoint d}
    {press : SpacePoint d × ℝ → ℝ} :
    SolvesIncompressibleNavierStokes ν f₀ u press ↔
      (∀ (x : SpacePoint d) (t : ℝ) (k : Fin d), DifferentiableAt ℝ (fun s ↦ u (x, s) k) t) ∧
        (∀ (x : SpacePoint d) (t : ℝ) (k : Fin d), DifferentiableAt ℝ (fun y ↦ u (y, t) k) x) ∧
        (∀ (x : SpacePoint d) (t : ℝ) (k : Fin d),
          DifferentiableAt ℝ (fderiv ℝ (fun y ↦ u (y, t) k)) x) ∧
        (∀ (x : SpacePoint d) (t : ℝ), DifferentiableAt ℝ (fun y ↦ press (y, t)) x) ∧
        (∀ xt, nsMomentumResidual ν u press xt = 0) ∧
        (∀ x, u (x, 0) = f₀ x) ∧
        (∀ xt, spatialDiv u xt = 0) := Iff.rfl

/-! ### 3. Depth-2 Neural Network Architecture (`def:nn`) -/

/-- The $q$-th row vector $\bm{w}_q = \bm{W}_{q, :} \in \mathbb{R}^{d+1}$ of the first-layer weight
matrix $\bm{W} \in \mathbb{R}^{p \times (d+1)}$. -/
def rowVec {p d : ℕ} (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (q : Fin p) : SpaceTimeVec d :=
  WithLp.toLp 2 (W q)

lemma rowVec_def {p d : ℕ} (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (q : Fin p) :
    rowVec W q = WithLp.toLp 2 (W q) := rfl

@[simp] theorem rowVec_apply {p d : ℕ} (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (q : Fin p)
    (j : Fin (d + 1)) : rowVec W q j = W q j := rfl

@[simp] theorem rowVec_zero {p d : ℕ} (q : Fin p) :
    rowVec (0 : Matrix (Fin p) (Fin (d + 1)) ℝ) q = 0 := by
  ext j; rfl

/-- Hidden-layer activation vector $\sigma(\bm{W} \bm{z}) =
[\sigma(\langle \bm{w}_1, \bm{z} \rangle), \dots, \sigma(\langle \bm{w}_p, \bm{z} \rangle)]^\top$
(`\label{def:nn}`). -/
def hiddenAct {p d : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (z : SpaceTimeVec d) :
    HiddenVec p :=
  WithLp.toLp 2 (fun q ↦ σ ⟪rowVec W q, z⟫)

lemma hiddenAct_def {p d : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin p) (Fin (d + 1)) ℝ)
    (z : SpaceTimeVec d) :
    hiddenAct σ W z = WithLp.toLp 2 (fun q ↦ σ ⟪rowVec W q, z⟫) := rfl

@[simp] theorem hiddenAct_apply {p d : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin p) (Fin (d + 1)) ℝ)
    (z : SpaceTimeVec d) (q : Fin p) :
    hiddenAct σ W z q = σ ⟪rowVec W q, z⟫ := rfl

/-- The $k$-th row vector $\bm{a}_{1k} = (\bm{A}_1)_{k, :} \in \mathbb{R}^p$ of the frozen
velocity output matrix $\bm{A}_1 \in \mathbb{R}^{d \times p}$. -/
def velRow {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (k : Fin d) : HiddenVec p :=
  WithLp.toLp 2 (A₁ k)

lemma velRow_def {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (k : Fin d) :
    velRow A₁ k = WithLp.toLp 2 (A₁ k) := rfl

@[simp] theorem velRow_apply {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (k : Fin d) (q : Fin p) :
    velRow A₁ k q = A₁ k q := rfl

/-- Velocity predictor $\mathcal{N}_{\bm{w}, u}(\bm{x}, t) = \bm{A}_1 \sigma(\bm{W} \bm{z})$ of the
depth-2 PINN (`\label{def:nn}`). -/
def netVel {p d : ℕ} (σ : ℝ → ℝ) (A₁ : Matrix (Fin d) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ) : SpacePoint d :=
  WithLp.toLp 2 (fun k ↦ ⟪velRow A₁ k, hiddenAct σ W (toSpaceTime xt.1 xt.2)⟫)

lemma netVel_def {p d : ℕ} (σ : ℝ → ℝ) (A₁ : Matrix (Fin d) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ) :
    netVel σ A₁ W xt =
      WithLp.toLp 2 (fun k ↦ ⟪velRow A₁ k, hiddenAct σ W (toSpaceTime xt.1 xt.2)⟫) := rfl

@[simp] theorem netVel_apply {p d : ℕ} (σ : ℝ → ℝ) (A₁ : Matrix (Fin d) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ) (k : Fin d) :
    netVel σ A₁ W xt k = ⟪velRow A₁ k, hiddenAct σ W (toSpaceTime xt.1 xt.2)⟫ := rfl

/-- Matrix-vector product representation $\mathcal{N}_{\bm{w}, u}(\bm{z}) =
\bm{A}_1 \sigma(\bm{W} \bm{z})$. -/
theorem netVel_ofLp_eq_mulVec {p d : ℕ} (σ : ℝ → ℝ) (A₁ : Matrix (Fin d) (Fin p) ℝ)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ) :
    (netVel σ A₁ W xt).ofLp = A₁.mulVec (hiddenAct σ W (toSpaceTime xt.1 xt.2)).ofLp := by
  ext k
  simp [netVel_def, PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Pressure predictor $\mathcal{N}_{\bm{w}, p}(\bm{x}, t) =
\langle \bm{a}_2, \sigma(\bm{W} \bm{z}) \rangle$ of the depth-2 PINN (`\label{def:nn}`). -/
def netPress {p d : ℕ} (σ : ℝ → ℝ) (a₂ : HiddenVec p)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ) : ℝ :=
  ⟪a₂, hiddenAct σ W (toSpaceTime xt.1 xt.2)⟫

lemma netPress_def {p d : ℕ} (σ : ℝ → ℝ) (a₂ : HiddenVec p)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ) :
    netPress σ a₂ W xt = ⟪a₂, hiddenAct σ W (toSpaceTime xt.1 xt.2)⟫ := rfl

/-- Full depth-2 PINN predictor $\mathcal{N}_{\bm{w}}(\bm{x}, t) =
(\mathcal{N}_{\bm{w}, u}(\bm{x}, t), \mathcal{N}_{\bm{w}, p}(\bm{x}, t))$ (`\label{def:nn}`). -/
def pinnNet {p d : ℕ} (σ : ℝ → ℝ) (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ) : SpacePoint d × ℝ :=
  (netVel σ A₁ W xt, netPress σ a₂ W xt)

lemma pinnNet_def {p d : ℕ} (σ : ℝ → ℝ) (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ) :
    pinnNet σ A₁ a₂ W xt = (netVel σ A₁ W xt, netPress σ a₂ W xt) := rfl

@[simp] theorem pinnNet_fst {p d : ℕ} (σ : ℝ → ℝ) (A₁ : Matrix (Fin d) (Fin p) ℝ)
    (a₂ : HiddenVec p) (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ) :
    (pinnNet σ A₁ a₂ W xt).1 = netVel σ A₁ W xt := rfl

@[simp] theorem pinnNet_snd {p d : ℕ} (σ : ℝ → ℝ) (A₁ : Matrix (Fin d) (Fin p) ℝ)
    (a₂ : HiddenVec p) (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (xt : SpacePoint d × ℝ) :
    (pinnNet σ A₁ a₂ W xt).2 = netPress σ a₂ W xt := rfl

/-! ### 4. Collocation Second-Moment Conditions, PINN Losses, and Risks -/

/-- Interior space-time collocation distribution second-moment bound
$\mathbb{E}_{(\bm{x}_r, t_r) \sim \mathcal{D}_1}[\|(\bm{x}_r, t_r)\|_2^2] \le C_{\bm{z}}^2$
(`\label{def:collocation}`), guarded with square-integrability. -/
def HasInteriorMomentBound {d : ℕ} (D₁ : Measure (SpacePoint d × ℝ)) (Cz : ℝ) : Prop :=
  0 ≤ Cz ∧ Integrable (fun xt ↦ ‖toSpaceTime xt.1 xt.2‖ ^ 2) D₁ ∧
    (∫ xt, ‖toSpaceTime xt.1 xt.2‖ ^ 2 ∂D₁) ≤ Cz ^ 2

lemma hasInteriorMomentBound_def {d : ℕ} (D₁ : Measure (SpacePoint d × ℝ)) (Cz : ℝ) :
    HasInteriorMomentBound D₁ Cz =
      (0 ≤ Cz ∧ Integrable (fun xt ↦ ‖toSpaceTime xt.1 xt.2‖ ^ 2) D₁ ∧
        (∫ xt, ‖toSpaceTime xt.1 xt.2‖ ^ 2 ∂D₁) ≤ Cz ^ 2) := rfl

@[simp] theorem hasInteriorMomentBound_iff {d : ℕ} {D₁ : Measure (SpacePoint d × ℝ)} {Cz : ℝ} :
    HasInteriorMomentBound D₁ Cz ↔
      0 ≤ Cz ∧ Integrable (fun xt ↦ ‖toSpaceTime xt.1 xt.2‖ ^ 2) D₁ ∧
        (∫ xt, ‖toSpaceTime xt.1 xt.2‖ ^ 2 ∂D₁) ≤ Cz ^ 2 := Iff.rfl

/-- Initial spatial collocation distribution second-moment bound
$\mathbb{E}_{\bm{x}_0 \sim \mathcal{D}_2}[\|(\bm{x}_0, 0)\|_2^2] \le C_{\bm{z}_0}^2$
(`\label{def:collocation}`), guarded with square-integrability. -/
def HasInitialMomentBound {d : ℕ} (D₂ : Measure (SpacePoint d)) (Cz0 : ℝ) : Prop :=
  0 ≤ Cz0 ∧ Integrable (fun x₀ ↦ ‖toSpaceTime x₀ 0‖ ^ 2) D₂ ∧
    (∫ x₀, ‖toSpaceTime x₀ 0‖ ^ 2 ∂D₂) ≤ Cz0 ^ 2

lemma hasInitialMomentBound_def {d : ℕ} (D₂ : Measure (SpacePoint d)) (Cz0 : ℝ) :
    HasInitialMomentBound D₂ Cz0 =
      (0 ≤ Cz0 ∧ Integrable (fun x₀ ↦ ‖toSpaceTime x₀ 0‖ ^ 2) D₂ ∧
        (∫ x₀, ‖toSpaceTime x₀ 0‖ ^ 2 ∂D₂) ≤ Cz0 ^ 2) := rfl

@[simp] theorem hasInitialMomentBound_iff {d : ℕ} {D₂ : Measure (SpacePoint d)} {Cz0 : ℝ} :
    HasInitialMomentBound D₂ Cz0 ↔
      0 ≤ Cz0 ∧ Integrable (fun x₀ ↦ ‖toSpaceTime x₀ 0‖ ^ 2) D₂ ∧
        (∫ x₀, ‖toSpaceTime x₀ 0‖ ^ 2 ∂D₂) ≤ Cz0 ^ 2 := Iff.rfl

/-- Pointwise interior PDE residual and divergence loss $\ell_{\mathrm{res}}(h, (\bm{x}_r, t_r))$
for a velocity-pressure predictor $h = (\bm{u}, p)$ (`\label{def:lossclass}`). -/
def residualLoss {d : ℕ} (ell : ℝ → ℝ) (ν lam0 : ℝ)
    (h : SpacePoint d × ℝ → SpacePoint d × ℝ) (xt : SpacePoint d × ℝ) : ℝ :=
  (∑ k : Fin d, ell (nsMomentumResidual ν (fun y ↦ (h y).1) (fun y ↦ (h y).2) xt k)) +
    lam0 * ell (spatialDiv (fun y ↦ (h y).1) xt)

lemma residualLoss_def {d : ℕ} (ell : ℝ → ℝ) (ν lam0 : ℝ)
    (h : SpacePoint d × ℝ → SpacePoint d × ℝ) (xt : SpacePoint d × ℝ) :
    residualLoss ell ν lam0 h xt =
      (∑ k : Fin d, ell (nsMomentumResidual ν (fun y ↦ (h y).1) (fun y ↦ (h y).2) xt k)) +
        lam0 * ell (spatialDiv (fun y ↦ (h y).1) xt) := rfl

/-- Pointwise initial-condition loss $\ell_0(h, \bm{x}_0) =
\lambda_1 \sum_{k=1}^d \ell(u_k(\bm{x}_0, 0) - (\bm{f}_0(\bm{x}_0))_k)$
(`\label{def:lossclass}`). -/
def initialLoss {d : ℕ} (ell : ℝ → ℝ) (lam1 : ℝ) (f₀ : SpacePoint d → SpacePoint d)
    (h : SpacePoint d × ℝ → SpacePoint d × ℝ) (x₀ : SpacePoint d) : ℝ :=
  lam1 * ∑ k : Fin d, ell ((h (x₀, 0)).1 k - f₀ x₀ k)

lemma initialLoss_def {d : ℕ} (ell : ℝ → ℝ) (lam1 : ℝ) (f₀ : SpacePoint d → SpacePoint d)
    (h : SpacePoint d × ℝ → SpacePoint d × ℝ) (x₀ : SpacePoint d) :
    initialLoss ell lam1 f₀ h x₀ = lam1 * ∑ k : Fin d, ell ((h (x₀, 0)).1 k - f₀ x₀ k) := rfl

/-- Full PINN empirical risk $\hat{R}(h)$ over $N_r$ interior collocation points and $N_0$ initial
points (`\label{def:erisk}`). -/
def pinnEmpiricalRisk {d Nr N0 : ℕ} (ell : ℝ → ℝ) (ν lam0 lam1 : ℝ)
    (f₀ : SpacePoint d → SpacePoint d) (h : SpacePoint d × ℝ → SpacePoint d × ℝ)
    (Sr : Fin Nr → SpacePoint d × ℝ) (S0 : Fin N0 → SpacePoint d) : ℝ :=
  (Nr : ℝ)⁻¹ *
      (∑ i : Fin Nr, ∑ k : Fin d,
        ell (nsMomentumResidual ν (fun y ↦ (h y).1) (fun y ↦ (h y).2) (Sr i) k)) +
    lam0 * (Nr : ℝ)⁻¹ * (∑ i : Fin Nr, ell (spatialDiv (fun y ↦ (h y).1) (Sr i))) +
    lam1 * (N0 : ℝ)⁻¹ * (∑ j : Fin N0, ∑ k : Fin d, ell ((h (S0 j, 0)).1 k - f₀ (S0 j) k))

lemma pinnEmpiricalRisk_def {d Nr N0 : ℕ} (ell : ℝ → ℝ) (ν lam0 lam1 : ℝ)
    (f₀ : SpacePoint d → SpacePoint d) (h : SpacePoint d × ℝ → SpacePoint d × ℝ)
    (Sr : Fin Nr → SpacePoint d × ℝ) (S0 : Fin N0 → SpacePoint d) :
    pinnEmpiricalRisk ell ν lam0 lam1 f₀ h Sr S0 =
      (Nr : ℝ)⁻¹ *
          (∑ i : Fin Nr, ∑ k : Fin d,
            ell (nsMomentumResidual ν (fun y ↦ (h y).1) (fun y ↦ (h y).2) (Sr i) k)) +
        lam0 * (Nr : ℝ)⁻¹ * (∑ i : Fin Nr, ell (spatialDiv (fun y ↦ (h y).1) (Sr i))) +
        lam1 * (N0 : ℝ)⁻¹ *
          (∑ j : Fin N0, ∑ k : Fin d, ell ((h (S0 j, 0)).1 k - f₀ (S0 j) k)) := rfl

/-- Decomposition of `pinnEmpiricalRisk` into empirical expectations of `residualLoss` and
`initialLoss` (`\label{eq:genpinn}` in `\label{def:lossclass}`). -/
theorem pinnEmpiricalRisk_eq_sum_empiricalExpectation {d Nr N0 : ℕ} (ell : ℝ → ℝ)
    (ν lam0 lam1 : ℝ) (f₀ : SpacePoint d → SpacePoint d)
    (h : SpacePoint d × ℝ → SpacePoint d × ℝ)
    (Sr : Fin Nr → SpacePoint d × ℝ) (S0 : Fin N0 → SpacePoint d) :
    pinnEmpiricalRisk ell ν lam0 lam1 f₀ h Sr S0 =
      empiricalExpectation Sr (residualLoss ell ν lam0 h) +
        empiricalExpectation S0 (initialLoss ell lam1 f₀ h) := by
  simp only [pinnEmpiricalRisk_def, empiricalExpectation_def, Fintype.card_fin,
    residualLoss_def, initialLoss_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Population PINN risk
$R(h) = \mathbb{E}_{(\bm{x}_r, t_r) \sim \mathcal{D}_1}[\ell_{\mathrm{res}}(h, (\bm{x}_r, t_r))] +
\mathbb{E}_{\bm{x}_0 \sim \mathcal{D}_2}[\ell_0(h, \bm{x}_0)]$. -/
def pinnPopulationRisk {d : ℕ} (ell : ℝ → ℝ) (ν lam0 lam1 : ℝ)
    (f₀ : SpacePoint d → SpacePoint d) (D₁ : Measure (SpacePoint d × ℝ))
    (D₂ : Measure (SpacePoint d)) (h : SpacePoint d × ℝ → SpacePoint d × ℝ) : ℝ :=
  (∫ xt, residualLoss ell ν lam0 h xt ∂D₁) + ∫ x₀, initialLoss ell lam1 f₀ h x₀ ∂D₂

lemma pinnPopulationRisk_def {d : ℕ} (ell : ℝ → ℝ) (ν lam0 lam1 : ℝ)
    (f₀ : SpacePoint d → SpacePoint d) (D₁ : Measure (SpacePoint d × ℝ))
    (D₂ : Measure (SpacePoint d)) (h : SpacePoint d × ℝ → SpacePoint d × ℝ) :
    pinnPopulationRisk ell ν lam0 lam1 f₀ D₁ D₂ h =
      (∫ xt, residualLoss ell ν lam0 h xt ∂D₁) + ∫ x₀, initialLoss ell lam1 f₀ h x₀ ∂D₂ := rfl

/-- Data-averaged worst-case generalization error
$\mathbb{E}_{S_r \sim \mathcal{D}_1^{\otimes N_r},\, S_0 \sim \mathcal{D}_2^{\otimes N_0}}
[\sup_{h \in \mathcal{H}} (\hat{R}(h, (S_r, S_0)) - R(h))]$ (`\label{thm:NSRad}`,
`\label{lem:genbound}`). -/
def pinnExpectedGeneralizationError {d : ℕ} (Nr N0 : ℕ) (ell : ℝ → ℝ) (ν lam0 lam1 : ℝ)
    (f₀ : SpacePoint d → SpacePoint d) (D₁ : Measure (SpacePoint d × ℝ))
    (D₂ : Measure (SpacePoint d)) (ℋ : Set (SpacePoint d × ℝ → SpacePoint d × ℝ)) : ℝ :=
  ∫ S : (Fin Nr → SpacePoint d × ℝ) × (Fin N0 → SpacePoint d),
    sSup ((fun h ↦
      pinnEmpiricalRisk ell ν lam0 lam1 f₀ h S.1 S.2 -
        pinnPopulationRisk ell ν lam0 lam1 f₀ D₁ D₂ h) '' ℋ)
    ∂((Measure.pi fun _ : Fin Nr ↦ D₁).prod (Measure.pi fun _ : Fin N0 ↦ D₂))

lemma pinnExpectedGeneralizationError_def {d : ℕ} (Nr N0 : ℕ) (ell : ℝ → ℝ) (ν lam0 lam1 : ℝ)
    (f₀ : SpacePoint d → SpacePoint d) (D₁ : Measure (SpacePoint d × ℝ))
    (D₂ : Measure (SpacePoint d)) (ℋ : Set (SpacePoint d × ℝ → SpacePoint d × ℝ)) :
    pinnExpectedGeneralizationError Nr N0 ell ν lam0 lam1 f₀ D₁ D₂ ℋ =
      ∫ S : (Fin Nr → SpacePoint d × ℝ) × (Fin N0 → SpacePoint d),
        sSup ((fun h ↦
          pinnEmpiricalRisk ell ν lam0 lam1 f₀ h S.1 S.2 -
            pinnPopulationRisk ell ν lam0 lam1 f₀ D₁ D₂ h) '' ℋ)
        ∂((Measure.pi fun _ : Fin Nr ↦ D₁).prod (Measure.pi fun _ : Fin N0 ↦ D₂)) := rfl

/-- Residual population Rademacher complexity $\mathcal{R}_{\mathrm{res}}(\mathcal{H})$
(`\label{lem:genbound}`), defined via `ProbabilityTheory.populationRademacherComplexity`. -/
def residualRademacherComplexity {d : ℕ} (Nr : ℕ) (ell : ℝ → ℝ) (ν lam0 : ℝ)
    (D₁ : Measure (SpacePoint d × ℝ)) (ℋ : Set (SpacePoint d × ℝ → SpacePoint d × ℝ)) : ℝ :=
  populationRademacherComplexity (Fin Nr) D₁ ((fun h ↦ residualLoss ell ν lam0 h) '' ℋ)

lemma residualRademacherComplexity_def {d : ℕ} (Nr : ℕ) (ell : ℝ → ℝ) (ν lam0 : ℝ)
    (D₁ : Measure (SpacePoint d × ℝ)) (ℋ : Set (SpacePoint d × ℝ → SpacePoint d × ℝ)) :
    residualRademacherComplexity Nr ell ν lam0 D₁ ℋ =
      populationRademacherComplexity (Fin Nr) D₁ ((fun h ↦ residualLoss ell ν lam0 h) '' ℋ) := rfl

/-- Initial-condition population Rademacher complexity $\mathcal{R}_0(\mathcal{H})$
(`\label{lem:genbound}`), defined via `ProbabilityTheory.populationRademacherComplexity`. -/
def initialRademacherComplexity {d : ℕ} (N0 : ℕ) (ell : ℝ → ℝ) (lam1 : ℝ)
    (f₀ : SpacePoint d → SpacePoint d) (D₂ : Measure (SpacePoint d))
    (ℋ : Set (SpacePoint d × ℝ → SpacePoint d × ℝ)) : ℝ :=
  populationRademacherComplexity (Fin N0) D₂ ((fun h ↦ initialLoss ell lam1 f₀ h) '' ℋ)

lemma initialRademacherComplexity_def {d : ℕ} (N0 : ℕ) (ell : ℝ → ℝ) (lam1 : ℝ)
    (f₀ : SpacePoint d → SpacePoint d) (D₂ : Measure (SpacePoint d))
    (ℋ : Set (SpacePoint d × ℝ → SpacePoint d × ℝ)) :
    initialRademacherComplexity N0 ell lam1 f₀ D₂ ℋ =
      populationRademacherComplexity (Fin N0) D₂ ((fun h ↦ initialLoss ell lam1 f₀ h) '' ℋ) := rfl

/-! ### 5. Weight Combinations, Weight Classes, and Row Space (`def:Wspace`) -/

/-- Entrywise Hadamard product $\bm{u} \odot \bm{v}$ on $\mathbb{R}^p$. -/
def hadamard {p : ℕ} (u v : HiddenVec p) : HiddenVec p :=
  WithLp.toLp 2 (fun q ↦ u q * v q)

lemma hadamard_def {p : ℕ} (u v : HiddenVec p) :
    hadamard u v = WithLp.toLp 2 (fun q ↦ u q * v q) := rfl

@[simp] theorem hadamard_apply {p : ℕ} (u v : HiddenVec p) (q : Fin p) :
    hadamard u v q = u q * v q := rfl

@[simp] theorem hadamard_zero_left {p : ℕ} (v : HiddenVec p) : hadamard 0 v = 0 := by
  ext q; simp

@[simp] theorem hadamard_zero_right {p : ℕ} (u : HiddenVec p) : hadamard u 0 = 0 := by
  ext q; simp

/-- Entrywise $\ell_1$ sum $\sum_{q=1}^p |u_q|$ on `HiddenVec p`. -/
def l1NormHidden {p : ℕ} (u : HiddenVec p) : ℝ :=
  ∑ q : Fin p, |u q|

lemma l1NormHidden_def {p : ℕ} (u : HiddenVec p) :
    l1NormHidden u = ∑ q : Fin p, |u q| := rfl

@[simp] theorem l1NormHidden_zero {p : ℕ} : l1NormHidden (0 : HiddenVec p) = 0 := by
  simp [l1NormHidden_def]

theorem l1NormHidden_nonneg {p : ℕ} (u : HiddenVec p) : 0 ≤ l1NormHidden u :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Time-column weight vector $\bm{w}_t = \bm{W}_{:,\,d+1} \in \mathbb{R}^p$
(`\label{def:Wspace}`). -/
def timeWeightCol {p d : ℕ} (W : Matrix (Fin p) (Fin (d + 1)) ℝ) : HiddenVec p :=
  WithLp.toLp 2 (fun q ↦ W q (Fin.last d))

@[simp] theorem timeWeightCol_apply {p d : ℕ} (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (q : Fin p) :
    timeWeightCol W q = W q (Fin.last d) := rfl

@[simp] theorem timeWeightCol_zero {p d : ℕ} :
    timeWeightCol (0 : Matrix (Fin p) (Fin (d + 1)) ℝ) = 0 := by ext q; rfl

/-- Spatial-column weight vector $\bm{w}_{\bm{x}_m} = \bm{W}_{:,\,m} \in \mathbb{R}^p$ for
$m \in \{1, \dots, d\}$ (`\label{def:Wspace}`). -/
def spatialWeightCol {p d : ℕ} (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (m : Fin d) : HiddenVec p :=
  WithLp.toLp 2 (fun q ↦ W q (Fin.castSucc m))

@[simp] theorem spatialWeightCol_apply {p d : ℕ} (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (m : Fin d)
    (q : Fin p) : spatialWeightCol W m q = W q (Fin.castSucc m) := rfl

@[simp] theorem spatialWeightCol_zero {p d : ℕ} (m : Fin d) :
    spatialWeightCol (0 : Matrix (Fin p) (Fin (d + 1)) ℝ) m = 0 := by ext q; rfl

/-- Summed spatial weight vector $\bm{w}_{\bm{x}} = \sum_{m=1}^d \bm{w}_{\bm{x}_m}$
(`\label{def:Wspace}`). -/
def spatialWeightSum {p d : ℕ} (W : Matrix (Fin p) (Fin (d + 1)) ℝ) : HiddenVec p :=
  ∑ m : Fin d, spatialWeightCol W m

@[simp] theorem spatialWeightSum_apply {p d : ℕ} (W : Matrix (Fin p) (Fin (d + 1)) ℝ) (q : Fin p) :
    spatialWeightSum W q = ∑ m : Fin d, W q (Fin.castSucc m) := by
  simp [spatialWeightSum]

@[simp] theorem spatialWeightSum_zero {p d : ℕ} :
    spatialWeightSum (0 : Matrix (Fin p) (Fin (d + 1)) ℝ) = 0 := by
  ext q; simp

/-- Summed velocity output weight vector $\bm{a}_1 = \sum_{k=1}^d \bm{a}_{1k}$
(`\label{def:Wspace}`). -/
def velRowSum {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) : HiddenVec p :=
  ∑ k : Fin d, velRow A₁ k

@[simp] theorem velRowSum_apply {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (q : Fin p) :
    velRowSum A₁ q = ∑ k : Fin d, A₁ k q := by
  simp [velRowSum]

/-- Weight combination $f_1(\bm{W}) = \bm{a}_1 \odot \bm{w}_t$ (`\label{def:Wspace}` (i)). -/
def weightFun1 {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (W : Matrix (Fin p) (Fin (d + 1)) ℝ) :
    HiddenVec p :=
  hadamard (velRowSum A₁) (timeWeightCol W)

/-- Weight combination $f_{2m}(\bm{W}) = \bm{a}_1 \odot \bm{w}_{\bm{x}_m}$
(`\label{def:Wspace}` (ii)). -/
def weightFun2 {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (W : Matrix (Fin p) (Fin (d + 1)) ℝ)
    (m : Fin d) : HiddenVec p :=
  hadamard (velRowSum A₁) (spatialWeightCol W m)

/-- Weight combination $f_3(\bm{W}) = \bm{a}_2 \odot \bm{w}_{\bm{x}}$
(`\label{def:Wspace}` (iii)). -/
def weightFun3 {d p : ℕ} (a₂ : HiddenVec p) (W : Matrix (Fin p) (Fin (d + 1)) ℝ) : HiddenVec p :=
  hadamard a₂ (spatialWeightSum W)

/-- Weight combination $f_4(\bm{W}) = \sum_{m=1}^d \bm{a}_1 \odot \bm{w}_{\bm{x}_m} \odot
\bm{w}_{\bm{x}_m}$ (`\label{def:Wspace}` (iv)). -/
def weightFun4 {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (W : Matrix (Fin p) (Fin (d + 1)) ℝ) :
    HiddenVec p :=
  ∑ m : Fin d, hadamard (hadamard (velRowSum A₁) (spatialWeightCol W m)) (spatialWeightCol W m)

/-- Weight combination $f_5(\bm{W}) = \sum_{m=1}^d \bm{a}_{1m} \odot \bm{w}_{\bm{x}_m}$
(`\label{def:Wspace}` (v)). -/
def weightFun5 {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (W : Matrix (Fin p) (Fin (d + 1)) ℝ) :
    HiddenVec p :=
  ∑ m : Fin d, hadamard (velRow A₁ m) (spatialWeightCol W m)

@[simp] theorem weightFun1_zero {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) :
    weightFun1 A₁ (0 : Matrix (Fin p) (Fin (d + 1)) ℝ) = 0 := by simp [weightFun1]

@[simp] theorem weightFun2_zero {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (m : Fin d) :
    weightFun2 A₁ (0 : Matrix (Fin p) (Fin (d + 1)) ℝ) m = 0 := by simp [weightFun2]

@[simp] theorem weightFun3_zero {d p : ℕ} (a₂ : HiddenVec p) :
    weightFun3 a₂ (0 : Matrix (Fin p) (Fin (d + 1)) ℝ) = 0 := by simp [weightFun3]

@[simp] theorem weightFun4_zero {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) :
    weightFun4 A₁ (0 : Matrix (Fin p) (Fin (d + 1)) ℝ) = 0 := by simp [weightFun4]

@[simp] theorem weightFun5_zero {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) :
    weightFun5 A₁ (0 : Matrix (Fin p) (Fin (d + 1)) ℝ) = 0 := by simp [weightFun5]

/-- Verbatim signed-sum weight class $\mathcal{C}$ of Definition 6 (`\label{def:Wspace}`,
`\label{eq:fbounds}`). -/
def weightClass {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    (Bf1 Bf2 Bf3 Bf4 Bf5 : ℝ) : Set (Matrix (Fin p) (Fin (d + 1)) ℝ) :=
  { W | l1NormHidden (weightFun1 A₁ W) ≤ Bf1 ∧
        (∑ m : Fin d, ∑ q₁ : Fin p, ∑ q₂ : Fin p,
          |weightFun2 A₁ W m q₁| * |A₁ m q₂|) ≤ Bf2 ∧
        l1NormHidden (weightFun3 a₂ W) ≤ Bf3 ∧
        l1NormHidden (weightFun4 A₁ W) ≤ Bf4 ∧
        l1NormHidden (weightFun5 A₁ W) ≤ Bf5 }

lemma weightClass_def {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    (Bf1 Bf2 Bf3 Bf4 Bf5 : ℝ) :
    weightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5 =
      { W | l1NormHidden (weightFun1 A₁ W) ≤ Bf1 ∧
            (∑ m : Fin d, ∑ q₁ : Fin p, ∑ q₂ : Fin p,
              |weightFun2 A₁ W m q₁| * |A₁ m q₂|) ≤ Bf2 ∧
            l1NormHidden (weightFun3 a₂ W) ≤ Bf3 ∧
            l1NormHidden (weightFun4 A₁ W) ≤ Bf4 ∧
            l1NormHidden (weightFun5 A₁ W) ≤ Bf5 } := rfl

@[simp] theorem mem_weightClass_iff {d p : ℕ} {A₁ : Matrix (Fin d) (Fin p) ℝ} {a₂ : HiddenVec p}
    {Bf1 Bf2 Bf3 Bf4 Bf5 : ℝ} {W : Matrix (Fin p) (Fin (d + 1)) ℝ} :
    W ∈ weightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5 ↔
      l1NormHidden (weightFun1 A₁ W) ≤ Bf1 ∧
        (∑ m : Fin d, ∑ q₁ : Fin p, ∑ q₂ : Fin p,
          |weightFun2 A₁ W m q₁| * |A₁ m q₂|) ≤ Bf2 ∧
        l1NormHidden (weightFun3 a₂ W) ≤ Bf3 ∧
        l1NormHidden (weightFun4 A₁ W) ≤ Bf4 ∧
        l1NormHidden (weightFun5 A₁ W) ≤ Bf5 := Iff.rfl

/-- The zero weight matrix belongs to `weightClass` whenever all five bounds are nonnegative. -/
theorem zero_mem_weightClass {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    {Bf1 Bf2 Bf3 Bf4 Bf5 : ℝ} (h1 : 0 ≤ Bf1) (h2 : 0 ≤ Bf2) (h3 : 0 ≤ Bf3) (h4 : 0 ≤ Bf4)
    (h5 : 0 ≤ Bf5) :
    (0 : Matrix (Fin p) (Fin (d + 1)) ℝ) ∈ weightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5 := by
  simp [h1, h2, h3, h4, h5]

/-- Coordinatewise temporal weight combination $f_{1,k}(\bm{W}) = \bm{a}_{1k} \odot \bm{w}_t$. -/
def coordWeightFun1 {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (k : Fin d)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) : HiddenVec p :=
  hadamard (velRow A₁ k) (timeWeightCol W)

/-- Coordinatewise convective weight combination $f_{2,k,m}(\bm{W}) =
\bm{a}_{1k} \odot \bm{w}_{\bm{x}_m}$. -/
def coordWeightFun2 {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (k m : Fin d)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) : HiddenVec p :=
  hadamard (velRow A₁ k) (spatialWeightCol W m)

/-- Coordinatewise pressure-gradient weight combination $f_{3,k}(\bm{W}) =
\bm{a}_2 \odot \bm{w}_{\bm{x}_k}$. -/
def coordWeightFun3 {d p : ℕ} (a₂ : HiddenVec p) (k : Fin d)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) : HiddenVec p :=
  hadamard a₂ (spatialWeightCol W k)

/-- Coordinatewise Laplacian weight combination $f_{4,k}(\bm{W}) =
\sum_{m=1}^d \bm{a}_{1k} \odot \bm{w}_{\bm{x}_m} \odot \bm{w}_{\bm{x}_m}$. -/
def coordWeightFun4 {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (k : Fin d)
    (W : Matrix (Fin p) (Fin (d + 1)) ℝ) : HiddenVec p :=
  ∑ m : Fin d, hadamard (hadamard (velRow A₁ k) (spatialWeightCol W m)) (spatialWeightCol W m)

@[simp] theorem coordWeightFun1_zero {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (k : Fin d) :
    coordWeightFun1 A₁ k (0 : Matrix (Fin p) (Fin (d + 1)) ℝ) = 0 := by simp [coordWeightFun1]

@[simp] theorem coordWeightFun2_zero {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (k m : Fin d) :
    coordWeightFun2 A₁ k m (0 : Matrix (Fin p) (Fin (d + 1)) ℝ) = 0 := by simp [coordWeightFun2]

@[simp] theorem coordWeightFun3_zero {d p : ℕ} (a₂ : HiddenVec p) (k : Fin d) :
    coordWeightFun3 a₂ k (0 : Matrix (Fin p) (Fin (d + 1)) ℝ) = 0 := by simp [coordWeightFun3]

@[simp] theorem coordWeightFun4_zero {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (k : Fin d) :
    coordWeightFun4 A₁ k (0 : Matrix (Fin p) (Fin (d + 1)) ℝ) = 0 := by simp [coordWeightFun4]

/-- Repaired coordinatewise weight class for general spatial dimension $d \ge 1$, avoiding signed
cancellation across velocity/pressure coordinates $k \in \{1, \dots, d\}$. -/
def coordWeightClass {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    (Bf1 Bf2 Bf3 Bf4 : Fin d → ℝ) (Bf5 : ℝ) : Set (Matrix (Fin p) (Fin (d + 1)) ℝ) :=
  { W | (∀ k, l1NormHidden (coordWeightFun1 A₁ k W) ≤ Bf1 k) ∧
        (∀ k, (∑ m : Fin d, ∑ q₁ : Fin p, ∑ q₂ : Fin p,
          |coordWeightFun2 A₁ k m W q₁| * |A₁ m q₂|) ≤ Bf2 k) ∧
        (∀ k, l1NormHidden (coordWeightFun3 a₂ k W) ≤ Bf3 k) ∧
        (∀ k, l1NormHidden (coordWeightFun4 A₁ k W) ≤ Bf4 k) ∧
        l1NormHidden (weightFun5 A₁ W) ≤ Bf5 }

lemma coordWeightClass_def {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    (Bf1 Bf2 Bf3 Bf4 : Fin d → ℝ) (Bf5 : ℝ) :
    coordWeightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5 =
      { W | (∀ k, l1NormHidden (coordWeightFun1 A₁ k W) ≤ Bf1 k) ∧
            (∀ k, (∑ m : Fin d, ∑ q₁ : Fin p, ∑ q₂ : Fin p,
              |coordWeightFun2 A₁ k m W q₁| * |A₁ m q₂|) ≤ Bf2 k) ∧
            (∀ k, l1NormHidden (coordWeightFun3 a₂ k W) ≤ Bf3 k) ∧
            (∀ k, l1NormHidden (coordWeightFun4 A₁ k W) ≤ Bf4 k) ∧
            l1NormHidden (weightFun5 A₁ W) ≤ Bf5 } := rfl

@[simp] theorem mem_coordWeightClass_iff {d p : ℕ} {A₁ : Matrix (Fin d) (Fin p) ℝ}
    {a₂ : HiddenVec p} {Bf1 Bf2 Bf3 Bf4 : Fin d → ℝ} {Bf5 : ℝ}
    {W : Matrix (Fin p) (Fin (d + 1)) ℝ} :
    W ∈ coordWeightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5 ↔
      (∀ k, l1NormHidden (coordWeightFun1 A₁ k W) ≤ Bf1 k) ∧
        (∀ k, (∑ m : Fin d, ∑ q₁ : Fin p, ∑ q₂ : Fin p,
          |coordWeightFun2 A₁ k m W q₁| * |A₁ m q₂|) ≤ Bf2 k) ∧
        (∀ k, l1NormHidden (coordWeightFun3 a₂ k W) ≤ Bf3 k) ∧
        (∀ k, l1NormHidden (coordWeightFun4 A₁ k W) ≤ Bf4 k) ∧
        l1NormHidden (weightFun5 A₁ W) ≤ Bf5 := Iff.rfl

/-- The zero weight matrix belongs to `coordWeightClass` whenever all bounds are nonnegative. -/
theorem zero_mem_coordWeightClass {d p : ℕ} (A₁ : Matrix (Fin d) (Fin p) ℝ) (a₂ : HiddenVec p)
    {Bf1 Bf2 Bf3 Bf4 : Fin d → ℝ} {Bf5 : ℝ} (h1 : ∀ k, 0 ≤ Bf1 k) (h2 : ∀ k, 0 ≤ Bf2 k)
    (h3 : ∀ k, 0 ≤ Bf3 k) (h4 : ∀ k, 0 ≤ Bf4 k) (h5 : 0 ≤ Bf5) :
    (0 : Matrix (Fin p) (Fin (d + 1)) ℝ) ∈ coordWeightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5 := by
  simp [h1, h2, h3, h4, h5]

/-- At spatial dimension $d = 1$, `coordWeightClass` coincides identically with the verbatim
`weightClass` of Definition 6 (`\label{def:Wspace}`). -/
theorem coordWeightClass_eq_weightClass_of_dim_one {p : ℕ} (A₁ : Matrix (Fin 1) (Fin p) ℝ)
    (a₂ : HiddenVec p) (Bf1 Bf2 Bf3 Bf4 Bf5 : ℝ) :
    coordWeightClass A₁ a₂ (fun _ ↦ Bf1) (fun _ ↦ Bf2) (fun _ ↦ Bf3) (fun _ ↦ Bf4) Bf5 =
      weightClass A₁ a₂ Bf1 Bf2 Bf3 Bf4 Bf5 := by
  have hsum : velRowSum A₁ = velRow A₁ 0 := by simp [velRowSum]
  have hwsum : ∀ W : Matrix (Fin p) (Fin (1 + 1)) ℝ,
      spatialWeightSum W = spatialWeightCol W 0 := fun W ↦ by simp [spatialWeightSum]
  ext W
  simp [coordWeightClass_def, weightClass_def, Fin.forall_fin_one, coordWeightFun1, weightFun1,
    coordWeightFun2, weightFun2, coordWeightFun3, weightFun3, coordWeightFun4, weightFun4,
    hsum, hwsum]

/-- Row-vector set $\mathrm{RS}(\mathcal{C}) \subseteq \mathbb{R}^{d+1}$ consisting of all rows of
matrices in $\mathcal{C}$ (`\label{def:Wspace}`). -/
def rowSpace {p d : ℕ} (𝒞 : Set (Matrix (Fin p) (Fin (d + 1)) ℝ)) : Set (SpaceTimeVec d) :=
  { w | ∃ W ∈ 𝒞, ∃ q : Fin p, rowVec W q = w }

lemma rowSpace_def {p d : ℕ} (𝒞 : Set (Matrix (Fin p) (Fin (d + 1)) ℝ)) :
    rowSpace 𝒞 = { w | ∃ W ∈ 𝒞, ∃ q : Fin p, rowVec W q = w } := rfl

@[simp] theorem mem_rowSpace_iff {p d : ℕ} {𝒞 : Set (Matrix (Fin p) (Fin (d + 1)) ℝ)}
    {w : SpaceTimeVec d} :
    w ∈ rowSpace 𝒞 ↔ ∃ W ∈ 𝒞, ∃ q : Fin p, rowVec W q = w := Iff.rfl

theorem rowVec_mem_rowSpace {p d : ℕ} {𝒞 : Set (Matrix (Fin p) (Fin (d + 1)) ℝ)}
    {W : Matrix (Fin p) (Fin (d + 1)) ℝ} (hW : W ∈ 𝒞) (q : Fin p) :
    rowVec W q ∈ rowSpace 𝒞 :=
  ⟨W, hW, q, rfl⟩

/-- When $p > 0$ and $\bm{0} \in \mathcal{C}$, the zero vector belongs to
$\mathrm{RS}(\mathcal{C})$. -/
theorem zero_mem_rowSpace {p d : ℕ} {𝒞 : Set (Matrix (Fin p) (Fin (d + 1)) ℝ)}
    (hp : 0 < p) (h0 : (0 : Matrix (Fin p) (Fin (d + 1)) ℝ) ∈ 𝒞) :
    (0 : SpaceTimeVec d) ∈ rowSpace 𝒞 :=
  ⟨0, h0, ⟨0, hp⟩, rowVec_zero ⟨0, hp⟩⟩

end Papers.arxiv_2603_23072
