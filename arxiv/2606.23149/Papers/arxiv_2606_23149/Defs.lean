module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ram Massas, Michael Margaliot, "On the gain
   of entrainment in stable linear control systems with a nonlinear output", arXiv:2606.23149,
   https://arxiv.org/abs/2606.23149. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Optimization.Control.Controllability.Basic

/-!
# Definitions, Entrained Periodic Orbits, and Lemma 1 (`arXiv:2606.23149`)

This module formalizes the core definitions and foundational results of Section I and the beginning
of Section II of:
* Ram Massas and Michael Margaliot, *"On the gain of entrainment in stable linear control systems
  with a nonlinear output"*, `arXiv:2606.23149`.

## Main definitions and results

* `timeAverage`: the time average $\bar z := \frac{1}{T}\int_0^T z(t)\,dt$ of a $T$-periodic signal
  (Eq. (2), Section I).
* `generalGainOfEntrainment`: the gain of entrainment
  $\mathrm{GOE}(v) := \frac{1}{T}\int_0^T h(\gamma^v(t), v(t))\,dt - h(e^{\bar v}, \bar v)$ for a
  general nonlinear control system (Eq. (1), Section I).
* `IsPeriodicOrbit`: predicate for an entrained $T$-periodic trajectory $\gamma^v$ of the MISO
  linear control system $\dot x(t) = A x(t) + B u(t)$ (Eq. (3)).
* `equilibrium` and `avgEquilibrium`: the equilibrium $e^{\bar u} = -A^{-1} B \bar u$ associated
  with a constant or time-averaged control input.
* `gainOfEntrainment`: the gain of entrainment
  $\mathrm{GOE}(v) := \frac{1}{T}\int_0^T h(\gamma^v(t))\,dt - h(e^{\bar v})$ for the Wiener system
  (Eq. (3)).
* `orbitCovariance`: the orbit covariance matrix
  $\Sigma^u := \frac{1}{T}\int_0^T (\gamma^u(t) - e^{\bar u})(\gamma^u(t) - e^{\bar u})^\top\,dt$
  (Eq. (10)).
* `gradVec`, `hessianMatrix`, `bregmanDivergence` (Eq. (13)),
  `quadOutput` (Eq. (15)), `transferMatrix` (Eq. (18)),
  `freqGainMatrix`, `harmonicControl` (Eq. (19)), and `harmonicOrbit`.
* `equilibrium_mem_reachableSubmodule`, `avgEquilibrium_mem_reachableSubmodule`, and
  `periodicOrbit_mem_reachableSubmodule`: Eq. (4), establishing that both
  $e^{\bar v} \in \mathcal C$ and $\gamma^v(t) \in \mathcal C$ for all $t$, where
  $\mathcal C = \mathrm{range}\{B, AB, \dots, A^{n-1}B\}$ is the controllable subspace
  (`Matrix.reachableSubmodule A B`).
* `IsPeriodicOrbit.unique_of_isHurwitzStable` and `existsUnique_isPeriodicOrbit_of_isHurwitzStable`:
  existence and uniqueness of the $T$-periodic entrained orbit when $A$ is Hurwitz.
* `lemma_1_timeAverage_periodicOrbit_eq_avgEquilibrium`: **Lemma 1** (`\label{lemma:simple}`,
  Eq. (5)), $\frac{1}{T}\int_0^T \gamma^v(t)\,dt = e^{\bar v}$.
-/

public section

open scoped Matrix Real Topology
open MeasureTheory Set Filter

namespace Papers.arxiv_2606_23149

variable {ι κ E : Type*}

/-! ### Time average and general Gain of Entrainment (§I) -/

section TimeAverage

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The time average $\bar z := \frac{1}{T}\int_0^T z(t)\,dt$ of a signal $z : \mathbb R \to E$
over one period $[0, T]$ (`main.tex`, Eq. (2) and line 272). -/
noncomputable def timeAverage (T : ℝ) (z : ℝ → E) : E :=
  T⁻¹ • ∫ t in (0 : ℝ)..T, z t

theorem timeAverage_def (T : ℝ) (z : ℝ → E) :
    timeAverage T z = T⁻¹ • ∫ t in (0 : ℝ)..T, z t := by
  rfl

@[simp]
theorem timeAverage_real_eq (T : ℝ) (z : ℝ → ℝ) :
    timeAverage T z = (1 / T) * ∫ t in (0 : ℝ)..T, z t := by
  simp [timeAverage, one_div]

@[simp]
theorem timeAverage_zero (T : ℝ) :
    timeAverage T (0 : ℝ → E) = 0 := by
  simp [timeAverage]

@[simp]
theorem timeAverage_const [CompleteSpace E] {T : ℝ} (hT : T ≠ 0) (c : E) :
    timeAverage T (fun _ : ℝ ↦ c) = c := by
  rw [timeAverage_def, intervalIntegral.integral_const, sub_zero, smul_smul,
    inv_mul_cancel₀ hT, one_smul]

theorem timeAverage_add {T : ℝ} {z₁ z₂ : ℝ → E}
    (hz₁ : IntervalIntegrable z₁ volume 0 T) (hz₂ : IntervalIntegrable z₂ volume 0 T) :
    timeAverage T (z₁ + z₂) = timeAverage T z₁ + timeAverage T z₂ := by
  simp only [timeAverage, Pi.add_apply,
    intervalIntegral.integral_add hz₁ hz₂, smul_add]

theorem timeAverage_sub {T : ℝ} {z₁ z₂ : ℝ → E}
    (hz₁ : IntervalIntegrable z₁ volume 0 T) (hz₂ : IntervalIntegrable z₂ volume 0 T) :
    timeAverage T (z₁ - z₂) = timeAverage T z₁ - timeAverage T z₂ := by
  simp only [timeAverage, Pi.sub_apply,
    intervalIntegral.integral_sub hz₁ hz₂, smul_sub]

theorem timeAverage_smul (T : ℝ) (c : ℝ) (z : ℝ → E) :
    timeAverage T (fun t ↦ c • z t) = c • timeAverage T z := by
  simp only [timeAverage, intervalIntegral.integral_smul, smul_comm T⁻¹ c]

end TimeAverage

section PiTimeAverage

/-- Componentwise evaluation of the time average of a vector-valued signal `z : ℝ → (ι → ℝ)`. -/
theorem timeAverage_pi_apply [Fintype ι] (T : ℝ) {z : ℝ → (ι → ℝ)}
    (hz : IntervalIntegrable z volume 0 T) (i : ι) :
    timeAverage T z i = timeAverage T (fun t ↦ z t i) := by
  have hint := ContinuousLinearMap.intervalIntegral_comp_comm
    (ContinuousLinearMap.proj (R := ℝ) i) hz
  simp only [timeAverage, Pi.smul_apply, smul_eq_mul]
  exact congrArg (T⁻¹ * ·) hint.symm

/-- Matrix-vector multiplication commutes with `timeAverage`. -/
theorem mulVec_timeAverage [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) (T : ℝ) {z : ℝ → (κ → ℝ)}
    (hz : IntervalIntegrable z volume 0 T) :
    M.mulVec (timeAverage T z) = timeAverage T (fun t ↦ M.mulVec (z t)) := by
  let L : (κ → ℝ) →L[ℝ] (ι → ℝ) := M.mulVecLin.toContinuousLinearMap
  have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm L hz
  change L (T⁻¹ • ∫ t in (0 : ℝ)..T, z t) = T⁻¹ • ∫ t in (0 : ℝ)..T, L (z t)
  rw [L.map_smul, hcomm]

/-- Dot product against a constant vector commutes with `timeAverage`. -/
theorem dotProduct_timeAverage [Fintype ι] (c : ι → ℝ) (T : ℝ) {z : ℝ → (ι → ℝ)}
    (hz : IntervalIntegrable z volume 0 T) :
    dotProduct c (timeAverage T z) = timeAverage T (fun t ↦ dotProduct c (z t)) := by
  let L : (ι → ℝ) →L[ℝ] ℝ := ∑ i : ι, c i • ContinuousLinearMap.proj (R := ℝ) i
  have hL : ∀ v : ι → ℝ, L v = dotProduct c v := fun v ↦ by
    simp [L, dotProduct]
  simp_rw [← hL]
  have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm L hz
  change L (T⁻¹ • ∫ t in (0 : ℝ)..T, z t) = T⁻¹ • ∫ t in (0 : ℝ)..T, L (z t)
  rw [L.map_smul, hcomm]

end PiTimeAverage

/-! ### General and Wiener-system Gain of Entrainment (§I–§II) -/

/-- The gain of entrainment $\mathrm{GOE}(v) := \frac{1}{T}\int_0^T h(\gamma^v(t), v(t))\,dt -
h(e^{\bar v}, \bar v)$ for a general nonlinear control system $\dot x = f(x, u)$, $y = h(x, u)$
(`main.tex`, Section I, lines 171–174). -/
noncomputable def generalGainOfEntrainment {X U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (h : X → U → ℝ) (T : ℝ) (v : ℝ → U) (γ : ℝ → X) (eBar : X) : ℝ :=
  timeAverage T (fun t ↦ h (γ t) (v t)) - h eBar (timeAverage T v)

theorem generalGainOfEntrainment_def {X U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (h : X → U → ℝ) (T : ℝ) (v : ℝ → U) (γ : ℝ → X) (eBar : X) :
    generalGainOfEntrainment h T v γ eBar =
      timeAverage T (fun t ↦ h (γ t) (v t)) - h eBar (timeAverage T v) := by
  rfl

/-- A trajectory $\gamma : \mathbb R \to (\iota \to \mathbb R)$ is a $T$-periodic solution of the
linear control system $\dot x(t) = A x(t) + B u(t)$ (`main.tex`, Eq. (3) and Eq. (6)). -/
def IsPeriodicOrbit [Fintype ι] [Fintype κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (T : ℝ)
    (u : ℝ → (κ → ℝ)) (γ : ℝ → (ι → ℝ)) : Prop :=
  Function.Periodic γ T ∧ ∀ t : ℝ, HasDerivAt γ (A.mulVec (γ t) + B.mulVec (u t)) t

theorem isPeriodicOrbit_def [Fintype ι] [Fintype κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (T : ℝ)
    (u : ℝ → (κ → ℝ)) (γ : ℝ → (ι → ℝ)) :
    IsPeriodicOrbit A B T u γ =
      (Function.Periodic γ T ∧ ∀ t : ℝ, HasDerivAt γ (A.mulVec (γ t) + B.mulVec (u t)) t) := by
  rfl

@[simp]
theorem isPeriodicOrbit_iff [Fintype ι] [Fintype κ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (T : ℝ)
    (u : ℝ → (κ → ℝ)) (γ : ℝ → (ι → ℝ)) :
    IsPeriodicOrbit A B T u γ ↔
      Function.Periodic γ T ∧ ∀ t : ℝ, HasDerivAt γ (A.mulVec (γ t) + B.mulVec (u t)) t :=
  Iff.rfl

theorem IsPeriodicOrbit.periodic [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {T : ℝ}
    {u : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)} (hγ : IsPeriodicOrbit A B T u γ) :
    Function.Periodic γ T :=
  hγ.1

theorem IsPeriodicOrbit.hasDerivAt [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {T : ℝ}
    {u : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)} (hγ : IsPeriodicOrbit A B T u γ) (t : ℝ) :
    HasDerivAt γ (A.mulVec (γ t) + B.mulVec (u t)) t :=
  hγ.2 t

theorem IsPeriodicOrbit.continuous [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {T : ℝ}
    {u : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)} (hγ : IsPeriodicOrbit A B T u γ) :
    Continuous γ :=
  continuous_iff_continuousAt.2 fun t ↦ (hγ.hasDerivAt t).continuousAt

theorem IsPeriodicOrbit.intervalIntegrable [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {T : ℝ}
    {u : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)} (hγ : IsPeriodicOrbit A B T u γ) (a b : ℝ) :
    IntervalIntegrable γ volume a b :=
  hγ.continuous.intervalIntegrable a b

/-- The equilibrium state $e^{\bar u} := -A^{-1} B \bar u$ of $\dot x = A x + B u$ corresponding to
a constant control input $\bar u$ (`main.tex`, line 354). -/
noncomputable def equilibrium [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (uBar : κ → ℝ) : ι → ℝ :=
  -(A⁻¹).mulVec (B.mulVec uBar)

theorem equilibrium_def [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (uBar : κ → ℝ) :
    equilibrium A B uBar = -(A⁻¹).mulVec (B.mulVec uBar) := by
  rfl

@[simp]
theorem equilibrium_apply [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (uBar : κ → ℝ) (i : ι) :
    equilibrium A B uBar i = -((A⁻¹).mulVec (B.mulVec uBar) i) := by
  rfl

@[simp]
theorem equilibrium_zero [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) :
    equilibrium A B 0 = 0 := by
  simp [equilibrium]

theorem equilibrium_add [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (u₁ u₂ : κ → ℝ) :
    equilibrium A B (u₁ + u₂) = equilibrium A B u₁ + equilibrium A B u₂ := by
  simp only [equilibrium, Matrix.mulVec_add, neg_add_rev, add_comm]

theorem equilibrium_smul [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (c : ℝ) (uBar : κ → ℝ) :
    equilibrium A B (c • uBar) = c • equilibrium A B uBar := by
  simp only [equilibrium, Matrix.mulVec_smul, smul_neg]

/-- When $A$ is invertible (in particular, when $A$ is Hurwitz), $e^{\bar u}$ satisfies the
equilibrium equation $A e^{\bar u} + B \bar u = 0$. -/
theorem mulVec_equilibrium_add_mulVec [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : IsUnit A.det) (B : Matrix ι κ ℝ) (uBar : κ → ℝ) :
    A.mulVec (equilibrium A B uBar) + B.mulVec uBar = 0 := by
  rw [equilibrium_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec, neg_add_cancel]

/-- The constant trajectory $t \mapsto e^{\bar u}$ is a $T$-periodic orbit for the constant control
$u(t) \equiv \bar u$ whenever $A$ is Hurwitz. -/
theorem isPeriodicOrbit_const_equilibrium [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (B : Matrix ι κ ℝ) (T : ℝ) (uBar : κ → ℝ) :
    IsPeriodicOrbit A B T (fun _ ↦ uBar) (fun _ ↦ equilibrium A B uBar) := by
  refine ⟨fun _ ↦ rfl, fun t ↦ ?_⟩
  rw [mulVec_equilibrium_add_mulVec hA.isUnit_det]
  exact hasDerivAt_const t (equilibrium A B uBar)

/-- The equilibrium $e^{\bar v} = -A^{-1} B \bar v$ associated with the time average $\bar v$ of a
$T$-periodic control $v$ (`main.tex`, Section I–II). -/
noncomputable def avgEquilibrium [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (T : ℝ) (v : ℝ → (κ → ℝ)) : ι → ℝ :=
  equilibrium A B (timeAverage T v)

theorem avgEquilibrium_def [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (T : ℝ) (v : ℝ → (κ → ℝ)) :
    avgEquilibrium A B T v = equilibrium A B (timeAverage T v) := by
  rfl

@[simp]
theorem avgEquilibrium_const [Fintype ι] [DecidableEq ι] [Fintype κ]
    {T : ℝ} (hT : T ≠ 0) (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (uBar : κ → ℝ) :
    avgEquilibrium A B T (fun _ ↦ uBar) = equilibrium A B uBar := by
  simp [avgEquilibrium, hT]

/-- The gain of entrainment
$\mathrm{GOE}(v) := \frac{1}{T}\int_0^T h(\gamma^v(t))\,dt - h(e^{\bar v})$
for the MISO linear control system with nonlinear output $y = h(x)$ (`main.tex`, Eq. (3)). -/
noncomputable def gainOfEntrainment [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (h : (ι → ℝ) → ℝ) (T : ℝ) (v : ℝ → (κ → ℝ)) (γ : ℝ → (ι → ℝ)) : ℝ :=
  timeAverage T (fun t ↦ h (γ t)) - h (avgEquilibrium A B T v)

theorem gainOfEntrainment_def [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (h : (ι → ℝ) → ℝ) (T : ℝ) (v : ℝ → (κ → ℝ)) (γ : ℝ → (ι → ℝ)) :
    gainOfEntrainment A B h T v γ =
      timeAverage T (fun t ↦ h (γ t)) - h (avgEquilibrium A B T v) := by
  rfl

@[simp]
theorem gainOfEntrainment_const [Fintype ι] [DecidableEq ι] [Fintype κ]
    {T : ℝ} (hT : T ≠ 0)
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (h : (ι → ℝ) → ℝ) (uBar : κ → ℝ) :
    gainOfEntrainment A B h T (fun _ ↦ uBar) (fun _ ↦ equilibrium A B uBar) = 0 := by
  simp [gainOfEntrainment, hT]

/-- The orbit covariance matrix
$\Sigma^u := \frac{1}{T}\int_0^T (\gamma^u(t) - e^{\bar u})(\gamma^u(t) - e^{\bar u})^\top\,dt$
(`main.tex`, Eq. (10)). -/
noncomputable def orbitCovariance [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (T : ℝ) (u : ℝ → (κ → ℝ)) (γ : ℝ → (ι → ℝ)) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    timeAverage T (fun t ↦
      (γ t i - avgEquilibrium A B T u i) * (γ t j - avgEquilibrium A B T u j))

theorem orbitCovariance_def [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (T : ℝ) (u : ℝ → (κ → ℝ)) (γ : ℝ → (ι → ℝ)) :
    orbitCovariance A B T u γ =
      Matrix.of fun i j ↦
        timeAverage T (fun t ↦
          (γ t i - avgEquilibrium A B T u i) * (γ t j - avgEquilibrium A B T u j)) := by
  rfl

@[simp]
theorem orbitCovariance_apply [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (T : ℝ) (u : ℝ → (κ → ℝ)) (γ : ℝ → (ι → ℝ)) (i j : ι) :
    orbitCovariance A B T u γ i j =
      timeAverage T (fun t ↦
        (γ t i - avgEquilibrium A B T u i) * (γ t j - avgEquilibrium A B T u j)) := by
  rfl

theorem isSymm_orbitCovariance [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (T : ℝ) (u : ℝ → (κ → ℝ)) (γ : ℝ → (ι → ℝ)) :
    (orbitCovariance A B T u γ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, orbitCovariance_apply, mul_comm]

/-! ### Gradient, Hessian, Bregman divergence, quadratic output, and frequency response -/

/-- The coordinate gradient vector $\nabla h(x) \in \iota \to \mathbb R$ of a scalar output function
$h : (\iota \to \mathbb R) \to \mathbb R$. -/
noncomputable def gradVec [DecidableEq ι] (h : (ι → ℝ) → ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ fderiv ℝ h x (Pi.single i 1)

theorem gradVec_def [DecidableEq ι] (h : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    gradVec h x = fun i ↦ fderiv ℝ h x (Pi.single i 1) := by
  rfl

@[simp]
theorem gradVec_apply [DecidableEq ι] (h : (ι → ℝ) → ℝ) (x : ι → ℝ) (i : ι) :
    gradVec h x i = fderiv ℝ h x (Pi.single i 1) := by
  rfl

@[simp]
theorem dotProduct_gradVec [Fintype ι] [DecidableEq ι] (h : (ι → ℝ) → ℝ) (x v : ι → ℝ) :
    dotProduct (gradVec h x) v = fderiv ℝ h x v := by
  have hv : ∑ i : ι, v i • (Pi.single i (1 : ℝ) : ι → ℝ) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← hv, map_sum]
  simp only [dotProduct, gradVec_apply, map_smul, smul_eq_mul, mul_comm]

/-- The coordinate Hessian matrix $\nabla^2 h(x) \in \mathrm{Matrix}\,\iota\,\iota\,\mathbb R$ of a
scalar output function $h : (\iota \to \mathbb R) \to \mathbb R$. -/
noncomputable def hessianMatrix [DecidableEq ι]
    (h : (ι → ℝ) → ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ h) x (Pi.single i 1) (Pi.single j 1)

theorem hessianMatrix_def [DecidableEq ι]
    (h : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    hessianMatrix h x =
      Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ h) x (Pi.single i 1) (Pi.single j 1) := by
  rfl

@[simp]
theorem hessianMatrix_apply [DecidableEq ι]
    (h : (ι → ℝ) → ℝ) (x : ι → ℝ) (i j : ι) :
    hessianMatrix h x i j = fderiv ℝ (fderiv ℝ h) x (Pi.single i 1) (Pi.single j 1) := by
  rfl

/-- The quadratic form $v^\top \nabla^2 h(x) w$ equals the second Fréchet derivative
$\mathrm{fderiv}\,\mathbb R\,(\mathrm{fderiv}\,\mathbb R\,h)\,x\,v\,w$. -/
theorem dotProduct_mulVec_hessianMatrix [Fintype ι] [DecidableEq ι]
    (h : (ι → ℝ) → ℝ) (x v w : ι → ℝ) :
    dotProduct v ((hessianMatrix h x).mulVec w) = fderiv ℝ (fderiv ℝ h) x v w := by
  have hv : ∑ i : ι, v i • (Pi.single i (1 : ℝ) : ι → ℝ) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hw : ∑ j : ι, w j • (Pi.single j (1 : ℝ) : ι → ℝ) = w := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← hv, ← hw]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
    hessianMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The Bregman divergence $D_g(x, z) := g(x) - g(z) - (\nabla g(z))^\top (x - z)$ associated with
$g : (\iota \to \mathbb R) \to \mathbb R$ (`main.tex`, Eq. (13)). -/
noncomputable def bregmanDivergence [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → ℝ) (x z : ι → ℝ) : ℝ :=
  g x - g z - dotProduct (gradVec g z) (x - z)

theorem bregmanDivergence_def [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → ℝ) (x z : ι → ℝ) :
    bregmanDivergence g x z = g x - g z - dotProduct (gradVec g z) (x - z) := by
  rfl

@[simp]
theorem bregmanDivergence_eq_fderiv [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → ℝ) (x z : ι → ℝ) :
    bregmanDivergence g x z = g x - g z - fderiv ℝ g z (x - z) := by
  simp [bregmanDivergence]

theorem bregmanDivergence_self [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    bregmanDivergence g x x = 0 := by
  simp

/-- The quadratic output mapping $h(z) = z^\top Q z$ (`main.tex`, Eq. (15)). -/
def quadOutput [Fintype ι] (Q : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ :=
  dotProduct z (Q.mulVec z)

theorem quadOutput_def [Fintype ι] (Q : Matrix ι ι ℝ) (z : ι → ℝ) :
    quadOutput Q z = dotProduct z (Q.mulVec z) := by
  rfl

@[simp]
theorem quadOutput_apply [Fintype ι] (Q : Matrix ι ι ℝ) (z : ι → ℝ) :
    quadOutput Q z = dotProduct z (Q.mulVec z) := by
  rfl

theorem quadOutput_zero [Fintype ι] (Q : Matrix ι ι ℝ) :
    quadOutput Q 0 = 0 := by
  simp

/-- The input-to-state transfer function $G(s) := (s I_n - A)^{-1} B$ of $\dot x = A x + B u$
(`main.tex`, Eq. (18)). -/
noncomputable def transferMatrix [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (s : ℂ) : Matrix ι κ ℂ :=
  (s • (1 : Matrix ι ι ℂ) - A.map Complex.ofRealHom)⁻¹ * B.map Complex.ofRealHom

theorem transferMatrix_def [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (s : ℂ) :
    transferMatrix A B s =
      (s • (1 : Matrix ι ι ℂ) - A.map Complex.ofRealHom)⁻¹ * B.map Complex.ofRealHom := by
  rfl

/-- Real part of a complex matrix. -/
def complexMatrixRe {m n : Type*} (M : Matrix m n ℂ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ (M i j).re

theorem complexMatrixRe_def {m n : Type*} (M : Matrix m n ℂ) :
    complexMatrixRe M = Matrix.of fun i j ↦ (M i j).re := by
  rfl

@[simp]
theorem complexMatrixRe_apply {m n : Type*} (M : Matrix m n ℂ) (i : m) (j : n) :
    complexMatrixRe M i j = (M i j).re := by
  rfl

/-- Imaginary part of a complex matrix. -/
def complexMatrixIm {m n : Type*} (M : Matrix m n ℂ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ (M i j).im

theorem complexMatrixIm_def {m n : Type*} (M : Matrix m n ℂ) :
    complexMatrixIm M = Matrix.of fun i j ↦ (M i j).im := by
  rfl

@[simp]
theorem complexMatrixIm_apply {m n : Type*} (M : Matrix m n ℂ) (i : m) (j : n) :
    complexMatrixIm M i j = (M i j).im := by
  rfl

/-- The frequency-domain gain matrix
$H(\omega) := \mathrm{Re}(G^*(\mathrm{i}\omega) Q G(\mathrm{i}\omega))$
(`main.tex`, Proposition 9, Proposition 11, and Section II-C.2, line 1267). -/
noncomputable def freqGainMatrix [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ) (ω : ℝ) : Matrix κ κ ℝ :=
  complexMatrixRe
    ((transferMatrix A B (Complex.I * (ω : ℂ)))ᴴ * Q.map Complex.ofRealHom *
      transferMatrix A B (Complex.I * (ω : ℂ)))

theorem freqGainMatrix_def [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ) (ω : ℝ) :
    freqGainMatrix A B Q ω =
      complexMatrixRe
        ((transferMatrix A B (Complex.I * (ω : ℂ)))ᴴ * Q.map Complex.ofRealHom *
          transferMatrix A B (Complex.I * (ω : ℂ))) := by
  rfl

/-- The multi-harmonic periodic control
$v(t) = \bar v + \sum_{k \in \mathbb K} c^k \sin(k \omega t + \eta_k)$ (`main.tex`, Eq. (19)). -/
noncomputable def harmonicControl (vBar : κ → ℝ) (K : Finset ℕ) (ω : ℝ)
    (c : ℕ → (κ → ℝ)) (η : ℕ → ℝ) (t : ℝ) : κ → ℝ :=
  vBar + ∑ k ∈ K, Real.sin ((k : ℝ) * ω * t + η k) • c k

theorem harmonicControl_def (vBar : κ → ℝ) (K : Finset ℕ) (ω : ℝ)
    (c : ℕ → (κ → ℝ)) (η : ℕ → ℝ) (t : ℝ) :
    harmonicControl vBar K ω c η t =
      vBar + ∑ k ∈ K, Real.sin ((k : ℝ) * ω * t + η k) • c k := by
  rfl

@[simp]
theorem harmonicControl_apply (vBar : κ → ℝ) (K : Finset ℕ) (ω : ℝ)
    (c : ℕ → (κ → ℝ)) (η : ℕ → ℝ) (t : ℝ) (j : κ) :
    harmonicControl vBar K ω c η t j =
      vBar j + ∑ k ∈ K, Real.sin ((k : ℝ) * ω * t + η k) * c k j := by
  simp [harmonicControl, Finset.sum_apply]

/-- The entrained $T$-periodic state response corresponding to `harmonicControl`:
$\gamma^v(t) = e^{\bar v} + \sum_{k \in \mathbb K} \mathrm{Im}(e^{\mathrm{i}(k\omega t +
\eta_k)} G(\mathrm{i}k\omega)) c^k$ (`main.tex`, proof of Proposition 9, line 1144). -/
noncomputable def harmonicOrbit [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (vBar : κ → ℝ) (K : Finset ℕ) (ω : ℝ) (c : ℕ → (κ → ℝ)) (η : ℕ → ℝ) (t : ℝ) : ι → ℝ :=
  equilibrium A B vBar +
    ∑ k ∈ K,
      (complexMatrixIm
        (Complex.exp (Complex.I * (((k : ℝ) * ω * t + η k : ℝ) : ℂ)) •
          transferMatrix A B (Complex.I * ((k : ℝ) * ω : ℝ)))).mulVec (c k)

theorem harmonicOrbit_def [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (vBar : κ → ℝ) (K : Finset ℕ) (ω : ℝ) (c : ℕ → (κ → ℝ)) (η : ℕ → ℝ) (t : ℝ) :
    harmonicOrbit A B vBar K ω c η t =
      equilibrium A B vBar +
        ∑ k ∈ K,
          (complexMatrixIm
            (Complex.exp (Complex.I * (((k : ℝ) * ω * t + η k : ℝ) : ℂ)) •
              transferMatrix A B (Complex.I * ((k : ℝ) * ω : ℝ)))).mulVec (c k) := by
  rfl

/-! ### Controllable Subspace Invariance (Eq. (4)) & Orbit Uniqueness -/

/-- When $A$ is invertible, $A^{-1}$ preserves the controllable subspace
$\mathcal C = \mathrm{Matrix.reachableSubmodule}\,A\,B$. -/
theorem inv_mulVec_mem_reachableSubmodule [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : IsUnit A.det)
    (B : Matrix ι κ ℝ) {x : ι → ℝ} (hx : x ∈ Matrix.reachableSubmodule A B) :
    (A⁻¹).mulVec x ∈ Matrix.reachableSubmodule A B := by
  let C := Matrix.reachableSubmodule A B
  have hinv : ∀ y ∈ C, A.mulVecLin y ∈ C := fun y hy ↦
    Matrix.map_mulVecLin_reachableSubmodule_le A B (Submodule.mem_map_of_mem hy)
  let f : C →ₗ[ℝ] C := A.mulVecLin.restrict hinv
  have hinj : Function.Injective f := by
    intro y₁ y₂ hfy
    ext1
    have hmul : A.mulVec y₁.1 = A.mulVec y₂.1 := congrArg Subtype.val hfy
    have h1 := congrArg (A⁻¹).mulVec hmul
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA] using h1
  have hsurj : Function.Surjective f := LinearMap.surjective_of_injective hinj
  obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
  have hAy : A.mulVec y.1 = x := congrArg Subtype.val hy
  have hy_eq : (A⁻¹).mulVec x = y.1 := by
    rw [← hAy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
  rw [hy_eq]
  exact y.2

/-- **First part of Eq. (4)**: the equilibrium $e^{\bar u} = -A^{-1} B \bar u$
lies in the controllable subspace $\mathcal C = \mathrm{Matrix.reachableSubmodule}\,A\,B$
(`main.tex`, line 296). -/
theorem equilibrium_mem_reachableSubmodule [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix ι κ ℝ) (uBar : κ → ℝ) :
    equilibrium A B uBar ∈ Matrix.reachableSubmodule A B := by
  rw [equilibrium_def]
  exact Submodule.neg_mem _ (inv_mulVec_mem_reachableSubmodule hA.isUnit_det B
    (Matrix.mulVec_mem_reachableSubmodule A B uBar))

/-- **Eq. (4) for the averaged equilibrium**: $e^{\bar v} \in \mathcal C$
(`main.tex`, Eq. (4)). -/
theorem avgEquilibrium_mem_reachableSubmodule [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix ι κ ℝ) (T : ℝ) (v : ℝ → (κ → ℝ)) :
    avgEquilibrium A B T v ∈ Matrix.reachableSubmodule A B :=
  equilibrium_mem_reachableSubmodule hA B (timeAverage T v)

private lemma isBounded_range_of_periodic_continuous {F : Type*} [PseudoMetricSpace F]
    {f : ℝ → F} {T : ℝ} (hT : 0 < T) (hper : Function.Periodic f T) (hcont : Continuous f) :
    Bornology.IsBounded (Set.range f) := by
  have hsub : Set.range f ⊆ f '' Set.Icc 0 T := by
    rintro _ ⟨t, rfl⟩
    refine ⟨t - ⌊t / T⌋ • T, ⟨?_, ?_⟩, ?_⟩
    · rw [zsmul_eq_mul, sub_nonneg]
      exact (le_div_iff₀ hT).1 (Int.floor_le (t / T))
    · rw [zsmul_eq_mul, sub_le_iff_le_add]
      have h1 := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one (t / T))
      linarith
    · simpa [sub_eq_add_neg, ← neg_zsmul] using hper.zsmul (-⌊t / T⌋) t
  exact (isCompact_Icc.image hcont).isBounded.subset hsub

private lemma toEuclideanCLM_isLinearSol_of_hasDerivAt [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {g x : ℝ → (ι → ℝ)}
    (hderiv : ∀ t : ℝ, HasDerivAt x (A.mulVec (x t) + g t) t) :
    ODE.IsLinearSol (Matrix.toEuclideanCLM (𝕜 := ℝ) A)
      (fun t ↦ (WithLp.equiv 2 (ι → ℝ)).symm (g t))
      (fun t ↦ (WithLp.equiv 2 (ι → ℝ)).symm (x t)) := by
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm
  rw [ODE.isLinearSol_iff]
  intro t
  have h1 :=
    (e : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι).hasFDerivAt.comp_hasDerivAt t (hderiv t)
  have h2 : (e : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι) (A.mulVec (x t) + g t) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A ((WithLp.equiv 2 (ι → ℝ)).symm (x t)) +
        (WithLp.equiv 2 (ι → ℝ)).symm (g t) := by
    rw [map_add]
    exact congrArg (· + (WithLp.equiv 2 (ι → ℝ)).symm (g t))
      (Matrix.toEuclideanCLM_toLp A (x t)).symm
  rw [h2] at h1
  exact h1

/-- **Uniqueness of the entrained $T$-periodic orbit**: when $A$ is Hurwitz and $T > 0$, the
MISO linear system $\dot x = A x + B u$ admits at most one $T$-periodic solution for a given
control input $u$ (`main.tex`, lines 280–283). -/
theorem IsPeriodicOrbit.unique_of_isHurwitzStable [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix ι κ ℝ} {T : ℝ} (hT : 0 < T) {u : ℝ → (κ → ℝ)} {γ₁ γ₂ : ℝ → (ι → ℝ)}
    (hγ₁ : IsPeriodicOrbit A B T u γ₁) (hγ₂ : IsPeriodicOrbit A B T u γ₂) :
    γ₁ = γ₂ := by
  let Aclm := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hAhyp : Aclm.IsSpectrallyHyperbolic :=
    ((Matrix.isHurwitzStable_toEuclideanCLM_iff A).2 hA).isSpectrallyHyperbolic
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm
  let δ : ℝ → EuclideanSpace ℝ ι := fun t ↦ e (γ₁ t - γ₂ t)
  have hδ_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ γ₁ s - γ₂ s)
      (A.mulVec (γ₁ t - γ₂ t) + (0 : ℝ → (ι → ℝ)) t) t := by
    intro t
    have hsub := (hγ₁.hasDerivAt t).sub (hγ₂.hasDerivAt t)
    convert hsub using 1
    simp [Matrix.mulVec_sub]
  have hδ_sol : ODE.IsLinearSol Aclm 0 δ :=
    toEuclideanCLM_isLinearSol_of_hasDerivAt A hδ_deriv
  have hδ_per : Function.Periodic δ T := fun t ↦ by
    simp [δ, hγ₁.periodic t, hγ₂.periodic t]
  have hδ_bdd : Bornology.IsBounded (Set.range δ) :=
    isBounded_range_of_periodic_continuous hT hδ_per hδ_sol.continuous
  obtain ⟨_, _, hAP, _, _, _, hα, hs, hu⟩ := hAhyp.exists_dichotomy
  have hδ_zero : δ = 0 := ODE.eq_zero_of_isLinearSol_zero_of_bdd hs hu hα hAP hδ_sol hδ_bdd
  funext t
  have ht : e (γ₁ t - γ₂ t) = 0 := congrFun hδ_zero t
  exact sub_eq_zero.1 (e.injective (ht.trans e.map_zero.symm))

/-- **Existence and uniqueness of the entrained $T$-periodic orbit**: when $A$ is Hurwitz, $T > 0$,
and $u$ is continuous and $T$-periodic, $\dot x = A x + B u$ admits a unique $T$-periodic solution
(`main.tex`, lines 280–283). -/
theorem existsUnique_isPeriodicOrbit_of_isHurwitzStable [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix ι κ ℝ) {T : ℝ} (hT : 0 < T) {u : ℝ → (κ → ℝ)}
    (hu_cont : Continuous u) (hu_per : Function.Periodic u T) :
    ∃! γ : ℝ → (ι → ℝ), IsPeriodicOrbit A B T u γ := by
  let Aclm := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hAhyp : Aclm.IsSpectrallyHyperbolic :=
    ((Matrix.isHurwitzStable_toEuclideanCLM_iff A).2 hA).isSpectrallyHyperbolic
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm
  let g : ℝ → EuclideanSpace ℝ ι := fun t ↦ e (B.mulVec (u t))
  have hg_cont : Continuous g :=
    e.continuous.comp (B.mulVecLin.toContinuousLinearMap.continuous.comp hu_cont)
  have hg_per : Function.Periodic g T := fun t ↦ by simp [g, hu_per t]
  have hg_bdd : Bornology.IsBounded (Set.range g) :=
    isBounded_range_of_periodic_continuous hT hg_per hg_cont
  obtain ⟨x, ⟨hx_sol, _, hx_per⟩, _⟩ :=
    ODE.existsUnique_bdd_isLinearSol_periodic_of_isSpectrallyHyperbolic hAhyp hg_cont hg_bdd hg_per
  have hx_orb : IsPeriodicOrbit A B T u (fun t ↦ e.symm (x t)) := by
    refine ⟨fun t ↦ by simp [hx_per t], fun t ↦ ?_⟩
    have h1 := (e.symm : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t
      ((ODE.isLinearSol_iff.1 hx_sol) t)
    have h2 : (e.symm : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ)) (Aclm (x t) + g t) =
        A.mulVec (e.symm (x t)) + B.mulVec (u t) := by
      rw [map_add]
      exact congrArg (· + B.mulVec (u t)) (Matrix.ofLp_toEuclideanCLM A (x t))
    rw [h2] at h1
    exact h1
  exact ⟨fun t ↦ e.symm (x t), hx_orb, fun γ' hγ' ↦ hγ'.unique_of_isHurwitzStable hA hT hx_orb⟩

/-- **Second part of Eq. (4)**: when $A$ is Hurwitz and $T > 0$, every
$T$-periodic orbit $\gamma^v$ of $\dot x = A x + B v$ lies inside the controllable subspace
$\mathcal C = \mathrm{Matrix.reachableSubmodule}\,A\,B$ at every time $t \in \mathbb R$
(`main.tex`, Eq. (4), line 296). -/
theorem periodicOrbit_mem_reachableSubmodule [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix ι κ ℝ} {T : ℝ} (hT : 0 < T) {v : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B T v γ) (t : ℝ) :
    γ t ∈ Matrix.reachableSubmodule A B := by
  let C := Matrix.reachableSubmodule A B
  obtain ⟨C', hCompl⟩ := Submodule.exists_isCompl C
  let proj : (ι → ℝ) →ₗ[ℝ] C := C.projectionOnto C' hCompl
  let pLin : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := LinearMap.id - C.subtype.comp proj
  have hp_sub_mem : ∀ z : ι → ℝ, z - pLin z ∈ C := fun z ↦ by
    change z - (z - (proj z : ι → ℝ)) ∈ C
    rw [sub_sub_cancel]
    exact (proj z).2
  have hp_of_mem : ∀ {z : ι → ℝ}, z ∈ C → pLin z = 0 := fun {z} hz ↦ by
    change z - (proj (⟨z, hz⟩ : C) : ι → ℝ) = 0
    rw [Submodule.projectionOnto_apply_left hCompl ⟨z, hz⟩, sub_self]
  have hp_mem_of_zero : ∀ {z : ι → ℝ}, pLin z = 0 → z ∈ C := fun {z} hz ↦ by
    have h1 : z = (proj z : ι → ℝ) := sub_eq_zero.1 hz
    rw [h1]
    exact (proj z).2
  let q : (ι → ℝ) →L[ℝ] (ι → ℝ) := pLin.toContinuousLinearMap
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm
  let qE : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ) :=
    q.comp (e.symm : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ))
  let barA : (ι → ℝ) →L[ℝ] (ι → ℝ) := q.comp A.mulVecLin.toContinuousLinearMap
  let Aclm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hqA_vec : ∀ z : ι → ℝ, q (A.mulVec z) = barA (q z) := by
    intro z
    have hAmem : A.mulVec (z - q z) ∈ C :=
      Matrix.map_mulVecLin_reachableSubmodule_le A B (Submodule.mem_map_of_mem (hp_sub_mem z))
    have hzero : q (A.mulVec (z - q z)) = 0 := hp_of_mem hAmem
    rw [Matrix.mulVec_sub, map_sub] at hzero
    exact sub_eq_zero.1 hzero
  have hqA : ∀ x : EuclideanSpace ℝ ι, qE (Aclm x) = barA (qE x) := by
    intro x
    have hAx : e.symm (Aclm x) = A.mulVec (e.symm x) := Matrix.ofLp_toEuclideanCLM A x
    change q (e.symm (Aclm x)) = barA (q (e.symm x))
    rw [hAx, hqA_vec]
  let y : ℝ → (ι → ℝ) := fun s ↦ q (γ s)
  have hy_sol : ODE.IsLinearSol barA 0 y := by
    rw [ODE.isLinearSol_iff]
    intro s
    have h1 := q.hasFDerivAt.comp_hasDerivAt s (hγ.hasDerivAt s)
    have hBv : q (B.mulVec (v s)) = 0 :=
      hp_of_mem (Matrix.mulVec_mem_reachableSubmodule A B (v s))
    have h2 : q (A.mulVec (γ s) + B.mulVec (v s)) = barA (y s) + (0 : ℝ → (ι → ℝ)) s := by
      rw [map_add, hBv, add_zero, hqA_vec, Pi.zero_apply, add_zero]
    rw [h2] at h1
    exact h1
  have hy_eq : ∀ k : ℕ, y t = qE (NormedSpace.exp (((k : ℝ) * T) • Aclm) (e (γ t))) := by
    intro k
    let t₀ : ℝ := t - (k : ℝ) * T
    have hper_k : γ t₀ = γ t := by
      have := hγ.periodic.nat_mul k t₀
      simpa [t₀, sub_add_cancel] using this.symm
    obtain ⟨z, ⟨hz0, hz_sol⟩, _⟩ :=
      ODE.existsUnique_isLinearSol_at Aclm (g := 0) continuous_const (e (γ t)) t₀
    have hz_exp : z t = NormedSpace.exp (((k : ℝ) * T) • Aclm) (e (γ t)) := by
      have h1 := ODE.eq_exp_smul_of_isLinearSol_zero hz_sol t t₀
      simpa [t₀, sub_sub_cancel, hz0] using h1
    have hqz_sol : ODE.IsLinearSol barA 0 (fun s ↦ qE (z s)) := by
      rw [ODE.isLinearSol_iff]
      intro s
      have h1 := qE.hasFDerivAt.comp_hasDerivAt s ((ODE.isLinearSol_iff.1 hz_sol) s)
      have h2 : qE (Aclm (z s) + (0 : ℝ → EuclideanSpace ℝ ι) s) =
          barA (qE (z s)) + (0 : ℝ → (ι → ℝ)) s := by
        rw [Pi.zero_apply, add_zero, hqA, Pi.zero_apply, add_zero]
      rw [h2] at h1
      exact h1
    obtain ⟨_, _, huniq⟩ :=
      ODE.existsUnique_isLinearSol_at barA (g := 0) continuous_const (y t₀) t₀
    have hy_t0 : qE (z t₀) = y t₀ := by
      simp [hz0, qE, y, hper_k]
    have hy_eq_qz : y = fun s ↦ qE (z s) :=
      (huniq y ⟨rfl, hy_sol⟩).trans (huniq (fun s ↦ qE (z s)) ⟨hy_t0, hqz_sol⟩).symm
    exact (congrFun hy_eq_qz t).trans (congrArg qE hz_exp)
  have hAclm_hurwitz : Aclm.IsHurwitzStable :=
    (Matrix.isHurwitzStable_toEuclideanCLM_iff A).2 hA
  obtain ⟨K, α, _, hα, hdecay⟩ := hAclm_hurwitz.exists_exp_decay
  have htend_exp : Tendsto (fun k : ℕ ↦ NormedSpace.exp (((k : ℝ) * T) • Aclm) (e (γ t)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k : ℕ ↦ K * Real.exp (-α * ((k : ℝ) * T)) * ‖e (γ t)‖)
      (fun k ↦ ?_) ?_
    · have hkT : 0 ≤ (k : ℝ) * T := mul_nonneg (Nat.cast_nonneg k) hT.le
      calc ‖NormedSpace.exp (((k : ℝ) * T) • Aclm) (e (γ t))‖
          ≤ ‖NormedSpace.exp (((k : ℝ) * T) • Aclm)‖ * ‖e (γ t)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ K * Real.exp (-α * ((k : ℝ) * T)) * ‖e (γ t)‖ :=
            mul_le_mul_of_nonneg_right (hdecay _ hkT) (norm_nonneg _)
    · have h1 : Tendsto (fun k : ℕ ↦ -α * ((k : ℝ) * T)) atTop atBot := by
        have hpos : 0 < α * T := mul_pos hα hT
        have : Tendsto (fun k : ℕ ↦ -(α * T) * (k : ℝ)) atTop atBot :=
          (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hpos))
        convert this using 1
        ext k
        ring
      simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul K).mul_const ‖e (γ t)‖
  have htend_q : Tendsto (fun k : ℕ ↦ qE (NormedSpace.exp (((k : ℝ) * T) • Aclm) (e (γ t))))
      atTop (𝓝 0) := by
    have h0 : (0 : ι → ℝ) = qE 0 := qE.map_zero.symm
    rw [h0]
    exact (qE.continuous.tendsto 0).comp htend_exp
  have htend_const : Tendsto (fun _ : ℕ ↦ y t) atTop (𝓝 0) :=
    htend_q.congr fun k ↦ (hy_eq k).symm
  exact hp_mem_of_zero (tendsto_const_nhds_iff.1 htend_const)

/-! ### Lemma 1 (`\label{lemma:simple}`, lines 304–358) -/

/-- The integral of $\dot{\gamma}^v(t)$ over one period $[0, T]$ vanishes because $\gamma^v$ is
$T$-periodic (`main.tex`, proof of Lemma 1, lines 331–337). -/
theorem integral_deriv_eq_zero_of_isPeriodicOrbit [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {T : ℝ} {v : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B T v γ) (hv : IntervalIntegrable v volume 0 T) :
    ∫ t in (0 : ℝ)..T, (A.mulVec (γ t) + B.mulVec (v t)) = 0 := by
  have hA_int : IntervalIntegrable (fun t ↦ A.mulVec (γ t)) volume 0 T :=
    (A.mulVecLin.toContinuousLinearMap.continuous.comp hγ.continuous).intervalIntegrable 0 T
  let BL : (κ → ℝ) →L[ℝ] (ι → ℝ) := B.mulVecLin.toContinuousLinearMap
  have hB_int : IntervalIntegrable (fun t ↦ B.mulVec (v t)) volume 0 T :=
    ⟨BL.integrable_comp hv.1, BL.integrable_comp hv.2⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hγ.hasDerivAt t) (hA_int.add hB_int)]
  have hper : γ T = γ 0 := by simpa using hγ.periodic 0
  exact sub_eq_zero.2 hper

/-- Averaging the ODE $\dot{\gamma}^v(t) = A \gamma^v(t) + B v(t)$ over one period gives
$A \overline{\gamma^v} + B \bar v = 0$ (`main.tex`, proof of Lemma 1, lines 338–342). -/
theorem mulVec_timeAverage_add_mulVec_timeAverage_eq_zero [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    {T : ℝ} {v : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B T v γ) (hv : IntervalIntegrable v volume 0 T) :
    A.mulVec (timeAverage T γ) + B.mulVec (timeAverage T v) = 0 := by
  have hA_int : IntervalIntegrable (fun t ↦ A.mulVec (γ t)) volume 0 T :=
    (A.mulVecLin.toContinuousLinearMap.continuous.comp hγ.continuous).intervalIntegrable 0 T
  let BL : (κ → ℝ) →L[ℝ] (ι → ℝ) := B.mulVecLin.toContinuousLinearMap
  have hB_int : IntervalIntegrable (fun t ↦ B.mulVec (v t)) volume 0 T :=
    ⟨BL.integrable_comp hv.1, BL.integrable_comp hv.2⟩
  rw [mulVec_timeAverage A T (hγ.intervalIntegrable 0 T), mulVec_timeAverage B T hv,
    ← timeAverage_add hA_int hB_int]
  change T⁻¹ • ∫ t in (0 : ℝ)..T, (A.mulVec (γ t) + B.mulVec (v t)) = 0
  rw [integral_deriv_eq_zero_of_isPeriodicOrbit hγ hv, smul_zero]

/-- Equation (7) (`main.tex`, line 344): $\overline{\gamma^v} = -A^{-1} B \bar v$. -/
theorem timeAverage_periodicOrbit_eq_neg_inv_mulVec [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix ι κ ℝ} {T : ℝ} {v : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B T v γ) (hv : IntervalIntegrable v volume 0 T) :
    timeAverage T γ = -(A⁻¹).mulVec (B.mulVec (timeAverage T v)) := by
  have hsum := mulVec_timeAverage_add_mulVec_timeAverage_eq_zero hγ hv
  have hAγ : A.mulVec (timeAverage T γ) = -B.mulVec (timeAverage T v) :=
    eq_neg_of_add_eq_zero_left hsum
  have hinv := congrArg (A⁻¹).mulVec hAγ
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul A hA.isUnit_det, Matrix.one_mulVec] at hinv
  exact hinv

/-- **Lemma 1 (`\label{lemma:simple}`, `main.tex`, lines 304–312)**:
For a stable linear system $\dot x = A x + B u$, the time average of the entrained $T$-periodic
orbit equals the equilibrium corresponding to the averaged input:
$$\frac{1}{T}\int_0^T \gamma^v(t)\,dt = e^{\bar v}.$$ -/
theorem lemma_1_timeAverage_periodicOrbit_eq_avgEquilibrium [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable)
    {B : Matrix ι κ ℝ} {T : ℝ} {v : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B T v γ) (hv : IntervalIntegrable v volume 0 T) :
    timeAverage T γ = avgEquilibrium A B T v := by
  rw [avgEquilibrium_def, equilibrium_def]
  exact timeAverage_periodicOrbit_eq_neg_inv_mulVec hA hγ hv

end Papers.arxiv_2606_23149

end
