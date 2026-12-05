module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua C Chang, "Solving linear-rate ODE
   hierarchies (like master equations) using closures and operator splitting", arXiv:2605.17186,
   https://arxiv.org/abs/2605.17186. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_17186/README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Matrix-Valued Telegraph Characteristic and Repaired Matrix Multiplier

Matrix-to-operator bridge (`mulVecCLM`), scalar-drift characteristic `Φ_t(z)` (`telegraphPhi`),
and the repaired right-multiplied matrix multiplier `K_t(z)` (`telegraphMatK`) via
`TauCeti.dysonSeries` (`cor:matrix_recursion`, `sec:matrix`), establishing its cocycle flow law,
polynomial Dyson coefficient expansion, spatial differentiability, and matrix PDE
`∂_t K = (A + z B) K + μ (1 - z) ∂_z K`, from Joshua C. Chang, *"Solving linear-rate ODE
hierarchies (like master equations) using closures and operator splitting"* (`arXiv:2605.17186`).

## Main declarations

- `Papers.arxiv_2605_17186.mulVecCLM`: canonical embedding of `Matrix ι ι ℝ` into
  `(ι → ℝ) →L[ℝ] (ι → ℝ)`.
- `Papers.arxiv_2605_17186.telegraphPhi`: scalar-drift characteristic `1 - (1 - z) exp(-μ t)`.
- `Papers.arxiv_2605_17186.telegraphGenCLM`, `Papers.arxiv_2605_17186.telegraphMatK`:
  repaired right-multiplied matrix multiplier solving `dK_t/dt = K_t (A + Φ_t(z) B)`.
- `Papers.arxiv_2605_17186.telegraphMatK_add`, `Papers.arxiv_2605_17186.telegraphMatK_pde`:
  cocycle flow law and matrix first-order PDE.

## Formalization Notes

- **`cor:matrix_recursion` and `eq:telegraph_cm`**: this module implements the repaired
  right-multiplied ODE `dK_t/dt = K_t (A + Φ_t(z) B)`; comparison with the paper's printed
  left-multiplied ODE and the Peccoud–Ycart third-derivative witness appear in
  `Papers.arxiv_2605_17186.MatrixTelegraphErratumAndSplit`.
-/

public section

namespace Papers.arxiv_2605_17186

open Filter Finset MeasureTheory Set
open scoped Interval Topology

/-! ### 1. Matrix-to-Operator Bridge and Scalar-Drift Characteristic -/

section MatrixOperatorBridge

variable {ι : Type*} [Fintype ι]

/-- Continuous linear map on `ι → ℝ` induced by left matrix multiplication `M.mulVec`. -/
noncomputable def mulVecCLM (M : Matrix ι ι ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)

/-- Definitional expansion of `mulVecCLM`. -/
theorem mulVecCLM_def (M : Matrix ι ι ℝ) :
    mulVecCLM M = LinearMap.toContinuousLinearMap (Matrix.mulVecLin M) := (rfl)

/-- Action of `mulVecCLM M` on vectors is matrix-vector multiplication `M.mulVec v`. -/
@[simp, grind =]
theorem mulVecCLM_apply (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    mulVecCLM M v = M.mulVec v := by
  rw [mulVecCLM_def, LinearMap.coe_toContinuousLinearMap']
  rfl

/-- `mulVecCLM` sends the identity matrix to `1`. -/
@[simp, grind =]
theorem mulVecCLM_one [DecidableEq ι] :
    mulVecCLM (1 : Matrix ι ι ℝ) = 1 := by
  ext v i; simp

/-- `mulVecCLM` sends `0` to `0`. -/
@[simp, grind =]
theorem mulVecCLM_zero : mulVecCLM (0 : Matrix ι ι ℝ) = 0 := by
  ext v i; simp

/-- `mulVecCLM` is additive. -/
@[simp, grind =]
theorem mulVecCLM_add (M N : Matrix ι ι ℝ) :
    mulVecCLM (M + N) = mulVecCLM M + mulVecCLM N := by
  ext v i; simp [Matrix.add_mulVec]

/-- `mulVecCLM` preserves subtraction. -/
@[simp, grind =]
theorem mulVecCLM_sub (M N : Matrix ι ι ℝ) :
    mulVecCLM (M - N) = mulVecCLM M - mulVecCLM N := by
  ext v i; simp [Matrix.sub_mulVec]

/-- `mulVecCLM` is `ℝ`-linear in scalar multiplication. -/
@[simp, grind =]
theorem mulVecCLM_smul (c : ℝ) (M : Matrix ι ι ℝ) :
    mulVecCLM (c • M) = c • mulVecCLM M := by
  ext v i; simp [Matrix.smul_mulVec]

/-- `mulVecCLM` turns matrix multiplication into operator composition (`*`). -/
@[simp, grind =]
theorem mulVecCLM_mul (M N : Matrix ι ι ℝ) :
    mulVecCLM (M * N) = mulVecCLM M * mulVecCLM N := by
  ext v i
  simp [Matrix.mulVec_mulVec]

/-- `mulVecCLM` is injective on `Matrix ι ι ℝ`. -/
theorem mulVecCLM_injective : Function.Injective (mulVecCLM (ι := ι)) := by
  classical
  intro M N h
  ext i j
  have hv := congrFun (congrArg (fun f : (ι → ℝ) →L[ℝ] (ι → ℝ) ↦ f (Pi.single j 1)) h) i
  simpa [mulVecCLM_apply, Matrix.mulVec_single] using hv

end MatrixOperatorBridge

section TelegraphCharacteristic

/-- Scalar-drift characteristic `Φ_t(z) = 1 - (1 - z) exp(-μ t)` (`sec:matrix_pgf`). -/
noncomputable def telegraphPhi (mu t z : ℝ) : ℝ :=
  1 - (1 - z) * Real.exp (-mu * t)

/-- Definitional expansion of `telegraphPhi`. -/
theorem telegraphPhi_def (mu t z : ℝ) :
    telegraphPhi mu t z = 1 - (1 - z) * Real.exp (-mu * t) := (rfl)

/-- Initial condition `Φ_0(z) = z`. -/
@[simp, grind =]
theorem telegraphPhi_zero_time (mu z : ℝ) : telegraphPhi mu 0 z = z := by
  simp [telegraphPhi_def]

/-- Fixed point `Φ_t(1) = 1`. -/
@[simp, grind =]
theorem telegraphPhi_one (mu t : ℝ) : telegraphPhi mu t 1 = 1 := by
  simp [telegraphPhi_def]

/-- Semigroup flow law `Φ_{t + h}(z) = Φ_t(Φ_h(z))`. -/
theorem telegraphPhi_add (mu t h z : ℝ) :
    telegraphPhi mu (t + h) z = telegraphPhi mu t (telegraphPhi mu h z) := by
  simp only [telegraphPhi_def]
  have hexp : Real.exp (-mu * (t + h)) = Real.exp (-mu * h) * Real.exp (-mu * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp]; ring

/-- Time derivative `∂_t Φ_t(z) = μ (1 - Φ_t(z))`. -/
theorem hasDerivAt_telegraphPhi_time (mu t z : ℝ) :
    HasDerivAt (fun s ↦ telegraphPhi mu s z) (mu * (1 - telegraphPhi mu t z)) t := by
  have h1 : HasDerivAt (fun s ↦ -mu * s) (-mu) t := by
    simpa using (hasDerivAt_id t).const_mul (-mu)
  have h2 : HasDerivAt (fun s ↦ 1 - (1 - z) * Real.exp (-mu * s))
      (0 - (1 - z) * (Real.exp (-mu * t) * (-mu))) t :=
    (hasDerivAt_const t (1 : ℝ)).sub ((h1.exp).const_mul (1 - z))
  refine h2.congr_deriv ?_
  simp only [telegraphPhi_def]; ring

/-- Spatial derivative `∂_z Φ_t(z) = exp(-μ t)`. -/
theorem hasDerivAt_telegraphPhi_space (mu t z : ℝ) :
    HasDerivAt (fun w ↦ telegraphPhi mu t w) (Real.exp (-mu * t)) z := by
  have h1 : HasDerivAt (fun w ↦ 1 - (1 - w) * Real.exp (-mu * t))
      (0 - (0 - 1) * Real.exp (-mu * t)) z :=
    (hasDerivAt_const z (1 : ℝ)).sub
      (((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).mul_const (Real.exp (-mu * t)))
  refine h1.congr_deriv ?_
  ring

/-- Characteristic transport PDE `∂_t Φ = μ (1 - z) ∂_z Φ`. -/
theorem telegraphPhi_pde (mu t z : ℝ) :
    deriv (fun s ↦ telegraphPhi mu s z) t =
      mu * (1 - z) * deriv (fun w ↦ telegraphPhi mu t w) z := by
  rw [(hasDerivAt_telegraphPhi_time mu t z).deriv,
    (hasDerivAt_telegraphPhi_space mu t z).deriv, telegraphPhi_def]
  ring

/-- Power-series coefficient `[z^k] Φ_t(z)` (`φ_0 = 1 - exp(-μ t)`, `φ_1 = exp(-μ t)`). -/
noncomputable def telegraphPhiCoeff (mu t : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 - Real.exp (-mu * t) else if k = 1 then Real.exp (-mu * t) else 0

/-- Definitional expansion of `telegraphPhiCoeff`. -/
theorem telegraphPhiCoeff_def (mu t : ℝ) (k : ℕ) :
    telegraphPhiCoeff mu t k =
      if k = 0 then 1 - Real.exp (-mu * t) else if k = 1 then Real.exp (-mu * t) else 0 := (rfl)

/-- Constant coefficient `[z^0] Φ_t(z) = 1 - exp(-μ t)`. -/
@[simp, grind =]
theorem telegraphPhiCoeff_zero (mu t : ℝ) :
    telegraphPhiCoeff mu t 0 = 1 - Real.exp (-mu * t) := by
  simp [telegraphPhiCoeff_def]

/-- Linear coefficient `[z^1] Φ_t(z) = exp(-μ t)`. -/
@[simp, grind =]
theorem telegraphPhiCoeff_one (mu t : ℝ) :
    telegraphPhiCoeff mu t 1 = Real.exp (-mu * t) := by
  simp [telegraphPhiCoeff_def]

/-- Higher coefficients `[z^k] Φ_t(z)` (`k ≥ 2`) vanish identically. -/
@[simp, grind =]
theorem telegraphPhiCoeff_of_two_le (mu t : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    telegraphPhiCoeff mu t k = 0 := by
  rw [telegraphPhiCoeff_def]
  simp [show k ≠ 0 by omega, show k ≠ 1 by omega]

/-- Affine form `Φ_t(z) = (1 - exp(-μ t)) + z * exp(-μ t)`. -/
theorem telegraphPhi_eq_linear (mu t z : ℝ) :
    telegraphPhi mu t z = (1 - Real.exp (-mu * t)) + z * Real.exp (-mu * t) := by
  rw [telegraphPhi_def]; ring

end TelegraphCharacteristic

/-! ### 2. Repaired Right-Multiplied Matrix Multiplier, Cocycle Law, and Matrix PDE -/

section TelegraphMatrixMultiplier

variable {ι : Type*}

/-- Time-dependent operator path `A + Φ_t(z) B` driving the matrix multiplier. -/
noncomputable def telegraphGenCLM (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu t z : ℝ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  A + telegraphPhi mu t z • B

/-- Definitional expansion of `telegraphGenCLM`. -/
theorem telegraphGenCLM_def (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu t z : ℝ) :
    telegraphGenCLM A B mu t z = A + telegraphPhi mu t z • B := (rfl)

/-- Constant-in-`z` part `A + (1 - exp(-μ t)) B` of `telegraphGenCLM`. -/
noncomputable def telegraphGenP (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu t : ℝ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  A + (1 - Real.exp (-mu * t)) • B

/-- Definitional expansion of `telegraphGenP`. -/
theorem telegraphGenP_def (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu t : ℝ) :
    telegraphGenP A B mu t = A + (1 - Real.exp (-mu * t)) • B := (rfl)

/-- Linear-in-`z` part `exp(-μ t) B` of `telegraphGenCLM`. -/
noncomputable def telegraphGenQ (B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu t : ℝ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  Real.exp (-mu * t) • B

/-- Definitional expansion of `telegraphGenQ`. -/
theorem telegraphGenQ_def (B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu t : ℝ) :
    telegraphGenQ B mu t = Real.exp (-mu * t) • B := (rfl)

/-- Continuity of `telegraphGenP A B mu`. -/
theorem continuous_telegraphGenP (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) :
    Continuous (telegraphGenP A B mu) := by
  change Continuous fun t ↦ A + (1 - Real.exp (-mu * t)) • B; fun_prop

/-- Continuity of `telegraphGenQ B mu`. -/
theorem continuous_telegraphGenQ (B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) :
    Continuous (telegraphGenQ B mu) := by
  change Continuous fun t ↦ Real.exp (-mu * t) • B; fun_prop

/-- Affine decomposition `telegraphGenCLM A B mu t z = telegraphGenP A B mu t + z • telegraphGenQ`.
-/
theorem telegraphGenCLM_eq_linear (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu t z : ℝ) :
    telegraphGenCLM A B mu t z = telegraphGenP A B mu t + z • telegraphGenQ B mu t := by
  rw [telegraphGenCLM_def, telegraphGenP_def, telegraphGenQ_def, telegraphPhi_eq_linear]
  ext v i
  simp only [add_apply, smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Continuity of `s ↦ telegraphGenCLM A B mu s z`. -/
theorem continuous_telegraphGenCLM (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu z : ℝ) :
    Continuous fun s ↦ telegraphGenCLM A B mu s z := by
  simp only [telegraphGenCLM_def, telegraphPhi_def]
  fun_prop

variable [Fintype ι]

/-- **Repaired right-multiplied matrix multiplier** (`cor:matrix_recursion`, `eq:telegraph_cm`),
solving `dK_t/dt = K_t (A + Φ_t(z) B)` with `K_0(z) = 1`. -/
noncomputable def telegraphMatK (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu t z : ℝ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  TauCeti.dysonSeries (fun s ↦ telegraphGenCLM A B mu s z) t

/-- Definitional expansion of `telegraphMatK`. -/
theorem telegraphMatK_def (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu t z : ℝ) :
    telegraphMatK A B mu t z = TauCeti.dysonSeries (fun s ↦ telegraphGenCLM A B mu s z) t := (rfl)

/-- Initial condition `K_0(z) = 1`. -/
@[simp, grind =]
theorem telegraphMatK_zero (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu z : ℝ) :
    telegraphMatK A B mu 0 z = 1 :=
  TauCeti.dysonSeries_zero _

/-- Right-multiplied ODE `dK_t/dt = K_t (A + Φ_t(z) B)`. -/
theorem hasDerivAt_telegraphMatK_time (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu t z : ℝ) :
    HasDerivAt (fun s ↦ telegraphMatK A B mu s z)
      (telegraphMatK A B mu t z * telegraphGenCLM A B mu t z) t :=
  TauCeti.hasDerivAt_dysonSeries (continuous_telegraphGenCLM A B mu z) t

/-- **Cocycle flow law** for the repaired matrix multiplier:
`K_{t + h}(z) = K_h(z) * K_t(Φ_h(z))`. -/
theorem telegraphMatK_add (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu t h z : ℝ) :
    telegraphMatK A B mu (t + h) z =
      telegraphMatK A B mu h z * telegraphMatK A B mu t (telegraphPhi mu h z) := by
  let f : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun s ↦ telegraphMatK A B mu (s + h) z
  have hf : ∀ s, HasDerivAt f (f s * telegraphGenCLM A B mu s (telegraphPhi mu h z)) s := by
    intro s
    have hd := (hasDerivAt_telegraphMatK_time A B mu (s + h) z).comp_add_const s h
    have hphi : telegraphGenCLM A B mu (s + h) z =
        telegraphGenCLM A B mu s (telegraphPhi mu h z) := by
      simp only [telegraphGenCLM_def, telegraphPhi_add]
    simpa [f, hphi] using hd
  have heq := TauCeti.eq_mul_dysonSeries (continuous_telegraphGenCLM A B mu (telegraphPhi mu h z))
    hf t
  simpa [f, telegraphMatK_def] using heq

/-- Polynomial-in-`z` coefficient `[z^k]` of the `n`-th Dyson integral
`dysonTerm (fun s ↦ telegraphGenCLM A B mu s z) n t`. -/
noncomputable def telegraphDysonPolyCoeff (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) :
    ℕ → ℕ → ℝ → ((ι → ℝ) →L[ℝ] (ι → ℝ))
  | 0, k, _ => if k = 0 then 1 else 0
  | n + 1, k, t =>
    (∫ s in (0 : ℝ)..t, telegraphDysonPolyCoeff A B mu n k s * telegraphGenP A B mu s) +
      if 1 ≤ k then
        ∫ s in (0 : ℝ)..t, telegraphDysonPolyCoeff A B mu n (k - 1) s * telegraphGenQ B mu s
      else 0

/-- Base step `n = 0` of `telegraphDysonPolyCoeff`. -/
@[simp, grind =]
theorem telegraphDysonPolyCoeff_zero (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) (k : ℕ) (t : ℝ) :
    telegraphDysonPolyCoeff A B mu 0 k t = if k = 0 then 1 else 0 := (rfl)

/-- Inductive step `n + 1` of `telegraphDysonPolyCoeff`. -/
theorem telegraphDysonPolyCoeff_succ (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) (n k : ℕ) (t : ℝ) :
    telegraphDysonPolyCoeff A B mu (n + 1) k t =
      (∫ s in (0 : ℝ)..t, telegraphDysonPolyCoeff A B mu n k s * telegraphGenP A B mu s) +
        if 1 ≤ k then
          ∫ s in (0 : ℝ)..t, telegraphDysonPolyCoeff A B mu n (k - 1) s * telegraphGenQ B mu s
        else 0 := (rfl)

/-- `telegraphDysonPolyCoeff` vanishes when `n < k`. -/
theorem telegraphDysonPolyCoeff_eq_zero_of_lt (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ)
    {n k : ℕ} (h : n < k) (t : ℝ) :
    telegraphDysonPolyCoeff A B mu n k t = 0 := by
  induction n generalizing k t with
  | zero => simp [show k ≠ 0 by omega]
  | succ n ih =>
    have h1 : ∀ s, telegraphDysonPolyCoeff A B mu n k s * telegraphGenP A B mu s = 0 := fun s ↦ by
      rw [ih (by omega) s, zero_mul]
    have h2 : ∀ s, telegraphDysonPolyCoeff A B mu n (k - 1) s * telegraphGenQ B mu s = 0 :=
      fun s ↦ by rw [ih (by omega) s, zero_mul]
    simp [telegraphDysonPolyCoeff_succ, h1, h2]

/-- At `t = 0`, `telegraphDysonPolyCoeff A B mu n k 0` is `1` iff `n = 0 ∧ k = 0`. -/
@[simp, grind =]
theorem telegraphDysonPolyCoeff_zero_time (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) (n k : ℕ) :
    telegraphDysonPolyCoeff A B mu n k 0 = if n = 0 ∧ k = 0 then 1 else 0 := by
  rcases n with _ | n
  · by_cases hk : k = 0 <;> simp [hk]
  · rw [telegraphDysonPolyCoeff_succ]; simp

/-- Continuity of `t ↦ telegraphDysonPolyCoeff A B mu n k t`. -/
theorem continuous_telegraphDysonPolyCoeff (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ) (n k : ℕ) :
    Continuous (telegraphDysonPolyCoeff A B mu n k) := by
  have hP := continuous_telegraphGenP A B mu
  have hQ := continuous_telegraphGenQ B mu
  induction n generalizing k with
  | zero =>
    rw [show telegraphDysonPolyCoeff A B mu 0 k = fun _ ↦ if k = 0 then 1 else 0 from
      funext fun t ↦ telegraphDysonPolyCoeff_zero A B mu k t]
    exact continuous_const
  | succ n ih =>
    have hc1 : Continuous fun t ↦
        ∫ s in (0 : ℝ)..t, telegraphDysonPolyCoeff A B mu n k s * telegraphGenP A B mu s :=
      intervalIntegral.continuous_primitive
        (fun _ _ ↦ ((ih k).mul hP).intervalIntegrable _ _) 0
    have hc2 : Continuous fun t ↦ if 1 ≤ k then
        ∫ s in (0 : ℝ)..t, telegraphDysonPolyCoeff A B mu n (k - 1) s * telegraphGenQ B mu s
        else 0 := by
      by_cases hk : 1 ≤ k
      · simp only [hk, ↓reduceIte]
        exact intervalIntegral.continuous_primitive
          (fun _ _ ↦ ((ih (k - 1)).mul hQ).intervalIntegrable _ _) 0
      · simp only [hk, ↓reduceIte]; exact continuous_const
    exact hc1.add hc2

/-- Time derivative of `telegraphDysonPolyCoeff A B mu (n + 1) k`. -/
theorem hasDerivAt_telegraphDysonPolyCoeff_succ (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu : ℝ)
    (n k : ℕ) (t : ℝ) :
    HasDerivAt (telegraphDysonPolyCoeff A B mu (n + 1) k)
      (telegraphDysonPolyCoeff A B mu n k t * telegraphGenP A B mu t +
        if 1 ≤ k then telegraphDysonPolyCoeff A B mu n (k - 1) t * telegraphGenQ B mu t else 0)
      t := by
  have hP := continuous_telegraphGenP A B mu
  have hQ := continuous_telegraphGenQ B mu
  have hd1 : HasDerivAt (fun s ↦
      ∫ u in (0 : ℝ)..s, telegraphDysonPolyCoeff A B mu n k u * telegraphGenP A B mu u)
      (telegraphDysonPolyCoeff A B mu n k t * telegraphGenP A B mu t) t :=
    (((continuous_telegraphDysonPolyCoeff A B mu n k).mul hP).integral_hasStrictDerivAt 0
      t).hasDerivAt
  have hd2 : HasDerivAt (fun s ↦ if 1 ≤ k then
      ∫ u in (0 : ℝ)..s, telegraphDysonPolyCoeff A B mu n (k - 1) u * telegraphGenQ B mu u
      else 0)
      (if 1 ≤ k then telegraphDysonPolyCoeff A B mu n (k - 1) t * telegraphGenQ B mu t else 0)
      t := by
    by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte]
      exact (((continuous_telegraphDysonPolyCoeff A B mu n (k - 1)).mul
        hQ).integral_hasStrictDerivAt 0 t).hasDerivAt
    · simp only [hk, ↓reduceIte]; exact hasDerivAt_const t 0
  exact hd1.add hd2

/-- Exact polynomial expansion of `TauCeti.dysonTerm` in powers of `z`. -/
theorem dysonTerm_telegraphGen_eq_sum (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu z : ℝ)
    (n : ℕ) (t : ℝ) :
    TauCeti.dysonTerm (fun s ↦ telegraphGenCLM A B mu s z) n t =
      ∑ k ∈ Finset.range (n + 1), z ^ k • telegraphDysonPolyCoeff A B mu n k t := by
  have hP := continuous_telegraphGenP A B mu
  have hQ := continuous_telegraphGenQ B mu
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [TauCeti.dysonTerm_succ]
    have hint_eq : (fun s ↦
        TauCeti.dysonTerm (fun u ↦ telegraphGenCLM A B mu u z) n s *
          telegraphGenCLM A B mu s z) =
        fun s ↦ (∑ k ∈ Finset.range (n + 1),
          z ^ k • (telegraphDysonPolyCoeff A B mu n k s * telegraphGenP A B mu s)) +
          ∑ k ∈ Finset.range (n + 1),
            z ^ (k + 1) • (telegraphDysonPolyCoeff A B mu n k s * telegraphGenQ B mu s) := by
      funext s
      rw [ih s, telegraphGenCLM_eq_linear, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_add, smul_mul_assoc, smul_mul_smul_comm, ← pow_succ]
    have hsumP_int : IntervalIntegrable (fun s ↦ ∑ k ∈ Finset.range (n + 1),
        z ^ k • (telegraphDysonPolyCoeff A B mu n k s * telegraphGenP A B mu s)) volume 0 t :=
      (Continuous.intervalIntegrable (by
        have hc : ∀ k, Continuous fun s ↦
            z ^ k • (telegraphDysonPolyCoeff A B mu n k s * telegraphGenP A B mu s) := fun k ↦
          ((continuous_telegraphDysonPolyCoeff A B mu n k).mul hP).const_smul (z ^ k)
        fun_prop) 0 t)
    have hsumQ_int : IntervalIntegrable (fun s ↦ ∑ k ∈ Finset.range (n + 1),
        z ^ (k + 1) • (telegraphDysonPolyCoeff A B mu n k s * telegraphGenQ B mu s)) volume 0 t :=
      (Continuous.intervalIntegrable (by
        have hc : ∀ k, Continuous fun s ↦
            z ^ (k + 1) • (telegraphDysonPolyCoeff A B mu n k s * telegraphGenQ B mu s) := fun k ↦
          ((continuous_telegraphDysonPolyCoeff A B mu n k).mul hQ).const_smul (z ^ (k + 1))
        fun_prop) 0 t)
    have hiP : ∀ k ∈ Finset.range (n + 1), IntervalIntegrable
        (fun s ↦ z ^ k • (telegraphDysonPolyCoeff A B mu n k s * telegraphGenP A B mu s))
        volume 0 t := fun k _ ↦
      (((continuous_telegraphDysonPolyCoeff A B mu n k).mul hP).const_smul
        (z ^ k)).intervalIntegrable 0 t
    have hiQ : ∀ k ∈ Finset.range (n + 1), IntervalIntegrable
        (fun s ↦ z ^ (k + 1) • (telegraphDysonPolyCoeff A B mu n k s * telegraphGenQ B mu s))
        volume 0 t := fun k _ ↦
      (((continuous_telegraphDysonPolyCoeff A B mu n k).mul hQ).const_smul
        (z ^ (k + 1))).intervalIntegrable 0 t
    have hadd :
        (∫ s in (0 : ℝ)..t,
          (∑ k ∈ Finset.range (n + 1),
            z ^ k • (telegraphDysonPolyCoeff A B mu n k s * telegraphGenP A B mu s)) +
          ∑ k ∈ Finset.range (n + 1),
            z ^ (k + 1) • (telegraphDysonPolyCoeff A B mu n k s * telegraphGenQ B mu s)) =
        (∫ s in (0 : ℝ)..t, ∑ k ∈ Finset.range (n + 1),
            z ^ k • (telegraphDysonPolyCoeff A B mu n k s * telegraphGenP A B mu s)) +
          ∫ s in (0 : ℝ)..t, ∑ k ∈ Finset.range (n + 1),
            z ^ (k + 1) • (telegraphDysonPolyCoeff A B mu n k s * telegraphGenQ B mu s) :=
      intervalIntegral.integral_add hsumP_int hsumQ_int
    rw [hint_eq, hadd, intervalIntegral.integral_finsetSum hiP,
      intervalIntegral.integral_finsetSum hiQ]
    simp_rw [intervalIntegral.integral_smul]
    have hsumP :
        (∑ k ∈ Finset.range (n + 1), z ^ k •
          ∫ s in (0 : ℝ)..t, telegraphDysonPolyCoeff A B mu n k s * telegraphGenP A B mu s) =
          ∑ k ∈ Finset.range (n + 2), z ^ k •
            ∫ s in (0 : ℝ)..t, telegraphDysonPolyCoeff A B mu n k s * telegraphGenP A B mu s := by
      symm
      rw [Finset.sum_range_succ]
      have htop : ∀ s, telegraphDysonPolyCoeff A B mu n (n + 1) s * telegraphGenP A B mu s = 0 :=
        fun s ↦ by
          rw [telegraphDysonPolyCoeff_eq_zero_of_lt A B mu (Nat.lt_succ_self n) s, zero_mul]
      simp_rw [htop]
      simp
    have hsumQ :
        (∑ k ∈ Finset.range (n + 1), z ^ (k + 1) •
          ∫ s in (0 : ℝ)..t, telegraphDysonPolyCoeff A B mu n k s * telegraphGenQ B mu s) =
          ∑ k ∈ Finset.range (n + 2), z ^ k • (if 1 ≤ k then
            ∫ s in (0 : ℝ)..t, telegraphDysonPolyCoeff A B mu n (k - 1) s * telegraphGenQ B mu s
            else 0) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, smul_zero, add_zero, Nat.le_add_left,
        Nat.add_sub_cancel]
    rw [hsumP, hsumQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← smul_add]; rfl

/-- Uniform norm bound on `telegraphGenP` and `telegraphGenQ` over `|s| ≤ R`. -/
noncomputable def telegraphGenBound (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu R : ℝ) : ℝ :=
  ‖A‖ + (1 + 2 * Real.exp (|mu| * R)) * ‖B‖

/-- Definitional expansion of `telegraphGenBound`. -/
theorem telegraphGenBound_def (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu R : ℝ) :
    telegraphGenBound A B mu R = ‖A‖ + (1 + 2 * Real.exp (|mu| * R)) * ‖B‖ := (rfl)

/-- Nonnegativity of `telegraphGenBound`. -/
theorem telegraphGenBound_nonneg (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu R : ℝ) :
    0 ≤ telegraphGenBound A B mu R := by
  rw [telegraphGenBound_def]
  have hexp : 0 ≤ Real.exp (|mu| * R) := (Real.exp_pos _).le
  positivity

/-- Uniform norm bound for `telegraphGenP` and `telegraphGenQ` on `[-R, R]`. -/
theorem norm_telegraphGenPQ_le {A B : (ι → ℝ) →L[ℝ] (ι → ℝ)} {mu R : ℝ}
    {s : ℝ} (hs : |s| ≤ R) :
    ‖telegraphGenP A B mu s‖ ≤ telegraphGenBound A B mu R ∧
      ‖telegraphGenQ B mu s‖ ≤ telegraphGenBound A B mu R := by
  have hexp : Real.exp (-mu * s) ≤ Real.exp (|mu| * R) := by
    refine Real.exp_le_exp.mpr ?_
    calc -mu * s ≤ |-mu * s| := le_abs_self _
      _ = |mu| * |s| := by rw [abs_mul, abs_neg]
      _ ≤ |mu| * R := mul_le_mul_of_nonneg_left hs (abs_nonneg mu)
  have h1exp : |1 - Real.exp (-mu * s)| ≤ 1 + 2 * Real.exp (|mu| * R) := by
    calc |1 - Real.exp (-mu * s)| ≤ |(1 : ℝ)| + |Real.exp (-mu * s)| := abs_sub _ _
      _ = 1 + Real.exp (-mu * s) := by rw [abs_one, abs_of_pos (Real.exp_pos _)]
      _ ≤ 1 + 2 * Real.exp (|mu| * R) := by linarith [Real.exp_pos (|mu| * R)]
  refine ⟨?_, ?_⟩
  · calc ‖telegraphGenP A B mu s‖
        ≤ ‖A‖ + ‖(1 - Real.exp (-mu * s)) • B‖ := norm_add_le _ _
      _ = ‖A‖ + |1 - Real.exp (-mu * s)| * ‖B‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖A‖ + (1 + 2 * Real.exp (|mu| * R)) * ‖B‖ := by gcongr
  · calc ‖telegraphGenQ B mu s‖
        = Real.exp (-mu * s) * ‖B‖ := by
          rw [telegraphGenQ_def, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ (1 + 2 * Real.exp (|mu| * R)) * ‖B‖ := by gcongr; linarith [Real.exp_pos (|mu| * R)]
      _ ≤ ‖A‖ + (1 + 2 * Real.exp (|mu| * R)) * ‖B‖ := le_add_of_nonneg_left (norm_nonneg A)

/-- Binomial factorial bound on `telegraphDysonPolyCoeff A B mu n k t` for `|t| ≤ R`. -/
theorem norm_telegraphDysonPolyCoeff_le (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) {mu R : ℝ}
    (n k : ℕ) {t : ℝ} (ht : |t| ≤ R) :
    ‖telegraphDysonPolyCoeff A B mu n k t‖ ≤
      (n.choose k : ℝ) * ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ *
        (telegraphGenBound A B mu R * |t|) ^ n / (n.factorial : ℝ) := by
  set M := telegraphGenBound A B mu R
  have hM0 : 0 ≤ M := telegraphGenBound_nonneg A B mu R
  have hP := continuous_telegraphGenP A B mu
  have hQ := continuous_telegraphGenQ B mu
  induction n generalizing k t with
  | zero =>
    by_cases hk : k = 0
    · simp [hk]
    · simp only [telegraphDysonPolyCoeff_zero, hk, ↓reduceIte, norm_zero]
      positivity
  | succ n ih =>
    have hcoeff_int : ∀ (k' : ℕ) (g : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ)), Continuous g →
        (∀ s, |s| ≤ R → ‖g s‖ ≤ M) →
        ‖∫ s in (0 : ℝ)..t, telegraphDysonPolyCoeff A B mu n k' s * g s‖ ≤
          (n.choose k' : ℝ) * ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ *
            (M * |t|) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      intro k' g hgcont hgbound
      set K : ℝ := (n.choose k' : ℝ) * ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ *
        M ^ (n + 1) / (n.factorial : ℝ)
      have hK_bound : ∀ s ∈ Ι (0 : ℝ) t,
          ‖telegraphDysonPolyCoeff A B mu n k' s * g s‖ ≤ K * |s| ^ n := by
        intro s hs
        have hst : |s| ≤ |t| := by
          rcases Set.mem_uIcc.1 (Set.uIoc_subset_uIcc hs) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
            exact abs_le.2 ⟨by linarith [neg_abs_le t, abs_nonneg t],
              by linarith [le_abs_self t, abs_nonneg t]⟩
        calc ‖telegraphDysonPolyCoeff A B mu n k' s * g s‖
            ≤ ‖telegraphDysonPolyCoeff A B mu n k' s‖ * ‖g s‖ := norm_mul_le _ _
          _ ≤ ((n.choose k' : ℝ) * ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ *
              (M * |s|) ^ n / (n.factorial : ℝ)) * M :=
            mul_le_mul (ih k' (hst.trans ht)) (hgbound s (hst.trans ht))
              (norm_nonneg _) (by positivity)
          _ = K * |s| ^ n := by simp only [K]; ring
      refine (intervalIntegral.norm_integral_le_abs_of_norm_le
        (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc hK_bound)
        ((by fun_prop : Continuous fun s : ℝ ↦ K * |s| ^ n).intervalIntegrable _ _)).trans_eq ?_
      have hint : |∫ s in (0 : ℝ)..t, |s| ^ n| = |t| ^ (n + 1) / (n + 1) := by
        have h := integral_pow_abs_sub_uIoc (a := (0 : ℝ)) (b := t) (n := n)
        simp only [sub_zero] at h
        rw [intervalIntegral.abs_intervalIntegral_eq, h, abs_of_nonneg (by positivity)]
      rw [intervalIntegral.integral_const_mul, abs_mul, hint, abs_of_nonneg (by positivity),
        Nat.factorial_succ]
      simp only [K]; push_cast; field_simp; ring
    have h1 := hcoeff_int k (telegraphGenP A B mu) hP
      (fun s hs ↦ (norm_telegraphGenPQ_le (A := A) (B := B) (mu := mu) hs).1)
    have h2 : ‖if 1 ≤ k then
        ∫ s in (0 : ℝ)..t, telegraphDysonPolyCoeff A B mu n (k - 1) s * telegraphGenQ B mu s
        else 0‖ ≤
        (if 1 ≤ k then (n.choose (k - 1) : ℝ) else 0) *
          ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * (M * |t|) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      by_cases hk : 1 ≤ k
      · simp only [hk, ↓reduceIte]
        exact hcoeff_int (k - 1) (telegraphGenQ B mu) hQ
          (fun s hs ↦ (norm_telegraphGenPQ_le (A := A) (B := B) (mu := mu) hs).2)
      · simp [hk]
    calc ‖telegraphDysonPolyCoeff A B mu (n + 1) k t‖
        ≤ ‖∫ s in (0 : ℝ)..t, telegraphDysonPolyCoeff A B mu n k s * telegraphGenP A B mu s‖ +
          ‖if 1 ≤ k then
            ∫ s in (0 : ℝ)..t, telegraphDysonPolyCoeff A B mu n (k - 1) s * telegraphGenQ B mu s
            else 0‖ := norm_add_le _ _
      _ ≤ (n.choose k : ℝ) * ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ *
            (M * |t|) ^ (n + 1) / ((n + 1).factorial : ℝ) +
          (if 1 ≤ k then (n.choose (k - 1) : ℝ) else 0) *
            ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * (M * |t|) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
        add_le_add h1 h2
      _ = ((n + 1).choose k : ℝ) * ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ *
            (M * |t|) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        rcases k with _ | k
        · simp
        · simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_succ_succ,
            Nat.cast_add]; ring

/-- Spatial differentiability of `z ↦ telegraphMatK A B mu t z` on `ℝ`. -/
theorem differentiable_telegraphMatK_space (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu t : ℝ) :
    Differentiable ℝ (fun w ↦ telegraphMatK A B mu t w) := by
  intro z₀
  set Z : ℝ := |z₀| + 1
  set M : ℝ := telegraphGenBound A B mu |t|
  have hM0 : 0 ≤ M := telegraphGenBound_nonneg A B mu |t|
  let f : ℕ → ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun n w ↦
    TauCeti.dysonTerm (fun s ↦ telegraphGenCLM A B mu s w) n t
  let f' : ℕ → ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun n w ↦
    match n with
    | 0 => 0
    | m + 1 => ∑ k ∈ Finset.range (m + 1),
        (((k + 1 : ℕ) : ℝ) * w ^ k) • telegraphDysonPolyCoeff A B mu (m + 1) (k + 1) t
  have hder : ∀ n w, w ∈ Metric.ball (0 : ℝ) Z → HasDerivAt (f n) (f' n w) w := by
    intro n w _
    have hfeq : f n = fun x ↦ ∑ k ∈ Finset.range (n + 1),
        x ^ k • telegraphDysonPolyCoeff A B mu n k t :=
      funext fun x ↦ dysonTerm_telegraphGen_eq_sum A B mu x n t
    rw [hfeq]
    rcases n with _ | m
    · simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul, f']
      exact hasDerivAt_const w _
    · have hterm : HasDerivAt (fun x ↦ ∑ k ∈ Finset.range (m + 2),
          x ^ k • telegraphDysonPolyCoeff A B mu (m + 1) k t)
          (∑ k ∈ Finset.range (m + 2),
            (((k : ℝ) * w ^ (k - 1)) • telegraphDysonPolyCoeff A B mu (m + 1) k t)) w :=
        HasDerivAt.fun_sum fun k _ ↦
          ((hasDerivAt_pow k w).smul_const (telegraphDysonPolyCoeff A B mu (m + 1) k t))
      refine hterm.congr_deriv ?_
      rw [Finset.sum_range_succ']
      simp [f']
  let u : ℕ → ℝ := fun n ↦
    match n with
    | 0 => 0
    | m + 1 => ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * (M * |t|) *
        (((1 + Z) * M * |t|) ^ m / (m.factorial : ℝ))
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (Real.summable_pow_div_factorial ((1 + Z) * M * |t|)).mul_left _
  have hbound : ∀ n w, w ∈ Metric.ball (0 : ℝ) Z → ‖f' n w‖ ≤ u n := by
    intro n w hw
    rcases n with _ | m
    · simp [f', u]
    · have hwZ : |w| ≤ Z := by simpa [Real.dist_eq] using (Metric.mem_ball.1 hw).le
      have hZ0 : 0 ≤ Z := by positivity
      calc ‖f' (m + 1) w‖
          ≤ ∑ k ∈ Finset.range (m + 1),
            ‖(((k + 1 : ℕ) : ℝ) * w ^ k) • telegraphDysonPolyCoeff A B mu (m + 1) (k + 1) t‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (m + 1),
            (((k + 1 : ℕ) : ℝ) * Z ^ k) *
              (((m + 1).choose (k + 1) : ℝ) * ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ *
                (M * |t|) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
          refine mul_le_mul ?_ (norm_telegraphDysonPolyCoeff_le A B (m + 1) (k + 1) le_rfl)
            (norm_nonneg _) (by positivity)
          gcongr
        _ = (∑ k ∈ Finset.range (m + 1), Z ^ k * (1 : ℝ) ^ (m - k) * (m.choose k : ℝ)) *
            ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * (M * |t|) ^ (m + 1) / (m.factorial : ℝ) := by
          have hfact : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          simp_rw [hfact]
          have hchoose : ∀ k ∈ Finset.range (m + 1),
              ((k + 1 : ℕ) : ℝ) * Z ^ k *
                (((m + 1).choose (k + 1) : ℝ) * ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ *
                  (M * |t|) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))) =
                Z ^ k * (1 : ℝ) ^ (m - k) * (m.choose k : ℝ) *
                  (‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * (M * |t|) ^ (m + 1) /
                    (m.factorial : ℝ)) := fun k _ ↦ by
            have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
            have hch : (((m + 1).choose (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
                ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by
              exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
            rw [one_pow, mul_one]
            calc ((k + 1 : ℕ) : ℝ) * Z ^ k *
                  (((m + 1).choose (k + 1) : ℝ) * ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ *
                    (M * |t|) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)))
                = (((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * Z ^ k *
                    ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * (M * |t|) ^ (m + 1) /
                      (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) := by ring
              _ = (((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ)) * Z ^ k *
                    ‖(1 : (ι → ℝ) →L[ℝ] (ι → ℝ))‖ * (M * |t|) ^ (m + 1) /
                      (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) := by rw [hch]
              _ = _ := by field_simp [hne]
          rw [Finset.sum_congr rfl hchoose, ← Finset.sum_mul]
          ring
        _ = u (m + 1) := by
          rw [← add_pow Z 1 m, add_comm Z 1, pow_succ']
          simp only [u, mul_pow]; ring
  have hsum : Summable (fun n ↦ f n z₀) :=
    TauCeti.summable_dysonTerm (continuous_telegraphGenCLM A B mu z₀) t
  have hd := hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
    (convex_ball (0 : ℝ) Z).isPreconnected hder hbound (by simp [Z]) hsum
    (by simp [Z] : z₀ ∈ Metric.ball (0 : ℝ) Z)
  have hKeq : (fun z ↦ ∑' n, f n z) = fun w ↦ telegraphMatK A B mu t w := funext fun w ↦
    (TauCeti.hasSum_dysonSeries (continuous_telegraphGenCLM A B mu w) t).tsum_eq
  rw [hKeq] at hd
  exact hd.differentiableAt

/-- **Matrix PDE** solved by `telegraphMatK`:
`∂_t K(t, z) = (A + z • B) * K(t, z) + μ (1 - z) ∂_z K(t, z)`. -/
theorem telegraphMatK_pde (A B : (ι → ℝ) →L[ℝ] (ι → ℝ)) (mu t z : ℝ) :
    HasDerivAt (fun s ↦ telegraphMatK A B mu s z)
      ((A + z • B) * telegraphMatK A B mu t z +
        (mu * (1 - z)) • deriv (fun w ↦ telegraphMatK A B mu t w) z) t := by
  let g : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun h ↦ telegraphMatK A B mu (h + t) z
  let k₁ : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun h ↦ telegraphMatK A B mu h z
  let k₂ : ℝ → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun h ↦ telegraphMatK A B mu t (telegraphPhi mu h z)
  have hg_eq : g = fun h ↦ k₁ h * k₂ h := funext fun h ↦ by
    simpa [g, k₁, k₂, add_comm t h] using telegraphMatK_add A B mu t h z
  have hk₁ : HasDerivAt k₁ (A + z • B) 0 := by
    simpa [k₁, telegraphGenCLM_def] using hasDerivAt_telegraphMatK_time A B mu 0 z
  have hk₂ : HasDerivAt k₂ ((mu * (1 - z)) • deriv (fun w ↦ telegraphMatK A B mu t w) z) 0 := by
    have hKdiff : HasDerivAt (fun w ↦ telegraphMatK A B mu t w)
        (deriv (fun w ↦ telegraphMatK A B mu t w) z) z :=
      (differentiable_telegraphMatK_space A B mu t z).hasDerivAt
    have hphi : HasDerivAt (fun s ↦ telegraphPhi mu s z) (mu * (1 - z)) 0 := by
      simpa using hasDerivAt_telegraphPhi_time mu 0 z
    have hKdiff' : HasDerivAt (fun w ↦ telegraphMatK A B mu t w)
        (deriv (fun w ↦ telegraphMatK A B mu t w) z) (telegraphPhi mu 0 z) := by
      rw [telegraphPhi_zero_time]; exact hKdiff
    exact HasDerivAt.scomp (0 : ℝ) hKdiff' hphi
  have hprod : HasDerivAt g
      ((A + z • B) * k₂ 0 + k₁ 0 * ((mu * (1 - z)) • deriv (fun w ↦ telegraphMatK A B mu t w) z))
      0 := by
    rw [hg_eq]; exact hk₁.mul hk₂
  have htime : HasDerivAt g (telegraphMatK A B mu t z * telegraphGenCLM A B mu t z) 0 := by
    simpa [g] using (hasDerivAt_telegraphMatK_time A B mu (0 + t) z).comp_add_const 0 t
  have heq := htime.unique hprod
  rw [show k₂ 0 = telegraphMatK A B mu t z by simp [k₂],
    show k₁ 0 = 1 by simp [k₁], one_mul] at heq
  exact (hasDerivAt_telegraphMatK_time A B mu t z).congr_deriv heq

end TelegraphMatrixMultiplier

end Papers.arxiv_2605_17186

end
