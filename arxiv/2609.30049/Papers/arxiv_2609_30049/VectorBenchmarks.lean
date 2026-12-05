module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Wang, Gideon Simpson, Jaroslaw Knap,
   "Optimal Recovery for Solving Variational Problems", arXiv:2609.30049 (v1),
   https://arxiv.org/abs/2609.30049. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2609_30049.MatrixKernels
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Vector and Constrained Physical Benchmark Models (Sections 6.4–6.5)

This module formalizes Sections 6.4–6.5 (`\label{sec:numerical-experiments}`, lines 2343–2737) of
Wang, Simpson, and Knap (*Optimal Recovery for Solving Variational Problems*, `arXiv:2609.30049v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Section 6.4 (Linear elasticity with Murnaghan EOS, Eq. `(6.3)`)**: `linearizedStrainTensor`,
  `murnaghanVolumetricEnergy`, `murnaghanPressure`, `murnaghanStrainEnergy`, `Ψ' = p` identity,
  `κ₀ = 1` / `κ₀ = 2` reductions, `eosManufacturedDisp`, and `linearElasticityOp` (noting the
  `2π` vs `π` discrepancy in `GP_VAR_0923.tex` lines 2407–2412).
* **Section 6.5 (Constrained Stokes problem, Eq. `(6.4)`)**: `stokesEnergy`, `stokesAdmissibleSet`,
  strict convexity, existence/uniqueness of minimizers, `stokesManufacturedVel` (`C^1`, div-free,
  momentum PDE for `x₀ ≠ 0`, `¬ ContDiff ℝ 2`), and exact divergence-freeness of 2D vector
  optimal recovery interpolants from `divFreeMatrixKernel2D`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_30049

open Filter Function InnerProductSpace Matrix MeasureTheory Metric Set TauCeti TopologicalSpace
open Topology
open scoped ENNReal NNReal

/-! ### Private calculus, convexity, and domain helpers -/

section Helpers

private lemma hasFDerivAt_coord {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt

private lemma hasFDerivAt_sin_mul_coord {d : ℕ} (c : ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (c * y i))
      ((c * Real.cos (c * x i)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (c * t)) (Real.cos (c * x i) * c) (x i) :=
    (Real.hasDerivAt_sin (c * x i)).comp (x i) (by
      simpa using (hasDerivAt_id (x i)).const_mul c)
  refine (h1.comp_hasFDerivAt x (hasFDerivAt_coord i x)).congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_cos_mul_coord {d : ℕ} (c : ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.cos (c * y i))
      (-(c * Real.sin (c * x i)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos (c * t)) (-Real.sin (c * x i) * c) (x i) :=
    (Real.hasDerivAt_cos (c * x i)).comp (x i) (by
      simpa using (hasDerivAt_id (x i)).const_mul c)
  refine (h1.comp_hasFDerivAt x (hasFDerivAt_coord i x)).congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul]; ring

private lemma proj_single_apply {d : ℕ} (i j : Fin d) :
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (EuclideanSpace.single j (1 : ℝ)) = if i = j then 1 else 0 := by
  change (EuclideanSpace.single j (1 : ℝ)) i = if i = j then 1 else 0
  simp [PiLp.single_apply]

private lemma strictConvexOn_innerProduct_norm_rpow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {q : ℝ} (hq : 1 < q) :
    StrictConvexOn ℝ univ (fun v : H ↦ ‖v‖ ^ q) := by
  refine ⟨convex_univ, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hle : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
  rcases ne_or_eq ‖x‖ ‖y‖ with hn | hn
  · calc ‖a • x + b • y‖ ^ q ≤ (a * ‖x‖ + b * ‖y‖) ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) hle hq0.le
      _ < a * ‖x‖ ^ q + b * ‖y‖ ^ q := by
          simpa only [smul_eq_mul] using
            (strictConvexOn_rpow hq).2 (mem_Ici.2 (norm_nonneg x)) (mem_Ici.2 (norm_nonneg y))
              hn ha hb hab
  · have hxy_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    have hpar : ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
      have hsub : a • x + b • y = x - b • (x - y) := by
        have ha1 : a = 1 - b := by linarith
        rw [ha1, sub_smul, one_smul, smul_sub]
        abel
      have hid := norm_sub_sq_real x (b • (x - y))
      have hdot : ⟪x, x - y⟫_ℝ = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
        have h1 := norm_sub_sq_real x y
        have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by rw [hn]
        linarith [inner_sub_right (𝕜 := ℝ) x x y, real_inner_self_eq_norm_sq (F := H) x]
      rw [hsub, hid, norm_smul, Real.norm_of_nonneg hb.le, real_inner_smul_right, hdot]
      have ha1 : a = 1 - b := by linarith
      rw [hn, ha1]
      ring
    have hlt_sq : ‖a • x + b • y‖ ^ 2 < ‖x‖ ^ 2 := by
      have heq : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [hn, ← add_mul, hab, one_mul]
      have hpos_ab : 0 < a * b * ‖x - y‖ ^ 2 := mul_pos (mul_pos ha hb) hxy_pos
      linarith
    have hlt : ‖a • x + b • y‖ < ‖x‖ := by
      nlinarith [norm_nonneg (a • x + b • y), norm_nonneg x]
    calc ‖a • x + b • y‖ ^ q < ‖x‖ ^ q := Real.rpow_lt_rpow (norm_nonneg _) hlt hq0
      _ = a * ‖x‖ ^ q + b * ‖y‖ ^ q := by rw [← hn, ← add_mul, hab, one_mul]

private lemma hasDerivAt_abs_mul_self (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s * |s|) (2 * |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ s * |s|) =ᶠ[𝓝 t] fun s ↦ -(s ^ 2) := by
      filter_upwards [eventually_lt_nhds ht] with s hs; rw [abs_of_neg hs]; ring
    refine (((hasDerivAt_pow 2 t).neg).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg ht]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, mul_zero, sub_zero, smul_eq_mul, zero_add]
    have hlim : (fun h : ℝ ↦ h⁻¹ * (h * |h|)) =ᶠ[𝓝[≠] 0] fun h ↦ |h| := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      rw [← mul_assoc, inv_mul_cancel₀ hh, one_mul]
    have hcont : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    exact hcont.congr' hlim.symm
  · have hev : (fun s : ℝ ↦ s * |s|) =ᶠ[𝓝 t] fun s ↦ s ^ 2 := by
      filter_upwards [eventually_gt_nhds ht] with s hs; rw [abs_of_pos hs]; ring
    refine ((hasDerivAt_pow 2 t).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos ht]; simp

private lemma contDiff_abs_mul_self : ContDiff ℝ 1 (fun s : ℝ ↦ s * |s|) :=
  contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_abs_mul_self s).differentiableAt, by
    rw [show deriv (fun s : ℝ ↦ s * |s|) = fun s ↦ 2 * |s| from
      funext fun s ↦ (hasDerivAt_abs_mul_self s).deriv]
    exact continuous_const.mul continuous_abs⟩

private lemma hasDerivAt_sq_mul_abs (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ 2 * |s|) (3 * t * |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ s ^ 2 * |s|) =ᶠ[𝓝 t] fun s ↦ -(s ^ 3) := by
      filter_upwards [eventually_lt_nhds ht] with s hs; rw [abs_of_neg hs]; ring
    refine (((hasDerivAt_pow 3 t).neg).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg ht]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, smul_eq_mul, zero_add]
    have hc : Continuous (fun h : ℝ ↦ h * |h|) := continuous_id.mul continuous_abs
    have hlim : (fun h : ℝ ↦ h⁻¹ * (h ^ 2 * |h|)) =ᶠ[𝓝[≠] 0] fun h ↦ h * |h| := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      rw [sq, mul_assoc h, ← mul_assoc h⁻¹, inv_mul_cancel₀ hh, one_mul]
    have hcont : Tendsto (fun h : ℝ ↦ h * |h|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    exact hcont.congr' hlim.symm
  · have hev : (fun s : ℝ ↦ s ^ 2 * |s|) =ᶠ[𝓝 t] fun s ↦ s ^ 3 := by
      filter_upwards [eventually_gt_nhds ht] with s hs; rw [abs_of_pos hs]; ring
    refine ((hasDerivAt_pow 3 t).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos ht]; ring

private lemma contDiff_sq_mul_abs : ContDiff ℝ 2 (fun s : ℝ ↦ s ^ 2 * |s|) := by
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_sq_mul_abs s).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩
  rw [show deriv (fun s : ℝ ↦ s ^ 2 * |s|) = fun s ↦ 3 * (s * |s|) from
    funext fun s ↦ by rw [(hasDerivAt_sq_mul_abs s).deriv]; ring]
  exact contDiff_const.mul contDiff_abs_mul_self

end Helpers

/-! ### Section 6.4: Linear Elasticity with the Murnaghan Equation of State -/

section MurnaghanElasticity

/-- Spatial displacement gradient `(∇u)_{ij} = ∂u_i / ∂x^j` (`Section 6.4`, line 2354). -/
def displacementGradient {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1)

theorem displacementGradient_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    displacementGradient u x =
      Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1) := by
  unfold displacementGradient; rfl

@[simp]
theorem displacementGradient_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    displacementGradient u x i j = fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1) := by
  unfold displacementGradient; rfl

/-- Trace of `displacementGradient u x` equals the pointwise divergence `∑ i, ∂_i u_i(x)`. -/
theorem trace_displacementGradient {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (displacementGradient u x).trace =
      ∑ i : Fin d, fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single i 1) := by
  dsimp only [Matrix.trace, Matrix.diag]; simp [displacementGradient_apply]

/-- Symmetric part `(1 / 2) (A + Aᵀ)` of a square matrix `A`. -/
def matrixSymmPart {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

theorem matrixSymmPart_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    matrixSymmPart A = (1 / 2 : ℝ) • (A + Aᵀ) := by
  unfold matrixSymmPart; rfl

@[simp]
theorem matrixSymmPart_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    matrixSymmPart A i j = (1 / 2 : ℝ) * (A i j + A j i) := by
  unfold matrixSymmPart; rfl

theorem matrixSymmPart_isSymm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (matrixSymmPart A).IsSymm := by
  ext i j; simp [matrixSymmPart_apply, add_comm]

@[simp]
theorem trace_matrixSymmPart {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (matrixSymmPart A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, matrixSymmPart_apply]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring

/-- Linearized strain tensor `∇^s u(x) = (1 / 2)(∇u(x) + (∇u(x))ᵀ)` (`Section 6.4`, line 2359). -/
def linearizedStrainTensor {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  matrixSymmPart (displacementGradient u x)

theorem linearizedStrainTensor_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    linearizedStrainTensor u x = matrixSymmPart (displacementGradient u x) := by
  unfold linearizedStrainTensor; rfl

@[simp]
theorem linearizedStrainTensor_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    linearizedStrainTensor u x i j =
      (1 / 2 : ℝ) * (fderiv ℝ (fun y ↦ u y i) x (EuclideanSpace.single j 1) +
        fderiv ℝ (fun y ↦ u y j) x (EuclideanSpace.single i 1)) := by
  unfold linearizedStrainTensor matrixSymmPart; rfl

/-- Ambient bulk modulus `κ = λ + (2 / 3) μ` (`Section 6.4`, line 2382). -/
def murnaghanBulkModulus (lam μ : ℝ) : ℝ := lam + (2 / 3 : ℝ) * μ

@[simp]
theorem murnaghanBulkModulus_apply (lam μ : ℝ) :
    murnaghanBulkModulus lam μ = lam + (2 / 3 : ℝ) * μ := by
  unfold murnaghanBulkModulus; rfl

/-- Murnaghan volumetric strain energy density
`Ψ(a) = (κ / κ₀) (((1 + a)^{κ₀ + 1} - 1) / (κ₀ + 1) - a)` (`Section 6.4`, line 2371). -/
def murnaghanVolumetricEnergy (κ κ₀ a : ℝ) : ℝ :=
  (κ / κ₀) * (((1 + a) ^ (κ₀ + 1) - 1) / (κ₀ + 1) - a)

@[simp]
theorem murnaghanVolumetricEnergy_apply (κ κ₀ a : ℝ) :
    murnaghanVolumetricEnergy κ κ₀ a =
      (κ / κ₀) * (((1 + a) ^ (κ₀ + 1) - 1) / (κ₀ + 1) - a) := by
  unfold murnaghanVolumetricEnergy; rfl

/-- Murnaghan equation-of-state pressure `p(a) = (κ / κ₀) ((1 + a)^{κ₀} - 1)` (`line 2379`). -/
def murnaghanPressure (κ κ₀ a : ℝ) : ℝ := (κ / κ₀) * ((1 + a) ^ κ₀ - 1)

@[simp]
theorem murnaghanPressure_apply (κ κ₀ a : ℝ) :
    murnaghanPressure κ κ₀ a = (κ / κ₀) * ((1 + a) ^ κ₀ - 1) := by
  unfold murnaghanPressure; rfl

/-- Murnaghan total strain energy density
`G(G_u) = Ψ(tr G_u) + μ (ε : ε - (1 / 3) (tr G_u)^2)` (`Section 6.4`, lines 2364–2366). -/
def murnaghanStrainEnergy {d : ℕ} (lam μ κ₀ : ℝ) (G_u : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  let ε := matrixSymmPart G_u
  murnaghanVolumetricEnergy (murnaghanBulkModulus lam μ) κ₀ G_u.trace +
    μ * ((∑ i, ∑ j, ε i j ^ 2) - (1 / 3 : ℝ) * G_u.trace ^ 2)

@[simp]
theorem murnaghanStrainEnergy_apply {d : ℕ} (lam μ κ₀ : ℝ) (G_u : Matrix (Fin d) (Fin d) ℝ) :
    murnaghanStrainEnergy lam μ κ₀ G_u =
      let ε := matrixSymmPart G_u
      murnaghanVolumetricEnergy (murnaghanBulkModulus lam μ) κ₀ G_u.trace +
        μ * ((∑ i, ∑ j, ε i j ^ 2) - (1 / 3 : ℝ) * G_u.trace ^ 2) := by
  unfold murnaghanStrainEnergy; rfl

/-- **Murnaghan pressure derivative identity (`Section 6.4`, line 2376)**:
`Ψ'(a) = p(a)` whenever `0 < 1 + a`, `κ₀ ≠ 0`, and `κ₀ + 1 ≠ 0`. -/
theorem hasDerivAt_murnaghanVolumetricEnergy {κ κ₀ a : ℝ} (ha : 0 < 1 + a)
    (hκ₀ : κ₀ ≠ 0) (hκ₁ : κ₀ + 1 ≠ 0) :
    HasDerivAt (murnaghanVolumetricEnergy κ κ₀) (murnaghanPressure κ κ₀ a) a := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 a := (hasDerivAt_id a).const_add 1
  have h2 := (@Real.hasDerivAt_rpow_const (1 + a) (κ₀ + 1) (Or.inl ha.ne')).comp a h1
  have h3 := (((h2.sub_const 1).div_const (κ₀ + 1)).sub (hasDerivAt_id a)).const_mul (κ / κ₀)
  refine h3.congr_deriv ?_
  rw [add_sub_cancel_right, murnaghanPressure_apply]; field_simp [hκ₀, hκ₁]

/-- **Hookean volumetric reduction at `κ₀ = 1` (`Section 6.4`, line 2400)**:
`Ψ(a) = (1 / 2) κ a^2`. -/
theorem murnaghanVolumetricEnergy_one (κ a : ℝ) :
    murnaghanVolumetricEnergy κ 1 a = (1 / 2 : ℝ) * κ * a ^ 2 := by
  rw [murnaghanVolumetricEnergy_apply]
  rw [show (1 + a) ^ ((1 : ℝ) + 1) = (1 + a) ^ 2 by norm_num only; exact Real.rpow_two (1 + a)]
  ring

/-- **Hookean strain energy reduction at `κ₀ = 1` (`Section 6.4`)**:
`G(G_u) = μ ∑_{i,j} ε_{ij}^2 + (1 / 2) λ (tr ε)^2`. -/
theorem murnaghanStrainEnergy_one {d : ℕ} (lam μ : ℝ) (G_u : Matrix (Fin d) (Fin d) ℝ) :
    let ε := matrixSymmPart G_u
    murnaghanStrainEnergy lam μ 1 G_u =
      μ * ∑ i, ∑ j, ε i j ^ 2 + (1 / 2 : ℝ) * lam * (Matrix.trace ε) ^ 2 := by
  dsimp
  rw [murnaghanStrainEnergy_apply, murnaghanVolumetricEnergy_one, murnaghanBulkModulus_apply,
    trace_matrixSymmPart]
  ring

/-- **Cubic Murnaghan reduction at `κ₀ = 2` (`Section 6.4`, line 2446)**:
`Ψ(a) = (κ / 6) a^3 + (κ / 2) a^2`. -/
theorem murnaghanVolumetricEnergy_two (κ a : ℝ) :
    murnaghanVolumetricEnergy κ 2 a = (κ / 6 : ℝ) * a ^ 3 + (κ / 2 : ℝ) * a ^ 2 := by
  rw [murnaghanVolumetricEnergy_apply]
  rw [show (1 + a) ^ ((2 : ℝ) + 1) = (1 + a) ^ 3 by
    norm_num only; rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
  ring

/-- Cauchy stress tensor `σ(G_u) = 2μ ε + λ (tr G_u) I` for linear elasticity (`κ₀ = 1`). -/
def hookeanStressTensor {d : ℕ} (lam μ : ℝ) (G_u : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (2 * μ) • matrixSymmPart G_u + (lam * G_u.trace) • (1 : Matrix (Fin d) (Fin d) ℝ)

@[simp]
theorem hookeanStressTensor_apply {d : ℕ} (lam μ : ℝ) (G_u : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) :
    hookeanStressTensor lam μ G_u i j =
      (2 * μ) * matrixSymmPart G_u i j + if i = j then lam * G_u.trace else 0 := by
  unfold hookeanStressTensor; simp [Matrix.one_apply]

/-- Row-wise divergence `(div σ)_i = ∑ j, ∂_j σ_{ij}` of a matrix field `σ`. -/
def matrixRowDiv {d : ℕ} (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ :=
  ∑ j : Fin d, fderiv ℝ (fun y ↦ σ y i j) x (EuclideanSpace.single j 1)

theorem matrixRowDiv_def {d : ℕ} (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    matrixRowDiv σ x i =
      ∑ j : Fin d, fderiv ℝ (fun y ↦ σ y i j) x (EuclideanSpace.single j 1) := by
  unfold matrixRowDiv; rfl

/-- Linear elasticity strong-form Euler–Lagrange operator `(-div σ(∇u))_i` (`Section 6.4`). -/
def linearElasticityOp {d : ℕ} (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ :=
  -matrixRowDiv (fun y ↦ hookeanStressTensor lam μ (displacementGradient u y)) x i

theorem linearElasticityOp_def {d : ℕ} (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    linearElasticityOp lam μ u x i =
      -matrixRowDiv (fun y ↦ hookeanStressTensor lam μ (displacementGradient u y)) x i := by
  unfold linearElasticityOp; rfl

/-- Manufactured displacement `u(x) = δ (sin(2π x₀) + sin(2π x₁), cos(2π x₀) + cos(2π x₁))ᵀ`
(`Eq. (6.3)`, `eqn:manufactured-solution-EOS`, line 2402). -/
def eosManufacturedDisp (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![δ * (Real.sin (2 * Real.pi * x 0) + Real.sin (2 * Real.pi * x 1)),
    δ * (Real.cos (2 * Real.pi * x 0) + Real.cos (2 * Real.pi * x 1))]

@[simp]
theorem eosManufacturedDisp_apply_zero (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    eosManufacturedDisp δ x 0 =
      δ * (Real.sin (2 * Real.pi * x 0) + Real.sin (2 * Real.pi * x 1)) := by
  unfold eosManufacturedDisp; rfl

@[simp]
theorem eosManufacturedDisp_apply_one (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    eosManufacturedDisp δ x 1 =
      δ * (Real.cos (2 * Real.pi * x 0) + Real.cos (2 * Real.pi * x 1)) := by
  unfold eosManufacturedDisp; rfl

private lemma fderiv_eosManufacturedDisp_0 (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    fderiv ℝ (fun y ↦ eosManufacturedDisp δ y 0) x (EuclideanSpace.single j 1) =
      if j = 0 then 2 * Real.pi * δ * Real.cos (2 * Real.pi * x 0)
      else 2 * Real.pi * δ * Real.cos (2 * Real.pi * x 1) := by
  have h : HasFDerivAt (fun y ↦ eosManufacturedDisp δ y 0) _ x :=
    (((hasFDerivAt_sin_mul_coord (2 * Real.pi) 0 x).add
      (hasFDerivAt_sin_mul_coord (2 * Real.pi) 1 x)).const_mul δ).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [Pi.add_apply])
  rw [h.fderiv]; fin_cases j <;> simp <;> ring

private lemma fderiv_eosManufacturedDisp_1 (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    fderiv ℝ (fun y ↦ eosManufacturedDisp δ y 1) x (EuclideanSpace.single j 1) =
      if j = 0 then -(2 * Real.pi * δ * Real.sin (2 * Real.pi * x 0))
      else -(2 * Real.pi * δ * Real.sin (2 * Real.pi * x 1)) := by
  have h : HasFDerivAt (fun y ↦ eosManufacturedDisp δ y 1) _ x :=
    (((hasFDerivAt_cos_mul_coord (2 * Real.pi) 0 x).add
      (hasFDerivAt_cos_mul_coord (2 * Real.pi) 1 x)).const_mul δ).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [Pi.add_apply])
  rw [h.fderiv]; fin_cases j <;> simp <;> ring

/-- Exact divergence of `eosManufacturedDisp`: `2π δ (cos(2π x₀) - sin(2π x₁))`. -/
theorem div_eosManufacturedDisp (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (displacementGradient (eosManufacturedDisp δ) x).trace =
      2 * Real.pi * δ * (Real.cos (2 * Real.pi * x 0) - Real.sin (2 * Real.pi * x 1)) := by
  rw [trace_displacementGradient, Fin.sum_univ_two,
    fderiv_eosManufacturedDisp_0, fderiv_eosManufacturedDisp_1]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]; ring

/-- Exact Euler–Lagrange forcing `f = -div σ(∇u)` for `eosManufacturedDisp` (`κ₀ = 1`, repairing
the missing factor of `2` in `GP_VAR_0923.tex` lines 2407–2412). -/
def eosManufacturedForcing (lam μ δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![4 * δ * Real.pi ^ 2 * ((lam + 2 * μ) * Real.sin (2 * Real.pi * x 0) +
        μ * Real.sin (2 * Real.pi * x 1)),
    4 * δ * Real.pi ^ 2 * ((lam + 2 * μ) * Real.cos (2 * Real.pi * x 1) +
        μ * Real.cos (2 * Real.pi * x 0))]

@[simp]
theorem eosManufacturedForcing_apply_zero (lam μ δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    eosManufacturedForcing lam μ δ x 0 =
      4 * δ * Real.pi ^ 2 * ((lam + 2 * μ) * Real.sin (2 * Real.pi * x 0) +
        μ * Real.sin (2 * Real.pi * x 1)) := by
  unfold eosManufacturedForcing; rfl

@[simp]
theorem eosManufacturedForcing_apply_one (lam μ δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    eosManufacturedForcing lam μ δ x 1 =
      4 * δ * Real.pi ^ 2 * ((lam + 2 * μ) * Real.cos (2 * Real.pi * x 1) +
        μ * Real.cos (2 * Real.pi * x 0)) := by
  unfold eosManufacturedForcing; rfl

/-- First component of the exact linear-elasticity Euler–Lagrange forcing for
`eosManufacturedDisp`. -/
theorem linearElasticityOp_eosManufacturedDisp_zero (lam μ δ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    linearElasticityOp lam μ (eosManufacturedDisp δ) x 0 =
      eosManufacturedForcing lam μ δ x 0 := by
  rw [linearElasticityOp_def, matrixRowDiv_def, Fin.sum_univ_two, eosManufacturedForcing_apply_zero]
  have hd00 : HasFDerivAt
      (fun y ↦ hookeanStressTensor lam μ (displacementGradient (eosManufacturedDisp δ) y) 0 0)
      _ x :=
    ((((hasFDerivAt_cos_mul_coord (2 * Real.pi) 0 x).const_mul (lam + 2 * μ)).sub
      ((hasFDerivAt_sin_mul_coord (2 * Real.pi) 1 x).const_mul lam)).const_mul
      (2 * Real.pi * δ)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        simp only [hookeanStressTensor_apply, Fin.isValue, ↓reduceIte, matrixSymmPart_apply,
          displacementGradient_apply, trace_displacementGradient, Fin.sum_univ_two,
          fderiv_eosManufacturedDisp_0, fderiv_eosManufacturedDisp_1, one_ne_zero, Pi.sub_apply]
        ring)
  have hd01 : HasFDerivAt
      (fun y ↦ hookeanStressTensor lam μ (displacementGradient (eosManufacturedDisp δ) y) 0 1)
      _ x :=
    (((hasFDerivAt_cos_mul_coord (2 * Real.pi) 1 x).sub
      (hasFDerivAt_sin_mul_coord (2 * Real.pi) 0 x)).const_mul
      (2 * Real.pi * δ * μ)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        simp only [hookeanStressTensor_apply, Fin.isValue, zero_ne_one, ↓reduceIte, add_zero,
          matrixSymmPart_apply, displacementGradient_apply,
          fderiv_eosManufacturedDisp_0, fderiv_eosManufacturedDisp_1, one_ne_zero, Pi.sub_apply]
        ring)
  rw [hd00.fderiv, hd01.fderiv]
  simp; ring

/-- Second component of the exact linear-elasticity Euler–Lagrange forcing. -/
theorem linearElasticityOp_eosManufacturedDisp_one (lam μ δ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    linearElasticityOp lam μ (eosManufacturedDisp δ) x 1 =
      eosManufacturedForcing lam μ δ x 1 := by
  rw [linearElasticityOp_def, matrixRowDiv_def, Fin.sum_univ_two, eosManufacturedForcing_apply_one]
  have hd10 : HasFDerivAt
      (fun y ↦ hookeanStressTensor lam μ (displacementGradient (eosManufacturedDisp δ) y) 1 0)
      _ x :=
    (((hasFDerivAt_cos_mul_coord (2 * Real.pi) 1 x).sub
      (hasFDerivAt_sin_mul_coord (2 * Real.pi) 0 x)).const_mul
      (2 * Real.pi * δ * μ)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        simp only [hookeanStressTensor_apply, Fin.isValue, one_ne_zero, ↓reduceIte, add_zero,
          matrixSymmPart_apply, displacementGradient_apply,
          fderiv_eosManufacturedDisp_0, fderiv_eosManufacturedDisp_1, Pi.sub_apply]
        ring)
  have hd11 : HasFDerivAt
      (fun y ↦ hookeanStressTensor lam μ (displacementGradient (eosManufacturedDisp δ) y) 1 1)
      _ x :=
    ((((hasFDerivAt_cos_mul_coord (2 * Real.pi) 0 x).const_mul lam).sub
      ((hasFDerivAt_sin_mul_coord (2 * Real.pi) 1 x).const_mul (lam + 2 * μ))).const_mul
      (2 * Real.pi * δ)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        simp only [hookeanStressTensor_apply, Fin.isValue, ↓reduceIte, matrixSymmPart_apply,
          displacementGradient_apply, trace_displacementGradient, Fin.sum_univ_two,
          fderiv_eosManufacturedDisp_0, fderiv_eosManufacturedDisp_1, one_ne_zero, Pi.sub_apply]
        ring)
  rw [hd10.fderiv, hd11.fderiv]
  simp; ring

/-- Combined vector Euler–Lagrange identity `-div σ(∇u) = eosManufacturedForcing` everywhere. -/
theorem linearElasticityOp_eosManufacturedDisp (lam μ δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    linearElasticityOp lam μ (eosManufacturedDisp δ) x = eosManufacturedForcing lam μ δ x := by
  ext i; fin_cases i
  · exact linearElasticityOp_eosManufacturedDisp_zero lam μ δ x
  · exact linearElasticityOp_eosManufacturedDisp_one lam μ δ x

/-- The forcing formula printed in `GP_VAR_0923.tex` lines 2407–2412 (with `π x_i` in place of
`2π x_i`). -/
def eosPrintedForcing (lam μ δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![4 * δ * Real.pi ^ 2 * ((lam + 2 * μ) * Real.sin (Real.pi * x 0) +
        μ * Real.sin (Real.pi * x 1)),
    4 * δ * Real.pi ^ 2 * ((lam + 2 * μ) * Real.cos (Real.pi * x 1) +
        μ * Real.cos (Real.pi * x 0))]

/-- Witness for the erratum in `GP_VAR_0923.tex` lines 2407–2412: at `x = (1/2, 1/2)` with
`λ = 0.5, μ = 0.1, δ = 0.001`, true forcing is `0` while `eosPrintedForcing` is positive. -/
theorem linearElasticityOp_eosManufacturedDisp_ne_eosPrintedForcing :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    linearElasticityOp (0.5 : ℝ) (0.1 : ℝ) (eosManufacturedDisp (0.001 : ℝ)) x 0 ≠
      eosPrintedForcing (0.5 : ℝ) (0.1 : ℝ) (0.001 : ℝ) x 0 := by
  intro x
  rw [linearElasticityOp_eosManufacturedDisp_zero, eosManufacturedForcing_apply_zero]
  simp only [eosPrintedForcing, Matrix.cons_val_zero]
  have hx0 : x 0 = 1 / 2 := rfl
  have hx1 : x 1 = 1 / 2 := rfl
  have hxp1 : (WithLp.toLp 2 ![1 / 2, (1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 1 = 1 / 2 := rfl
  rw [hx0, hx1]
  have h2pi : (2 : ℝ) * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  have hpi2 : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
  change 4 * 0.001 * Real.pi ^ 2 * ((0.5 + 2 * 0.1) * Real.sin (2 * Real.pi * (1 / 2)) +
      0.1 * Real.sin (2 * Real.pi * (1 / 2))) ≠
    4 * 0.001 * Real.pi ^ 2 *
      ((0.5 + 2 * 0.1) * Real.sin (Real.pi * (1 / 2)) + 0.1 * Real.sin (Real.pi * (x 1)))
  rw [hx1, h2pi, hpi2, Real.sin_pi, Real.sin_pi_div_two]
  norm_num

end MurnaghanElasticity

/-! ### Section 6.5: Constrained Stokes Problem and Divergence-Free Optimal Recovery -/

section StokesBenchmark

/-- Variational Stokes energy functional `J(u) = (1 / 2) ν ‖∇u‖_{L^2(Ω)}^2 - ⟪f, u⟫_{L^2(Ω)}`
on `H^1(Ω; ℝ^2)` (`Eq. (6.4)`, `eqn:stokes-var`, line 2487). -/
def stokesEnergy {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (ν : ℝ)
    (f : PiLp 2 (fun _ : Fin 2 ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))))
    (u : PDE.SobolevH1Vec Ω) : ℝ :=
  (1 / 2 : ℝ) * ν * ‖PDE.sobolevGradL u‖ ^ 2 - ⟪f, PDE.sobolevH1VecValueL u⟫_ℝ

theorem stokesEnergy_def {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (ν : ℝ)
    (f : PiLp 2 (fun _ : Fin 2 ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))) :
    stokesEnergy (Ω := Ω) ν f = fun u ↦
      (1 / 2 : ℝ) * ν * ‖PDE.sobolevGradL u‖ ^ 2 - ⟪f, PDE.sobolevH1VecValueL u⟫_ℝ := by
  unfold stokesEnergy; rfl

@[simp]
theorem stokesEnergy_apply {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (ν : ℝ)
    (f : PiLp 2 (fun _ : Fin 2 ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))))
    (u : PDE.SobolevH1Vec Ω) :
    stokesEnergy ν f u =
      (1 / 2 : ℝ) * ν * ‖PDE.sobolevGradL u‖ ^ 2 - ⟪f, PDE.sobolevH1VecValueL u⟫_ℝ := by
  unfold stokesEnergy; rfl

/-- Integral representation of `stokesEnergy` matching `(1 / 2) ν ∫_Ω Du : Du - ∫_Ω f · u`. -/
theorem stokesEnergy_eq_integral {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (ν : ℝ)
    (f : PiLp 2 (fun _ : Fin 2 ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))))
    (u : PDE.SobolevH1Vec Ω) :
    stokesEnergy ν f u =
      (1 / 2 : ℝ) * ν * (∑ i : Fin 2, ∑ j : Fin 2,
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))), (PDE.sobolevGradL u i j x) ^ 2) -
        ∑ i : Fin 2, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
          f i x * W1p.value (u i) x := by
  rw [stokesEnergy_apply]
  have hgrad : ‖PDE.sobolevGradL u‖ ^ 2 =
      ∑ i : Fin 2, ∑ j : Fin 2, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        (PDE.sobolevGradL u i j x) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hL2 := MeasureTheory.L2.inner_def (𝕜 := ℝ)
      (PDE.sobolevGradL u i j) (PDE.sobolevGradL u i j)
    rw [real_inner_self_eq_norm_sq] at hL2
    rw [hL2]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [sq])
  have hval : ⟪f, PDE.sobolevH1VecValueL u⟫_ℝ =
      ∑ i : Fin 2, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        f i x * W1p.value (u i) x := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PDE.sobolevH1VecValueL_apply, MeasureTheory.L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [mul_comm])
  rw [hgrad, hval]

/-- Admissible divergence-free Dirichlet set
`𝒟 = {u ∈ H^1(Ω; ℝ^2) : div u = 0 in Ω, u = b on ∂Ω}` (`Section 6.5`, line 2491). -/
def stokesAdmissibleSet {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (b : PiLp 2 (fun _ : Fin 2 ↦
      Lp ℝ 2 (PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))))) :
    Set (PDE.SobolevH1Vec Ω) :=
  {u | PDE.sobolevDivL u = 0 ∧ PDE.vecFrontierTraceEuclidL Nat.zero_lt_two hΩ u = b}

@[simp]
theorem stokesAdmissibleSet_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (b : PiLp 2 (fun _ : Fin 2 ↦
      Lp ℝ 2 (PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))))))
    (u : PDE.SobolevH1Vec Ω) :
    u ∈ stokesAdmissibleSet hΩ b ↔
      PDE.sobolevDivL u = 0 ∧ PDE.vecFrontierTraceEuclidL Nat.zero_lt_two hΩ u = b := by
  unfold stokesAdmissibleSet; rfl

/-- `stokesAdmissibleSet hΩ b` is norm-closed in `H^1(Ω; ℝ^2)`. -/
theorem isClosed_stokesAdmissibleSet {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (b : PiLp 2 (fun _ : Fin 2 ↦
      Lp ℝ 2 (PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))))) :
    IsClosed (stokesAdmissibleSet hΩ b) := by
  rw [show stokesAdmissibleSet hΩ b = (PDE.sobolevDivL ⁻¹' {0}) ∩
      (PDE.vecFrontierTraceEuclidL Nat.zero_lt_two hΩ ⁻¹' {b}) by
    ext u; simp [stokesAdmissibleSet_iff]]
  exact (isClosed_singleton.preimage PDE.sobolevDivL.continuous).inter
    (isClosed_singleton.preimage (PDE.vecFrontierTraceEuclidL Nat.zero_lt_two hΩ).continuous)

/-- `stokesAdmissibleSet hΩ b` is convex in `H^1(Ω; ℝ^2)`. -/
theorem convex_stokesAdmissibleSet {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (b : PiLp 2 (fun _ : Fin 2 ↦
      Lp ℝ 2 (PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))))) :
    Convex ℝ (stokesAdmissibleSet hΩ b) := by
  intro u hu v hv a b_coeff ha hb hab
  rw [stokesAdmissibleSet_iff] at hu hv ⊢
  refine ⟨?_, ?_⟩
  · rw [PDE.sobolevDivL.map_add, PDE.sobolevDivL.map_smul, PDE.sobolevDivL.map_smul,
      hu.1, hv.1, smul_zero, smul_zero, add_zero]
  · rw [(PDE.vecFrontierTraceEuclidL Nat.zero_lt_two hΩ).map_add,
      (PDE.vecFrontierTraceEuclidL Nat.zero_lt_two hΩ).map_smul,
      (PDE.vecFrontierTraceEuclidL Nat.zero_lt_two hΩ).map_smul,
      hu.2, hv.2, ← add_smul, hab, one_smul]

private lemma norm_affineComb_sq_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x y : F) {a c : ℝ} (hac : a + c = 1) :
    ‖a • x + c • y‖ ^ 2 = a * ‖x‖ ^ 2 + c * ‖y‖ ^ 2 - a * c * ‖x - y‖ ^ 2 := by
  have h1 := norm_add_sq_real (a • x) (c • y)
  have h2 := norm_sub_sq_real x y
  rw [norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs] at h1
  have hc_eq : c = 1 - a := by linarith only [hac]
  rw [hc_eq] at h1 ⊢
  linear_combination h1 + a * (1 - a) * h2

private lemma sq_le_two_mul_add_two_mul {r s t : ℝ} (ht : 0 ≤ t) (hle : t ≤ r + s) :
    t ^ 2 ≤ 2 * r ^ 2 + 2 * s ^ 2 := by
  have hp := pow_le_pow_left₀ ht hle 2
  nlinarith only [hp, sq_nonneg (r - s)]

private lemma stokes_strictConvex_real {ν a c gu2 gv2 gab2 iu iv : ℝ}
    (hν : 0 < ν) (hlt : gab2 < a * gu2 + c * gv2) :
    (1 / 2 : ℝ) * ν * gab2 - (a * iu + c * iv) <
      a * ((1 / 2 : ℝ) * ν * gu2 - iu) + c * ((1 / 2 : ℝ) * ν * gv2 - iv) := by
  have hm : (1 / 2 : ℝ) * ν * gab2 < (1 / 2 : ℝ) * ν * (a * gu2 + c * gv2) :=
    mul_lt_mul_of_pos_left hlt (by positivity)
  linarith

private lemma stokes_coercive_real {C ν nu nu0 du gu gu0 gdu ipu nf : ℝ}
    (hC : 0 < C) (hν : 0 < ν) (hnu : 0 ≤ nu) (hgdu : 0 ≤ gdu)
    (hpoinc : C * du ^ 2 ≤ gdu ^ 2)
    (htri_u : nu ≤ du + nu0) (htri_g : gdu ≤ gu + gu0) (hval : ipu ≤ nf * nu) :
    (((1 / 8 : ℝ) * ν * C) / 2) * nu ^ 2 -
        ((1 / 2 : ℝ) * ν * gu0 ^ 2 + 2 * ((1 / 8 : ℝ) * ν * C) * nu0 ^ 2 +
          nf ^ 2 / (2 * ((1 / 8 : ℝ) * ν * C))) ≤
      (1 / 2 : ℝ) * ν * gu ^ 2 - ipu := by
  let α : ℝ := (1 / 8 : ℝ) * ν * C
  have hα : 0 < α := by positivity
  have htu2 : nu ^ 2 ≤ 2 * du ^ 2 + 2 * nu0 ^ 2 := sq_le_two_mul_add_two_mul hnu htri_u
  have htg2 : gdu ^ 2 ≤ 2 * gu ^ 2 + 2 * gu0 ^ 2 := sq_le_two_mul_add_two_mul hgdu htri_g
  have hc1 : C * nu ^ 2 ≤ 4 * gu ^ 2 + 4 * gu0 ^ 2 + 2 * C * nu0 ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left htu2 hC.le]
  have hquad : α * nu ^ 2 ≤
      (1 / 2 : ℝ) * ν * gu ^ 2 + (1 / 2 : ℝ) * ν * gu0 ^ 2 + 2 * α * nu0 ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hc1 (by positivity : (0 : ℝ) ≤ (1 / 8 : ℝ) * ν)
    have hl : (1 / 8 : ℝ) * ν * (C * nu ^ 2) = α * nu ^ 2 := by dsimp only [α]; ring
    have hr : (1 / 8 : ℝ) * ν * (4 * gu ^ 2 + 4 * gu0 ^ 2 + 2 * C * nu0 ^ 2) =
        (1 / 2 : ℝ) * ν * gu ^ 2 + (1 / 2 : ℝ) * ν * gu0 ^ 2 + 2 * α * nu0 ^ 2 := by
      dsimp only [α]; ring
    linarith
  have hcs : nf * nu ≤ (α / 2) * nu ^ 2 + nf ^ 2 / (2 * α) := by
    have hpos : (0 : ℝ) < 2 * α := by positivity
    have hne : 2 * α ≠ 0 := hpos.ne'
    have hident : (α / 2) * nu ^ 2 + nf ^ 2 / (2 * α) - nf * nu =
        (α * nu - nf) ^ 2 / (2 * α) := by field_simp [hne]; ring
    linarith [hident, div_nonneg (sq_nonneg (α * nu - nf)) hpos.le]
  change (α / 2) * nu ^ 2 -
    ((1 / 2 : ℝ) * ν * gu0 ^ 2 + 2 * α * nu0 ^ 2 + nf ^ 2 / (2 * α)) ≤
    (1 / 2 : ℝ) * ν * gu ^ 2 - ipu
  linarith

private theorem strictConvexOn_quadGradSubLinear
    {U G V T D : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
    [AddCommGroup D] [Module ℝ D] [TopologicalSpace D]
    (gradL : U →L[ℝ] G) (valL : U →L[ℝ] V) (divL : U →L[ℝ] D) (trL : U →L[ℝ] T)
    (b : T) {ν C : ℝ} (hν : 0 < ν) (hC : 0 < C)
    (hpoinc : ∀ w : U, trL w = 0 → C * ‖w‖ ^ 2 ≤ ‖gradL w‖ ^ 2) (f : V) :
    StrictConvexOn ℝ {u : U | divL u = 0 ∧ trL u = b}
      (fun u ↦ (1 / 2 : ℝ) * ν * ‖gradL u‖ ^ 2 - ⟪f, valL u⟫_ℝ) := by
  refine ⟨?_, fun u hu v hv huv a c ha hc hac ↦ ?_⟩
  · intro u hu v hv a c ha hc hac
    refine ⟨?_, ?_⟩
    · rw [divL.map_add, divL.map_smul, divL.map_smul, hu.1, hv.1, smul_zero, smul_zero, add_zero]
    · rw [trL.map_add, trL.map_smul, trL.map_smul, hu.2, hv.2, ← add_smul, hac, one_smul]
  · have htr0 : trL (u - v) = 0 := by rw [trL.map_sub, hu.2, hv.2, sub_self]
    have hgrad_ne : gradL u ≠ gradL v := fun heq ↦ by
      have hp := hpoinc (u - v) htr0
      rw [gradL.map_sub, heq, sub_self, norm_zero, zero_pow two_ne_zero] at hp
      have h0 : u - v = 0 := norm_eq_zero.mp
        (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hp hC) (sq_nonneg _)))
      exact huv (sub_eq_zero.mp h0)
    have hlt : ‖a • gradL u + c • gradL v‖ ^ 2 < a * ‖gradL u‖ ^ 2 + c * ‖gradL v‖ ^ 2 := by
      rw [norm_affineComb_sq_eq _ _ hac]
      exact sub_lt_self _
        (mul_pos (mul_pos ha hc) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hgrad_ne))))
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, gradL.map_add, gradL.map_smul, gradL.map_smul,
      valL.map_add, valL.map_smul, valL.map_smul, inner_add_right,
      real_inner_smul_right, real_inner_smul_right]
    exact stokes_strictConvex_real hν hlt

private theorem existsUnique_isMinOn_quadGradSubLinear
    {U G V T D : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [SeminormedAddCommGroup T] [NormedSpace ℝ T] [T1Space T]
    [SeminormedAddCommGroup D] [NormedSpace ℝ D] [T1Space D]
    (gradL : U →L[ℝ] G) (valL : U →L[ℝ] V) (divL : U →L[ℝ] D) (trL : U →L[ℝ] T)
    (hval_le : ∀ u : U, ‖valL u‖ ≤ ‖u‖)
    (b : T) (hne : {u : U | divL u = 0 ∧ trL u = b}.Nonempty)
    {ν C : ℝ} (hν : 0 < ν) (hC : 0 < C)
    (hpoinc : ∀ w : U, trL w = 0 → C * ‖w‖ ^ 2 ≤ ‖gradL w‖ ^ 2) (f : V) :
    ∃! u : U, u ∈ {u : U | divL u = 0 ∧ trL u = b} ∧
      IsMinOn (fun u ↦ (1 / 2 : ℝ) * ν * ‖gradL u‖ ^ 2 - ⟪f, valL u⟫_ℝ)
        {u : U | divL u = 0 ∧ trL u = b} u := by
  obtain ⟨u₀, hu₀⟩ := hne
  let S : Set U := {u : U | divL u = 0 ∧ trL u = b}
  let J : U → ℝ := fun u ↦ (1 / 2 : ℝ) * ν * ‖gradL u‖ ^ 2 - ⟪f, valL u⟫_ℝ
  have hS_closed : IsClosed S := by
    rw [show S = (divL ⁻¹' {0}) ∩ (trL ⁻¹' {b}) by ext; rfl]
    exact (isClosed_singleton.preimage divL.continuous).inter
      (isClosed_singleton.preimage trL.continuous)
  have hcont : Continuous J :=
    (continuous_const.mul (gradL.continuous.norm.pow 2)).sub
      (continuous_const.inner valL.continuous)
  have hcoerc : IsNormCoerciveOn (fun u ↦ (J u : EReal)) S := by
    refine isNormCoerciveOn_of_rpow_norm_le
      (α := ((1 / 8 : ℝ) * ν * C) / 2)
      (β := (1 / 2 : ℝ) * ν * ‖gradL u₀‖ ^ 2 + 2 * ((1 / 8 : ℝ) * ν * C) * ‖u₀‖ ^ 2 +
        ‖f‖ ^ 2 / (2 * ((1 / 8 : ℝ) * ν * C)))
      (by positivity) (by norm_num : (1 : ℝ) ≤ 2) fun u hu ↦ ?_
    rw [EReal.coe_le_coe_iff, Real.rpow_two]
    have htr0 : trL (u - u₀) = 0 := by rw [trL.map_sub, hu.2, hu₀.2, sub_self]
    have htri_u : ‖u‖ ≤ ‖u - u₀‖ + ‖u₀‖ := by
      have h := norm_add_le (u - u₀) u₀; rwa [sub_add_cancel] at h
    have htri_g : ‖gradL (u - u₀)‖ ≤ ‖gradL u‖ + ‖gradL u₀‖ := by
      rw [gradL.map_sub]; exact norm_sub_le _ _
    have hval : ⟪f, valL u⟫_ℝ ≤ ‖f‖ * ‖u‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hval_le u) (norm_nonneg f))
    exact stokes_coercive_real hC hν (norm_nonneg u) (norm_nonneg _) (hpoinc (u - u₀) htr0)
      htri_u htri_g hval
  exact existsUnique_isMinOn_of_strictConvexOn
    surjective_inclusionInDoubleDual_of_innerProductSpace ⟨u₀, hu₀⟩ hS_closed
    (strictConvexOn_quadGradSubLinear gradL valL divL trL b hν hC hpoinc f)
    hcont.continuousOn.lowerSemicontinuousOn (Or.inr hcoerc)

private theorem stokes_poincare_zero_trace {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : PDE.SobolevH1Vec Ω,
      PDE.vecFrontierTraceEuclidL Nat.zero_lt_two hΩ v = 0 →
        C * ‖v‖ ^ 2 ≤ ‖PDE.sobolevGradL v‖ ^ 2 := by
  obtain ⟨C, hC, hpoinc⟩ :=
    PDE.poincare_sobolevH10Vec (Ω := Ω) (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1
  refine ⟨C, hC, fun v hv ↦ ?_⟩
  obtain ⟨w, hw⟩ :=
    (PDE.mem_range_sobolevH10VecInclL_iff_vecFrontierTraceEuclidL_eq_zero
      Nat.zero_lt_two hΩ v).mpr hv
  have hw_eq : PDE.sobolevH10VecInclL w = v := by rwa [ContinuousLinearMap.coe_coe] at hw
  have hnw : ‖v‖ = ‖w‖ := (congrArg norm hw_eq).symm.trans (PDE.norm_sobolevH10VecInclL w)
  rw [hnw, ← hw_eq]
  exact hpoinc w

/-- For `ν > 0`, `stokesEnergy ν f` is strictly convex on `stokesAdmissibleSet hΩ b`. -/
theorem strictConvexOn_stokesEnergy_stokesAdmissibleSet {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (b : PiLp 2 (fun _ : Fin 2 ↦
      Lp ℝ 2 (PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))))))
    {ν : ℝ} (hν : 0 < ν)
    (f : PiLp 2 (fun _ : Fin 2 ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))) :
    StrictConvexOn ℝ (stokesAdmissibleSet hΩ b) (stokesEnergy ν f) := by
  obtain ⟨C, hC, hpoinc⟩ := stokes_poincare_zero_trace hΩ
  rw [stokesEnergy_def]
  exact strictConvexOn_quadGradSubLinear PDE.sobolevGradL PDE.sobolevH1VecValueL PDE.sobolevDivL
    (PDE.vecFrontierTraceEuclidL Nat.zero_lt_two hΩ) b hν hC hpoinc f

/-- **Existence and uniqueness of the constrained Stokes minimizer (`Eq. (6.4)`)**. -/
theorem existsUnique_isMinOn_stokesEnergy {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (b : PiLp 2 (fun _ : Fin 2 ↦
      Lp ℝ 2 (PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2))))))
    (hne : (stokesAdmissibleSet hΩ b).Nonempty) {ν : ℝ} (hν : 0 < ν)
    (f : PiLp 2 (fun _ : Fin 2 ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))) :
    ∃! u : PDE.SobolevH1Vec Ω,
      u ∈ stokesAdmissibleSet hΩ b ∧ IsMinOn (stokesEnergy ν f) (stokesAdmissibleSet hΩ b) u := by
  obtain ⟨C, hC, hpoinc⟩ := stokes_poincare_zero_trace hΩ
  rw [stokesEnergy_def]
  exact existsUnique_isMinOn_quadGradSubLinear PDE.sobolevGradL PDE.sobolevH1VecValueL
    PDE.sobolevDivL (PDE.vecFrontierTraceEuclidL Nat.zero_lt_two hΩ)
    PDE.norm_sobolevH1VecValueL_le b hne hν hC hpoinc f

/-- Non-vacuity witness on the unit disk `B(0, 1) ⊆ ℝ²`: the nonzero divergence-free polynomial
field `(x₁, -x₀)` belongs to `stokesAdmissibleSet` for its boundary trace `b₀`. -/
theorem stokesAdmissibleSet_ball_nonempty_nontrivial :
    let U : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let hLip : MeasureTheory.IsBoundedLipschitzDomain (U : Set (EuclideanSpace ℝ (Fin 2))) :=
      (PDE.isBoundedCkHolderDomain_ball (d := 2) (k := 1) (γ := 0) le_rfl le_rfl le_rfl
        zero_le_one zero_lt_one 0).isBoundedLipschitzDomain
    let u₀ : PDE.SobolevH1Vec U :=
      WithLp.toLp 2 ![PDE.coordW1pBall 1 1, -PDE.coordW1pBall 1 0]
    u₀ ∈ stokesAdmissibleSet hLip
        (PDE.vecFrontierTraceEuclidL Nat.zero_lt_two hLip u₀) ∧ u₀ ≠ 0 := by
  intro U hLip u₀
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))) := ⟨by
    change volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hpart (i j : Fin 2) : PDE.w1pPartialDerivL j (PDE.coordW1pBall (d := 2) 1 i) =
      Lp.const 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))))
        (if i = j then 1 else 0) := by
    have hgrad : W1p.gradient (PDE.coordW1pBall (d := 2) 1 i) =
        Lp.const 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))))
          (EuclideanSpace.single i (1 : ℝ)) := by
      let e_i : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1
      let gLp : Lp (EuclideanSpace ℝ (Fin 2)) 2
          (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))) := Lp.const 2 _ e_i
      change W1p.gradient (PDE.coordW1pBall (d := 2) 1 i) = gLp
      have hweak_g : HasWeakFDerivOn (volume : Measure (EuclideanSpace ℝ (Fin 2))) U
          (W1p.value (PDE.coordW1pBall (d := 2) 1 i) : EuclideanSpace ℝ (Fin 2) → ℝ)
          (fun x ↦ innerSL ℝ (gLp x)) := by
        have hdiff : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin 2))),
            DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) x := fun x _ ↦
          (EuclideanSpace.proj (𝕜 := ℝ) i :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt
        have hfderiv : ∀ x : EuclideanSpace ℝ (Fin 2),
            fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) x = innerSL ℝ e_i := fun x ↦ by
          have h1 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) x =
              (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
            (EuclideanSpace.proj (𝕜 := ℝ) i :
              EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.fderiv
          rw [h1]; ext v; change v i = ⟪e_i, v⟫_ℝ; simp [e_i, EuclideanSpace.inner_single_left]
        have hloc : LocallyIntegrableOn
            (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i)) (U : Set _) volume := by
          rw [show fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) = fun _ ↦ innerSL ℝ e_i from
            funext hfderiv]
          exact locallyIntegrableOn_const _
        have hg_ae : (gLp : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[
            volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))] fun _ ↦ e_i :=
          Lp.coeFn_const 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))) e_i
        exact ((hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := U) hloc hdiff).congr_ae
          (PDE.value_coordW1pBall_ae (d := 2) 1 i).symm).congr_ae_deriv (by
            filter_upwards [hg_ae] with x hx; rw [hfderiv x, hx])
      have huq := (W1p.hasWeakFDerivOn (PDE.coordW1pBall (d := 2) 1 i)).ae_eq hweak_g
      refine Lp.ext ?_
      filter_upwards [huq] with x hx
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective (by
        ext v
        simpa [InnerProductSpace.toDual_apply_apply] using DFunLike.congr_fun hx v)
    refine Lp.ext ?_
    filter_upwards [PDE.w1pPartialDerivL_apply_ae j (PDE.coordW1pBall (d := 2) 1 i),
      Lp.coeFn_const 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))))
        (EuclideanSpace.single i (1 : ℝ)),
      Lp.coeFn_const 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))))
        (if i = j then (1 : ℝ) else 0)] with x hx hg hc
    rw [hx, hc, hgrad, hg]
    dsimp only [Function.const_apply]
    rw [EuclideanSpace.inner_single_left]
    simp [PiLp.single_apply]
  refine ⟨⟨?_, rfl⟩, fun h0 ↦ ?_⟩
  · rw [PDE.sobolevDivL_apply, Fin.sum_univ_two]
    have h_u0 : u₀ 0 = PDE.coordW1pBall (d := 2) 1 1 := rfl
    have h_u1 : u₀ 1 = -PDE.coordW1pBall (d := 2) 1 0 := rfl
    rw [h_u0, h_u1, map_neg, hpart 1 0, hpart 0 1]
    simp
  · have hval0 : W1p.value (u₀ 0) = 0 := by
      have hu00 : u₀ 0 = 0 := congrArg (fun u : PDE.SobolevH1Vec U ↦ u 0) h0
      rw [hu00, ← W1p.valueL_apply 0, map_zero]
    have hae0 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) =ᵐ[
        volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
      filter_upwards [PDE.value_coordW1pBall_ae (d := 2) 1 1,
        Lp.coeFn_zero ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))))] with x hx hz
      change W1p.value (u₀ 0) x = _ at hx
      rw [hval0] at hx
      exact hx.symm.trans hz
    have hball_pos : 0 < volume (Metric.ball (WithLp.toLp 2 ![0, 1 / 2]) (1 / 4) :
        Set (EuclideanSpace ℝ (Fin 2))) :=
      Metric.measure_ball_pos volume _ (by norm_num)
    have hsub : Metric.ball (WithLp.toLp 2 ![0, (1 / 2 : ℝ)]) (1 / 4) ⊆
        (U : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro x hx
      change dist x 0 < 1
      rw [Metric.mem_ball] at hx
      have hn : ‖WithLp.toLp 2 ![0, (1 / 2 : ℝ)]‖ ≤ 1 / 2 := by
        refine le_of_sq_le_sq ?_ (by norm_num)
        rw [EuclideanSpace.norm_sq_eq]; simp
      calc dist x 0 ≤ dist x (WithLp.toLp 2 ![0, (1 / 2 : ℝ)]) +
          ‖WithLp.toLp 2 ![0, (1 / 2 : ℝ)]‖ := by
            simpa [dist_zero_right] using dist_triangle x (WithLp.toLp 2 ![0, (1 / 2 : ℝ)]) 0
        _ < 1 / 4 + 1 / 2 := by linarith
        _ < 1 := by norm_num
    have hae_sub : ∀ᵐ x ∂volume.restrict (Metric.ball (WithLp.toLp 2 ![0, (1 / 2 : ℝ)]) (1 / 4)),
        x 1 = 0 := ae_restrict_of_ae_restrict_of_subset hsub hae0
    have hne_pt : ∃ x ∈ Metric.ball (WithLp.toLp 2 ![0, (1 / 2 : ℝ)]) (1 / 4), x 1 = 0 := by
      have : (ae (volume.restrict (Metric.ball (WithLp.toLp 2 ![0, (1 / 2 : ℝ)]) (1 / 4)))).NeBot :=
        ae_neBot.2 (by
          rw [Ne, Measure.restrict_eq_zero]
          exact hball_pos.ne')
      obtain ⟨x, hx1, hx2⟩ := (hae_sub.and (ae_restrict_mem measurableSet_ball)).exists
      exact ⟨x, hx2, hx1⟩
    obtain ⟨x, hx_mem, hx1⟩ := hne_pt
    have hdist : |x 1 - 1 / 2| < 1 / 4 := by
      have := (PiLp.dist_apply_le x (WithLp.toLp 2 ![0, (1 / 2 : ℝ)]) 1).trans_lt
        (Metric.mem_ball.mp hx_mem)
      simpa [Real.dist_eq] using this
    rw [hx1] at hdist; norm_num at hdist

/-- Manufactured velocity `u(x) = ((1/2) x₀^2 |x₀| x₁, -(3/4) x₀ |x₀| x₁^2)ᵀ` (`Section 6.5`). -/
def stokesManufacturedVel (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![(1 / 2 : ℝ) * x 0 ^ 2 * |x 0| * x 1, -(3 / 4 : ℝ) * x 0 * |x 0| * x 1 ^ 2]

@[simp]
theorem stokesManufacturedVel_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    stokesManufacturedVel x 0 = (1 / 2 : ℝ) * x 0 ^ 2 * |x 0| * x 1 := by
  unfold stokesManufacturedVel; rfl

@[simp]
theorem stokesManufacturedVel_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    stokesManufacturedVel x 1 = -(3 / 4 : ℝ) * x 0 * |x 0| * x 1 ^ 2 := by
  unfold stokesManufacturedVel; rfl

/-- Manufactured hydrostatic pressure `p(x) = x₀` (`Section 6.5`). -/
def stokesManufacturedPressure (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0

@[simp]
theorem stokesManufacturedPressure_apply (x : EuclideanSpace ℝ (Fin 2)) :
    stokesManufacturedPressure x = x 0 := by
  unfold stokesManufacturedPressure; rfl

/-- Manufactured Stokes forcing
`f(x) = (-3 |x₀| x₁ + 1, (3/2) sgn(x₀) x₁^2 + (3/2) x₀ |x₀|)ᵀ` (`Section 6.5`, line 2527). -/
def stokesManufacturedForcing (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  ![-3 * |x 0| * x 1 + 1, (3 / 2 : ℝ) * Real.sign (x 0) * x 1 ^ 2 + (3 / 2 : ℝ) * x 0 * |x 0|]

@[simp]
theorem stokesManufacturedForcing_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    stokesManufacturedForcing x 0 = -3 * |x 0| * x 1 + 1 := by
  unfold stokesManufacturedForcing; rfl

@[simp]
theorem stokesManufacturedForcing_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    stokesManufacturedForcing x 1 =
      (3 / 2 : ℝ) * (x 0).sign * x 1 ^ 2 + (3 / 2 : ℝ) * x 0 * |x 0| := by
  unfold stokesManufacturedForcing; rfl

/-- Componentwise `C^1` regularity of `stokesManufacturedVel` on `ℝ^2` (`Section 6.5`). -/
theorem contDiff_stokesManufacturedVel : ContDiff ℝ 1 stokesManufacturedVel := by
  have p0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have p1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have h0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ stokesManufacturedVel x 0) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ stokesManufacturedVel x 0) =
        fun x ↦ (1 / 2 : ℝ) * (x 0 ^ 2 * |x 0|) * x 1 by ext x; simp [mul_assoc]]
    exact (contDiff_const.mul ((contDiff_sq_mul_abs.of_le (by norm_num)).comp p0)).mul p1
  have h1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ stokesManufacturedVel x 1) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ stokesManufacturedVel x 1) =
        fun x ↦ -(3 / 4 : ℝ) * (x 0 * |x 0|) * x 1 ^ 2 by ext x; simp [mul_assoc]]
    exact (contDiff_const.mul (contDiff_abs_mul_self.comp p0)).mul (p1.pow 2)
  exact contDiff_pi.mpr fun i ↦ by fin_cases i <;> [exact h0; exact h1]

private lemma fderiv_stokesVel0 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y ↦ stokesManufacturedVel y 0)
      (((3 / 2 : ℝ) * x 0 * |x 0| * x 1) •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        ((1 / 2 : ℝ) * x 0 ^ 2 * |x 0|) •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y 0 ^ 2 * |y 0|))
      (((3 / 2 : ℝ) * x 0 * |x 0|) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    have hd := ((hasDerivAt_sq_mul_abs (x 0)).const_mul (1 / 2 : ℝ)).comp_hasFDerivAt x
      (hasFDerivAt_coord 0 x)
    refine hd.congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul]; ring
  have hmul := h0.mul (hasFDerivAt_coord (d := 2) 1 x)
  have heq : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y 0 ^ 2 * |y 0|)) *
      fun y ↦ y 1) = fun y ↦ stokesManufacturedVel y 0 := by
    ext y; simp [Pi.mul_apply, mul_assoc]
  rw [heq] at hmul
  refine hmul.congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma fderiv_stokesVel1 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y ↦ stokesManufacturedVel y 1)
      ((-(3 / 2 : ℝ) * |x 0| * x 1 ^ 2) •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (-(3 / 2 : ℝ) * x 0 * |x 0| * x 1) •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(3 / 4 : ℝ) * (y 0 * |y 0|))
      ((-(3 / 2 : ℝ) * |x 0|) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    have hd := ((hasDerivAt_abs_mul_self (x 0)).const_mul (-(3 / 4 : ℝ))).comp_hasFDerivAt x
      (hasFDerivAt_coord 0 x)
    refine hd.congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul]; ring
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2)
      ((2 * x 1) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    have hd := (hasDerivAt_pow 2 (x 1)).comp_hasFDerivAt x (hasFDerivAt_coord 1 x)
    refine hd.congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul]; ring
  have hmul := h0.mul h1
  have heq : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ -(3 / 4 : ℝ) * (y 0 * |y 0|)) *
      fun y ↦ y 1 ^ 2) = fun y ↦ stokesManufacturedVel y 1 := by
    ext y; simp [Pi.mul_apply, mul_assoc]
  rw [heq] at hmul
  refine hmul.congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-- **Exact divergence-freeness of `stokesManufacturedVel`** everywhere on `ℝ^2` (`Section 6.5`). -/
theorem div_stokesManufacturedVel_eq_zero (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z ↦ stokesManufacturedVel z 0) x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun z ↦ stokesManufacturedVel z 1) x (EuclideanSpace.single 1 1) = 0 := by
  rw [(fderiv_stokesVel0 x).fderiv, (fderiv_stokesVel1 x).fderiv]
  simp

/-- **Exact Stokes momentum equation off the crease `x₀ = 0` (`Section 6.5`)**:
`-Δu(x) = f(x) - ∇p(x)` for every `x` with `x 0 ≠ 0`. -/
theorem stokesManufacturedVel_momentum_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 ≠ 0)
    (i : Fin 2) :
    -(fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ stokesManufacturedVel y i) z
          (EuclideanSpace.single 0 1)) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ stokesManufacturedVel y i) z
          (EuclideanSpace.single 1 1)) x (EuclideanSpace.single 1 1)) =
      stokesManufacturedForcing x i -
        fderiv ℝ stokesManufacturedPressure x (EuclideanSpace.single i 1) := by
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have hp : fderiv ℝ stokesManufacturedPressure x (EuclideanSpace.single i 1) =
      if i = 0 then 1 else 0 := by
    rw [show stokesManufacturedPressure = fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 from
      funext stokesManufacturedPressure_apply, (hasFDerivAt_coord 0 x).fderiv, proj_single_apply]
    simp [eq_comm]
  rw [hp]
  fin_cases i
  · have hfun0 : (fun z ↦ fderiv ℝ (fun y ↦ stokesManufacturedVel y 0) z
        (EuclideanSpace.single 0 1)) =
        ((fun z ↦ (3 / 2 : ℝ) * (z 0 * |z 0|)) * fun z ↦ z 1) := by
      ext z; rw [(fderiv_stokesVel0 z).fderiv]
      simp only [Pi.mul_apply, add_apply, smul_apply, proj_single_apply, smul_eq_mul,
        Fin.isValue, h10, ↓reduceIte]
      ring
    have hfun1 : (fun z ↦ fderiv ℝ (fun y ↦ stokesManufacturedVel y 0) z
        (EuclideanSpace.single 1 1)) = fun z ↦ (1 / 2 : ℝ) * (z 0 ^ 2 * |z 0|) := by
      ext z; rw [(fderiv_stokesVel0 z).fderiv]
      simp only [add_apply, smul_apply, proj_single_apply, smul_eq_mul,
        Fin.isValue, h01, ↓reduceIte]
      ring
    have ha0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (3 / 2 : ℝ) * (z 0 * |z 0|))
        ((3 * |x 0|) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
      have hd := ((hasDerivAt_abs_mul_self (x 0)).const_mul (3 / 2 : ℝ)).comp_hasFDerivAt x
        (hasFDerivAt_coord 0 x)
      refine hd.congr_fderiv ?_
      ext v; simp only [smul_apply, smul_eq_mul]; ring
    have ha1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (z 0 ^ 2 * |z 0|))
        (((3 / 2 : ℝ) * x 0 * |x 0|) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
      have hd := ((hasDerivAt_sq_mul_abs (x 0)).const_mul (1 / 2 : ℝ)).comp_hasFDerivAt x
        (hasFDerivAt_coord 0 x)
      refine hd.congr_fderiv ?_
      ext v; simp only [smul_apply, smul_eq_mul]; ring
    change -(fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ stokesManufacturedVel y 0) z
        (EuclideanSpace.single 0 1)) x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ stokesManufacturedVel y 0) z
        (EuclideanSpace.single 1 1)) x (EuclideanSpace.single 1 1)) =
      stokesManufacturedForcing x 0 - 1
    rw [hfun0, hfun1, (ha0.mul (hasFDerivAt_coord (d := 2) 1 x)).fderiv, ha1.fderiv]
    simp; ring
  · have hfun0 : (fun z ↦ fderiv ℝ (fun y ↦ stokesManufacturedVel y 1) z
        (EuclideanSpace.single 0 1)) =
        ((fun z ↦ -(3 / 2 : ℝ) * |z 0|) * fun z ↦ z 1 ^ 2) := by
      ext z; rw [(fderiv_stokesVel1 z).fderiv]
      simp only [Pi.mul_apply, add_apply, smul_apply, proj_single_apply, smul_eq_mul,
        Fin.isValue, h10, ↓reduceIte]
      ring
    have hfun1 : (fun z ↦ fderiv ℝ (fun y ↦ stokesManufacturedVel y 1) z
        (EuclideanSpace.single 1 1)) =
        ((fun z ↦ -(3 / 2 : ℝ) * (z 0 * |z 0|)) * fun z ↦ z 1) := by
      ext z; rw [(fderiv_stokesVel1 z).fderiv]
      simp only [Pi.mul_apply, add_apply, smul_apply, proj_single_apply, smul_eq_mul,
        Fin.isValue, h01, ↓reduceIte]
      ring
    have h_abs : HasDerivAt (fun t : ℝ ↦ |t|) (Real.sign (x 0)) (x 0) := by
      rcases lt_or_gt_of_ne hx with hneg | hpos
      · rw [Real.sign_of_neg hneg]
        exact ((hasDerivAt_id (x 0)).neg).congr_of_eventuallyEq (by
          filter_upwards [eventually_lt_nhds hneg] with t ht; exact abs_of_neg ht)
      · rw [Real.sign_of_pos hpos]
        exact (hasDerivAt_id (x 0)).congr_of_eventuallyEq (by
          filter_upwards [eventually_gt_nhds hpos] with t ht; exact abs_of_pos ht)
    have ha0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -(3 / 2 : ℝ) * |z 0|)
        ((-(3 / 2 : ℝ) * Real.sign (x 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
      have hd := (h_abs.const_mul (-(3 / 2 : ℝ))).comp_hasFDerivAt x (hasFDerivAt_coord 0 x)
      refine hd.congr_fderiv ?_
      ext v; simp only [smul_apply, smul_eq_mul]
    have hb0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 ^ 2)
        ((2 * x 1) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
      have hd := (hasDerivAt_pow 2 (x 1)).comp_hasFDerivAt x (hasFDerivAt_coord 1 x)
      refine hd.congr_fderiv ?_
      ext v; simp only [smul_apply, smul_eq_mul]; ring
    have ha1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -(3 / 2 : ℝ) * (z 0 * |z 0|))
        ((-3 * |x 0|) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
      have hd := ((hasDerivAt_abs_mul_self (x 0)).const_mul (-(3 / 2 : ℝ))).comp_hasFDerivAt x
        (hasFDerivAt_coord 0 x)
      refine hd.congr_fderiv ?_
      ext v; simp only [smul_apply, smul_eq_mul]; ring
    change -(fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ stokesManufacturedVel y 1) z
        (EuclideanSpace.single 0 1)) x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ stokesManufacturedVel y 1) z
        (EuclideanSpace.single 1 1)) x (EuclideanSpace.single 1 1)) =
      stokesManufacturedForcing x 1 - 0
    rw [hfun0, hfun1, (ha0.mul hb0).fderiv, (ha1.mul (hasFDerivAt_coord (d := 2) 1 x)).fderiv]
    simp; ring

/-- Along the crease `x₀ = 0` with `x₁ ≠ 0`, `stokesManufacturedVel` is not `C^2` (`line 2546`). -/
theorem not_contDiffAt_two_stokesManufacturedVel {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 = 0) (hx1 : x 1 ≠ 0) :
    ¬ ContDiffAt ℝ 2 stokesManufacturedVel x := by
  intro hcd
  have hcd1 : ContDiffAt ℝ 2 (fun y ↦ stokesManufacturedVel y 1) x := (contDiffAt_pi.mp hcd) 1
  let line : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, x 1]
  have hline0 : line 0 = x := by ext i; fin_cases i <;> simp [line, hx0]
  have hline_cd : ContDiff ℝ 2 line := by
    have heq : line = fun t : ℝ ↦
        t • EuclideanSpace.single (0 : Fin 2) 1 + x 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext t i; fin_cases i <;> simp [line]
    rw [heq]; exact (contDiff_id.smul contDiff_const).add contDiff_const
  have hg_cd : ContDiffAt ℝ 1
      (fun t ↦ fderiv ℝ (fun y ↦ stokesManufacturedVel y 1) (line t)
        (EuclideanSpace.single 0 1)) 0 := by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ (fun y ↦ stokesManufacturedVel y 1)) (line 0) :=
      (hline0 ▸ hcd1).fderiv_right (m := 1) le_rfl
    exact (hfd.comp 0 ((hline_cd.contDiffAt (x := 0)).of_le (by norm_num))).clm_apply
      contDiffAt_const
  let g : ℝ → ℝ := fun t ↦ -(3 / 2 : ℝ) * |t| * x 1 ^ 2
  have hg_eq : (fun t ↦ fderiv ℝ (fun y ↦ stokesManufacturedVel y 1) (line t)
      (EuclideanSpace.single 0 1)) = g := by
    ext t; rw [(fderiv_stokesVel1 (line t)).fderiv]
    simp [line, g]
  have hg_diff : DifferentiableAt ℝ g 0 := hg_eq ▸ hg_cd.differentiableAt one_ne_zero
  let L : ℝ := deriv g 0
  have hL : HasDerivAt g L 0 := hg_diff.hasDerivAt
  have hpos : HasDerivWithinAt g (-(3 / 2 : ℝ) * x 1 ^ 2) (Ici 0) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(3 / 2 : ℝ) * t * x 1 ^ 2) (-(3 / 2 : ℝ) * x 1 ^ 2) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-(3 / 2 : ℝ))).mul_const (x 1 ^ 2))
    refine hlin.hasDerivWithinAt.congr (fun t ht ↦ ?_) (by simp [g])
    simp only [g, abs_of_nonneg (mem_Ici.mp ht)]
  have hneg : HasDerivWithinAt g ((3 / 2 : ℝ) * x 1 ^ 2) (Iic 0) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (3 / 2 : ℝ) * t * x 1 ^ 2) ((3 / 2 : ℝ) * x 1 ^ 2) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (3 / 2 : ℝ)).mul_const (x 1 ^ 2))
    refine hlin.hasDerivWithinAt.congr (fun t ht ↦ ?_) (by simp [g])
    simp only [g, abs_of_nonpos (mem_Iic.mp ht)]; ring
  have h1 : L = -(3 / 2 : ℝ) * x 1 ^ 2 :=
    UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffWithinAt_Ici 0) hL.hasDerivWithinAt hpos
  have h2 : L = (3 / 2 : ℝ) * x 1 ^ 2 :=
    UniqueDiffWithinAt.eq_deriv (Iic 0) (uniqueDiffWithinAt_Iic 0) hL.hasDerivWithinAt hneg
  have hsq_pos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
  linarith

/-- `stokesManufacturedVel` is not `C^2` on `ℝ^2` (`Section 6.5`, line 2546). -/
theorem not_contDiff_two_stokesManufacturedVel :
    ¬ ContDiff ℝ 2 stokesManufacturedVel := fun h ↦
  not_contDiffAt_two_stokesManufacturedVel (x := WithLp.toLp 2 ![0, 1])
    (by simp) (by simp) h.contDiffAt

/-- **Exact pointwise divergence-freeness of 2D vector optimal recovery (`Section 6.5`)**:
for any `C^3` potential `ψ` inducing `divFreeMatrixKernel2D ψ`, the optimal recovery interpolant
`u = vectorOptimalRecovery hK x_nodes z` satisfies `∂₀ u₀(x) + ∂₁ u₁(x) = 0` on `ℝ^2`. -/
theorem div_vRKHSEval_vectorOptimalRecovery_divFreeMatrixKernel2D_eq_zero
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hK : IsMatrixValuedKernel (divFreeMatrixKernel2D ψ))
    {M : ℕ} (x_nodes : Fin M → EuclideanSpace ℝ (Fin 2)) (z : Fin M → Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ vRKHSEval hK (vectorOptimalRecovery hK x_nodes z) y 0)
        x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ vRKHSEval hK (vectorOptimalRecovery hK x_nodes z) y 1)
        x (EuclideanSpace.single 1 1) = 0 := by
  let w : Fin M → Fin 2 → ℝ := fun j b ↦
    (blockGramMatrix (divFreeMatrixKernel2D ψ) x_nodes)⁻¹.mulVec (Function.uncurry z) (j, b)
  have heval (a : Fin 2) :
      (fun y ↦ vRKHSEval hK (vectorOptimalRecovery hK x_nodes z) y a) =
        fun y ↦ ∑ j : Fin M, ∑ b : Fin 2, divFreeMatrixKernel2D ψ y (x_nodes j) a b * w j b :=
    funext fun y ↦ vRKHSEval_vectorOptimalRecovery hK x_nodes z y a
  have hdiff_hess (i j : Fin 2) : Differentiable ℝ (fun s ↦ hessianMatrix ψ s i j) := by
    have hcd : ContDiff ℝ 1 (fun s ↦ hessianMatrix ψ s i j) := by
      simpa only [hessianMatrix_apply] using
        (((hψ.fderiv_right (m := 2) le_rfl).fderiv_right (m := 1) le_rfl).clm_apply
          contDiff_const).clm_apply contDiff_const
    exact fun s ↦ (hcd.contDiffAt (x := s)).differentiableAt one_ne_zero
  have hdiff_ker (y₀ : EuclideanSpace ℝ (Fin 2)) (a b : Fin 2) :
      Differentiable ℝ (fun y ↦ divFreeMatrixKernel2D ψ y y₀ a b) := by
    intro y
    have hsub : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - y₀) y :=
      differentiableAt_id.sub (differentiableAt_const y₀)
    fin_cases a <;> fin_cases b
    · change DifferentiableAt ℝ (fun z ↦ divFreeMatrixKernel2D ψ z y₀ 0 0) y
      have hfn : (fun z ↦ divFreeMatrixKernel2D ψ z y₀ 0 0) =
          fun z ↦ -hessianMatrix ψ (z - y₀) 1 1 :=
        funext fun z ↦ divFreeMatrixKernel2D_apply_zero_zero ψ z y₀
      rw [hfn]
      exact ((hdiff_hess 1 1 (y - y₀)).comp y hsub).neg
    · change DifferentiableAt ℝ (fun z ↦ divFreeMatrixKernel2D ψ z y₀ 0 1) y
      have hfn : (fun z ↦ divFreeMatrixKernel2D ψ z y₀ 0 1) =
          fun z ↦ hessianMatrix ψ (z - y₀) 0 1 :=
        funext fun z ↦ divFreeMatrixKernel2D_apply_zero_one ψ z y₀
      rw [hfn]
      exact (hdiff_hess 0 1 (y - y₀)).comp y hsub
    · change DifferentiableAt ℝ (fun z ↦ divFreeMatrixKernel2D ψ z y₀ 1 0) y
      have hfn : (fun z ↦ divFreeMatrixKernel2D ψ z y₀ 1 0) =
          fun z ↦ hessianMatrix ψ (z - y₀) 0 1 :=
        funext fun z ↦ divFreeMatrixKernel2D_apply_one_zero ψ z y₀
      rw [hfn]
      exact (hdiff_hess 0 1 (y - y₀)).comp y hsub
    · change DifferentiableAt ℝ (fun z ↦ divFreeMatrixKernel2D ψ z y₀ 1 1) y
      have hfn : (fun z ↦ divFreeMatrixKernel2D ψ z y₀ 1 1) =
          fun z ↦ -hessianMatrix ψ (z - y₀) 0 0 :=
        funext fun z ↦ divFreeMatrixKernel2D_apply_one_one ψ z y₀
      rw [hfn]
      exact ((hdiff_hess 0 0 (y - y₀)).comp y hsub).neg
  have hfderiv_eval (a : Fin 2) :
      fderiv ℝ (fun y ↦ vRKHSEval hK (vectorOptimalRecovery hK x_nodes z) y a)
          x (EuclideanSpace.single a 1) =
        ∑ j : Fin M, ∑ b : Fin 2,
          fderiv ℝ (fun y ↦ divFreeMatrixKernel2D ψ y (x_nodes j) a b)
            x (EuclideanSpace.single a 1) * w j b := by
    rw [heval a, fderiv_fun_sum fun j _ ↦ DifferentiableAt.fun_sum fun b _ ↦
      (hdiff_ker (x_nodes j) a b x).mul_const (w j b)]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_fun_sum fun b _ ↦ (hdiff_ker (x_nodes j) a b x).mul_const (w j b)]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [fderiv_mul_const (hdiff_ker (x_nodes j) a b x), smul_apply, smul_eq_mul, mul_comm]
  have hsymm (y y₀ : EuclideanSpace ℝ (Fin 2)) (a b : Fin 2) :
      divFreeMatrixKernel2D ψ y y₀ a b = divFreeMatrixKernel2D ψ y y₀ b a := by
    fin_cases a <;> fin_cases b <;> rfl
  rw [hfderiv_eval 0, hfderiv_eval 1, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have hdiv_row := div_row_divFreeMatrixKernel2D_eq_zero hψ (x_nodes j) x b
  rw [show (fun y ↦ divFreeMatrixKernel2D ψ y (x_nodes j) 0 b) =
        fun y ↦ divFreeMatrixKernel2D ψ y (x_nodes j) b 0 from
          funext fun y ↦ hsymm y (x_nodes j) 0 b,
    show (fun y ↦ divFreeMatrixKernel2D ψ y (x_nodes j) 1 b) =
        fun y ↦ divFreeMatrixKernel2D ψ y (x_nodes j) b 1 from
          funext fun y ↦ hsymm y (x_nodes j) 1 b]
  linear_combination w j b * hdiv_row

/-- Non-vacuity witness for `div_vRKHSEval_vectorOptimalRecovery_divFreeMatrixKernel2D_eq_zero`:
`ψ(r) = cos(r₀ + r₁)` induces a genuine symmetric PSD matrix kernel `divFreeMatrixKernel2D ψ`. -/
theorem divFreeMatrixKernel2D_cos_sum_isMatrixValuedKernel :
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun r ↦ Real.cos (r 0 + r 1)
    ContDiff ℝ 3 ψ ∧ IsMatrixValuedKernel (divFreeMatrixKernel2D ψ) := by
  intro ψ
  have hψ_top : ContDiff ℝ ⊤ ψ := Real.contDiff_cos.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.add
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)
  have hψ_grad (r : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt ψ
        ((-Real.sin (r 0 + r 1)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)))
        r := by
    have hd := (Real.hasDerivAt_cos (r 0 + r 1)).comp_hasFDerivAt r
      ((hasFDerivAt_coord 0 r).add (hasFDerivAt_coord 1 r))
    exact hd.congr_fderiv (by ext v; simp)
  have hhess (r : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
      hessianMatrix ψ r i j = -Real.cos (r 0 + r 1) := by
    have hdiff : Differentiable ℝ (fderiv ℝ ψ) := fun s ↦
      ((hψ_top.of_le le_top).contDiffAt (x := s)).fderiv_right (m := 1) le_rfl |>.differentiableAt
        one_ne_zero
    rw [hessianMatrix_apply, ← fderiv_clm_apply_const_apply (hdiff r)]
    have hfirst : (fun s ↦ fderiv ℝ ψ s (EuclideanSpace.single j 1)) =
        fun s ↦ -Real.sin (s 0 + s 1) := by
      ext s; rw [(hψ_grad s).fderiv]; fin_cases j <;> simp
    change fderiv ℝ (fun s ↦ fderiv ℝ ψ s (EuclideanSpace.single j 1)) r
      (EuclideanSpace.single i 1) = -Real.cos (r 0 + r 1)
    rw [hfirst]
    have hf : HasFDerivAt (fun s : EuclideanSpace ℝ (Fin 2) ↦ -Real.sin (s 0 + s 1)) _ r :=
      (((Real.hasDerivAt_sin (r 0 + r 1)).comp_hasFDerivAt r
        ((hasFDerivAt_coord 0 r).add (hasFDerivAt_coord 1 r))).neg).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hf.fderiv]; fin_cases i <;> simp
  have hK_eq (x y : EuclideanSpace ℝ (Fin 2)) (a b : Fin 2) :
      divFreeMatrixKernel2D ψ x y a b =
        Real.cos ((x 0 + x 1) - (y 0 + y 1)) * (if a = b then 1 else -1) := by
    have hsub : (x - y) 0 + (x - y) 1 = (x 0 + x 1) - (y 0 + y 1) := by
      simp only [PiLp.sub_apply]; ring
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rw [divFreeMatrixKernel2D_apply_zero_zero, hhess, hsub]; simp
    · rw [divFreeMatrixKernel2D_apply_zero_one, hhess, hsub]; simp
    · rw [divFreeMatrixKernel2D_apply_one_zero, hhess, hsub]; simp
    · rw [divFreeMatrixKernel2D_apply_one_one, hhess, hsub]; simp
  refine ⟨hψ_top.of_le (by simp), fun x y ↦ ?_, fun n x c ↦ ?_⟩
  · ext a b; simp only [Matrix.transpose_apply, hK_eq]
    rw [← neg_sub (y 0 + y 1) (x 0 + x 1), Real.cos_neg, eq_comm]
    by_cases hab : a = b
    · simp [hab]
    · have hne : b ≠ a := Ne.symm hab
      simp [hab, hne]
  · have hquad :
        (∑ i, ∑ j, ∑ a : Fin 2, ∑ b : Fin 2,
            c i a * divFreeMatrixKernel2D ψ (x i) (x j) a b * c j b) =
          (∑ i : Fin n, (c i 0 - c i 1) * Real.cos (x i 0 + x i 1)) ^ 2 +
            (∑ i : Fin n, (c i 0 - c i 1) * Real.sin (x i 0 + x i 1)) ^ 2 := by
      have hinner (i j : Fin n) :
          (∑ a : Fin 2, ∑ b : Fin 2, c i a * divFreeMatrixKernel2D ψ (x i) (x j) a b * c j b) =
            (c i 0 - c i 1) * (c j 0 - c j 1) *
              (Real.cos (x i 0 + x i 1) * Real.cos (x j 0 + x j 1) +
                Real.sin (x i 0 + x i 1) * Real.sin (x j 0 + x j 1)) := by
        simp only [Fin.sum_univ_two, hK_eq, Real.cos_sub]; norm_num; ring
      simp_rw [hinner, sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hquad]; positivity

end StokesBenchmark

end Papers.arxiv_2609_30049

end
