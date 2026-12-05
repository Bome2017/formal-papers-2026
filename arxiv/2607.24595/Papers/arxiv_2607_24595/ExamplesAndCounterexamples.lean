module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kang-Kang Zhang, Emilia Fridman, Pengfei
   Wang, "Fixed-time stabilization of systems with nilpotent matrices in the presence of large
   unknown delays", arXiv:2607.24595 (v3), https://arxiv.org/abs/2607.24595. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24595.ContinuousNominal
public import Papers.arxiv_2607_24595.ContinuousPerturbed
public import Papers.arxiv_2607_24595.ContinuousRemark3Bounds
public import Papers.arxiv_2607_24595.DiscreteBounds
public import Papers.arxiv_2607_24595.DiscreteTime

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Section 4 Simulation Examples: Examples 1–2 (`paper.tex:1498-1711`)

Formalization of Section 4 (*Simulation Results*, Examples 1–2) of `arXiv:2607.24595v3` (
*Fixed-time stabilization of systems with nilpotent matrices in the presence of large unknown
delays*) with sector bounds, computable Remark 3 / Remark 8 sufficiency checks, fixed-time ISS
theorems, and genuine closed-loop trajectory witnesses, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Examples 3–4 live in
`Papers.arxiv_2607_24595.ExamplesHigherOrderAndDelay`.

## Main declarations

* **Example 1 (`\label{sys_simu}`, `paper.tex:1498-1611`)**: `ex1A`, `ex1B0`, `ex1DeltaB`,
  `ex1Nonlin`, `ex1A_sq_eq_zero`, `ex1A_ne_zero`, `ex1_isControllable`, `ex1_ctNominalAssump`,
  `ex1_sector_bound`, `ex1_sector_bound_euclid`, `ex1_case1_witness`,
  `ex1_case1_noisy_fixedTimeISS`, `ex1_case1_noisy_witness`, `ex1_remark3_sufficient`, and
  `ex1_remark3_sufficient_case1`.
* **Example 2 (`\label{x_ky}`, `paper.tex:1613-1711`)**: `ex2Ad`, `ex2Bd0`, `ex2DeltaBd`,
  `ex2Nonlin`, `ex2_norm_bd0`, `ex2_norm_deltaBd`, `ex2Ad_sub_one_sq_eq_zero`,
  `ex2_isControllable`, `ex2_dtNominalAssump`, `ex2_sector_bound`, `ex2_sector_bound_euclid`,
  `ex2_case1_witness`, `ex2_case1_noisy_fixedTimeISS`, `ex2_case1_noisy_witness`, and
  `ex2_remark8_sufficient_case1`.
-/

public section

namespace Papers.arxiv_2607_24595

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

section Example1ContinuousDoubleIntegrator

/-- Continuous-time double integrator system matrix $A$ in Example 1. -/
def ex1A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- Defining equation for `ex1A`. -/
theorem ex1A_def : ex1A = !![0, 1; 0, 0] := by rfl

/-- Nominal input matrix $B_0$ in Example 1. -/
def ex1B0 : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- Defining equation for `ex1B0`. -/
theorem ex1B0_def : ex1B0 = !![0; 1] := by rfl

/-- Input-channel perturbation matrix $\Delta B = [0, \delta_{\mathrm{b}}]^{\mathrm{T}}$ in
Example 1. -/
def ex1DeltaB (δb : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := !![0; δb]

/-- Defining equation for `ex1DeltaB`. -/
theorem ex1DeltaB_def (δb : ℝ) : ex1DeltaB δb = !![0; δb] := by rfl

/-- Nonlinearity $f(t, x) = [0, -\epsilon(t) x_2 + 9.81 \delta_{\mathrm{b}} \sin(x_1)]^{\mathrm{T}}$
in Example 1 ($G = 9.81$, $L = 1$). -/
noncomputable def ex1Nonlin (ε : ℝ → ℝ) (δb : ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, -(ε t) * x.ofLp 1 + 9.81 * δb * Real.sin (x.ofLp 0)]

/-- Defining equation for `ex1Nonlin`. -/
theorem ex1Nonlin_def (ε : ℝ → ℝ) (δb : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex1Nonlin ε δb t x =
      WithLp.toLp 2 ![0, -(ε t) * x.ofLp 1 + 9.81 * δb * Real.sin (x.ofLp 0)] := by rfl

/-- Coordinate representation of `ex1Nonlin`. -/
@[simp]
lemma ofLp_ex1Nonlin (ε : ℝ → ℝ) (δb : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (ex1Nonlin ε δb t x).ofLp =
      ![0, -(ε t) * x.ofLp 1 + 9.81 * δb * Real.sin (x.ofLp 0)] := by rfl

/-- Nilpotency `ex1A ^ 2 = 0` of order `q = 2` for Example 1. -/
theorem ex1A_sq_eq_zero : ex1A ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, ex1A_def, Matrix.mul_apply]

/-- Non-vanishing `ex1A ≠ 0` (establishing minimal nilpotency index `q = 2`). -/
theorem ex1A_ne_zero : ex1A ≠ 0 := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [ex1A_def] at h01

/-- Kalman controllability of `(ex1A, ex1B0)` in Example 1. -/
theorem ex1_isControllable : Matrix.IsControllable ex1A ex1B0 := by
  rw [Matrix.isControllable_iff_forall_exists_control_zero]
  intro x
  let u : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 0 then x 0 else x 1
  refine ⟨2, u, ?_⟩
  ext i
  fin_cases i <;>
    simp [u, ex1A_def, ex1B0_def, Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero,
      dotProduct]

/-- Verification of Assumption 1 (`CtNominalAssump 2`) for Example 1 (`paper.tex:1538`). -/
theorem ex1_ctNominalAssump : CtNominalAssump 2 ex1A ex1B0 := by
  rw [ctNominalAssump_iff]
  refine ⟨ex1_isControllable, le_rfl, ex1A_sq_eq_zero, ?_⟩
  rw [show (2 - 1 : ℕ) = 1 by decide, pow_one]
  exact ex1A_ne_zero

private lemma abs_sin_le_abs_real (u : ℝ) : |Real.sin u| ≤ |u| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (Real.hasDerivAt_sin x).hasDerivWithinAt)
    (fun x _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one x)
    (Set.mem_univ 0) (Set.mem_univ u)
  simpa [Real.norm_eq_abs] using h

private lemma norm_toLp_sin_two_le (a b : ℝ) :
    ‖(WithLp.toLp 2 ![Real.sin a, Real.sin b] : EuclideanSpace ℝ (Fin 2))‖ ≤ 2 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  have hsq : (Real.sin a) ^ 2 + (Real.sin b) ^ 2 ≤ 2 ^ 2 := by
    linarith [Real.sin_sq_le_one a, Real.sin_sq_le_one b]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))

private lemma abs_lin_sin_le_euclid {a b a_bar : ℝ} (ha : |a| ≤ a_bar)
    (x : EuclideanSpace ℝ (Fin 2)) :
    |a| * |x.ofLp 1| + |b| * |Real.sin (x.ofLp 0)| ≤
      Real.sqrt (a_bar ^ 2 + b ^ 2) * ‖x‖ := by
  have h1 : |a| * |x.ofLp 1| + |b| * |Real.sin (x.ofLp 0)| ≤
      |a| * |x.ofLp 1| + |b| * |x.ofLp 0| :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_sin_le_abs_real (x.ofLp 0)) (abs_nonneg b))
  have hx_sq : ‖x‖ ^ 2 = |x.ofLp 0| ^ 2 + |x.ofLp 1| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  have ha_sq : |a| ^ 2 ≤ a_bar ^ 2 := by nlinarith [abs_nonneg a, ha]
  have hcs : (|a| * |x.ofLp 1| + |b| * |x.ofLp 0|) ^ 2 ≤ (a_bar ^ 2 + b ^ 2) * ‖x‖ ^ 2 := by
    calc (|a| * |x.ofLp 1| + |b| * |x.ofLp 0|) ^ 2
        ≤ (|a| ^ 2 + |b| ^ 2) * (|x.ofLp 0| ^ 2 + |x.ofLp 1| ^ 2) := by
          linarith [sq_nonneg (|a| * |x.ofLp 0| - |b| * |x.ofLp 1|)]
      _ = (|a| ^ 2 + b ^ 2) * ‖x‖ ^ 2 := by rw [hx_sq, sq_abs b]
      _ ≤ (a_bar ^ 2 + b ^ 2) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (add_le_add_left ha_sq _) (sq_nonneg ‖x‖)
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg x)] at hsqrt
  exact h1.trans hsqrt

/-- Global sector bound `‖ex1Nonlin ε δb t x‖ ≤ (ε_bar + 9.81 * |δb|) * ‖x‖` when
`|ε t| ≤ ε_bar`. -/
theorem ex1_sector_bound {ε : ℝ → ℝ} {ε_bar δb t : ℝ} (hε : |ε t| ≤ ε_bar)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖ex1Nonlin ε δb t x‖ ≤ (ε_bar + 9.81 * |δb|) * ‖x‖ := by
  have hx0 : |x.ofLp 0| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2)
  have hx1 : |x.ofLp 1| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (1 : Fin 2)
  have hnorm : ‖ex1Nonlin ε δb t x‖ =
      |-(ε t) * x.ofLp 1 + 9.81 * δb * Real.sin (x.ofLp 0)| := by
    rw [EuclideanSpace.norm_eq]; simp [ofLp_ex1Nonlin, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have htri : |-(ε t) * x.ofLp 1 + 9.81 * δb * Real.sin (x.ofLp 0)| ≤
      |ε t| * |x.ofLp 1| + 9.81 * |δb| * |Real.sin (x.ofLp 0)| := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9.81)]
  have h1 : |ε t| * |x.ofLp 1| ≤ ε_bar * ‖x‖ :=
    mul_le_mul hε hx1 (abs_nonneg _) (le_trans (abs_nonneg _) hε)
  have h2 : 9.81 * |δb| * |Real.sin (x.ofLp 0)| ≤ (9.81 * |δb|) * ‖x‖ :=
    mul_le_mul_of_nonneg_left ((abs_sin_le_abs_real (x.ofLp 0)).trans hx0) (by positivity)
  rw [hnorm]; linarith

/-- Sharper `v3` Euclidean Cauchy–Schwarz sector bound for Example 1 (`paper.tex:1543-1545`):
`‖ex1Nonlin ε δb t x‖ ≤ √(ε_bar^2 + (9.81 * δb)^2) * ‖x‖` when `|ε t| ≤ ε_bar`. -/
theorem ex1_sector_bound_euclid {ε : ℝ → ℝ} {ε_bar δb t : ℝ} (hε : |ε t| ≤ ε_bar)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖ex1Nonlin ε δb t x‖ ≤ Real.sqrt (ε_bar ^ 2 + (9.81 * δb) ^ 2) * ‖x‖ := by
  have hnorm : ‖ex1Nonlin ε δb t x‖ =
      |-(ε t) * x.ofLp 1 + 9.81 * δb * Real.sin (x.ofLp 0)| := by
    rw [EuclideanSpace.norm_eq]; simp [ofLp_ex1Nonlin, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have htri : |-(ε t) * x.ofLp 1 + 9.81 * δb * Real.sin (x.ofLp 0)| ≤
      |ε t| * |x.ofLp 1| + |9.81 * δb| * |Real.sin (x.ofLp 0)| := by
    refine (abs_add_le _ _).trans_eq ?_; rw [abs_mul, abs_neg, abs_mul]
  rw [hnorm]; exact htri.trans (abs_lin_sin_le_euclid hε x)

/-- Non-vacuity witness for Example 1 Case I (`h = 0.25`, `τ₀ = 0.2`, `x(0) = [-1, 1]ᵀ`):
`nominalClosedLoopTraj` with `S = ctWeight (1 / 4)` is a genuine `IsCtSol` closed-loop trajectory
converging identically to `0` (with `u(t) = 0`) for all `t ≥ 3 * 2 * 0.25 = 1.5`. -/
theorem ex1_case1_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
    let x := nominalClosedLoopTraj ex1A ex1B0 (ctWeight (1 / 4)) (1 / 4) (1 / 5) x₀
    IsCtSol ex1A ex1B0
        (ctControl ex1A ex1B0 (ctWeight (1 / 4)) (1 / 4) (ctMeasConst (1 / 5) x 0)) 0 0 x ∧
      ∀ t : ℝ, 3 * (2 : ℝ) * (1 / 4) ≤ t →
        x t = 0 ∧
          ctControl ex1A ex1B0 (ctWeight (1 / 4)) (1 / 4) (ctMeasConst (1 / 5) x 0) t = 0 := by
  intro x₀ x
  have hS : IsAdmissibleWeight (1 / 4) (ctWeight (1 / 4)) :=
    isAdmissibleWeight_ctWeight (by norm_num)
  have hsol : IsCtSol ex1A ex1B0
      (ctControl ex1A ex1B0 (ctWeight (1 / 4)) (1 / 4) (ctMeasConst (1 / 5) x 0)) 0 0 x :=
    isCtSol_nominalClosedLoopTraj x₀ ex1_isControllable hS (by norm_num) (by norm_num)
  exact ⟨hsol, fun t ht ↦ ctNominal_fixedTime_stabilization ex1_ctNominalAssump hS
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) (by norm_num : (1 : ℝ) / 5 ≤ 1 / 4) le_rfl hsol
    t (by rw [Nat.cast_ofNat]; exact ht)⟩

/-- Fixed-time ISS for Example 1 Case I (`h = 0.25`, `τ₀ = 0.2`, `ΔB = 0`, `f = 0`, `w₁ = 0`)
under bounded integrable measurement noise `‖w₂(s)‖ ≤ w₂Max`: every closed-loop solution
satisfies `‖x(t)‖ ≤ ctDeltaGain ex1A ex1B0 0 (ctWeight (1 / 4)) (1 / 4) (1 / 5) * w₂Max` for all
`t ≥ 3 * (2 + 1) * 0.25 = 9 / 4`. -/
theorem ex1_case1_noisy_fixedTimeISS {w₂ x : ℝ → EuclideanSpace ℝ (Fin 2)} {w₂Max : ℝ}
    (hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s)
    (hw₂ : ∀ s : ℝ, 0 ≤ s → ‖w₂ s‖ ≤ w₂Max)
    (hx : IsCtSol ex1A ex1B0 (ctControl ex1A ex1B0 (ctWeight (1 / 4)) (1 / 4)
      (ctMeasConst (1 / 5) x w₂)) 0 0 x) :
    ∀ t : ℝ, 9 / 4 ≤ t →
      ‖x t‖ ≤ ctDeltaGain ex1A ex1B0 0 (ctWeight (1 / 4)) (1 / 4) (1 / 5) * w₂Max := by
  intro t ht
  have hS := isAdmissibleWeight_ctWeight (by norm_num : (0 : ℝ) < 1 / 4)
  have hW : 3 * (((2 : ℕ) : ℝ) + 1) * (1 / 4) = 9 / 4 := by norm_num
  have h := ctPerturbed_unperturbed_fixedTimeISS ex1_ctNominalAssump hS
    (by norm_num) (by norm_num : (1 : ℝ) / 5 ≤ 1 / 4) hx hw₂_int
    (IsLocallyBoundedOnIci.of_bdd (C := 0) fun _ _ ↦ by simp)
    (IsLocallyBoundedOnIci.of_bdd hw₂) (fun _ _ ↦ by simp) t (by rw [hW]; exact ht)
  rw [hW] at h
  have hw1 : intervalSupNorm (0 : ℝ → EuclideanSpace ℝ (Fin 2)) (t - 9 / 4) t = 0 :=
    le_antisymm (intervalSupNorm_le (by linarith) fun _ _ ↦ by simp)
      (intervalSupNorm_nonneg _ _ _)
  have hw2 : intervalSupNorm w₂ (t - 9 / 4) t ≤ w₂Max :=
    intervalSupNorm_le (by linarith) fun s hs ↦ hw₂ s (by linarith [hs.1])
  have hδ := ctDeltaGain_nonneg ex1A ex1B0 0 (ctWeight (1 / 4)) (by norm_num)
    (by norm_num : (1 : ℝ) / 5 ≤ 1 / 4)
  rw [hw1, zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left hw2 hδ)

/-- Explicit noisy closed-loop trajectory witness for Example 1 Case I (`h = 0.25`, `τ₀ = 0.2`,
`x₀ = [-1, 1]ᵀ`) with bounded integrable perturbation
`w₂(t) = (1 / 100) • (rnd t + [sin(11 t), sin(12 t)]ᵀ)` (`‖rnd t‖ ≤ 1`, `‖w₂(t)‖ ≤ 3 / 100`). -/
theorem ex1_case1_noisy_witness {rnd : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hrnd : ∀ t : ℝ, ‖rnd t‖ ≤ 1)
    (hrnd_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable rnd volume 0 s) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
    let w₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      (1 / 100 : ℝ) • (rnd t + WithLp.toLp 2 ![Real.sin (11 * t), Real.sin (12 * t)])
    let x := unperturbedGenTraj ex1A ex1B0 (ctWeight (1 / 4)) (1 / 4)
      (fun _ ↦ 1) (fun _ ↦ 1 / 5) 0 w₂ x₀
    IsCtSol ex1A ex1B0 (ctControl ex1A ex1B0 (ctWeight (1 / 4)) (1 / 4)
        (ctMeasConst (1 / 5) x w₂)) 0 0 x ∧
      ∀ t : ℝ, 9 / 4 ≤ t →
        ‖x t‖ ≤ ctDeltaGain ex1A ex1B0 0 (ctWeight (1 / 4)) (1 / 4) (1 / 5) * (3 / 100) := by
  intro x₀ w₂ x
  have hS := isAdmissibleWeight_ctWeight (by norm_num : (0 : ℝ) < 1 / 4)
  have hsin_cont : Continuous fun t : ℝ ↦
      (WithLp.toLp 2 ![Real.sin (11 * t), Real.sin (12 * t)] : EuclideanSpace ℝ (Fin 2)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> fun_prop
  have hw₂_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable w₂ volume 0 s := fun s hs ↦
    ((hrnd_int s hs).add (hsin_cont.intervalIntegrable 0 s)).smul (1 / 100 : ℝ)
  have hsol0 := isCtSol_unperturbedGenTraj ex1A ex1B0 (fun _ ↦ 1) (fun _ ↦ 1 / 5) 0 w₂ x₀ hS
    (fun _ _ ↦ measurable_const) (fun _ ↦ Matrix.l2_opNorm_one_le) measurable_const
    (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    (fun s _ ↦ (continuous_zero : Continuous (0 : ℝ → EuclideanSpace ℝ (Fin 2))).intervalIntegrable
      0 s) hw₂_int
  dsimp only at hsol0; rw [genControl_eq_ctControl_const] at hsol0
  have hw₂_bd : ∀ t : ℝ, 0 ≤ t → ‖w₂ t‖ ≤ 3 / 100 := fun t _ ↦ by
    dsimp only [w₂]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
    have hsum : ‖rnd t + WithLp.toLp 2 ![Real.sin (11 * t), Real.sin (12 * t)]‖ ≤ 3 :=
      (norm_add_le _ _).trans (by linarith [hrnd t, norm_toLp_sin_two_le (11 * t) (12 * t)])
    linarith
  exact ⟨hsol0, ex1_case1_noisy_fixedTimeISS hw₂_int hw₂_bd hsol0⟩

/-- Remark 3 computable sufficient contraction region holds at `ε = 0`, `f₀ = 0` for any
`h > 0` (`τM = h`, `S = ctWeight h`) in Example 1 (`paper.tex:1546-1582`). -/
theorem ex1_remark3_sufficient {h : ℝ} (hh : 0 < h) :
    0 < min (1 / (2 * (2 : ℝ) * ctM ex1A h h ^ (2 - 1) * ctCTheta ex1A ex1B0 (ctWeight h) h h))
        (1 / (ctEtaBar ex1A ex1B0 (ctWeight h) h h * (2 : ℝ) * ctM ex1A h h ^ (2 * 2 - 2) *
          ctCTheta ex1A ex1B0 (ctWeight h) h h)) ∧
      0 < (1 - ctEtaBar ex1A ex1B0 (ctWeight h) h h * (2 : ℝ) * ctM ex1A h h ^ (2 * 2 - 2) *
            ctCTheta ex1A ex1B0 (ctWeight h) h h * 0) /
          (Real.exp (3 * ‖ex1A‖ * h) *
            (2 * ctAlpha1Bar ex1A ex1B0 (ctWeight h) h h *
              ctEtaBar ex1A ex1B0 (ctWeight h) h h *
              (∑ j ∈ Finset.range 2, ctM ex1A h h ^ j) +
              (∫ s in (0 : ℝ)..(3 * h), Real.exp (‖ex1A‖ * s)) +
              ctAlpha1Bar ex1A ex1B0 (ctWeight h) h h)) ∧
      ∀ τ₀ ∈ Set.Icc (0 : ℝ) h, ∀ dB : Matrix (Fin 2) (Fin 1) ℝ, ‖dB‖ ≤ 0 →
        ‖ctF ex1A ex1B0 dB (ctWeight h) h τ₀ ^ 2‖ < 1 / 2 ∧
        Summable (fun i : ℕ ↦ ‖ctF ex1A ex1B0 dB (ctWeight h) h τ₀ ^ i‖) ∧
        ∀ l : ℕ, 2 ≤ l → ctRho ex1A ex1B0 dB (ctWeight h) h τ₀ l 0 < 1 := by
  have hS := isAdmissibleWeight_ctWeight hh
  have hcΘ := ctCTheta_pos (by omega) ex1_isControllable hS hh.le
  have hM : 0 < ctM ex1A h h := zero_lt_one.trans_le (one_le_ctM ex1A h h)
  have hη : 0 < ctEtaBar ex1A ex1B0 (ctWeight h) h h :=
    zero_lt_one.trans_le (one_le_ctEtaBar ex1A ex1B0 (ctWeight h) h h)
  have hα₁ := ctAlpha1Bar_pos ex1A ex1B0 h hS
  have hJ0 : 0 ≤ ∫ s in (0 : ℝ)..(3 * h), Real.exp (‖ex1A‖ * s) :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ (Real.exp_pos _).le
  have hSM : 0 ≤ ∑ j ∈ Finset.range 2, ctM ex1A h h ^ j :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg hM.le _
  have hε_lt : (0 : ℝ) < min
      (1 / (2 * (2 : ℝ) * ctM ex1A h h ^ (2 - 1) * ctCTheta ex1A ex1B0 (ctWeight h) h h))
      (1 / (ctEtaBar ex1A ex1B0 (ctWeight h) h h * (2 : ℝ) * ctM ex1A h h ^ (2 * 2 - 2) *
        ctCTheta ex1A ex1B0 (ctWeight h) h h)) :=
    lt_min (div_pos one_pos (by positivity)) (div_pos one_pos (by positivity))
  have hf₀_lt : (0 : ℝ) <
      (1 - ctEtaBar ex1A ex1B0 (ctWeight h) h h * (2 : ℝ) * ctM ex1A h h ^ (2 * 2 - 2) *
          ctCTheta ex1A ex1B0 (ctWeight h) h h * 0) /
        (Real.exp (3 * ‖ex1A‖ * h) *
          (2 * ctAlpha1Bar ex1A ex1B0 (ctWeight h) h h *
            ctEtaBar ex1A ex1B0 (ctWeight h) h h *
            (∑ j ∈ Finset.range 2, ctM ex1A h h ^ j) +
            (∫ s in (0 : ℝ)..(3 * h), Real.exp (‖ex1A‖ * s)) +
            ctAlpha1Bar ex1A ex1B0 (ctWeight h) h h)) := by
    rw [mul_zero, sub_zero]; exact div_pos one_pos (by positivity)
  refine ⟨hε_lt, hf₀_lt, ctRemark3_thresholds_sufficient (q := 2) ex1B0 (by omega)
    ex1_isControllable hS ex1A_sq_eq_zero hh.le le_rfl le_rfl ?_ le_rfl ?_⟩
  · rw [Nat.cast_ofNat]; exact hε_lt
  · rw [Nat.cast_ofNat]; exact hf₀_lt

/-- Example 1 Case I (`h = 0.25`, `τM = 0.25`, `ε = 0`, `f₀ = 0`) satisfies the computable
Remark 3 sufficient contraction region (`paper.tex:1546-1559`). -/
theorem ex1_remark3_sufficient_case1 :
    0 < min
        (1 / (2 * (2 : ℝ) * ctM ex1A (1 / 4) (1 / 4) ^ (2 - 1) *
          ctCTheta ex1A ex1B0 (ctWeight (1 / 4)) (1 / 4) (1 / 4)))
        (1 / (ctEtaBar ex1A ex1B0 (ctWeight (1 / 4)) (1 / 4) (1 / 4) * (2 : ℝ) *
          ctM ex1A (1 / 4) (1 / 4) ^ (2 * 2 - 2) *
          ctCTheta ex1A ex1B0 (ctWeight (1 / 4)) (1 / 4) (1 / 4))) ∧
      0 < (1 - ctEtaBar ex1A ex1B0 (ctWeight (1 / 4)) (1 / 4) (1 / 4) * (2 : ℝ) *
            ctM ex1A (1 / 4) (1 / 4) ^ (2 * 2 - 2) *
            ctCTheta ex1A ex1B0 (ctWeight (1 / 4)) (1 / 4) (1 / 4) * 0) /
          (Real.exp (3 * ‖ex1A‖ * (1 / 4)) *
            (2 * ctAlpha1Bar ex1A ex1B0 (ctWeight (1 / 4)) (1 / 4) (1 / 4) *
              ctEtaBar ex1A ex1B0 (ctWeight (1 / 4)) (1 / 4) (1 / 4) *
              (∑ j ∈ Finset.range 2, ctM ex1A (1 / 4) (1 / 4) ^ j) +
              (∫ s in (0 : ℝ)..(3 * (1 / 4)), Real.exp (‖ex1A‖ * s)) +
              ctAlpha1Bar ex1A ex1B0 (ctWeight (1 / 4)) (1 / 4) (1 / 4))) ∧
      ∀ τ₀ ∈ Set.Icc (0 : ℝ) (1 / 4), ∀ dB : Matrix (Fin 2) (Fin 1) ℝ, ‖dB‖ ≤ 0 →
        ‖ctF ex1A ex1B0 dB (ctWeight (1 / 4)) (1 / 4) τ₀ ^ 2‖ < 1 / 2 ∧
        Summable (fun i : ℕ ↦ ‖ctF ex1A ex1B0 dB (ctWeight (1 / 4)) (1 / 4) τ₀ ^ i‖) ∧
        ∀ l : ℕ, 2 ≤ l → ctRho ex1A ex1B0 dB (ctWeight (1 / 4)) (1 / 4) τ₀ l 0 < 1 :=
  ex1_remark3_sufficient (by norm_num : (0 : ℝ) < 1 / 4)

end Example1ContinuousDoubleIntegrator

section Example2DiscreteDoubleIntegrator

/-- Discretized double integrator system matrix $A_{\mathrm{d}}$ for sampling period
$T_{\mathrm{s}}$ in Example 2 (`\label{x_ky}`, `paper.tex:1615-1637`). -/
def ex2Ad (Ts : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, Ts; 0, 1]

/-- Defining equation for `ex2Ad`. -/
theorem ex2Ad_def (Ts : ℝ) : ex2Ad Ts = !![1, Ts; 0, 1] := by rfl

/-- Discretized nominal input matrix $B_{\mathrm{d}0}$ in Example 2. -/
noncomputable def ex2Bd0 (Ts : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := !![Ts ^ 2 / 2; Ts]

/-- Defining equation for `ex2Bd0`. -/
theorem ex2Bd0_def (Ts : ℝ) : ex2Bd0 Ts = !![Ts ^ 2 / 2; Ts] := by rfl

/-- Discretized input perturbation matrix $\Delta B_{\mathrm{d}} = \delta_{\mathrm{bd}}
B_{\mathrm{d}0}$ in Example 2 (`v3`, `paper.tex:1626`). -/
noncomputable def ex2DeltaBd (Ts δbd : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := δbd • ex2Bd0 Ts

/-- Defining equation for `ex2DeltaBd`. -/
theorem ex2DeltaBd_def (Ts δbd : ℝ) : ex2DeltaBd Ts δbd = δbd • ex2Bd0 Ts := by rfl

/-- Exact Euclidean operator norm of `ex2Bd0 Ts` (`paper.tex:1649-1653`):
`‖ex2Bd0 Ts‖ = √((Ts ^ 2 / 2) ^ 2 + Ts ^ 2)`. -/
theorem ex2_norm_bd0 (Ts : ℝ) :
    ‖ex2Bd0 Ts‖ = Real.sqrt ((Ts ^ 2 / 2) ^ 2 + Ts ^ 2) := by
  have hmul : (ex2Bd0 Ts)ᴴ * ex2Bd0 Ts =
      Matrix.of (fun _ _ : Fin 1 ↦ (Ts ^ 2 / 2) ^ 2 + Ts ^ 2) := by
    ext i j; fin_cases i; fin_cases j
    simp [ex2Bd0_def, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hsq : ‖ex2Bd0 Ts‖ ^ 2 = (Ts ^ 2 / 2) ^ 2 + Ts ^ 2 := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hmul, l2_opNorm_finOne,
      abs_of_nonneg (by positivity)]
  rw [← Real.sqrt_sq (norm_nonneg (ex2Bd0 Ts)), hsq]

/-- Euclidean operator norm bound on `ex2DeltaBd Ts δbd` (`paper.tex:1659-1661`). -/
theorem ex2_norm_deltaBd (Ts δbd : ℝ) :
    ‖ex2DeltaBd Ts δbd‖ ≤ |δbd| * Real.sqrt ((Ts ^ 2 / 2) ^ 2 + Ts ^ 2) := by
  rw [ex2DeltaBd_def, norm_smul, Real.norm_eq_abs, ex2_norm_bd0]

/-- Discretized nonlinearity $f_{\mathrm{d}}(k, x)$ in Example 2. -/
noncomputable def ex2Nonlin (Ts : ℝ) (εd : ℕ → ℝ) (δbd : ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  -(εd k * x.ofLp 1 - 9.81 * δbd * Real.sin (x.ofLp 0)) •
    WithLp.toLp 2 ![Ts ^ 2 / 2, Ts]

/-- Defining equation for `ex2Nonlin`. -/
theorem ex2Nonlin_def (Ts : ℝ) (εd : ℕ → ℝ) (δbd : ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ex2Nonlin Ts εd δbd k x =
      -(εd k * x.ofLp 1 - 9.81 * δbd * Real.sin (x.ofLp 0)) •
        WithLp.toLp 2 ![Ts ^ 2 / 2, Ts] := by rfl

/-- Unipotency `(ex2Ad Ts - 1) ^ 2 = 0` of order `qd = 2` for every sampling period `Ts`. -/
theorem ex2Ad_sub_one_sq_eq_zero (Ts : ℝ) : (ex2Ad Ts - 1) ^ 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sq, ex2Ad_def, Matrix.mul_apply]

/-- Kalman controllability of `(ex2Ad Ts, ex2Bd0 Ts)` for any nonzero sampling period `Ts ≠ 0`. -/
theorem ex2_isControllable {Ts : ℝ} (hTs : Ts ≠ 0) :
    Matrix.IsControllable (ex2Ad Ts) (ex2Bd0 Ts) := by
  rw [Matrix.isControllable_iff_forall_exists_control_zero]
  intro x
  let u0 : ℝ := (x 0 - Ts * x 1 / 2) / Ts ^ 2
  let u1 : ℝ := x 1 / Ts - u0
  let u : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 0 then u0 else u1
  refine ⟨2, u, ?_⟩
  ext i
  fin_cases i <;>
    · simp [u, ex2Ad_def, ex2Bd0_def, Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero,
        dotProduct]
      dsimp only [u1, u0]; field_simp [hTs]; ring

/-- Verification of Assumption 3 (`DtNominalAssump 2`) for Example 2 when `Ts ≠ 0`
(`paper.tex:1648`). -/
theorem ex2_dtNominalAssump {Ts : ℝ} (hTs : Ts ≠ 0) :
    DtNominalAssump 2 (ex2Ad Ts) (ex2Bd0 Ts) := by
  rw [dtNominalAssump_iff]
  refine ⟨ex2_isControllable hTs, le_rfl, ex2Ad_sub_one_sq_eq_zero Ts, ?_⟩
  rw [show (2 - 1 : ℕ) = 1 by decide, pow_one]
  intro h
  have h01 : Ts = 0 := by simpa [ex2Ad_def] using congr_fun (congr_fun h 0) 1
  exact hTs h01

/-- Non-vacuity witness for Example 2 Case I (`Ts = 0.1`, `h = 2`, `d₀ = 1`, `x(0) = [-1, 1]ᵀ`):
`dtClosedLoopTraj` is a genuine `IsDtSol` trajectory converging identically to `0` (with
`u(k) = 0`) for all `k ≥ 3 * 2 * 2 = 12`. -/
theorem ex2_case1_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
    let x := dtClosedLoopTraj (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) (ex2Bd0 (1 / 10))
      2 (fun _ ↦ 1) 0 0 0 x₀
    IsDtSol (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10))
        (dtControl (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 (dtMeasConst 1 x 0)) 0 0 x ∧
      ∀ k : ℕ, 12 ≤ k →
        x k = 0 ∧ dtControl (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 (dtMeasConst 1 x 0) k = 0 := by
  intro x₀ x
  have hsol : IsDtSol (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10))
      (dtControl (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 (dtMeasConst 1 x 0)) 0 0 x :=
    isDtSol_dtClosedLoopTraj_const (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) (ex2Bd0 (1 / 10))
      2 1 0 0 0 x₀
  refine ⟨hsol, fun k hk ↦ ?_⟩
  exact theorem3_fixed_time_convergence_noise_free_three_qd (DM := 2) (h := 2) (d₀ := 1)
    (ex2_dtNominalAssump (by norm_num)) (by omega) (by decide) (fun _ ↦ by simp)
    (fun _ ↦ by simp) (fun _ ↦ by simp) hsol (by omega)

/-- Global sector bound for the discretized nonlinearity `ex2Nonlin`: when `|εd k| ≤ εd_bar`,
`‖ex2Nonlin Ts εd δbd k x‖ ≤ (εd_bar + 9.81 * |δbd|) * √((Ts^2 / 2)^2 + Ts^2) * ‖x‖`. -/
theorem ex2_sector_bound {εd : ℕ → ℝ} {εd_bar Ts δbd : ℝ} {k : ℕ}
    (hε : |εd k| ≤ εd_bar) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖ex2Nonlin Ts εd δbd k x‖ ≤
      (εd_bar + 9.81 * |δbd|) * Real.sqrt ((Ts ^ 2 / 2) ^ 2 + Ts ^ 2) * ‖x‖ := by
  have hx0 : |x.ofLp 0| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2)
  have hx1 : |x.ofLp 1| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (1 : Fin 2)
  have hvec : ‖(WithLp.toLp 2 ![Ts ^ 2 / 2, Ts] : EuclideanSpace ℝ (Fin 2))‖ =
      Real.sqrt ((Ts ^ 2 / 2) ^ 2 + Ts ^ 2) := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hnorm : ‖ex2Nonlin Ts εd δbd k x‖ =
      |εd k * x.ofLp 1 - 9.81 * δbd * Real.sin (x.ofLp 0)| *
        Real.sqrt ((Ts ^ 2 / 2) ^ 2 + Ts ^ 2) := by
    rw [ex2Nonlin_def, norm_smul, Real.norm_eq_abs, abs_neg, hvec]
  have htri : |εd k * x.ofLp 1 - 9.81 * δbd * Real.sin (x.ofLp 0)| ≤
      |εd k| * |x.ofLp 1| + 9.81 * |δbd| * |Real.sin (x.ofLp 0)| := by
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9.81)]
  have h1 : |εd k| * |x.ofLp 1| ≤ εd_bar * ‖x‖ :=
    mul_le_mul hε hx1 (abs_nonneg _) (le_trans (abs_nonneg _) hε)
  have h2 : 9.81 * |δbd| * |Real.sin (x.ofLp 0)| ≤ (9.81 * |δbd|) * ‖x‖ :=
    mul_le_mul_of_nonneg_left ((abs_sin_le_abs_real (x.ofLp 0)).trans hx0) (by positivity)
  have hsum : |εd k * x.ofLp 1 - 9.81 * δbd * Real.sin (x.ofLp 0)| ≤
      (εd_bar + 9.81 * |δbd|) * ‖x‖ := by linarith
  rw [hnorm]
  exact (mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- Sharper `v3` Euclidean Cauchy–Schwarz sector bound for Example 2 (`paper.tex:1662-1666`):
`‖ex2Nonlin Ts εd δbd k x‖ ≤ √((Ts^2 / 2)^2 + Ts^2) * √(εd_bar^2 + (9.81 * δbd)^2) * ‖x‖`
when `|εd k| ≤ εd_bar`. -/
theorem ex2_sector_bound_euclid {εd : ℕ → ℝ} {εd_bar Ts δbd : ℝ} {k : ℕ}
    (hε : |εd k| ≤ εd_bar) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖ex2Nonlin Ts εd δbd k x‖ ≤
      Real.sqrt ((Ts ^ 2 / 2) ^ 2 + Ts ^ 2) * Real.sqrt (εd_bar ^ 2 + (9.81 * δbd) ^ 2) *
        ‖x‖ := by
  have hvec : ‖(WithLp.toLp 2 ![Ts ^ 2 / 2, Ts] : EuclideanSpace ℝ (Fin 2))‖ =
      Real.sqrt ((Ts ^ 2 / 2) ^ 2 + Ts ^ 2) := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hnorm : ‖ex2Nonlin Ts εd δbd k x‖ =
      |εd k * x.ofLp 1 - 9.81 * δbd * Real.sin (x.ofLp 0)| *
        Real.sqrt ((Ts ^ 2 / 2) ^ 2 + Ts ^ 2) := by
    rw [ex2Nonlin_def, norm_smul, Real.norm_eq_abs, abs_neg, hvec]
  have htri : |εd k * x.ofLp 1 - 9.81 * δbd * Real.sin (x.ofLp 0)| ≤
      |εd k| * |x.ofLp 1| + |9.81 * δbd| * |Real.sin (x.ofLp 0)| := by
    refine (abs_sub _ _).trans_eq ?_; rw [abs_mul, abs_mul]
  rw [hnorm]
  exact (mul_le_mul_of_nonneg_right (htri.trans (abs_lin_sin_le_euclid hε x))
    (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- Fixed-time ISS for Example 2 Case I (`Ts = 0.1`, `h = 2`, `d₀ = 1`, `ΔBd = 0`, `fd = 0`,
`wd₁ = 0`) under bounded measurement noise `‖wd₂ k‖ ≤ wd₂Max`: every closed-loop solution
satisfies `‖x k‖ ≤ dtDeltaGain ... * wd₂Max` for all `k ≥ 12`. -/
theorem ex2_case1_noisy_fixedTimeISS {wd₂ x : ℕ → EuclideanSpace ℝ (Fin 2)} {wd₂Max : ℝ}
    (hwd₂ : ∀ k : ℕ, ‖wd₂ k‖ ≤ wd₂Max)
    (hx : IsDtSol (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10))
      (dtControl (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 (dtMeasConst 1 x wd₂)) 0 0 x) :
    ∀ k : ℕ, 12 ≤ k →
      ‖x k‖ ≤
        dtDeltaGain (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) (ex2Bd0 (1 / 10)) 0 2 1 * wd₂Max := by
  intro k hk
  have h := theorem3_fixed_time_iss_unperturbed_three_qd (DM := 2) (h := 2) (d₀ := 1)
    (ex2_dtNominalAssump (by norm_num)) (by omega) (by decide) (fun _ ↦ by simp) hx (by omega)
  have hw1 : dtIntervalSup (0 : ℕ → EuclideanSpace ℝ (Fin 2)) (k - 3 * (2 + 1) * 2) k ≤ 0 :=
    dtIntervalSup_le _ (Nat.sub_le _ _) fun _ _ ↦ by simp
  have hw2 : dtIntervalSup wd₂ (k - 3 * (2 + 1) * 2) k ≤ wd₂Max :=
    dtIntervalSup_le wd₂ (Nat.sub_le _ _) fun j _ ↦ hwd₂ j
  have hδ := dtDeltaGain_nonneg (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) (ex2Bd0 (1 / 10)) 0 2 1
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hδ)

/-- Explicit noisy closed-loop trajectory witness for Example 2 Case I with initial state
`x₀ = [-1, 1]ᵀ` and bounded sinusoidal perturbation
`wd₂ k = (1 / 100) • (rnd k + [sin(11 k / 10), sin(12 k / 10)]ᵀ)` (`‖rnd k‖ ≤ 1`,
`wd₂Max = 3 / 100`). -/
theorem ex2_case1_noisy_witness {rnd : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hrnd : ∀ k : ℕ, ‖rnd k‖ ≤ 1) :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
    let wd₂ : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      (1 / 100 : ℝ) • (rnd k +
        WithLp.toLp 2 ![Real.sin (11 * (k : ℝ) * (1 / 10)),
          Real.sin (12 * (k : ℝ) * (1 / 10))])
    let x := dtClosedLoopTraj (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) (ex2Bd0 (1 / 10))
      2 (fun _ ↦ 1) 0 0 wd₂ x₀
    IsDtSol (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10))
        (dtControl (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 (dtMeasConst 1 x wd₂)) 0 0 x ∧
      ∀ k : ℕ, 12 ≤ k →
        ‖x k‖ ≤
          dtDeltaGain (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) (ex2Bd0 (1 / 10)) 0 2 1 *
            (3 / 100) := by
  intro x₀ wd₂ x
  have hsol : IsDtSol (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10))
      (dtControl (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 (dtMeasConst 1 x wd₂)) 0 0 x :=
    isDtSol_dtClosedLoopTraj_const (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) (ex2Bd0 (1 / 10))
      2 1 0 0 wd₂ x₀
  have hwd₂ : ∀ k : ℕ, ‖wd₂ k‖ ≤ 3 / 100 := fun k ↦ by
    dsimp only [wd₂]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
    have hsum : ‖rnd k + WithLp.toLp 2 ![Real.sin (11 * (k : ℝ) * (1 / 10)),
        Real.sin (12 * (k : ℝ) * (1 / 10))]‖ ≤ 3 := by
      have hsin := norm_toLp_sin_two_le (11 * (k : ℝ) * (1 / 10)) (12 * (k : ℝ) * (1 / 10))
      exact (norm_add_le _ _).trans (by linarith [hrnd k, hsin])
    linarith
  exact ⟨hsol, ex2_case1_noisy_fixedTimeISS hwd₂ hsol⟩

/-- Example 2 Case I (`Ts = 0.1`, `h = 2`, `DM = 2`, `εd = 0`, `fd₀ = 0`) satisfies the
computable Remark 8 sufficient contraction region (`paper.tex:1668-1684`). -/
theorem ex2_remark8_sufficient_case1 :
    0 < min
        (1 / (2 * (2 : ℝ) * dtMd (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2 ^ (2 - 1) *
          dtThetaConst (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2))
        (1 / (dtEtaBar (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2 * (2 : ℝ) *
          dtMd (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2 ^ (2 * 2 - 2) *
          dtThetaConst (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2)) ∧
      0 < (1 - dtEtaBar (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2 * (2 : ℝ) *
            dtMd (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2 ^ (2 * 2 - 2) *
            dtThetaConst (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2 * 0) /
          (2 * dtEtaBar (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2 *
              dtAlpha1Bar (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2 *
              (∑ j ∈ Finset.range 2, dtMd (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2 ^ j) +
            ∑ i ∈ Finset.range (3 * 2), ‖ex2Ad (1 / 10) ^ i‖ +
            dtAlpha1Bar (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2) ∧
      ∀ {d₀ : ℕ} (dBd : Matrix (Fin 2) (Fin 1) ℝ), d₀ ≤ 2 → ‖dBd‖ ≤ 0 →
        ‖dtFd (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) dBd 2 d₀ ^ 2‖ < 1 / 2 ∧
        Summable (fun i : ℕ ↦ ‖dtFd (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) dBd 2 d₀ ^ i‖) ∧
        ∀ l : ℕ, 2 ≤ l →
          dtRho (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) (ex2Bd0 (1 / 10) + dBd) dBd 0 2 d₀ l < 1 := by
  have hass := ex2_dtNominalAssump (by norm_num : (1 / 10 : ℝ) ≠ 0)
  have hh : max 2 2 ≤ 2 := by decide
  have hcΘ := dtThetaConst_pos hass hh
  have hM : 0 < dtMd (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2 :=
    zero_lt_one.trans_le (one_le_dtMd _ _ _ _)
  have hη : 0 < dtEtaBar (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2 :=
    zero_lt_one.trans_le (one_le_dtEtaBar _ _ _ _)
  have hα₁ : 0 < dtAlpha1Bar (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2 :=
    zero_lt_one.trans_le (one_le_dtAlpha1Bar _ _ 2 2 (by omega) (by omega))
  have hSM : 0 ≤ ∑ j ∈ Finset.range 2, dtMd (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2 ^ j :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg hM.le _
  have hSA : 0 ≤ ∑ i ∈ Finset.range (3 * 2), ‖ex2Ad (1 / 10) ^ i‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hε_lt : (0 : ℝ) < min
      (1 / (2 * (2 : ℝ) * dtMd (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2 ^ (2 - 1) *
        dtThetaConst (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2))
      (1 / (dtEtaBar (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2 * (2 : ℝ) *
        dtMd (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2 ^ (2 * 2 - 2) *
        dtThetaConst (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2)) :=
    lt_min (div_pos one_pos (by positivity)) (div_pos one_pos (by positivity))
  have hfd₀_lt : (0 : ℝ) <
      (1 - dtEtaBar (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2 * (2 : ℝ) *
          dtMd (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2 ^ (2 * 2 - 2) *
          dtThetaConst (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2 * 0) /
        (2 * dtEtaBar (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2 *
            dtAlpha1Bar (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2 *
            (∑ j ∈ Finset.range 2, dtMd (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2 ^ j) +
          ∑ i ∈ Finset.range (3 * 2), ‖ex2Ad (1 / 10) ^ i‖ +
          dtAlpha1Bar (ex2Ad (1 / 10)) (ex2Bd0 (1 / 10)) 2 2) := by
    rw [mul_zero, sub_zero]; exact div_pos one_pos (by positivity)
  refine ⟨hε_lt, hfd₀_lt, remark8_sufficient_bounds (qd := 2) (DM := 2) (h := 2) (εd := 0)
    (fd₀ := 0) hass hh ?_ le_rfl ?_⟩
  · rw [Nat.cast_ofNat]; exact hε_lt
  · rw [Nat.cast_ofNat]; exact hfd₀_lt

end Example2DiscreteDoubleIntegrator

end Papers.arxiv_2607_24595
