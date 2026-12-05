module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Periodic
   solutions of nonlinear control systems with switching: a Lie-algebraic and contraction
   approach", arXiv:2603.20935 (v3), https://arxiv.org/abs/2603.20935, DOI:
   https://doi.org/10.1109/LCSYS.2026.3712781. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricEquivalence
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2603_20935.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Convex LMI Contraction, Periodic Attractors, and Constant-Control Lyapunov LMIs

Section 3: Remark 3 (`\label{rem3}`, quadratic Lyapunov LMIs
`\eqref{Lyapunov_LMI}`–`\eqref{LMI_f0}`, L418–439) and the convex-domain quadratic LMI
specialization of Theorem 2 (`\label{thm2}`, L342–358) for `\eqref{sys_discontinuous}` of
`arXiv:2603.20935v3` (`BCHD_periodic_preprint_revised.tex`).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace
open scoped Topology

namespace Papers.arxiv_2603_20935

noncomputable section

/-! ### 1. Carathéodory Solutions and Periodic Time-Shift Invariance -/

section CaratheodorySolutions

section
variable {n m : ℕ} (D₀ : Set (EuclideanSpace ℝ (Fin n))) (U : Set (Fin m → ℝ))
  (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
  (u : ℝ → Fin m → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n))

/-- Trajectory `x` is a Carathéodory solution of `\eqref{sys_discontinuous}` (i.e.
`\eqref{cs_affine}` with control `u`) in `D₀` with a.e. `U`-valued control `u` on `[0, ∞)`
(`BCHD_periodic_preprint_revised.tex`, L317–323 of `arXiv:2603.20935v3`). -/
def IsCaratheodoryControlSolution : Prop :=
  (∀ t ≥ 0, x t ∈ D₀) ∧ (∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), u t ∈ U) ∧
    (∀ b : ℝ, 0 ≤ b → AbsolutelyContinuousOnInterval x 0 b) ∧
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), HasDerivAt x (ODE.controlAffineField f₀ g (u t) (x t)) t

/-- Definitional unfolding of `IsCaratheodoryControlSolution`. -/
theorem isCaratheodoryControlSolution_def :
    IsCaratheodoryControlSolution D₀ U f₀ g u x =
      ((∀ t ≥ 0, x t ∈ D₀) ∧ (∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), u t ∈ U) ∧
        (∀ b : ℝ, 0 ≤ b → AbsolutelyContinuousOnInterval x 0 b) ∧
        ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
          HasDerivAt x (ODE.controlAffineField f₀ g (u t) (x t)) t) := by rfl

/-- Characterization of `IsCaratheodoryControlSolution`. -/
@[simp]
theorem isCaratheodoryControlSolution_iff :
    IsCaratheodoryControlSolution D₀ U f₀ g u x ↔
      (∀ t ≥ 0, x t ∈ D₀) ∧ (∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), u t ∈ U) ∧
        (∀ b : ℝ, 0 ≤ b → AbsolutelyContinuousOnInterval x 0 b) ∧
        ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
          HasDerivAt x (ODE.controlAffineField f₀ g (u t) (x t)) t := by rfl

end

section
variable {n m : ℕ} {D₀ : Set (EuclideanSpace ℝ (Fin n))} {U : Set (Fin m → ℝ)}
  {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {u : ℝ → Fin m → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}

/-- Any Carathéodory solution is continuous on `[0, b]` for every `b ≥ 0`. -/
theorem IsCaratheodoryControlSolution.continuousOn
    (hx : IsCaratheodoryControlSolution D₀ U f₀ g u x) {b : ℝ} (hb : 0 ≤ b) :
    ContinuousOn x (Icc 0 b) := by simpa [uIcc_of_le hb] using (hx.2.2.1 b hb).continuousOn

/-- Any Carathéodory solution is continuous on `[0, ∞)`. -/
theorem IsCaratheodoryControlSolution.continuousOn_Ici
    (hx : IsCaratheodoryControlSolution D₀ U f₀ g u x) :
    ContinuousOn x (Ici (0 : ℝ)) := fun t ht ↦
  ((hx.continuousOn (b := t + 1) (by linarith [show 0 ≤ t from ht])).continuousWithinAt
    ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (by linarith))) fun _ hs ↦ ⟨hs.1, hs.2.le⟩)

private lemma ae_add_right_Ici {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), P t) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), P (t + s) :=
  (ae_restrict_iff' measurableSet_Ici).mpr <|
    ((measurePreserving_add_right volume s).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Ici).mp hP)).mono fun _ ht ht0 ↦ ht (add_nonneg ht0 hs)

/-- Shift invariance of Carathéodory solutions along any nonnegative `u`-period shift `s ≥ 0`.
-/
theorem isCaratheodoryControlSolution_shift
    (hx : IsCaratheodoryControlSolution D₀ U f₀ g u x) {s : ℝ} (hs : 0 ≤ s)
    (hu_shift : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), u (t + s) = u t) :
    IsCaratheodoryControlSolution D₀ U f₀ g u (fun t ↦ x (t + s)) := by
  refine ⟨fun t ht ↦ hx.1 (t + s) (add_nonneg ht hs), hx.2.1, fun b hb ↦ ?_, ?_⟩
  · refine (funext fun t ↦ congrArg x (by ring) : (fun t ↦ x (t + s)) = x ∘ fun t ↦ 1 * t + s) ▸
      (hx.2.2.1 (s + b) (add_nonneg hs hb)).comp_affine 1 s fun t ht ↦ ?_
    rw [uIcc_of_le hb] at ht; rw [uIcc_of_le (by linarith)]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · filter_upwards [ae_add_right_Ici hx.2.2.2 hs, hu_shift] with t htd htu; rw [← htu]
    exact (htd.scomp t ((hasDerivAt_id' t).add_const s)).congr_deriv (one_smul _ _)

/-- Shift invariance of Carathéodory solutions under `u (t + τ) = u t` a.e. on `[0, ∞)` for
`x (t + k * τ)` (`k : ℕ`). -/
theorem isCaratheodoryControlSolution_shift_nat
    (hx : IsCaratheodoryControlSolution D₀ U f₀ g u x) {τ : ℝ} (hτ : 0 ≤ τ)
    (hu_per : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), u (t + τ) = u t) (k : ℕ) :
    IsCaratheodoryControlSolution D₀ U f₀ g u (fun t ↦ x (t + (k : ℝ) * τ)) := by
  refine isCaratheodoryControlSolution_shift hx (mul_nonneg (Nat.cast_nonneg k) hτ) ?_
  induction k with
  | zero => exact Eventually.of_forall fun t ↦ by simp
  | succ k ih =>
    filter_upwards [ih, ae_add_right_Ici hu_per (mul_nonneg (Nat.cast_nonneg k) hτ)] with t h1 h2
    rw [show t + ((k + 1 : ℕ) : ℝ) * τ = t + (k : ℝ) * τ + τ by push_cast; ring, h2, h1]

end

end CaratheodorySolutions

/-! ### 2. Line-Segment Contraction and Exponential Trajectory Contraction -/

section SegmentAndTrajectoryContraction

private lemma two_mul_inner_toEuclideanLin_jacobian {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M : Matrix (Fin n) (Fin n) ℝ} {β : ℝ} (hM : M.IsHermitian) (z v : EuclideanSpace ℝ (Fin n))
    (hLMI : let J := jacobianMatrix F z; M * J + Jᵀ * M + β • 1 ≤ 0) :
    2 * ⟪v, M.toEuclideanLin (fderiv ℝ F z v)⟫_ℝ + β * ‖v‖ ^ 2 ≤ 0 := by
  let J := jacobianMatrix F z
  have hJv : J.toEuclideanLin v = fderiv ℝ F z v := by
    rw [show J = jacobianMatrix F z from rfl, jacobianMatrix_def,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]; rfl
  have hJM : ⟪v, (Jᵀ * M).toEuclideanLin v⟫_ℝ = ⟪v, M.toEuclideanLin (fderiv ℝ F z v)⟫_ℝ := by
    rw [Matrix.mul_toEuclideanLin_apply, Matrix.inner_toEuclideanLin_eq_inner_transpose,
      Matrix.transpose_transpose, hJv, real_inner_comm, Matrix.inner_toEuclideanLin_comm hM]
  have hq := (show (-(M * J + Jᵀ * M + β • (1 : Matrix (Fin n) (Fin n) ℝ))).PosSemidef by
    simpa [Matrix.le_iff] using hLMI).dotProduct_mulVec_nonneg v.ofLp
  rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg,
    show v.ofLp ⬝ᵥ (M * J + Jᵀ * M + β • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v.ofLp =
      ⟪v, (M * J + Jᵀ * M + β • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v⟫_ℝ by
      simpa only [Matrix.toEuclideanCLM_apply] using (Matrix.inner_toEuclideanCLM _ v v).symm,
    map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, inner_add_right, inner_add_right,
    Matrix.mul_toEuclideanLin_apply, hJv, hJM] at hq
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, map_smul, LinearMap.smul_apply,
    LinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq] at hq; linarith

/-- **Line-segment quadratic contraction lemma** for a single `C¹` vector field `F` on open
`D ⊇ D₀` with convex `D₀` and Hermitian weight matrix `M`. -/
theorem two_mul_inner_toEuclideanLin_sub_le {n : ℕ}
    {D D₀ : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M : Matrix (Fin n) (Fin n) ℝ} {β : ℝ} (hD : IsOpen D) (hD₀D : D₀ ⊆ D)
    (hD₀_conv : Convex ℝ D₀) (hF : ContDiffOn ℝ 1 F D) (hM : M.IsHermitian)
    (hLMI : ∀ z ∈ D₀,
      let J := jacobianMatrix F z
      M * J + Jᵀ * M + β • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 0)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D₀) (hy : y ∈ D₀) :
    2 * ⟪x - y, M.toEuclideanLin (F x - F y)⟫_ℝ ≤ -β * ‖x - y‖ ^ 2 := by
  let v := x - y; let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ y + s • v
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (2 : ℝ) • ((innerSL ℝ v).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) M))
  let Φ : ℝ → ℝ := fun s ↦ L (F (γ s)) + β * ‖v‖ ^ 2 * s
  have hΦ_d : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt Φ (2 * ⟪v, M.toEuclideanLin (fderiv ℝ F (γ s) v)⟫_ℝ + β * ‖v‖ ^ 2) s ∧
        2 * ⟪v, M.toEuclideanLin (fderiv ℝ F (γ s) v)⟫_ℝ + β * ‖v‖ ^ 2 ≤ 0 := fun s hs ↦ by
    have hγm := hD₀_conv.add_smul_sub_mem hy hx hs
    have hLd : HasDerivAt (fun r ↦ L (F (γ r)))
        (2 * ⟪v, M.toEuclideanLin (fderiv ℝ F (γ s) v)⟫_ℝ) s := by
      rw [show 2 * ⟪v, M.toEuclideanLin (fderiv ℝ F (γ s) v)⟫_ℝ = L (fderiv ℝ F (γ s) v) by
        simp [L, Matrix.toEuclideanCLM_apply]]
      exact L.hasFDerivAt.comp_hasDerivAt s (((hF.differentiableOn_one (γ s)
        (hD₀D hγm)).differentiableAt (hD.mem_nhds (hD₀D hγm))).hasFDerivAt.comp_hasDerivAt s
        (((hasDerivAt_const s y).add ((hasDerivAt_id s).smul_const v)).congr_deriv (by simp)))
    exact ⟨hLd.add (by simpa using (hasDerivAt_id s).const_mul (β * ‖v‖ ^ 2)),
      two_mul_inner_toEuclideanLin_jacobian hM (γ s) v (hLMI (γ s) hγm)⟩
  have h10 : Φ 1 ≤ Φ 0 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1)
    (fun s hs ↦ (hΦ_d s hs).1.continuousAt.continuousWithinAt)
    (fun s hs ↦ (hΦ_d s (interior_subset hs)).1.hasDerivWithinAt)
    (fun s hs ↦ (hΦ_d s (interior_subset hs)).2) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    zero_le_one
  have hL : L (F (γ 1)) - L (F (γ 0)) = 2 * ⟪v, M.toEuclideanLin (F x - F y)⟫_ℝ := by
    rw [← map_sub, show F (γ 1) - F (γ 0) = F x - F y by simp [γ, v]]
    simp [L, Matrix.toEuclideanCLM_apply]
  dsimp [Φ] at h10; linarith

/-- **Line-segment quadratic contraction lemma** for `ODE.controlAffineField f₀ g w` on convex
`D₀ ⊆ D`. -/
theorem two_mul_inner_toEuclideanLin_controlAffineField_sub_le {n m : ℕ}
    {D D₀ : Set (EuclideanSpace ℝ (Fin n))} {U : Set (Fin m → ℝ)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}
    (hD : IsOpen D) (hD₀D : D₀ ⊆ D) (hD₀_conv : Convex ℝ D₀)
    (hf₀ : ContDiffOn ℝ 1 f₀ D) (hg : ∀ j, ContDiffOn ℝ 1 (g j) D) (hM : M.IsHermitian)
    (hLMI : ∀ z ∈ D₀, ∀ w ∈ U,
      let J := jacobianMatrix (ODE.controlAffineField f₀ g w) z
      M * J + Jᵀ * M + β • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 0)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D₀) (hy : y ∈ D₀) {w : Fin m → ℝ} (hw : w ∈ U) :
    2 * ⟪x - y, M.toEuclideanLin
      (ODE.controlAffineField f₀ g w x - ODE.controlAffineField f₀ g w y)⟫_ℝ ≤ -β * ‖x - y‖ ^ 2 :=
  two_mul_inner_toEuclideanLin_sub_le hD hD₀D hD₀_conv
    (contDiffOn_controlAffineField hf₀ hg w) hM (fun z hz ↦ hLMI z hz w hw) hx hy

section WeightedDecay

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_pos_of_posDef {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) : 0 < ‖M‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; have hmin := Matrix.minEig_pos hM
  have hcond := Matrix.one_le_condNum hM; rw [Matrix.condNum_def, one_le_div hmin] at hcond
  exact hmin.trans_le hcond

private lemma hasDerivWithinAt_exp_mul_weighted_nonpos {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {β : ℝ} (hβ : 0 < β)
    {z : ℝ → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z v s t)
    (hdiss : 2 * ⟪z t, M.toEuclideanLin v⟫_ℝ ≤ -β * ‖z t‖ ^ 2) :
    HasDerivWithinAt (fun r ↦ Real.exp ((β / ‖M‖) * r) * ⟪z r, M.toEuclideanLin (z r)⟫_ℝ)
      (Real.exp ((β / ‖M‖) * t) *
        ((β / ‖M‖) * ⟪z t, M.toEuclideanLin (z t)⟫_ℝ + 2 * ⟪z t, M.toEuclideanLin v⟫_ℝ)) s t ∧
      Real.exp ((β / ‖M‖) * t) *
        ((β / ‖M‖) * ⟪z t, M.toEuclideanLin (z t)⟫_ℝ + 2 * ⟪z t, M.toEuclideanLin v⟫_ℝ) ≤ 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; have hMn := l2_opNorm_pos_of_posDef hn hM
  have hVd : HasDerivWithinAt (fun r ↦ ⟪z r, M.toEuclideanLin (z r)⟫_ℝ)
      (2 * ⟪z t, M.toEuclideanLin v⟫_ℝ) s t := by
    simpa [real_inner_comm v, Matrix.inner_toEuclideanLin_comm hM.isHermitian, two_mul] using
      hz.inner ℝ ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).hasFDerivAt.comp_hasDerivWithinAt t hz)
  have hmul : (β / ‖M‖) * ⟪z t, M.toEuclideanLin (z t)⟫_ℝ ≤ β * ‖z t‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left ((Matrix.weightedNorm_sq_of_posSemidef hM.posSemidef _).symm ▸
      Matrix.weightedNorm_sq_le_l2_opNorm_mul_norm_sq hM.posSemidef (z t))
      (div_pos hβ hMn).le).trans_eq (by rw [← mul_assoc, div_mul_cancel₀ _ hMn.ne'])
  exact ⟨(((hasDerivAt_id t).const_mul (β / ‖M‖)).exp.hasDerivWithinAt.fun_mul hVd).congr_deriv
      (by dsimp; ring),
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith)⟩

private lemma norm_le_of_exp_mul_weighted_le {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {β t : ℝ} (z : ℝ → EuclideanSpace ℝ (Fin n))
    (hΦt : Real.exp ((β / ‖M‖) * t) * ⟪z t, M.toEuclideanLin (z t)⟫_ℝ ≤
      ⟪z 0, M.toEuclideanLin (z 0)⟫_ℝ) :
    ‖z t‖ ≤ Real.sqrt (‖M‖ / Matrix.minEig M) * Real.exp (-(β / (2 * ‖M‖)) * t) * ‖z 0‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hmin := Matrix.minEig_pos hM; have hMn := l2_opNorm_pos_of_posDef hn hM
  have hVt : ⟪z t, M.toEuclideanLin (z t)⟫_ℝ ≤
      Real.exp (-(β / ‖M‖) * t) * ⟪z 0, M.toEuclideanLin (z 0)⟫_ℝ := by
    simpa [← mul_assoc, ← Real.exp_add] using
      mul_le_mul_of_nonneg_left hΦt (Real.exp_nonneg (-(β / ‖M‖) * t))
  have hlow := Matrix.minEig_mul_norm_sq_le_weightedNorm_sq hM.posSemidef (z t)
  have hup0 := Matrix.weightedNorm_sq_le_l2_opNorm_mul_norm_sq hM.posSemidef (z 0)
  simp only [Matrix.weightedNorm_sq_of_posSemidef hM.posSemidef] at hlow hup0
  rw [← le_div_iff₀' hmin] at hlow; refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hMn.le hmin.le), ← Real.exp_nat_mul,
    show (2 : ℕ) * (-(β / (2 * ‖M‖)) * t) = -(β / ‖M‖) * t by push_cast; ring]
  linarith [hlow.trans (div_le_div_of_nonneg_right
    (hVt.trans (mul_le_mul_of_nonneg_left hup0 (Real.exp_nonneg _))) hmin.le),
    show Real.exp (-(β / ‖M‖) * t) * (‖M‖ * ‖z 0‖ ^ 2) / Matrix.minEig M =
      (‖M‖ / Matrix.minEig M) * Real.exp (-(β / ‖M‖) * t) * ‖z 0‖ ^ 2 by ring]

/-- **Explicit-constant exponential contraction** of any two Carathéodory solutions in convex
`D₀ ⊆ D` under a positive-definite Lyapunov contraction metric `(M, β)` (`0 < n`). -/
theorem exp_contraction_of_posDef_lmi {n m : ℕ} (hn : 0 < n)
    {D D₀ : Set (EuclideanSpace ℝ (Fin n))} {U : Set (Fin m → ℝ)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → Fin m → ℝ} {M : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}
    (hD : IsOpen D) (hD₀D : D₀ ⊆ D) (hD₀_conv : Convex ℝ D₀)
    (hf₀ : ContDiffOn ℝ 1 f₀ D) (hg : ∀ j, ContDiffOn ℝ 1 (g j) D) (hM : M.PosDef) (hβ : 0 < β)
    (hLMI : ∀ z ∈ D₀, ∀ w ∈ U,
      let J := jacobianMatrix (ODE.controlAffineField f₀ g w) z
      M * J + Jᵀ * M + β • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 0)
    {x y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsCaratheodoryControlSolution D₀ U f₀ g u x)
    (hy : IsCaratheodoryControlSolution D₀ U f₀ g u y) {t : ℝ} (ht : 0 ≤ t) :
    ‖x t - y t‖ ≤
      Real.sqrt (‖M‖ / Matrix.minEig M) * Real.exp (-(β / (2 * ‖M‖)) * t) * ‖x 0 - y 0‖ := by
  let z : ℝ → EuclideanSpace ℝ (Fin n) := x - y; let Mclm := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  let Φ : ℝ → ℝ := fun s ↦ Real.exp ((β / ‖M‖) * s) * ⟪z s, Mclm (z s)⟫_ℝ
  let Φ' : ℝ → ℝ := fun s ↦ Real.exp ((β / ‖M‖) * s) *
    ((β / ‖M‖) * ⟪z s, M.toEuclideanLin (z s)⟫_ℝ + 2 * ⟪z s, M.toEuclideanLin
      (ODE.controlAffineField f₀ g (u s) (x s) - ODE.controlAffineField f₀ g (u s) (y s))⟫_ℝ)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 t :=
    (((contDiff_id : ContDiff ℝ 1 id).contDiffOn
      (s := uIcc 0 t)).absolutelyContinuousOnInterval.prodMk ((hx.2.2.1 t ht).sub
      (hy.2.2.1 t ht))).comp_of_contDiffAt (φ := fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      Real.exp ((β / ‖M‖) * p.1) * ⟪p.2, Mclm p.2⟫_ℝ) fun _ _ ↦ ((Real.contDiff_exp.comp
      (contDiff_const.mul contDiff_fst)).mul
      (contDiff_snd.inner ℝ (Mclm.contDiff.comp contDiff_snd))).contDiffAt
  have hderiv_all : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)), HasDerivAt Φ (Φ' s) s ∧ Φ' s ≤ 0 := by
    filter_upwards [hx.2.2.2, hy.2.2.2, ae_restrict_mem measurableSet_Ici, hx.2.1] with
      s hxs hys hs hsu
    obtain ⟨hdΦ, hd0⟩ := hasDerivWithinAt_exp_mul_weighted_nonpos hn hM hβ
      (hxs.sub hys).hasDerivWithinAt (two_mul_inner_toEuclideanLin_controlAffineField_sub_le
        hD hD₀D hD₀_conv hf₀ hg hM.isHermitian hLMI (hx.1 s hs) (hy.1 s hs) hsu)
    exact ⟨by simpa only [Φ, Mclm, Matrix.toEuclideanCLM_apply] using
      hasDerivWithinAt_univ.mp hdΦ, hd0⟩
  have hderiv_uIoc : ∀ᵐ s, s ∈ uIoc (0 : ℝ) t → HasDerivAt Φ (Φ' s) s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans Icc_subset_Ici_self) hderiv_all)] with s hs hmem
    exact (hs (uIoc_of_le ht ▸ hmem)).1
  refine norm_le_of_exp_mul_weighted_le hn hM z ?_
  simpa only [Φ, Mclm, Matrix.toEuclideanCLM_apply, mul_zero, Real.exp_zero, one_mul,
    sub_nonpos] using ((hΦ_ac.integral_eq_sub_of_ae_hasDerivAt hderiv_uIoc).symm.trans_le
      (intervalIntegral.integral_mono_ae_restrict ht
        (hΦ_ac.intervalIntegrable_of_ae_hasDerivAt hderiv_uIoc) intervalIntegrable_const
        ((ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hderiv_all).mono
          fun _ h ↦ h.2))).trans_eq intervalIntegral.integral_zero

/-- **Exponential contraction of Carathéodory trajectories** under the uniform quadratic
Lyapunov LMI `\eqref{Lyapunov_LMI}` on convex `D₀ ⊆ D` (Remark 3 `\label{rem3}`, L418–432, and
Theorem 2 `\label{thm2}`, L342–358, of `arXiv:2603.20935v3`,
`BCHD_periodic_preprint_revised.tex`). -/
theorem rem3_exp_contraction_of_lyapunovLMI {n m : ℕ}
    {D D₀ : Set (EuclideanSpace ℝ (Fin n))} {U : Set (Fin m → ℝ)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}
    (hD : IsOpen D) (hD₀D : D₀ ⊆ D) (hD₀_conv : Convex ℝ D₀)
    (hf₀ : ContDiffOn ℝ 1 f₀ D) (hg : ∀ j, ContDiffOn ℝ 1 (g j) D)
    (hM : M.PosDef) (hβ : 0 < β)
    (hlmi : ∀ w ∈ U, IsLyapunovLMI M β D₀ (ODE.controlAffineField f₀ g w)) :
    ∃ K > 0, ∃ c > 0, ∀ (u : ℝ → Fin m → ℝ) (x y : ℝ → EuclideanSpace ℝ (Fin n)),
      IsCaratheodoryControlSolution D₀ U f₀ g u x →
      IsCaratheodoryControlSolution D₀ U f₀ g u y →
      ∀ t ≥ 0, ‖x t - y t‖ ≤ K * Real.exp (-c * t) * ‖x 0 - y 0‖ := by
  by_cases hn : 0 < n
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; have hMn := l2_opNorm_pos_of_posDef hn hM
    have hLMI : ∀ z ∈ D₀, ∀ w ∈ U,
        let J := jacobianMatrix (ODE.controlAffineField f₀ g w) z
        M * J + Jᵀ * M + β • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 0 := fun z hz w hw ↦
      le_neg_iff_add_nonpos_right.mp (((isLyapunovLMI_iff M β D₀ _).mp (hlmi w hw)).2.2 z hz)
    exact ⟨Real.sqrt (‖M‖ / Matrix.minEig M),
      Real.sqrt_pos.mpr (div_pos hMn (Matrix.minEig_pos hM)), β / (2 * ‖M‖),
      div_pos hβ (mul_pos zero_lt_two hMn), fun u x y hx hy t ht ↦
      exp_contraction_of_posDef_lmi hn hD hD₀D hD₀_conv hf₀ hg hM hβ hLMI hx hy ht⟩
  · obtain rfl := Nat.eq_zero_of_not_pos hn
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun u x y _ _ t _ ↦ ?_⟩
    rw [show x t - y t = 0 from Subsingleton.elim _ _, norm_zero]; positivity

end WeightedDecay

end SegmentAndTrajectoryContraction

/-! ### 3. Convex LMI Contraction: Existence, Uniqueness, and Attraction of Periodic Solutions -/

section Remark3Periodic

private lemma controlAffineField_bound_on_compact {n m : ℕ}
    {D K : Set (EuclideanSpace ℝ (Fin n))}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → Fin m → ℝ} (hK : IsCompact K) (hKD : K ⊆ D)
    (hf₀ : ContDiffOn ℝ 1 f₀ D) (hg : ∀ j, ContDiffOn ℝ 1 (g j) D)
    (hu_lp : MemLp u ⊤ (volume.restrict (Ici (0 : ℝ)))) :
    ∃ Btot : ℝ, ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      ∀ y ∈ K, ‖ODE.controlAffineField f₀ g (u t) y‖ ≤ Btot := by
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn (hf₀.continuousOn.mono hKD)
  choose B hB using fun j ↦ hK.exists_bound_of_continuousOn ((hg j).continuousOn.mono hKD)
  obtain ⟨C, hC_ae⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp (by
    simpa [eLpNorm_exponent_top hu_lp.aestronglyMeasurable] using hu_lp.eLpNorm_lt_top)
  refine ⟨max B₀ 0 + ∑ j : Fin m, C * max (B j) 0, ?_⟩
  filter_upwards [hC_ae] with t htu y hy; rw [ODE.controlAffineField_apply]
  refine (norm_add_le _ _).trans (add_le_add ((hB₀ y hy).trans (le_max_left _ _))
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (u t) j)).trans htu)
    ((hB j y hy).trans (le_max_left _ _)) (norm_nonneg _) C.coe_nonneg

private lemma integrableOn_controlAffineField {n m : ℕ}
    {D D₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → Fin m → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hD₀D : D₀ ⊆ D) (hf₀ : ContDiffOn ℝ 1 f₀ D) (hg : ∀ j, ContDiffOn ℝ 1 (g j) D)
    (hu_lp : MemLp u ⊤ (volume.restrict (Ici (0 : ℝ))))
    (hy_cont : ContinuousOn y (Icc 0 b)) (hyD : ∀ t ∈ Icc 0 b, y t ∈ D₀) :
    IntegrableOn (fun t ↦ ODE.controlAffineField f₀ g (u t) (y t)) (Icc 0 b) := by
  have hmeas : AEStronglyMeasurable (fun t ↦ ODE.controlAffineField f₀ g (u t) (y t))
      (volume.restrict (Icc 0 b)) := by
    rw [show (fun t ↦ ODE.controlAffineField f₀ g (u t) (y t)) =
        fun t ↦ f₀ (y t) + ∑ j : Fin m, u t j • g j (y t) from
      funext fun t ↦ ODE.controlAffineField_apply f₀ g (u t) (y t)]
    exact ((hf₀.continuousOn.comp hy_cont fun t ht ↦ hD₀D (hyD t ht)).aestronglyMeasurable
      measurableSet_Icc).add (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        ((continuous_apply j).comp_aestronglyMeasurable (hu_lp.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono Icc_subset_Ici_self le_rfl))).smul (((hg j).continuousOn.comp
            hy_cont fun t ht ↦ hD₀D (hyD t ht)).aestronglyMeasurable measurableSet_Icc))
  obtain ⟨Btot, hBtot⟩ := controlAffineField_bound_on_compact
    (isCompact_Icc.image_of_continuousOn hy_cont)
    (image_subset_iff.mpr fun t ht ↦ hD₀D (hyD t ht)) hf₀ hg hu_lp
  refine (integrableOn_const (C := Btot) (hs := isCompact_Icc.measure_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae_restrict_of_subset
    Icc_subset_Ici_self hBtot] with t ht hbt; exact hbt (y t) (mem_image_of_mem y ht)

private lemma controlAffineField_eq_add_intervalIntegral {n m : ℕ}
    {D D₀ : Set (EuclideanSpace ℝ (Fin n))} {U : Set (Fin m → ℝ)} {f₀ g}
    {u : ℝ → Fin m → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    (hD₀D : D₀ ⊆ D) (hf₀ : ContDiffOn ℝ 1 f₀ D) (hg : ∀ j, ContDiffOn ℝ 1 (g j) D)
    (hu_lp : MemLp u ⊤ (volume.restrict (Ici (0 : ℝ))))
    (hy : IsCaratheodoryControlSolution D₀ U f₀ g u y) {b : ℝ} (hb : 0 ≤ b) :
    ∀ t ∈ Icc 0 b, y t = y 0 + ∫ s in (0 : ℝ)..t, ODE.controlAffineField f₀ g (u s) (y s) :=
  (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hb
    (integrableOn_controlAffineField hD₀D hf₀ hg hu_lp (hy.continuousOn hb)
      fun t ht ↦ hy.1 t ht.1)).mp
    ⟨hy.2.2.1 b hb, ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hy.2.2.2⟩

private lemma periodic_add_nat_mul {α : Type*} {τ : ℝ} (hτ : 0 ≤ τ) {z : ℝ → α}
    (hz : ∀ t ≥ 0, z (t + τ) = z t) : ∀ (k : ℕ) {s : ℝ}, 0 ≤ s → z (s + (k : ℝ) * τ) = z s
  | 0, s, _ => by simp
  | k + 1, s, hs => by
    rw [show s + ((k + 1 : ℕ) : ℝ) * τ = (s + (k : ℝ) * τ) + τ by push_cast; ring,
      hz _ (by positivity), periodic_add_nat_mul hτ hz k hs]

/-- **Convex-domain quadratic LMI periodic attractor** (`arXiv:2603.20935v3`,
`BCHD_periodic_preprint_revised.tex`, Theorem 2 `\label{thm2}`, L342–358, and Remark 3
`\label{rem3}`, `\eqref{Lyapunov_LMI}`, L426–432, for `\eqref{sys_discontinuous}`): under a
uniform quadratic Lyapunov LMI `(M, β)` (`M.PosDef`, `0 < β`) for `ODE.controlAffineField f₀ g w`
(`w ∈ U`) on closed convex `D₀ ⊆ D` (`D` open, `f₀, g j` `C¹` on `D`), `u ∈ L^∞([0, ∞); U)`
`τ`-periodic a.e. (`0 < τ`), and Carathéodory solution `x` in `D₀`,
`xStar := periodicExtension τ (fun t ↦ lim_{k → ∞} x (t + k * τ))` is the unique `τ`-periodic
Carathéodory solution in `D₀` and exponentially attracts all solutions in `D₀`. -/
theorem rem3_thm2_convex_existsUnique_periodic_attractive {n m : ℕ}
    {D D₀ : Set (EuclideanSpace ℝ (Fin n))} {U : Set (Fin m → ℝ)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → Fin m → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {τ : ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}
    (hD : IsOpen D) (hD₀D : D₀ ⊆ D) (hD₀_closed : IsClosed D₀) (hD₀_conv : Convex ℝ D₀)
    (hf₀ : ContDiffOn ℝ 1 f₀ D) (hg : ∀ j, ContDiffOn ℝ 1 (g j) D)
    (hM : M.PosDef) (hβ : 0 < β)
    (hlmi : ∀ w ∈ U, IsLyapunovLMI M β D₀ (ODE.controlAffineField f₀ g w)) (hτ : 0 < τ)
    (hu_lp : MemLp u ⊤ (volume.restrict (Ici (0 : ℝ))))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), u t ∈ U)
    (hu_per : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), u (t + τ) = u t)
    (hx : IsCaratheodoryControlSolution D₀ U f₀ g u x) :
    ∃ xStar : ℝ → EuclideanSpace ℝ (Fin n),
      IsCaratheodoryControlSolution D₀ U f₀ g u xStar ∧ Function.Periodic xStar τ ∧
      (∀ t ≥ 0, Tendsto (fun k : ℕ ↦ x (t + (k : ℝ) * τ)) atTop (𝓝 (xStar t))) ∧
      (∃ K > 0, ∃ c > 0, ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
        IsCaratheodoryControlSolution D₀ U f₀ g u y →
          (∀ t ≥ 0, ‖y t - xStar t‖ ≤ K * Real.exp (-c * t) * ‖y 0 - xStar 0‖) ∧
          Tendsto (fun t ↦ ‖y t - xStar t‖) atTop (𝓝 0)) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin n), IsCaratheodoryControlSolution D₀ U f₀ g u y →
        (∀ t ≥ 0, y (t + τ) = y t) → ∀ t ≥ 0, y t = xStar t) := by
  obtain ⟨K, hK, c, hc, hcontr⟩ :=
    rem3_exp_contraction_of_lyapunovLMI hD hD₀D hD₀_conv hf₀ hg hM hβ hlmi
  let xShift : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun k t ↦ x (t + (k : ℝ) * τ)
  have hxShift_sol := isCaratheodoryControlSolution_shift_nat hx hτ.le hu_per
  let r : ℝ := Real.exp (-c * τ); have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  let A : ℝ := K * ‖x τ - x 0‖
  have hstep (t : ℝ) (ht : 0 ≤ t) (k : ℕ) : dist (xShift k t) (xShift (k + 1) t) ≤ A * r ^ k := by
    have hb := hcontr u (xShift 1) x (hxShift_sol 1) hx (t + (k : ℝ) * τ) (by positivity)
    have hexp : Real.exp (-c * (t + (k : ℝ) * τ)) ≤ r ^ k := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
    rw [dist_comm, dist_eq_norm, show xShift (k + 1) t - xShift k t = xShift 1 (t + (k : ℝ) * τ) -
      x (t + (k : ℝ) * τ) by dsimp only [xShift]; rw [show t + ((k + 1 : ℕ) : ℝ) * τ =
        (t + (k : ℝ) * τ) + (1 : ℕ) * τ by push_cast; ring]]
    refine hb.trans ?_; simp only [A, xShift, zero_add, Nat.cast_one, one_mul]
    simpa [mul_right_comm] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp hK.le) (norm_nonneg (x τ - x 0))
  let L : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ limUnder atTop (fun k ↦ xShift k t)
  have hL_tendsto : ∀ t ≥ 0, Tendsto (fun k ↦ xShift k t) atTop (𝓝 (L t)) := fun t ht ↦
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric r A hr_lt_one (hstep t ht)))
  have hL_rate : ∀ t ≥ 0, ∀ k : ℕ, ‖xShift k t - L t‖ ≤ A * r ^ k / (1 - r) := fun t ht k ↦ by
    simpa [dist_eq_norm] using
      dist_le_of_le_geometric_of_tendsto r A hr_lt_one (hstep t ht) (hL_tendsto t ht) k
  have hL_unif : TendstoUniformlyOn xShift L atTop (Ici (0 : ℝ)) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [((((tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt_one).const_mul
      A).div_const (1 - r)).eventually (gt_mem_nhds (by simpa using hε)))] with k hk t ht
    rw [dist_comm, dist_eq_norm]; exact (hL_rate t ht k).trans_lt hk
  have hL_cont : ContinuousOn L (Ici (0 : ℝ)) := hL_unif.continuousOn
    (Eventually.frequently (Eventually.of_forall fun k ↦ (hxShift_sol k).continuousOn_Ici))
  have hL_mem : ∀ t ≥ 0, L t ∈ D₀ := fun t ht ↦ hD₀_closed.mem_of_tendsto (hL_tendsto t ht)
    (Eventually.of_forall fun k ↦ (hxShift_sol k).1 t ht)
  have hL_per : ∀ t ≥ 0, L (t + τ) = L t := fun t ht ↦ tendsto_nhds_unique
    (hL_tendsto (t + τ) (add_nonneg ht hτ.le))
    ((funext fun k ↦ congrArg x (by push_cast; ring) :
      (fun k : ℕ ↦ xShift k (t + τ)) = fun k ↦ xShift (k + 1) t) ▸
      (tendsto_add_atTop_iff_nat 1).mpr (hL_tendsto t ht))
  let xStar : ℝ → EuclideanSpace ℝ (Fin n) := periodicExtension τ L
  have hxStar_per : Function.Periodic xStar τ := periodicExtension_periodic hτ.ne' L
  have hxStar_eq_L : ∀ t ≥ 0, xStar t = L t := fun t ht ↦ by
    have hk_eq : ((Int.toNat ⌊t / τ⌋ : ℕ) : ℝ) = ⌊t / τ⌋ := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (div_nonneg ht hτ.le))
    dsimp only [xStar]; rw [periodicExtension_def]
    conv_rhs => rw [show t = (t - ⌊t / τ⌋ * τ) + (Int.toNat ⌊t / τ⌋ : ℕ) * τ by
      rw [hk_eq]; ring, periodic_add_nat_mul hτ.le hL_per _ (sub_nonneg.mpr
        ((le_div_iff₀ hτ).mp (Int.floor_le _)))]
  have hxStar_mem : ∀ t ≥ 0, xStar t ∈ D₀ := fun t ht ↦ hxStar_eq_L t ht ▸ hL_mem t ht
  have hxStar_intEq : ∀ b ≥ 0, ∀ t ∈ Icc (0 : ℝ) b,
      xStar t = xStar 0 + ∫ s in (0 : ℝ)..t, ODE.controlAffineField f₀ g (u s) (xStar s) := by
    intro b _ t ht; have ht0 : 0 ≤ t := ht.1
    obtain ⟨Btot, hBtot⟩ := controlAffineField_bound_on_compact
      ((isCompact_Icc.image_of_continuousOn
        (hL_cont.mono Icc_subset_Ici_self)).cthickening.inter_left hD₀_closed)
      (inter_subset_left.trans hD₀D) hf₀ hg hu_lp
    have hF_bound : ∀ k : ℕ, ∀ᵐ s ∂volume.restrict (Ioc 0 t),
        ‖ODE.controlAffineField f₀ g (u s) (xShift k s)‖ ≤ Btot := fun k ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans Icc_subset_Ici_self) hBtot] with s hs hsb
      refine hsb _ ⟨(hxShift_sol k).1 s hs.1.le, Metric.mem_cthickening_of_dist_le _ (L s)
        (A / (1 - r)) (L '' Icc 0 t) ⟨s, Ioc_subset_Icc_self hs, rfl⟩ ?_⟩
      rw [dist_eq_norm]; exact (hL_rate s hs.1.le k).trans (div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr_pos.le hr_lt_one.le))
        (sub_pos.mpr hr_lt_one).le)
    have hF_lim : ∀ᵐ s ∂volume.restrict (Ioc 0 t), Tendsto (fun k ↦
        ODE.controlAffineField f₀ g (u s) (xShift k s)) atTop
        (𝓝 (ODE.controlAffineField f₀ g (u s) (xStar s))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hxs := (hxStar_eq_L s hs.1.le).symm ▸ hL_tendsto s hs.1.le
      have hxD := hD.mem_nhds (hD₀D (hxStar_mem s hs.1.le))
      simpa only [ODE.controlAffineField_apply, Function.comp_apply] using
        ((hf₀.continuousOn.continuousAt hxD).tendsto.comp hxs).add (tendsto_finsetSum Finset.univ
          fun j _ ↦ (((hg j).continuousOn.continuousAt hxD).tendsto.comp hxs).const_smul (u s j))
    refine tendsto_nhds_unique ((hxStar_eq_L t ht0 ▸ hL_tendsto t ht0).congr fun k ↦
      controlAffineField_eq_add_intervalIntegral hD₀D hf₀ hg hu_lp (hxShift_sol k) ht0 t
        (right_mem_Icc.mpr ht0)) ((hxStar_eq_L 0 le_rfl ▸ hL_tendsto 0 le_rfl).add ?_)
    simp_rw [intervalIntegral.integral_of_le ht0]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ Btot) (fun k ↦
      ((integrableOn_controlAffineField hD₀D hf₀ hg hu_lp ((hxShift_sol k).continuousOn ht0)
        (fun s hs ↦ (hxShift_sol k).1 s hs.1)).mono_set Ioc_subset_Icc_self).aestronglyMeasurable)
      (integrableOn_const (hs := ((measure_mono (Ioc_subset_Icc_self (a := 0) (b := t))).trans_lt
        isCompact_Icc.measure_lt_top).ne)) hF_bound hF_lim
  have hac : ∀ b ≥ 0, AbsolutelyContinuousOnInterval xStar 0 b ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 b),
        HasDerivAt xStar (ODE.controlAffineField f₀ g (u t) (xStar t)) t := fun b hb ↦
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hb
      (integrableOn_controlAffineField hD₀D hf₀ hg hu_lp
        ((hL_cont.congr fun t ht ↦ hxStar_eq_L t ht).mono Icc_subset_Ici_self)
        fun t ht ↦ hxStar_mem t ht.1)).mpr (hxStar_intEq b hb)
  have hxStar_sol : IsCaratheodoryControlSolution D₀ U f₀ g u xStar := by
    refine ⟨hxStar_mem, hu_mem, fun b hb ↦ (hac b hb).1, ?_⟩
    rw [show Ici (0 : ℝ) = ⋃ n : ℕ, Icc 0 (n : ℝ) by ext s; simp [exists_nat_ge],
      ae_restrict_iUnion_iff]; exact fun n ↦ (hac n (Nat.cast_nonneg n)).2
  have hlim_zero : ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
      IsCaratheodoryControlSolution D₀ U f₀ g u y →
      Tendsto (fun t ↦ ‖y t - xStar t‖) atTop (𝓝 0) := fun y hy ↦
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hcontr u y xStar hy hxStar_sol t ht)
      (by
        simpa [mul_zero, zero_mul] using ((Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul K).mul_const
          ‖y 0 - xStar 0‖)
  refine ⟨xStar, hxStar_sol, hxStar_per, fun t ht ↦ hxStar_eq_L t ht ▸ hL_tendsto t ht,
    ⟨K, hK, c, hc, fun y hy ↦ ⟨fun t ht ↦ hcontr u y xStar hy hxStar_sol t ht, hlim_zero y hy⟩⟩,
    fun y hy hy_per t ht ↦ ?_⟩
  have hconst : Tendsto (fun _ : ℕ ↦ ‖y t - xStar t‖) atTop (𝓝 0) :=
    ((hlim_zero y hy).comp (tendsto_const_nhds.add_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const hτ))).congr fun k ↦ by
      dsimp only [Function.comp_def]; rw [periodic_add_nat_mul hτ.le hy_per k ht,
        periodic_add_nat_mul hτ.le (fun s _ ↦ hxStar_per s) k ht]
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst))

/-- Convenience specialization of `rem3_thm2_convex_existsUnique_periodic_attractive` when `u`
satisfies `Function.Periodic u τ` everywhere on `ℝ`. -/
theorem rem3_thm2_convex_existsUnique_periodic_attractive_of_periodic {n m : ℕ}
    {D D₀ : Set (EuclideanSpace ℝ (Fin n))} {U : Set (Fin m → ℝ)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → Fin m → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {τ : ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}
    (hD : IsOpen D) (hD₀D : D₀ ⊆ D) (hD₀_closed : IsClosed D₀) (hD₀_conv : Convex ℝ D₀)
    (hf₀ : ContDiffOn ℝ 1 f₀ D) (hg : ∀ j, ContDiffOn ℝ 1 (g j) D)
    (hM : M.PosDef) (hβ : 0 < β)
    (hlmi : ∀ w ∈ U, IsLyapunovLMI M β D₀ (ODE.controlAffineField f₀ g w)) (hτ : 0 < τ)
    (hu_lp : MemLp u ⊤ (volume.restrict (Ici (0 : ℝ))))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), u t ∈ U)
    (hu_per : Function.Periodic u τ) (hx : IsCaratheodoryControlSolution D₀ U f₀ g u x) :
    ∃ xStar : ℝ → EuclideanSpace ℝ (Fin n),
      IsCaratheodoryControlSolution D₀ U f₀ g u xStar ∧ Function.Periodic xStar τ ∧
      (∀ t ≥ 0, Tendsto (fun k : ℕ ↦ x (t + (k : ℝ) * τ)) atTop (𝓝 (xStar t))) ∧
      (∃ K > 0, ∃ c > 0, ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
        IsCaratheodoryControlSolution D₀ U f₀ g u y →
          (∀ t ≥ 0, ‖y t - xStar t‖ ≤ K * Real.exp (-c * t) * ‖y 0 - xStar 0‖) ∧
          Tendsto (fun t ↦ ‖y t - xStar t‖) atTop (𝓝 0)) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin n), IsCaratheodoryControlSolution D₀ U f₀ g u y →
        (∀ t ≥ 0, y (t + τ) = y t) → ∀ t ≥ 0, y t = xStar t) :=
  rem3_thm2_convex_existsUnique_periodic_attractive hD hD₀D hD₀_closed hD₀_conv hf₀ hg hM hβ
    hlmi hτ hu_lp hu_mem (Eventually.of_forall fun t ↦ hu_per t) hx

end Remark3Periodic

/-! ### 4. Remark 3: Constant Control Fields, Hurwitz Stability, and Equilibria -/

section Remark3

/-- **Remark 3 (`\label{rem3}`, `\eqref{LMI_f0}`, L432–436 of
`BCHD_periodic_preprint_revised.tex`, `arXiv:2603.20935v3`)**: when every `g j` is constant,
`IsLyapunovLMI M β D₀ (ODE.controlAffineField f₀ g w)` is equivalent to
`IsLyapunovLMI M β D₀ f₀` for every `w : Fin m → ℝ`. -/
theorem rem3_isLyapunovLMI_controlAffineField_of_const {n m : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {β : ℝ} {D₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} (hg : ∀ j x, g j x = c j) (w : Fin m → ℝ) :
    IsLyapunovLMI M β D₀ (ODE.controlAffineField f₀ g w) ↔ IsLyapunovLMI M β D₀ f₀ := by
  simp only [isLyapunovLMI_iff, jacobianMatrix_controlAffineField_of_const hg]

/-- **Remark 3 + Theorem 2 (`\label{rem3}`, `\eqref{LMI_f0}`, L432–436, and `\label{thm2}`,
L342–358, of `BCHD_periodic_preprint_revised.tex`, `arXiv:2603.20935v3`)**: for constant control
fields `g j x = c j` and a drift Lyapunov LMI `IsLyapunovLMI M β D₀ f₀` on closed convex
`D₀ ⊆ D`, every Carathéodory solution in `D₀` converges exponentially to a unique `τ`-periodic
Carathéodory solution `xStar` in `D₀`. -/
theorem rem3_thm2_const_lmi_existsUnique_periodic_attractive {n m : ℕ}
    {D D₀ : Set (EuclideanSpace ℝ (Fin n))} {U : Set (Fin m → ℝ)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → Fin m → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} {τ : ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}
    (hD : IsOpen D) (hD₀D : D₀ ⊆ D) (hD₀_closed : IsClosed D₀) (hD₀_conv : Convex ℝ D₀)
    (hf₀ : ContDiffOn ℝ 1 f₀ D) (hg_const : ∀ j x, g j x = c j)
    (hlmi : IsLyapunovLMI M β D₀ f₀) (hτ : 0 < τ)
    (hu_lp : MemLp u ⊤ (volume.restrict (Ici (0 : ℝ))))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), u t ∈ U)
    (hu_per : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), u (t + τ) = u t)
    (hx : IsCaratheodoryControlSolution D₀ U f₀ g u x) :
    ∃ xStar : ℝ → EuclideanSpace ℝ (Fin n),
      IsCaratheodoryControlSolution D₀ U f₀ g u xStar ∧ Function.Periodic xStar τ ∧
      (∀ t ≥ 0, Tendsto (fun k : ℕ ↦ x (t + (k : ℝ) * τ)) atTop (𝓝 (xStar t))) ∧
      (∃ K > 0, ∃ c > 0, ∀ y : ℝ → EuclideanSpace ℝ (Fin n),
        IsCaratheodoryControlSolution D₀ U f₀ g u y →
          (∀ t ≥ 0, ‖y t - xStar t‖ ≤ K * Real.exp (-c * t) * ‖y 0 - xStar 0‖) ∧
          Tendsto (fun t ↦ ‖y t - xStar t‖) atTop (𝓝 0)) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin n), IsCaratheodoryControlSolution D₀ U f₀ g u y →
        (∀ t ≥ 0, y (t + τ) = y t) → ∀ t ≥ 0, y t = xStar t) := by
  have hg : ∀ j, ContDiffOn ℝ 1 (g j) D := fun j ↦ by
    simpa only [show g j = fun _ ↦ c j from funext (hg_const j)] using contDiffOn_const
  obtain ⟨hM, hβ, _⟩ := (isLyapunovLMI_iff M β D₀ f₀).mp hlmi
  exact rem3_thm2_convex_existsUnique_periodic_attractive hD hD₀D hD₀_closed hD₀_conv hf₀ hg
    hM hβ (fun w _ ↦ (rem3_isLyapunovLMI_controlAffineField_of_const hg_const w).mpr hlmi) hτ
    hu_lp hu_mem hu_per hx

/-- **Remark 3 (`\label{rem3}`, `\eqref{LMI_f0}`, L437 of `BCHD_periodic_preprint_revised.tex`,
`arXiv:2603.20935v3`)**: if `IsLyapunovLMI M β D₀ f₀` holds and `x ∈ D₀`, then every complex
root `z` of `(jacobianMatrix f₀ x).charpoly` satisfies `z.re < 0` (uniformly Hurwitz Jacobian). -/
theorem rem3_lmi_implies_hurwitz {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}
    {D₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hlmi : IsLyapunovLMI M β D₀ f₀) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D₀) :
    ∀ z : ℂ, Polynomial.aeval z (jacobianMatrix f₀ x).charpoly = 0 → z.re < 0 := by
  obtain ⟨hM, hβ, hmat⟩ := (isLyapunovLMI_iff M β D₀ f₀).mp hlmi
  have hle0 := hmat x hx
  intro z hz; let J := jacobianMatrix f₀ x
  have heig : ∃ v : Fin n → ℂ, v ≠ 0 ∧ J.map (algebraMap ℝ ℂ) *ᵥ v = z • v := by
    have haeval :
        Polynomial.aeval z J.charpoly = (J.map (algebraMap ℝ ℂ)).charpoly.eval z := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    change Polynomial.aeval z J.charpoly = 0 at hz
    rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hz
    rcases hz with ⟨v, hv, hmul⟩
    refine ⟨v, hv, ?_⟩
    simpa [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm] using hmul
  obtain ⟨v, hv, hJv⟩ := heig
  let vRe : Fin n → ℝ := fun i ↦ (v i).re; let vIm : Fin n → ℝ := fun i ↦ (v i).im
  have hv_ne : vRe ≠ 0 ∨ vIm ≠ 0 := not_and_or.mp fun ⟨h1, h2⟩ ↦
    hv (funext fun i ↦ Complex.ext (congrFun h1 i) (congrFun h2 i))
  have hre_dot (A : Matrix (Fin n) (Fin n) ℝ) :
      (star v ⬝ᵥ (A.map (algebraMap ℝ ℂ) *ᵥ v)).re = vRe ⬝ᵥ A *ᵥ vRe + vIm ⬝ᵥ A *ᵥ vIm := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.re_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [vRe, vIm]
  have hpos_sum {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
      0 < vRe ⬝ᵥ P *ᵥ vRe + vIm ⬝ᵥ P *ᵥ vIm := by
    rcases hv_ne with hne | hne
    · exact add_pos_of_pos_of_nonneg (by simpa using hP.dotProduct_mulVec_pos hne)
        (by simpa using hP.posSemidef.dotProduct_mulVec_nonneg vIm)
    · exact add_pos_of_nonneg_of_pos (by simpa using hP.posSemidef.dotProduct_mulVec_nonneg vRe)
        (by simpa using hP.dotProduct_mulVec_pos hne)
  have hM_re_pos := hpos_sum hM
  have hnorm_pos : 0 < vRe ⬝ᵥ vRe + vIm ⬝ᵥ vIm := by
    simpa only [Matrix.one_mulVec] using hpos_sum Matrix.PosDef.one
  have hlhs_complex : (star v ⬝ᵥ ((M * J + Jᵀ * M).map (algebraMap ℝ ℂ) *ᵥ v)).re =
      2 * z.re * (vRe ⬝ᵥ M *ᵥ vRe + vIm ⬝ᵥ M *ᵥ vIm) := by
    let f := algebraMap ℝ ℂ
    have hmap : (M * J + Jᵀ * M).map f = M.map f * J.map f + (J.map f)ᵀ * M.map f := by
      ext i j; simp [Matrix.mul_apply]
    have hstar : J.map f *ᵥ star v = star (z • v) := by
      rw [← hJv]; ext i; dsimp only [J, f]; simp [Matrix.mulVec, dotProduct, star_sum]
    rw [hmap, Matrix.add_mulVec, dotProduct_add,
      show star v ⬝ᵥ (M.map f * J.map f) *ᵥ v = z * (star v ⬝ᵥ M.map f *ᵥ v) by
        rw [← Matrix.mulVec_mulVec, hJv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul],
      show star v ⬝ᵥ ((J.map f)ᵀ * M.map f) *ᵥ v = star z * (star v ⬝ᵥ M.map f *ᵥ v) by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hstar,
          star_smul, smul_dotProduct, smul_eq_mul],
      ← add_mul, show z + star z = ((2 * z.re : ℝ) : ℂ) by apply Complex.ext <;> simp [two_mul],
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_dot M]
  have h1 := (Matrix.le_iff.mp hle0).dotProduct_mulVec_nonneg vRe
  have h2 := (Matrix.le_iff.mp hle0).dotProduct_mulVec_nonneg vIm
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_neg, dotProduct_smul, smul_eq_mul] at h1 h2
  nlinarith [(hre_dot (M * J + Jᵀ * M)).symm.trans hlhs_complex]

/-- For constant control vector fields `g j x = c j` and weights summing to `1`, the Jacobian
of `F1 x = ∑ k, α k • driftlessVectorField f₀ g uSeq k x` equals `jacobianMatrix f₀ x`
(Remark 3 `\label{rem3}`, L432–438 of `BCHD_periodic_preprint_revised.tex`,
`arXiv:2603.20935v3`). -/
theorem rem3_jacobianMatrix_firstOrder {n m N : ℕ}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {α : Fin N → ℝ} (uSeq : Fin N → Fin m → ℝ)
    (hg : ∀ j x, g j x = c j) (hsum : ∑ k : Fin N, α k = 1) (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix (fun y ↦ ∑ k : Fin N, α k • driftlessVectorField f₀ g uSeq k y) x =
      jacobianMatrix f₀ x := by
  have hfun : (fun y ↦ ∑ k : Fin N, α k • driftlessVectorField f₀ g uSeq k y) =
      fun y ↦ f₀ y + ∑ k : Fin N, α k • ∑ j : Fin m, uSeq k j • c j := funext fun y ↦ by
    simp only [driftlessVectorField_apply, hg, smul_add, Finset.sum_add_distrib,
      ← Finset.sum_smul, hsum, one_smul]
  rw [jacobianMatrix_def, hfun, fderiv_add_const, ← jacobianMatrix_def]

open scoped Matrix.Norms.L2Operator in
/-- **Remark 3 (`\label{rem3}`, L437–438 of `BCHD_periodic_preprint_revised.tex`,
`arXiv:2603.20935v3`, exponential stability of first-order averaged equilibrium)**: under constant
control fields `g j x = c j`, `∑ k, α k = 1`, `IsLyapunovLMI M β D₀ f₀` on convex `D₀ ⊆ D`, and
`F1 x₀ = 0`, every forward solution of `y'(t) = τ • F1 (y t)` (`τ > 0`) in `D₀` converges
exponentially to `x₀`. -/
theorem rem3_firstOrder_exp_stable {n m N : ℕ}
    {D D₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {α : Fin N → ℝ} {uSeq : Fin N → Fin m → ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} {β τ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hD : IsOpen D) (hD₀D : D₀ ⊆ D) (hD₀_conv : Convex ℝ D₀)
    (hf₀ : ContDiffOn ℝ 1 f₀ D) (hg : ∀ j x, g j x = c j) (hsum : ∑ k : Fin N, α k = 1)
    (hlmi : IsLyapunovLMI M β D₀ f₀) (hτ : 0 < τ) (hx₀ : x₀ ∈ D₀)
    (hF1_eq : (∑ k : Fin N, α k • driftlessVectorField f₀ g uSeq k x₀) = 0) :
    ∃ K > 0, ∃ r > 0, ∀ y : ℝ → EuclideanSpace ℝ (Fin n), ContinuousOn y (Ici (0 : ℝ)) →
      (∀ t ≥ 0, y t ∈ D₀) →
      (∀ t ≥ 0, HasDerivWithinAt y
        (τ • ∑ k : Fin N, α k • driftlessVectorField f₀ g uSeq k (y t)) (Ici t) t) →
      ∀ t ≥ 0, ‖y t - x₀‖ ≤ K * Real.exp (-r * t) * ‖y 0 - x₀‖ := by
  let F1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ ∑ k : Fin N, α k • driftlessVectorField f₀ g uSeq k y
  have hF1_val (z : EuclideanSpace ℝ (Fin n)) : F1 z = f₀ z - f₀ x₀ := by
    have hdiff : F1 z - F1 x₀ = f₀ z - f₀ x₀ := by
      simp only [F1, driftlessVectorField_apply, hg, smul_add, Finset.sum_add_distrib,
        ← Finset.sum_smul, hsum, one_smul]; abel
    rwa [show F1 x₀ = 0 from hF1_eq, sub_zero] at hdiff
  obtain ⟨hM, hβ, hmat⟩ := (isLyapunovLMI_iff M β D₀ f₀).mp hlmi
  have hseg : ∀ z ∈ D₀, 2 * ⟪z - x₀, M.toEuclideanLin (F1 z)⟫_ℝ ≤ -β * ‖z - x₀‖ ^ 2 := fun z hz ↦
    hF1_val z ▸ two_mul_inner_toEuclideanLin_sub_le hD hD₀D hD₀_conv hf₀ hM.isHermitian
      (fun w hw ↦ le_neg_iff_add_nonpos_right.mp (hmat w hw)) hz hx₀
  by_cases hn : 0 < n
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; have hMn := l2_opNorm_pos_of_posDef hn hM
    refine ⟨Real.sqrt (‖M‖ / Matrix.minEig M),
      Real.sqrt_pos.mpr (div_pos hMn (Matrix.minEig_pos hM)), τ * β / (2 * ‖M‖),
      div_pos (mul_pos hτ hβ) (mul_pos zero_lt_two hMn), fun y hy_cont hyD hy_deriv t ht ↦ ?_⟩
    let z : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ y s - x₀
    let Φ : ℝ → ℝ := fun s ↦ Real.exp ((τ * β / ‖M‖) * s) * ⟪z s, M.toEuclideanLin (z s)⟫_ℝ
    let Φ' : ℝ → ℝ := fun s ↦ Real.exp ((τ * β / ‖M‖) * s) * ((τ * β / ‖M‖) *
      ⟪z s, M.toEuclideanLin (z s)⟫_ℝ + 2 * ⟪z s, M.toEuclideanLin (τ • F1 (y s))⟫_ℝ)
    have hΦ_d : ∀ s ∈ Ico (0 : ℝ) t, HasDerivWithinAt Φ (Φ' s) (Ici s) s ∧ Φ' s ≤ 0 :=
      fun s hs ↦ hasDerivWithinAt_exp_mul_weighted_nonpos hn hM (mul_pos hτ hβ)
        (((hy_deriv s hs.1).sub (hasDerivAt_const s x₀).hasDerivWithinAt).congr_deriv
          (sub_zero _))
        (by rw [map_smul, inner_smul_right]
            linarith [mul_le_mul_of_nonneg_left (hseg (y s) (hyD s hs.1)) hτ.le])
    have hz_cont : ContinuousOn z (Icc 0 t) :=
      (hy_cont.mono Icc_subset_Ici_self).sub continuousOn_const
    refine norm_le_of_exp_mul_weighted_le hn hM z (by
      simpa [Φ] using image_le_of_deriv_right_le_deriv_boundary
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          (hz_cont.inner
            ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.comp_continuousOn hz_cont)))
        (fun s hs ↦ (hΦ_d s hs).1) (B := fun _ ↦ Φ 0) (B' := fun _ ↦ 0) le_rfl
        continuousOn_const (fun _ _ ↦ (hasDerivAt_const _ (Φ 0)).hasDerivWithinAt)
        (fun s hs ↦ (hΦ_d s hs).2) (right_mem_Icc.mpr ht))
  · obtain rfl := Nat.eq_zero_of_not_pos hn
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun y _ _ _ t _ ↦ ?_⟩
    rw [show y t - x₀ = 0 from Subsingleton.elim _ _, norm_zero]; positivity

end Remark3

end

end Papers.arxiv_2603_20935
