module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jizu Huang, Yue Qian, and Tao Zhou,
"PI-DOSnet: A Physics-Informed Deep Operator-Splitting Network for Evolution Partial Differential
Equations", arXiv:2606.22514 (arXiv:2606.22514v1), https://arxiv.org/abs/2606.22514.
Original paper copyright (c) 2026 Jizu Huang, Yue Qian, and Tao Zhou, retained under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import TauCeti.Analysis.Semigroups.Identity

import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Physics-Informed Loss Functionals and Iterative Long-Time Inference in PI-DOSnet

This module formalizes the spatio-temporal PDE residual, physics-informed collocation loss
functionals, iterative multi-horizon long-time rollout, and quantitative inference residual MSE
criterion of Physics-Informed Deep Operator-Splitting Networks (PI-DOSnet) from Sections 2.3 and
3.1–3.2 of Jizu Huang, Yue Qian, and Tao Zhou, *"PI-DOSnet: A Physics-Informed Deep
Operator-Splitting Network for Evolution Partial Differential Equations"* (`arXiv:2606.22514v1`).

## Main declarations

- **Spatio-temporal PINN residual and collocation losses (Section 2.3)**:
  `timeDerivOp`, `pidosnetResidual`, `pidosnetResidual_eq_zero_iff`, `spatioTemporalOp`,
  `spatioTemporalTrace`, `pidosnetResidual_eq_physicsResidual`, `spatioTemporal_physicsLoss_eq`,
  `spatioTemporal_boundaryLoss_eq`, `spatioTemporal_pinnDataLoss_eq_pinnLoss_of_initial`.
- **PI-DOSnet physics-informed loss functionals (Section 3.1)**:
  `pidosnetResidualLoss`, `pidosnetBoundaryLoss`, `pidosnetLoss`,
  `pidosnetLoss_eq_mean_pinnLoss`, `pidosnetLoss_nonneg`, `pidosnetLoss_eq_zero_iff`.
- **Iterative long-time rollout and inference residual criterion (Section 3.2)**:
  `pidosnetStepRollout`, `pidosnetLongTimePredict`, `pidosnetLongTimePredict_mul_succ`,
  `pidosnetLongTimePredict_mul_self_of_zero`, `pidosnetStepRollout_semigroup`,
  `pidosnetLongTimePredict_semigroup`, `pidosnetLongTimePredict_stronglyContinuousSemigroup`,
  `inferenceResidualMSE`, `IsValidInferenceAt`, `inferenceResidualMSE_nonneg`,
  `inferenceResidualMSE_eq_zero_iff`, `isValidInferenceAt_horizon`,
  `isValidInferenceAt_of_exact`.

## Source correspondence

From `pidosnet.tex` (`arXiv:2606.22514v1`):

- Section 2.3 (PINN PDE / initial / boundary collocation losses):
  `timeDerivOp`, `pidosnetResidual`, `spatioTemporalOp`, `spatioTemporalTrace`, and compatibility
  with `NumericalAnalysis.NeuralNetwork.physicsResidual`, `physicsLoss`, `boundaryLoss`,
  `pinnLoss`, and `pinnDataLoss`.
- Section 3.1: `pidosnetResidualLoss`, `pidosnetBoundaryLoss`,
  `pidosnetLoss`.
- Section 3.2: `pidosnetStepRollout`, `pidosnetLongTimePredict`,
  `inferenceResidualMSE`, `IsValidInferenceAt`.

## Formalization Notes

None for the loss and long-time inference definitions in this module; see
`README.md#formalization-notes` for statement discrepancies in Sections 3.3 and 3.4.
-/

@[expose] public section

namespace Papers.arxiv_2606_22514

open NumericalAnalysis

/-! ### Section 2.3: Spatio-Temporal PINN Residual and Collocation Losses -/

section SpatioTemporalPINN

section SpatioTemporalTrace

/-- Uncurried spatio-temporal boundary operator lifting an autonomous spatial boundary operator
`B : (Ω → Y) → Ω → Z` to `(ℝ × Ω) → Y`. -/
def spatioTemporalTrace {Ω Y Z : Type*} (B : (Ω → Y) → Ω → Z) (v : ℝ × Ω → Y) (p : ℝ × Ω) : Z :=
  B (Function.curry v p.1) p.2

/-- Definitional unfolding of `spatioTemporalTrace`. -/
lemma spatioTemporalTrace_def {Ω Y Z : Type*} (B : (Ω → Y) → Ω → Z)
    (v : ℝ × Ω → Y) (p : ℝ × Ω) :
    spatioTemporalTrace B v p = B (Function.curry v p.1) p.2 := rfl

@[simp, grind =]
lemma spatioTemporalTrace_apply {Ω Y Z : Type*} (B : (Ω → Y) → Ω → Z)
    (v : ℝ × Ω → Y) (p : ℝ × Ω) :
    spatioTemporalTrace B v p = B (fun x ↦ v (p.1, x)) p.2 := rfl

/-- Exact compatibility between spatio-temporal `NeuralNetwork.boundaryLoss` and the mean squared
autonomous boundary trace `B (u t) x` over boundary collocation points `ptsB`. -/
theorem spatioTemporal_boundaryLoss_eq {Ω Y Z ι : Type*} [NormedAddCommGroup Z] [Fintype ι]
    (B : (Ω → Y) → Ω → Z) (ptsB : ι → ℝ × Ω) (u : ℝ → Ω → Y) :
    NeuralNetwork.boundaryLoss (spatioTemporalTrace B) 0 ptsB (Function.uncurry u) =
      (∑ i : ι, ‖B (u (ptsB i).1) (ptsB i).2‖ ^ 2) / (Fintype.card ι : ℝ) := by
  rw [NeuralNetwork.boundaryLoss_def]
  simp

end SpatioTemporalTrace

section SpatioTemporalResidual

variable {Ω Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Pointwise partial time-derivative operator `(∂_t u)(t, x) = deriv (fun s ↦ u s x) t` for a
spatio-temporal field `u : ℝ → Ω → Y`. When `s ↦ u s x` is not differentiable at `t`, Mathlib's
`deriv` defaults to `0`; use `timeDerivOp_eq_of_hasDerivAt` under `HasDerivAt`. -/
noncomputable def timeDerivOp (u : ℝ → Ω → Y) (t : ℝ) (x : Ω) : Y :=
  deriv (fun s ↦ u s x) t

/-- Definitional unfolding of `timeDerivOp`. -/
lemma timeDerivOp_def (u : ℝ → Ω → Y) (t : ℝ) (x : Ω) :
    timeDerivOp u t x = deriv (fun s ↦ u s x) t := rfl

@[simp, grind =]
lemma timeDerivOp_apply (u : ℝ → Ω → Y) (t : ℝ) (x : Ω) :
    timeDerivOp u t x = deriv (fun s ↦ u s x) t := rfl

/-- Evaluation of `timeDerivOp` from a genuine `HasDerivAt` certificate. -/
theorem timeDerivOp_eq_of_hasDerivAt {u : ℝ → Ω → Y} {t : ℝ} {x : Ω} {u' : Y}
    (hu : HasDerivAt (fun s ↦ u s x) u' t) :
    timeDerivOp u t x = u' :=
  hu.deriv

/-- Pointwise evolution PDE residual `u_t(t, x) - F(u(t))(x)` for an autonomous spatial operator
`F : (Ω → Y) → Ω → Y`. -/
noncomputable def pidosnetResidual (F : (Ω → Y) → Ω → Y) (u : ℝ → Ω → Y) (t : ℝ) (x : Ω) : Y :=
  deriv (fun s ↦ u s x) t - F (u t) x

/-- Definitional unfolding of `pidosnetResidual`. -/
lemma pidosnetResidual_def (F : (Ω → Y) → Ω → Y) (u : ℝ → Ω → Y) (t : ℝ) (x : Ω) :
    pidosnetResidual F u t x = deriv (fun s ↦ u s x) t - F (u t) x := rfl

/-- Representation of `pidosnetResidual` in terms of `timeDerivOp`. -/
lemma pidosnetResidual_eq_timeDerivOp_sub (F : (Ω → Y) → Ω → Y) (u : ℝ → Ω → Y)
    (t : ℝ) (x : Ω) :
    pidosnetResidual F u t x = timeDerivOp u t x - F (u t) x := rfl

/-- Evaluation of `pidosnetResidual` from a genuine `HasDerivAt` certificate in time. -/
theorem pidosnetResidual_eq_of_hasDerivAt (F : (Ω → Y) → Ω → Y) {u : ℝ → Ω → Y}
    {t : ℝ} {x : Ω} {u' : Y} (hu : HasDerivAt (fun s ↦ u s x) u' t) :
    pidosnetResidual F u t x = u' - F (u t) x := by
  rw [pidosnetResidual_def, hu.deriv]

/-- Pointwise vanishing of `pidosnetResidual` is equivalent to `timeDerivOp u t x = F (u t) x`. -/
@[simp, grind =]
theorem pidosnetResidual_eq_zero_iff (F : (Ω → Y) → Ω → Y) (u : ℝ → Ω → Y) (t : ℝ) (x : Ω) :
    pidosnetResidual F u t x = 0 ↔ timeDerivOp u t x = F (u t) x :=
  sub_eq_zero

/-- Uncurried spatio-temporal differential operator `(∂_t - F)` on `(ℝ × Ω) → Y`, bridging curried
evolution fields `u : ℝ → Ω → Y` with `NeuralNetwork.physicsResidual`. -/
noncomputable def spatioTemporalOp (F : (Ω → Y) → Ω → Y) (v : ℝ × Ω → Y) (p : ℝ × Ω) : Y :=
  timeDerivOp (Function.curry v) p.1 p.2 - F (Function.curry v p.1) p.2

/-- Definitional unfolding of `spatioTemporalOp`. -/
lemma spatioTemporalOp_def (F : (Ω → Y) → Ω → Y) (v : ℝ × Ω → Y) (p : ℝ × Ω) :
    spatioTemporalOp F v p =
      timeDerivOp (Function.curry v) p.1 p.2 - F (Function.curry v p.1) p.2 := rfl

@[simp, grind =]
lemma spatioTemporalOp_apply (F : (Ω → Y) → Ω → Y) (v : ℝ × Ω → Y) (p : ℝ × Ω) :
    spatioTemporalOp F v p =
      deriv (fun s ↦ v (s, p.2)) p.1 - F (fun x ↦ v (p.1, x)) p.2 := rfl

/-- Exact compatibility between `pidosnetResidual` and `NeuralNetwork.physicsResidual` with
homogeneous right-hand side `0` on `ℝ × Ω`. -/
theorem pidosnetResidual_eq_physicsResidual (F : (Ω → Y) → Ω → Y) (u : ℝ → Ω → Y)
    (t : ℝ) (x : Ω) :
    pidosnetResidual F u t x =
      NeuralNetwork.physicsResidual (spatioTemporalOp F) 0 (Function.uncurry u) (t, x) := by
  simp [pidosnetResidual_def]

/-- Exact compatibility between spatio-temporal collocation `NeuralNetwork.physicsLoss` and the
mean squared `pidosnetResidual` over collocation points `ptsR`. -/
theorem spatioTemporal_physicsLoss_eq {ι : Type*} [Fintype ι] (F : (Ω → Y) → Ω → Y)
    (ptsR : ι → ℝ × Ω) (u : ℝ → Ω → Y) :
    NeuralNetwork.physicsLoss (spatioTemporalOp F) 0 ptsR (Function.uncurry u) =
      (∑ i : ι, ‖pidosnetResidual F u (ptsR i).1 (ptsR i).2‖ ^ 2) / (Fintype.card ι : ℝ) := by
  rw [NeuralNetwork.physicsLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pidosnetResidual_eq_physicsResidual]

/-- When a spatio-temporal ansatz satisfies the initial condition `u 0 = u₀` identically (as in
PI-DOSnet), the full three-term PINN loss (`lamR * L_r + lamBC * L_bc + lamIC * L_ic`, modeled via
`NeuralNetwork.pinnDataLoss` at `t = 0`) reduces identically to the two-term data-free
`NeuralNetwork.pinnLoss`. -/
theorem spatioTemporal_pinnDataLoss_eq_pinnLoss_of_initial
    {Z ι_r ι_b ι_ic : Type*} [NormedAddCommGroup Z] [Fintype ι_r] [Fintype ι_b] [Fintype ι_ic]
    (lamR lamBC lamIC : ℝ) (F : (Ω → Y) → Ω → Y) (B : (Ω → Y) → Ω → Z)
    (ptsR : ι_r → ℝ × Ω) (ptsB : ι_b → ℝ × Ω) (ptsIC : ι_ic → Ω)
    {u : ℝ → Ω → Y} {u₀ : Ω → Y} (h_init : u 0 = u₀) :
    NeuralNetwork.pinnDataLoss lamR lamBC lamIC (spatioTemporalOp F) 0 (spatioTemporalTrace B) 0
      ptsR ptsB (fun i ↦ ((0 : ℝ), ptsIC i)) (fun i ↦ u₀ (ptsIC i)) (Function.uncurry u) =
      NeuralNetwork.pinnLoss lamR lamBC (spatioTemporalOp F) 0 (spatioTemporalTrace B) 0
        ptsR ptsB (Function.uncurry u) := by
  rw [NeuralNetwork.pinnDataLoss_def,
    NeuralNetwork.dataLoss_eq_zero_of_exact _ _ fun i ↦ by simp [h_init],
    mul_zero, add_zero]

end SpatioTemporalResidual

end SpatioTemporalPINN

/-! ### Section 3.1: PI-DOSnet Physics-Informed Loss Functionals -/

section PIDOSnetLoss

section ResidualLoss

variable {X Ω Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- PI-DOSnet interior PDE residual loss `(∑ n, ∑ j, ‖pidosnetResidual F (Φ (u₀ n)) ...‖ ^ 2) /
(Nu * Nr)` over `Nu` training initial functions and `Nr` spatio-temporal collocation points per
initial function. On empty index sets (`Nu = 0` or `Nr = 0`), division totalizes to `0`. -/
noncomputable def pidosnetResidualLoss {Nu Nr : ℕ}
    (F : (Ω → Y) → Ω → Y) (Φ : X → ℝ → Ω → Y) (u₀ : Fin Nu → X)
    (tr : Fin Nu → Fin Nr → ℝ) (xr : Fin Nu → Fin Nr → Ω) : ℝ :=
  (∑ n : Fin Nu, ∑ j : Fin Nr, ‖pidosnetResidual F (Φ (u₀ n)) (tr n j) (xr n j)‖ ^ 2) /
    ((Nu : ℝ) * (Nr : ℝ))

/-- Definitional unfolding of `pidosnetResidualLoss`. -/
lemma pidosnetResidualLoss_def {Nu Nr : ℕ}
    (F : (Ω → Y) → Ω → Y) (Φ : X → ℝ → Ω → Y) (u₀ : Fin Nu → X)
    (tr : Fin Nu → Fin Nr → ℝ) (xr : Fin Nu → Fin Nr → Ω) :
    pidosnetResidualLoss F Φ u₀ tr xr =
      (∑ n : Fin Nu, ∑ j : Fin Nr, ‖pidosnetResidual F (Φ (u₀ n)) (tr n j) (xr n j)‖ ^ 2) /
        ((Nu : ℝ) * (Nr : ℝ)) := rfl

/-- `pidosnetResidualLoss` equals the sample average of `NeuralNetwork.physicsLoss` across the `Nu`
training trajectories. -/
theorem pidosnetResidualLoss_eq_mean_physicsLoss {Nu Nr : ℕ}
    (F : (Ω → Y) → Ω → Y) (Φ : X → ℝ → Ω → Y) (u₀ : Fin Nu → X)
    (tr : Fin Nu → Fin Nr → ℝ) (xr : Fin Nu → Fin Nr → Ω) :
    pidosnetResidualLoss F Φ u₀ tr xr =
      (∑ n : Fin Nu, NeuralNetwork.physicsLoss (spatioTemporalOp F) 0
        (fun j : Fin Nr ↦ (tr n j, xr n j)) (Function.uncurry (Φ (u₀ n)))) / (Nu : ℝ) := by
  simp_rw [spatioTemporal_physicsLoss_eq, Fintype.card_fin]
  rw [pidosnetResidualLoss_def, ← Finset.sum_div, div_div, mul_comm (Nr : ℝ) (Nu : ℝ)]

/-- `pidosnetResidualLoss` is always nonnegative. -/
theorem pidosnetResidualLoss_nonneg {Nu Nr : ℕ}
    (F : (Ω → Y) → Ω → Y) (Φ : X → ℝ → Ω → Y) (u₀ : Fin Nu → X)
    (tr : Fin Nu → Fin Nr → ℝ) (xr : Fin Nu → Fin Nr → Ω) :
    0 ≤ pidosnetResidualLoss F Φ u₀ tr xr :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg (Nat.cast_nonneg Nu) (Nat.cast_nonneg Nr))

/-- For `[NeZero Nu]` and `[NeZero Nr]`, `pidosnetResidualLoss` vanishes if and only if all sampled
PDE residuals vanish. -/
theorem pidosnetResidualLoss_eq_zero_iff {Nu Nr : ℕ} [NeZero Nu] [NeZero Nr]
    (F : (Ω → Y) → Ω → Y) (Φ : X → ℝ → Ω → Y) (u₀ : Fin Nu → X)
    (tr : Fin Nu → Fin Nr → ℝ) (xr : Fin Nu → Fin Nr → Ω) :
    pidosnetResidualLoss F Φ u₀ tr xr = 0 ↔
      ∀ (n : Fin Nu) (j : Fin Nr), pidosnetResidual F (Φ (u₀ n)) (tr n j) (xr n j) = 0 := by
  have hNu : (Nu : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Nu)
  have hNr : (Nr : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Nr)
  rw [pidosnetResidualLoss_def, div_eq_zero_iff, or_iff_left (mul_ne_zero hNu hNr),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _, sq_eq_zero_iff, norm_eq_zero]

end ResidualLoss

section BoundaryLoss

variable {X Ω Y Z : Type*} [NormedAddCommGroup Z]

/-- PI-DOSnet boundary collocation loss `(∑ n, ∑ j, ‖B (Φ (u₀ n) (tb n j)) (xb n j)‖ ^ 2) /
(Nu * Nb)` over `Nu` training initial functions and `Nb` boundary collocation points per initial
function. On empty index sets (`Nu = 0` or `Nb = 0`), division totalizes to `0`. -/
noncomputable def pidosnetBoundaryLoss {Nu Nb : ℕ}
    (B : (Ω → Y) → Ω → Z) (Φ : X → ℝ → Ω → Y) (u₀ : Fin Nu → X)
    (tb : Fin Nu → Fin Nb → ℝ) (xb : Fin Nu → Fin Nb → Ω) : ℝ :=
  (∑ n : Fin Nu, ∑ j : Fin Nb, ‖B (Φ (u₀ n) (tb n j)) (xb n j)‖ ^ 2) /
    ((Nu : ℝ) * (Nb : ℝ))

/-- Definitional unfolding of `pidosnetBoundaryLoss`. -/
lemma pidosnetBoundaryLoss_def {Nu Nb : ℕ}
    (B : (Ω → Y) → Ω → Z) (Φ : X → ℝ → Ω → Y) (u₀ : Fin Nu → X)
    (tb : Fin Nu → Fin Nb → ℝ) (xb : Fin Nu → Fin Nb → Ω) :
    pidosnetBoundaryLoss B Φ u₀ tb xb =
      (∑ n : Fin Nu, ∑ j : Fin Nb, ‖B (Φ (u₀ n) (tb n j)) (xb n j)‖ ^ 2) /
        ((Nu : ℝ) * (Nb : ℝ)) := rfl

/-- `pidosnetBoundaryLoss` equals the sample average of `NeuralNetwork.boundaryLoss` across the
`Nu` training trajectories. -/
theorem pidosnetBoundaryLoss_eq_mean_boundaryLoss {Nu Nb : ℕ}
    (B : (Ω → Y) → Ω → Z) (Φ : X → ℝ → Ω → Y) (u₀ : Fin Nu → X)
    (tb : Fin Nu → Fin Nb → ℝ) (xb : Fin Nu → Fin Nb → Ω) :
    pidosnetBoundaryLoss B Φ u₀ tb xb =
      (∑ n : Fin Nu, NeuralNetwork.boundaryLoss (spatioTemporalTrace B) 0
        (fun j : Fin Nb ↦ (tb n j, xb n j)) (Function.uncurry (Φ (u₀ n)))) / (Nu : ℝ) := by
  simp_rw [spatioTemporal_boundaryLoss_eq, Fintype.card_fin]
  rw [pidosnetBoundaryLoss_def, ← Finset.sum_div, div_div, mul_comm (Nb : ℝ) (Nu : ℝ)]

/-- `pidosnetBoundaryLoss` is always nonnegative. -/
theorem pidosnetBoundaryLoss_nonneg {Nu Nb : ℕ}
    (B : (Ω → Y) → Ω → Z) (Φ : X → ℝ → Ω → Y) (u₀ : Fin Nu → X)
    (tb : Fin Nu → Fin Nb → ℝ) (xb : Fin Nu → Fin Nb → Ω) :
    0 ≤ pidosnetBoundaryLoss B Φ u₀ tb xb :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg (Nat.cast_nonneg Nu) (Nat.cast_nonneg Nb))

/-- For `[NeZero Nu]` and `[NeZero Nb]`, `pidosnetBoundaryLoss` vanishes if and only if all sampled
boundary residuals vanish. -/
theorem pidosnetBoundaryLoss_eq_zero_iff {Nu Nb : ℕ} [NeZero Nu] [NeZero Nb]
    (B : (Ω → Y) → Ω → Z) (Φ : X → ℝ → Ω → Y) (u₀ : Fin Nu → X)
    (tb : Fin Nu → Fin Nb → ℝ) (xb : Fin Nu → Fin Nb → Ω) :
    pidosnetBoundaryLoss B Φ u₀ tb xb = 0 ↔
      ∀ (n : Fin Nu) (j : Fin Nb), B (Φ (u₀ n) (tb n j)) (xb n j) = 0 := by
  have hNu : (Nu : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Nu)
  have hNb : (Nb : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Nb)
  rw [pidosnetBoundaryLoss_def, div_eq_zero_iff, or_iff_left (mul_ne_zero hNu hNb),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _, sq_eq_zero_iff, norm_eq_zero]

end BoundaryLoss

section TotalLoss

variable {X Ω Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]

/-- Weighted total physics-informed PI-DOSnet loss `lamR * L_r + lamB * L_b`. -/
noncomputable def pidosnetLoss {Nu Nr Nb : ℕ}
    (lamR lamB : ℝ) (F : (Ω → Y) → Ω → Y) (B : (Ω → Y) → Ω → Z)
    (Φ : X → ℝ → Ω → Y) (u₀ : Fin Nu → X)
    (tr : Fin Nu → Fin Nr → ℝ) (xr : Fin Nu → Fin Nr → Ω)
    (tb : Fin Nu → Fin Nb → ℝ) (xb : Fin Nu → Fin Nb → Ω) : ℝ :=
  lamR * pidosnetResidualLoss F Φ u₀ tr xr + lamB * pidosnetBoundaryLoss B Φ u₀ tb xb

/-- Definitional unfolding of `pidosnetLoss`. -/
lemma pidosnetLoss_def {Nu Nr Nb : ℕ}
    (lamR lamB : ℝ) (F : (Ω → Y) → Ω → Y) (B : (Ω → Y) → Ω → Z)
    (Φ : X → ℝ → Ω → Y) (u₀ : Fin Nu → X)
    (tr : Fin Nu → Fin Nr → ℝ) (xr : Fin Nu → Fin Nr → Ω)
    (tb : Fin Nu → Fin Nb → ℝ) (xb : Fin Nu → Fin Nb → Ω) :
    pidosnetLoss lamR lamB F B Φ u₀ tr xr tb xb =
      lamR * pidosnetResidualLoss F Φ u₀ tr xr + lamB * pidosnetBoundaryLoss B Φ u₀ tb xb := rfl

/-- `pidosnetLoss` equals the sample average of `NeuralNetwork.pinnLoss` across the `Nu` training
initial conditions. -/
theorem pidosnetLoss_eq_mean_pinnLoss {Nu Nr Nb : ℕ}
    (lamR lamB : ℝ) (F : (Ω → Y) → Ω → Y) (B : (Ω → Y) → Ω → Z)
    (Φ : X → ℝ → Ω → Y) (u₀ : Fin Nu → X)
    (tr : Fin Nu → Fin Nr → ℝ) (xr : Fin Nu → Fin Nr → Ω)
    (tb : Fin Nu → Fin Nb → ℝ) (xb : Fin Nu → Fin Nb → Ω) :
    pidosnetLoss lamR lamB F B Φ u₀ tr xr tb xb =
      (∑ n : Fin Nu,
        NeuralNetwork.pinnLoss lamR lamB (spatioTemporalOp F) 0 (spatioTemporalTrace B) 0
          (fun j : Fin Nr ↦ (tr n j, xr n j)) (fun j : Fin Nb ↦ (tb n j, xb n j))
          (Function.uncurry (Φ (u₀ n)))) / (Nu : ℝ) := by
  rw [pidosnetLoss_def, pidosnetResidualLoss_eq_mean_physicsLoss,
    pidosnetBoundaryLoss_eq_mean_boundaryLoss]
  simp_rw [NeuralNetwork.pinnLoss_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- `pidosnetLoss` is nonnegative whenever `0 ≤ lamR` and `0 ≤ lamB`. -/
theorem pidosnetLoss_nonneg {Nu Nr Nb : ℕ} {lamR lamB : ℝ} (hlamR : 0 ≤ lamR) (hlamB : 0 ≤ lamB)
    (F : (Ω → Y) → Ω → Y) (B : (Ω → Y) → Ω → Z) (Φ : X → ℝ → Ω → Y) (u₀ : Fin Nu → X)
    (tr : Fin Nu → Fin Nr → ℝ) (xr : Fin Nu → Fin Nr → Ω)
    (tb : Fin Nu → Fin Nb → ℝ) (xb : Fin Nu → Fin Nb → Ω) :
    0 ≤ pidosnetLoss lamR lamB F B Φ u₀ tr xr tb xb :=
  add_nonneg (mul_nonneg hlamR (pidosnetResidualLoss_nonneg F Φ u₀ tr xr))
    (mul_nonneg hlamB (pidosnetBoundaryLoss_nonneg B Φ u₀ tb xb))

/-- With `[NeZero Nu]`, `[NeZero Nr]`, `[NeZero Nb]` and positive weights `0 < lamR`, `0 < lamB`,
`pidosnetLoss` vanishes if and only if all sampled interior PDE residuals and boundary residuals
vanish across every training initial condition. -/
theorem pidosnetLoss_eq_zero_iff {Nu Nr Nb : ℕ} [NeZero Nu] [NeZero Nr] [NeZero Nb]
    {lamR lamB : ℝ} (hlamR : 0 < lamR) (hlamB : 0 < lamB)
    (F : (Ω → Y) → Ω → Y) (B : (Ω → Y) → Ω → Z) (Φ : X → ℝ → Ω → Y) (u₀ : Fin Nu → X)
    (tr : Fin Nu → Fin Nr → ℝ) (xr : Fin Nu → Fin Nr → Ω)
    (tb : Fin Nu → Fin Nb → ℝ) (xb : Fin Nu → Fin Nb → Ω) :
    pidosnetLoss lamR lamB F B Φ u₀ tr xr tb xb = 0 ↔
      (∀ (n : Fin Nu) (j : Fin Nr), pidosnetResidual F (Φ (u₀ n)) (tr n j) (xr n j) = 0) ∧
      (∀ (n : Fin Nu) (j : Fin Nb), B (Φ (u₀ n) (tb n j)) (xb n j) = 0) := by
  rw [pidosnetLoss_def,
    add_eq_zero_iff_of_nonneg (mul_nonneg hlamR.le (pidosnetResidualLoss_nonneg F Φ u₀ tr xr))
      (mul_nonneg hlamB.le (pidosnetBoundaryLoss_nonneg B Φ u₀ tb xb)),
    mul_eq_zero, mul_eq_zero, or_iff_right hlamR.ne', or_iff_right hlamB.ne',
    pidosnetResidualLoss_eq_zero_iff, pidosnetBoundaryLoss_eq_zero_iff]

end TotalLoss

end PIDOSnetLoss

/-! ### Section 3.2: Iterative Long-Time Rollout and Inference Residual Criterion -/

section LongTimeInference

/-- Iterative `s`-horizon rollout `(fun v ↦ Φ v T)^[s] u₀` advancing `u₀` across `s` consecutive
training horizons of length `T`. -/
def pidosnetStepRollout {X : Type*} (Φ : X → ℝ → X) (T : ℝ) (s : ℕ) (u₀ : X) : X :=
  (fun v ↦ Φ v T)^[s] u₀

/-- Definitional unfolding of `pidosnetStepRollout`. -/
lemma pidosnetStepRollout_def {X : Type*} (Φ : X → ℝ → X) (T : ℝ) (s : ℕ) (u₀ : X) :
    pidosnetStepRollout Φ T s u₀ = (fun v ↦ Φ v T)^[s] u₀ := rfl

@[simp, grind =]
lemma pidosnetStepRollout_zero {X : Type*} (Φ : X → ℝ → X) (T : ℝ) (u₀ : X) :
    pidosnetStepRollout Φ T 0 u₀ = u₀ := rfl

@[simp, grind =]
theorem pidosnetStepRollout_succ {X : Type*} (Φ : X → ℝ → X) (T : ℝ) (s : ℕ) (u₀ : X) :
    pidosnetStepRollout Φ T (s + 1) u₀ = Φ (pidosnetStepRollout Φ T s u₀) T :=
  Function.iterate_succ_apply' (fun v ↦ Φ v T) s u₀

/-- Addition law for `pidosnetStepRollout` across `s₁ + s₂` full horizons. -/
theorem pidosnetStepRollout_add {X : Type*} (Φ : X → ℝ → X) (T : ℝ) (s₁ s₂ : ℕ) (u₀ : X) :
    pidosnetStepRollout Φ T (s₁ + s₂) u₀ =
      pidosnetStepRollout Φ T s₂ (pidosnetStepRollout Φ T s₁ u₀) := by
  rw [pidosnetStepRollout_def, Nat.add_comm, Function.iterate_add_apply]
  rfl

/-- Iterative long-time PI-DOSnet prediction at `tStar ∈ (m * T, (m + 1) * T]`, combining `m` full
horizon steps of length `T` with a final fractional evaluation at `tStar - m * T`. -/
def pidosnetLongTimePredict {X : Type*} (Φ : X → ℝ → X) (T : ℝ) (m : ℕ)
    (u₀ : X) (tStar : ℝ) : X :=
  Φ (pidosnetStepRollout Φ T m u₀) (tStar - (m : ℝ) * T)

/-- Definitional unfolding of `pidosnetLongTimePredict`. -/
lemma pidosnetLongTimePredict_def {X : Type*} (Φ : X → ℝ → X) (T : ℝ) (m : ℕ)
    (u₀ : X) (tStar : ℝ) :
    pidosnetLongTimePredict Φ T m u₀ tStar =
      Φ (pidosnetStepRollout Φ T m u₀) (tStar - (m : ℝ) * T) := rfl

/-- Horizon-multiple compatibility: at `tStar = (m + 1) * T`, `pidosnetLongTimePredict` coincides
with the `(m + 1)`-step rollout `pidosnetStepRollout Φ T (m + 1) u₀`. -/
@[simp, grind =]
theorem pidosnetLongTimePredict_mul_succ {X : Type*} (Φ : X → ℝ → X) (T : ℝ)
    (m : ℕ) (u₀ : X) :
    pidosnetLongTimePredict Φ T m u₀ (((m : ℝ) + 1) * T) =
      pidosnetStepRollout Φ T (m + 1) u₀ := by
  rw [pidosnetLongTimePredict_def, pidosnetStepRollout_succ]
  congr 1
  ring

/-- Left-endpoint compatibility: if `Φ` satisfies the exact initial condition `∀ v, Φ v 0 = v`,
then `pidosnetLongTimePredict Φ T m u₀ (m * T) = pidosnetStepRollout Φ T m u₀`. -/
theorem pidosnetLongTimePredict_mul_self_of_zero {X : Type*} {Φ : X → ℝ → X}
    (hΦ₀ : ∀ v, Φ v 0 = v) (T : ℝ) (m : ℕ) (u₀ : X) :
    pidosnetLongTimePredict Φ T m u₀ ((m : ℝ) * T) = pidosnetStepRollout Φ T m u₀ := by
  rw [pidosnetLongTimePredict_def, sub_self, hΦ₀]

/-- Exact semigroup reproduction of `pidosnetStepRollout`: if `S : ℝ → X → X` is an evolution
semigroup on `[0, ∞)`, then `s` rollout steps of length `T ≥ 0` equal `S (s * T) u₀`. -/
theorem pidosnetStepRollout_semigroup {X : Type*} {S : ℝ → X → X}
    (hS₀ : ∀ u, S 0 u = u)
    (hS_add : ∀ t₁ ≥ 0, ∀ t₂ ≥ 0, ∀ u, S (t₁ + t₂) u = S t₂ (S t₁ u))
    {T : ℝ} (hT : 0 ≤ T) (s : ℕ) (u₀ : X) :
    pidosnetStepRollout (fun u t ↦ S t u) T s u₀ = S ((s : ℝ) * T) u₀ := by
  induction s with
  | zero =>
    simp [hS₀]
  | succ k ih =>
    rw [pidosnetStepRollout_succ, ih,
      ← hS_add ((k : ℝ) * T) (mul_nonneg (Nat.cast_nonneg k) hT) T hT u₀]
    congr 1
    push_cast
    ring

/-- Exact semigroup reproduction of `pidosnetLongTimePredict`: if `Φ u t = S t u` for an evolution
semigroup `S` on `[0, ∞)`, then for `0 ≤ T` and `(m : ℝ) * T ≤ tStar`, the iterative long-time
prediction equals `S tStar u₀` without splitting or horizon-concatenation error. -/
theorem pidosnetLongTimePredict_semigroup {X : Type*} {S : ℝ → X → X}
    (hS₀ : ∀ u, S 0 u = u)
    (hS_add : ∀ t₁ ≥ 0, ∀ t₂ ≥ 0, ∀ u, S (t₁ + t₂) u = S t₂ (S t₁ u))
    {T tStar : ℝ} (hT : 0 ≤ T) {m : ℕ} (hm : (m : ℝ) * T ≤ tStar) (u₀ : X) :
    pidosnetLongTimePredict (fun u t ↦ S t u) T m u₀ tStar = S tStar u₀ := by
  rw [pidosnetLongTimePredict_def, pidosnetStepRollout_semigroup hS₀ hS_add hT m u₀,
    ← hS_add ((m : ℝ) * T) (mul_nonneg (Nat.cast_nonneg m) hT)
      (tStar - (m : ℝ) * T) (sub_nonneg.mpr hm) u₀,
    add_sub_cancel]

/-- Specialization of `pidosnetLongTimePredict_semigroup` to any `C₀`-semigroup
`E : TauCeti.Semigroups.StronglyContinuousSemigroup X` on a real normed space `X`. -/
theorem pidosnetLongTimePredict_stronglyContinuousSemigroup {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T tStar : ℝ} (hT : 0 ≤ T) {m : ℕ} (hm : (m : ℝ) * T ≤ tStar) (u₀ : X) :
    pidosnetLongTimePredict (fun u t ↦ E.realOperator t u) T m u₀ tStar =
      E.realOperator tStar u₀ :=
  pidosnetLongTimePredict_semigroup
    (fun u ↦ E.realOperator_of_nonpos_apply le_rfl u)
    (fun t₁ ht₁ t₂ ht₂ u ↦ by
      rw [add_comm t₁ t₂, E.realOperator_add_apply t₂ t₁ ht₂ ht₁ u])
    hT hm u₀

end LongTimeInference

section InferenceCriterion

variable {Ω Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]

/-- Quantitative inference residual mean-square error `R_t` over `I₀` test/training trajectories
`uHat` and `Nx` spatial grid points `xGrid` at inference time `t`. On empty index sets (`I₀ = 0`
or `Nx = 0`), real division totalizes this metric to `0`. -/
noncomputable def inferenceResidualMSE {I₀ Nx : ℕ}
    (F : (Ω → Y) → Ω → Y) (B : (Ω → Y) → Ω → Z)
    (uHat : Fin I₀ → ℝ → Ω → Y) (xGrid : Fin Nx → Ω) (t : ℝ) : ℝ :=
  (∑ n : Fin I₀, ∑ j : Fin Nx,
    (‖pidosnetResidual F (uHat n) t (xGrid j)‖ ^ 2 +
      ‖B (uHat n t) (xGrid j)‖ ^ 2)) / ((I₀ : ℝ) * (Nx : ℝ))

/-- Definitional unfolding of `inferenceResidualMSE`. -/
lemma inferenceResidualMSE_def {I₀ Nx : ℕ}
    (F : (Ω → Y) → Ω → Y) (B : (Ω → Y) → Ω → Z)
    (uHat : Fin I₀ → ℝ → Ω → Y) (xGrid : Fin Nx → Ω) (t : ℝ) :
    inferenceResidualMSE F B uHat xGrid t =
      (∑ n : Fin I₀, ∑ j : Fin Nx,
        (‖pidosnetResidual F (uHat n) t (xGrid j)‖ ^ 2 +
          ‖B (uHat n t) (xGrid j)‖ ^ 2)) / ((I₀ : ℝ) * (Nx : ℝ)) := rfl

/-- `inferenceResidualMSE` is always nonnegative. -/
theorem inferenceResidualMSE_nonneg {I₀ Nx : ℕ}
    (F : (Ω → Y) → Ω → Y) (B : (Ω → Y) → Ω → Z)
    (uHat : Fin I₀ → ℝ → Ω → Y) (xGrid : Fin Nx → Ω) (t : ℝ) :
    0 ≤ inferenceResidualMSE F B uHat xGrid t :=
  div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      add_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (Nat.cast_nonneg I₀) (Nat.cast_nonneg Nx))

/-- For `[NeZero I₀]` and `[NeZero Nx]`, `inferenceResidualMSE` vanishes at time `t` if and only if
both the PDE residual and boundary residual vanish at every grid point `xGrid j` across all `I₀`
trajectories. -/
theorem inferenceResidualMSE_eq_zero_iff {I₀ Nx : ℕ} [NeZero I₀] [NeZero Nx]
    (F : (Ω → Y) → Ω → Y) (B : (Ω → Y) → Ω → Z)
    (uHat : Fin I₀ → ℝ → Ω → Y) (xGrid : Fin Nx → Ω) (t : ℝ) :
    inferenceResidualMSE F B uHat xGrid t = 0 ↔
      ∀ (n : Fin I₀) (j : Fin Nx),
        pidosnetResidual F (uHat n) t (xGrid j) = 0 ∧ B (uHat n t) (xGrid j) = 0 := by
  have hI : (I₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne I₀)
  have hNx : (Nx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Nx)
  rw [inferenceResidualMSE_def, div_eq_zero_iff, or_iff_left (mul_ne_zero hI hNx),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      add_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp only [Finset.mem_univ, forall_const,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)]
  refine forall₂_congr fun n j ↦ ?_
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff,
    norm_eq_zero, norm_eq_zero]

/-- Adaptive inference acceptance criterion `R_t ≤ ε * R_T` determining whether the predicted
trajectories at time `t` remain valid without augmenting the initial-function training set and
retraining. -/
def IsValidInferenceAt {I₀ Nx : ℕ}
    (F : (Ω → Y) → Ω → Y) (B : (Ω → Y) → Ω → Z)
    (uHat : Fin I₀ → ℝ → Ω → Y) (xGrid : Fin Nx → Ω) (T ε t : ℝ) : Prop :=
  inferenceResidualMSE F B uHat xGrid t ≤ ε * inferenceResidualMSE F B uHat xGrid T

/-- Definitional unfolding of `IsValidInferenceAt`. -/
lemma isValidInferenceAt_def {I₀ Nx : ℕ}
    (F : (Ω → Y) → Ω → Y) (B : (Ω → Y) → Ω → Z)
    (uHat : Fin I₀ → ℝ → Ω → Y) (xGrid : Fin Nx → Ω) (T ε t : ℝ) :
    IsValidInferenceAt F B uHat xGrid T ε t =
      (inferenceResidualMSE F B uHat xGrid t ≤ ε * inferenceResidualMSE F B uHat xGrid T) := rfl

@[simp, grind =]
lemma isValidInferenceAt_iff {I₀ Nx : ℕ}
    {F : (Ω → Y) → Ω → Y} {B : (Ω → Y) → Ω → Z}
    {uHat : Fin I₀ → ℝ → Ω → Y} {xGrid : Fin Nx → Ω} {T ε t : ℝ} :
    IsValidInferenceAt F B uHat xGrid T ε t ↔
      inferenceResidualMSE F B uHat xGrid t ≤ ε * inferenceResidualMSE F B uHat xGrid T :=
  Iff.rfl

/-- Automatic acceptance at the reference training horizon `T` for every tolerance `ε ≥ 1`. -/
theorem isValidInferenceAt_horizon {I₀ Nx : ℕ}
    (F : (Ω → Y) → Ω → Y) (B : (Ω → Y) → Ω → Z)
    (uHat : Fin I₀ → ℝ → Ω → Y) (xGrid : Fin Nx → Ω) (T : ℝ) {ε : ℝ} (hε : 1 ≤ ε) :
    IsValidInferenceAt F B uHat xGrid T ε T :=
  le_mul_of_one_le_left (inferenceResidualMSE_nonneg F B uHat xGrid T) hε

/-- Exact trajectories at time `t` automatically satisfy `IsValidInferenceAt` whenever `0 ≤ ε`. -/
theorem isValidInferenceAt_of_exact {I₀ Nx : ℕ}
    (F : (Ω → Y) → Ω → Y) (B : (Ω → Y) → Ω → Z)
    (uHat : Fin I₀ → ℝ → Ω → Y) (xGrid : Fin Nx → Ω) (T : ℝ) {ε t : ℝ} (hε : 0 ≤ ε)
    (hexact : ∀ (n : Fin I₀) (j : Fin Nx),
      pidosnetResidual F (uHat n) t (xGrid j) = 0 ∧ B (uHat n t) (xGrid j) = 0) :
    IsValidInferenceAt F B uHat xGrid T ε t := by
  rw [isValidInferenceAt_iff, inferenceResidualMSE_def]
  have hsum : (∑ n : Fin I₀, ∑ j : Fin Nx,
      (‖pidosnetResidual F (uHat n) t (xGrid j)‖ ^ 2 + ‖B (uHat n t) (xGrid j)‖ ^ 2)) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    simp [(hexact n j).1, (hexact n j).2]
  rw [hsum, zero_div]
  exact mul_nonneg hε (inferenceResidualMSE_nonneg F B uHat xGrid T)

end InferenceCriterion

end Papers.arxiv_2606_22514
end
