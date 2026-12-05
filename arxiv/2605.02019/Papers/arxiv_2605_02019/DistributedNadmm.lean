module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anja Hellander, Daniel Axehill,
   "Multi-Agent Motion Planning for Simultaneous Arrival using Time-Reversed Search and
   Distributed Optimal Control", arXiv:2605.02019, https://arxiv.org/abs/2605.02019. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02019.Problem
public import PaperLib.Optimization.ADMM.Basic
public import PaperLib.Optimization.Control.DirectTranscription
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distributed NADMM Formulation and Direct-Transcription Bridges

Formalizes the Nonlinear Alternating Direction Method of Multipliers (NADMM) formulation,
distributed consensus reformulation of simultaneous-arrival multi-agent motion planning (MAMP),
parallel consensus Algorithm 3, and zero-order-hold direct-transcription bridge to
finite-dimensional nonlinear programming from Hellander and Axehill (`arXiv:2605.02019`).

## Main declarations

- `nadmmAugLagrangian`, `nadmmAugLagrangian_coe_eq_admmAugLagrangian`,
  `isAdmmXMin_iff_nadmmAugLagrangian`, `isAdmmZMin_iff_nadmmAugLagrangian`: real NADMM augmented
  Lagrangian and exact bridge to `ADMM.admmAugLagrangian` and ADMM subproblem optimality.
- `nadmmDualHalf`, `nadmmDualNext`, `IsNadmmStep`, `IsNadmmFixedPoint`,
  `isNadmmFixedPoint_iff_blockMin_and_feasible`, `isNadmmFixedPoint_iff_isAdmmSaddlePoint`,
  `isNadmmFixedPoint_kkt_stationarity`: relaxed NADMM iteration, fixed-point / saddle-point
  equivalence for convex objectives, and Hilbert-space first-order KKT stationarity for smooth
  nonconvex objectives.
- `IsDistOptFeasible`, `distOptCost`, `distOpt_equiv_centralized_of_injective`,
  `distOpt_optimal_iff_simArrivalOptimal_of_injective`, `distOpt_not_equiv_when_weight_zero`:
  distributed trajectory/horizon consensus problem, exact equivalence with
  `MampProblem.IsSimArrivalFeasible` and `MampProblem.totalCost` under injective weights, and
  sharpness counterexamples when `W_t = 0` or `W_{ij} = 0`.
- `nadmmAgentAugLag`, `nadmmAgentAugLag_coe_eq_admmAugLagrangian`, `alg3Consensus`,
  `alg3DualHalfUpdate`, `alg3DualUpdate`, `alg3Broadcast`, `IsAlg3Step`, `IsAlg3FixedPoint`,
  `alg3Consensus_eq_avg_add_dual`, `alg3_dual_sum_formula`,
  `alg3_fixedPoint_iff_consensus_and_dual_balanced`, `alg3_fixedPoint_stationarity`:
  per-agent augmented Lagrangian, Algorithm 3 consensus averaging, dual-sum residual identity,
  fixed-point equivalence with primal consensus and balanced dual multipliers, and KKT
  stationarity.
- `IsMampDiscreteEulerFeasible`, `mampZOHNonlinearProgram`,
  `mamp_zoh_direct_transcription_bridge`: zero-order-hold piecewise-linear Euler direct
  transcription bridging `Dynamics.piecewiseLinearCurve`, `Dynamics.clampedPiecewiseConstFun`,
  `Dynamics.discreteRKSum`, and `Optimization.NonlinearProgram`.
- `twoAgentConsensusOpt_alg3_fixedPoint_witness`, `twoAgentCorridor_zoh_transcription_witness`:
  non-degenerate two-agent planar witnesses in `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

Section IV.A (`improvement.tex`, lines 1–90):
- Problem `(9)`–`(10)` and relaxed NADMM iteration (`improvement.tex:11-38`):
  `nadmmAugLagrangian`, `nadmmAugLagrangian_coe_eq_admmAugLagrangian`, `nadmmDualHalf`,
  `nadmmDualNext`, `IsNadmmStep`, `IsNadmmFixedPoint`,
  `isNadmmFixedPoint_iff_isAdmmSaddlePoint`.
- Distributed consensus MAMP `\eqref{eq:dist-opt}` (`improvement.tex:48-61`):
  `IsDistOptFeasible`, `distOptCost`, `distOpt_equiv_centralized_of_injective`,
  `distOpt_not_equiv_when_weight_zero`, `mampZOHNonlinearProgram`,
  `mamp_zoh_direct_transcription_bridge`.
- Augmented Lagrangian `(11)` and Algorithm 3 (`improvement.tex:64-89`):
  `nadmmAgentAugLag`, `nadmmAgentAugLag_coe_eq_admmAugLagrangian`, `alg3Consensus`,
  `alg3DualHalfUpdate`, `alg3DualUpdate`, `alg3Broadcast`, `IsAlg3Step`, `IsAlg3FixedPoint`,
  `alg3_dual_sum_formula`, `alg3_fixedPoint_iff_consensus_and_dual_balanced`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_02019

open MeasureTheory Set
open scoped InnerProductSpace BigOperators Gradient

/-! ### 1. NADMM Augmented Lagrangian and Relaxed Iteration -/

section NadmmIteration

variable {H₁ H₂ H₃ : Type*}
variable [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
variable [SeminormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

/-- Real-valued NADMM augmented Lagrangian
`f w + g v + ⟪z, A w + B v - b⟫_ℝ + (β / 2) * ‖A w + B v - b‖ ^ 2`. -/
noncomputable def nadmmAugLagrangian (f : H₁ → ℝ) (g : H₂ → ℝ)
    (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (b : H₃) (β : ℝ)
    (w : H₁) (v : H₂) (z : H₃) : ℝ :=
  f w + g v + ⟪z, A w + B v - b⟫_ℝ + (β / 2) * ‖A w + B v - b‖ ^ 2

lemma nadmmAugLagrangian_def (f : H₁ → ℝ) (g : H₂ → ℝ)
    (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (b : H₃) (β : ℝ)
    (w : H₁) (v : H₂) (z : H₃) :
    nadmmAugLagrangian f g A B b β w v z =
      f w + g v + ⟪z, A w + B v - b⟫_ℝ + (β / 2) * ‖A w + B v - b‖ ^ 2 :=
  rfl

@[simp, grind =]
lemma nadmmAugLagrangian_apply (f : H₁ → ℝ) (g : H₂ → ℝ)
    (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (b : H₃) (β : ℝ)
    (w : H₁) (v : H₂) (z : H₃) :
    nadmmAugLagrangian f g A B b β w v z =
      f w + g v + ⟪z, A w + B v - b⟫_ℝ + (β / 2) * ‖A w + B v - b‖ ^ 2 :=
  rfl

/-- On any primally feasible pair `A w + B v = b`, `nadmmAugLagrangian` equals `f w + g v`. -/
theorem nadmmAugLagrangian_of_feasible (f : H₁ → ℝ) (g : H₂ → ℝ)
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {b : H₃} (β : ℝ) {w : H₁} {v : H₂}
    (hfeas : A w + B v = b) (z : H₃) :
    nadmmAugLagrangian f g A B b β w v z = f w + g v := by
  simp [hfeas]

/-- Exact coercion identity bridging `nadmmAugLagrangian` to `ADMM.admmAugLagrangian`. -/
theorem nadmmAugLagrangian_coe_eq_admmAugLagrangian (f : H₁ → ℝ) (g : H₂ → ℝ)
    (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (b : H₃) (β : ℝ) (w : H₁) (v : H₂) (z : H₃) :
    (nadmmAugLagrangian f g A B b β w v z : EReal) =
      ADMM.admmAugLagrangian (fun u ↦ (f u : EReal)) (fun u ↦ (g u : EReal))
        A B b β w v z := by
  rw [ADMM.admmAugLagrangian_eq, nadmmAugLagrangian_def, add_assoc (f w + g v), EReal.coe_add,
    EReal.coe_add]

/-- Equivalence between `ADMM.IsAdmmXMin` and minimizing `nadmmAugLagrangian` over `w`. -/
theorem isAdmmXMin_iff_nadmmAugLagrangian (f : H₁ → ℝ) (g : H₂ → ℝ)
    (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (b : H₃) (β : ℝ) (w : H₁) (v : H₂) (z : H₃) :
    ADMM.IsAdmmXMin f A B b β v z w ↔
      ∀ w', nadmmAugLagrangian f g A B b β w v z ≤ nadmmAugLagrangian f g A B b β w' v z := by
  rw [ADMM.isAdmmXMin_iff_augLagrangian (g := fun u ↦ (g u : EReal))
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
  refine forall_congr' fun w' ↦ ?_
  rw [← nadmmAugLagrangian_coe_eq_admmAugLagrangian,
    ← nadmmAugLagrangian_coe_eq_admmAugLagrangian, EReal.coe_le_coe_iff]

/-- Equivalence between `ADMM.IsAdmmZMin` and minimizing `nadmmAugLagrangian` over `v`. -/
theorem isAdmmZMin_iff_nadmmAugLagrangian (f : H₁ → ℝ) (g : H₂ → ℝ)
    (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (b : H₃) (β : ℝ) (w : H₁) (v : H₂) (z : H₃) :
    ADMM.IsAdmmZMin (fun u ↦ (g u : EReal)) A B b β w z v ↔
      ∀ v', nadmmAugLagrangian f g A B b β w v z ≤ nadmmAugLagrangian f g A B b β w v' z := by
  rw [ADMM.isAdmmZMin_iff_augLagrangian (f := fun u ↦ (f u : EReal))
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
  refine forall_congr' fun v' ↦ ?_
  rw [← nadmmAugLagrangian_coe_eq_admmAugLagrangian,
    ← nadmmAugLagrangian_coe_eq_admmAugLagrangian, EReal.coe_le_coe_iff]

/-- Relaxed half dual update `z^{+1/2} = z - β (1 - λ) (A w + B v - b)`. -/
noncomputable def nadmmDualHalf (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (b : H₃)
    (β lam : ℝ) (w : H₁) (v : H₂) (z : H₃) : H₃ :=
  z - (β * (1 - lam)) • (A w + B v - b)

lemma nadmmDualHalf_def (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (b : H₃)
    (β lam : ℝ) (w : H₁) (v : H₂) (z : H₃) :
    nadmmDualHalf A B b β lam w v z = z - (β * (1 - lam)) • (A w + B v - b) :=
  rfl

@[simp, grind =]
lemma nadmmDualHalf_apply (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (b : H₃)
    (β lam : ℝ) (w : H₁) (v : H₂) (z : H₃) :
    nadmmDualHalf A B b β lam w v z = z - (β * (1 - lam)) • (A w + B v - b) :=
  rfl

/-- Full NADMM dual update `z^+ = z^{+1/2} + β (A w + B v - b)`. -/
noncomputable def nadmmDualNext (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (b : H₃)
    (β : ℝ) (w : H₁) (v : H₂) (zHalf : H₃) : H₃ :=
  zHalf + β • (A w + B v - b)

lemma nadmmDualNext_def (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (b : H₃)
    (β : ℝ) (w : H₁) (v : H₂) (zHalf : H₃) :
    nadmmDualNext A B b β w v zHalf = zHalf + β • (A w + B v - b) :=
  rfl

@[simp, grind =]
lemma nadmmDualNext_apply (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (b : H₃)
    (β : ℝ) (w : H₁) (v : H₂) (zHalf : H₃) :
    nadmmDualNext A B b β w v zHalf = zHalf + β • (A w + B v - b) :=
  rfl

/-- Composition of the relaxed half and full dual updates simplifies to
`z + (β * lam) • (A w + B v - b)`. -/
theorem nadmmDualNext_comp_nadmmDualHalf (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (b : H₃)
    (β lam : ℝ) (w : H₁) (v : H₂) (z : H₃) :
    nadmmDualNext A B b β w v (nadmmDualHalf A B b β lam w v z) =
      z + (β * lam) • (A w + B v - b) := by
  rw [nadmmDualNext_def, nadmmDualHalf_def]
  module

/-- At `lam = 1`, the half dual update leaves `z` unchanged and the full dual update agrees with
`ADMM.admmDualUpdate`. -/
theorem nadmmDualNext_lam_one_eq_admmDualUpdate (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (b : H₃)
    (β : ℝ) (w : H₁) (v : H₂) (z : H₃) :
    nadmmDualHalf A B b β 1 w v z = z ∧
      nadmmDualNext A B b β w v (nadmmDualHalf A B b β 1 w v z) =
        ADMM.admmDualUpdate A B b β w v z := by
  refine ⟨by simp, ?_⟩
  rw [nadmmDualNext_comp_nadmmDualHalf, mul_one, ADMM.admmDualUpdate_def]

/-- One step `(w, v, z) ↦ (wNext, vNext, zNext)` of the relaxed NADMM iteration. -/
def IsNadmmStep (f : H₁ → ℝ) (g : H₂ → ℝ) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (b : H₃)
    (β lam : ℝ) (w : H₁) (v : H₂) (z : H₃) (wNext : H₁) (vNext : H₂) (zNext : H₃) : Prop :=
  let zHalf := nadmmDualHalf A B b β lam w v z
  (∀ w', nadmmAugLagrangian f g A B b β wNext v zHalf ≤
      nadmmAugLagrangian f g A B b β w' v zHalf) ∧
    zNext = nadmmDualNext A B b β w v zHalf ∧
    (∀ v', nadmmAugLagrangian f g A B b β w vNext zHalf ≤
      nadmmAugLagrangian f g A B b β w v' zHalf)

lemma isNadmmStep_def (f : H₁ → ℝ) (g : H₂ → ℝ) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (b : H₃)
    (β lam : ℝ) (w : H₁) (v : H₂) (z : H₃) (wNext : H₁) (vNext : H₂) (zNext : H₃) :
    IsNadmmStep f g A B b β lam w v z wNext vNext zNext =
      (let zHalf := nadmmDualHalf A B b β lam w v z
      (∀ w', nadmmAugLagrangian f g A B b β wNext v zHalf ≤
          nadmmAugLagrangian f g A B b β w' v zHalf) ∧
        zNext = nadmmDualNext A B b β w v zHalf ∧
        (∀ v', nadmmAugLagrangian f g A B b β w vNext zHalf ≤
          nadmmAugLagrangian f g A B b β w v' zHalf)) :=
  rfl

@[simp, grind =]
lemma isNadmmStep_iff (f : H₁ → ℝ) (g : H₂ → ℝ) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (b : H₃)
    (β lam : ℝ) (w : H₁) (v : H₂) (z : H₃) (wNext : H₁) (vNext : H₂) (zNext : H₃) :
    IsNadmmStep f g A B b β lam w v z wNext vNext zNext ↔
      (let zHalf := nadmmDualHalf A B b β lam w v z
      (∀ w', nadmmAugLagrangian f g A B b β wNext v zHalf ≤
          nadmmAugLagrangian f g A B b β w' v zHalf) ∧
        zNext = nadmmDualNext A B b β w v zHalf ∧
        (∀ v', nadmmAugLagrangian f g A B b β w vNext zHalf ≤
          nadmmAugLagrangian f g A B b β w v' zHalf)) :=
  Iff.rfl

/-- Fixed point of the relaxed NADMM iteration: `(w, v, z)` maps to itself under `IsNadmmStep`.
-/
def IsNadmmFixedPoint (f : H₁ → ℝ) (g : H₂ → ℝ) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃)
    (b : H₃) (β lam : ℝ) (w : H₁) (v : H₂) (z : H₃) : Prop :=
  IsNadmmStep f g A B b β lam w v z w v z

lemma isNadmmFixedPoint_def (f : H₁ → ℝ) (g : H₂ → ℝ) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃)
    (b : H₃) (β lam : ℝ) (w : H₁) (v : H₂) (z : H₃) :
    IsNadmmFixedPoint f g A B b β lam w v z = IsNadmmStep f g A B b β lam w v z w v z :=
  rfl

@[simp, grind =]
lemma isNadmmFixedPoint_iff (f : H₁ → ℝ) (g : H₂ → ℝ) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃)
    (b : H₃) (β lam : ℝ) (w : H₁) (v : H₂) (z : H₃) :
    IsNadmmFixedPoint f g A B b β lam w v z ↔ IsNadmmStep f g A B b β lam w v z w v z :=
  Iff.rfl

/-- For `β ≠ 0` and `lam ≠ 0`, a relaxed NADMM fixed point is equivalent to primal feasibility
`A w + B v = b` together with blockwise augmented-Lagrangian minimality (`ADMM.IsAdmmXMin` and
`ADMM.IsAdmmZMin`). -/
theorem isNadmmFixedPoint_iff_blockMin_and_feasible (f : H₁ → ℝ) (g : H₂ → ℝ)
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {b : H₃} {β lam : ℝ} (hβ : β ≠ 0) (hlam : lam ≠ 0)
    {w : H₁} {v : H₂} {z : H₃} :
    IsNadmmFixedPoint f g A B b β lam w v z ↔
      A w + B v = b ∧ ADMM.IsAdmmXMin f A B b β v z w ∧
        ADMM.IsAdmmZMin (fun u ↦ (g u : EReal)) A B b β w z v := by
  constructor
  · intro hfix
    rcases (isNadmmFixedPoint_iff ..).mp hfix with ⟨hwmin, hz_eq, hvmin⟩
    rw [nadmmDualNext_comp_nadmmDualHalf] at hz_eq
    have hsmul : (β * lam) • (A w + B v - b) = 0 := by
      have hsub := congr_arg (fun u ↦ u - z) hz_eq
      simpa using hsub.symm
    have hr : A w + B v - b = 0 := (smul_eq_zero.mp hsmul).resolve_left (mul_ne_zero hβ hlam)
    have hfeas : A w + B v = b := sub_eq_zero.mp hr
    have hhalf : nadmmDualHalf A B b β lam w v z = z := by
      simp [hr]
    rw [hhalf] at hwmin hvmin
    exact ⟨hfeas,
      (isAdmmXMin_iff_nadmmAugLagrangian f g A B b β w v z).mpr hwmin,
      (isAdmmZMin_iff_nadmmAugLagrangian f g A B b β w v z).mpr hvmin⟩
  · rintro ⟨hfeas, hwmin, hvmin⟩
    have hr : A w + B v - b = 0 := sub_eq_zero.mpr hfeas
    have hhalf : nadmmDualHalf A B b β lam w v z = z := by
      simp [hr]
    refine ⟨?_, ?_, ?_⟩
    · rw [hhalf]
      exact (isAdmmXMin_iff_nadmmAugLagrangian f g A B b β w v z).mp hwmin
    · rw [nadmmDualNext_comp_nadmmDualHalf, hr, smul_zero, add_zero]
    · rw [hhalf]
      exact (isAdmmZMin_iff_nadmmAugLagrangian f g A B b β w v z).mp hvmin

private lemma convex_epigraph_coe_of_convexOn {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {g : H → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    Convex ℝ {p : H × ℝ | (g p.1 : EReal) ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul] at hp hq ⊢
  calc
    g (a • p.1 + b • q.1) ≤ a * g p.1 + b * g q.1 := by
      simpa [smul_eq_mul] using hg.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
    _ ≤ a * p.2 + b * q.2 := add_le_add (mul_le_mul_of_nonneg_left hp ha)
      (mul_le_mul_of_nonneg_left hq hb)

end NadmmIteration

section NadmmConvexAndKKT

/-- **Fixed-point / saddle-point equivalence for convex NADMM**: for convex `f`, `g`, `0 < β`,
and `lam ∈ Set.Ioo 0 2`, `(w, v, z)` is a fixed point of the relaxed NADMM iteration if and only if
it is a saddle point of `ADMM.admmLagrangian`. -/
theorem isNadmmFixedPoint_iff_isAdmmSaddlePoint {H₁ H₂ H₃ : Type*}
    [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]
    {f : H₁ → ℝ} {g : H₂ → ℝ} (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g)
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {b : H₃} {β lam : ℝ}
    (hβ : 0 < β) (hlam : lam ∈ Set.Ioo 0 2) {w : H₁} {v : H₂} {z : H₃} :
    IsNadmmFixedPoint f g A B b β lam w v z ↔
      ADMM.IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) (fun u ↦ (g u : EReal)) A B b w v z := by
  constructor
  · intro hfix
    obtain ⟨hfeas, hwmin, hvmin⟩ :=
      (isNadmmFixedPoint_iff_blockMin_and_feasible f g hβ.ne' hlam.1.ne').mp hfix
    rw [ADMM.isAdmmSaddlePoint_iff]
    refine ⟨fun z' ↦ ?_, fun w' v' ↦ ?_⟩
    · rw [ADMM.admmLagrangian_of_feasible _ _ hfeas, ADMM.admmLagrangian_of_feasible _ _ hfeas]
    · have hfx := ADMM.subgrad_of_isAdmmXMin hβ hf hwmin w'
      have hfz := ADMM.subgrad_of_isAdmmZMin (x := w) (w := v') hβ
        (convex_epigraph_coe_of_convexOn hg) (fun _ ↦ EReal.coe_ne_bot _) hvmin
        (EReal.coe_ne_top _)
      have hr : A w + B v - b = 0 := sub_eq_zero.mpr hfeas
      rw [hr, smul_zero, add_zero, map_sub] at hfx hfz
      simp only [EReal.toReal_coe] at hfz
      rw [ADMM.admmLagrangian_of_feasible _ _ hfeas, ADMM.admmLagrangian_def,
        ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hlin : ⟪z, A w' - A w⟫_ℝ + ⟪z, B v' - B v⟫_ℝ = ⟪z, A w' + B v' - b⟫_ℝ := by
        rw [← inner_add_right]
        congr 1
        rw [← hfeas]
        abel
      linarith
  · intro hsad
    have hfeas := (hsad.primal_feasible (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _)
      ⟨w, v, EReal.coe_ne_top _, EReal.coe_ne_top _⟩).2.2.2.2
    have haug := (hsad.augLagrangian_saddle (fun _ ↦ EReal.coe_ne_bot _)
      (fun _ ↦ EReal.coe_ne_bot _) ⟨w, v, EReal.coe_ne_top _, EReal.coe_ne_top _⟩ hβ.le).2
    refine (isNadmmFixedPoint_iff_blockMin_and_feasible f g hβ.ne' hlam.1.ne').mpr
      ⟨hfeas, ?_, ?_⟩
    · rw [isAdmmXMin_iff_nadmmAugLagrangian f g]
      intro w'
      rw [← EReal.coe_le_coe_iff, nadmmAugLagrangian_coe_eq_admmAugLagrangian,
        nadmmAugLagrangian_coe_eq_admmAugLagrangian]
      exact haug w' v
    · rw [isAdmmZMin_iff_nadmmAugLagrangian f g]
      intro v'
      rw [← EReal.coe_le_coe_iff, nadmmAugLagrangian_coe_eq_admmAugLagrangian,
        nadmmAugLagrangian_coe_eq_admmAugLagrangian]
      exact haug w v'

/-- Every convex NADMM fixed point (`0 < β`, `lam ∈ (0, 2)`) is primally optimal for (9)-(10).
-/
theorem IsNadmmFixedPoint.primal_optimal {H₁ H₂ H₃ : Type*}
    [SeminormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]
    {f : H₁ → ℝ} {g : H₂ → ℝ} (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g)
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {b : H₃} {β lam : ℝ}
    (hβ : 0 < β) (hlam : lam ∈ Set.Ioo 0 2) {w : H₁} {v : H₂} {z : H₃}
    (hfix : IsNadmmFixedPoint f g A B b β lam w v z) {w' : H₁} {v' : H₂}
    (hfeas : A w' + B v' = b) :
    f w + g v ≤ f w' + g v' := by
  have hsad := (isNadmmFixedPoint_iff_isAdmmSaddlePoint hf hg hβ hlam).mp hfix
  have hle := hsad.primal_optimal (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _)
    ⟨w, v, EReal.coe_ne_top _, EReal.coe_ne_top _⟩ hfeas
  rwa [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle

/-- First-order Hilbert-space KKT stationarity at any smooth (possibly nonconvex) NADMM fixed
point: `gf + A.adjoint z = 0`, `gg + B.adjoint z = 0`, and `A w + B v = b`. -/
theorem isNadmmFixedPoint_kkt_stationarity {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]
    {f : H₁ → ℝ} {g : H₂ → ℝ} {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {b : H₃}
    {β lam : ℝ} (hβ : β ≠ 0) (hlam : lam ≠ 0) {w : H₁} {v : H₂} {z : H₃}
    (hfix : IsNadmmFixedPoint f g A B b β lam w v z)
    {gf : H₁} {gg : H₂} (hf : HasGradientAt f gf w) (hg : HasGradientAt g gg v) :
    A w + B v = b ∧ gf + A.adjoint z = 0 ∧ gg + B.adjoint z = 0 := by
  obtain ⟨hfeas, hwmin, hvmin⟩ :=
    (isNadmmFixedPoint_iff_blockMin_and_feasible f g hβ hlam).mp hfix
  have hr : A w + B v - b = 0 := sub_eq_zero.mpr hfeas
  have hw_loc : IsLocalMin (fun u ↦ nadmmAugLagrangian f g A B b β u v z) w :=
    Filter.Eventually.of_forall fun u ↦
      (isAdmmXMin_iff_nadmmAugLagrangian f g A B b β w v z).mp hwmin u
  have hv_loc : IsLocalMin (fun u ↦ nadmmAugLagrangian f g A B b β w u z) v :=
    Filter.Eventually.of_forall fun u ↦
      (isAdmmZMin_iff_nadmmAugLagrangian f g A B b β w v z).mp hvmin u
  have hpen_w : HasGradientAt (fun u ↦ (β / 2) * ‖A u + B v - b‖ ^ 2) 0 w := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsq : HasFDerivAt (fun u ↦ ‖A u + B v - b‖ ^ 2) ((InnerProductSpace.toDual ℝ H₁) 0) w := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      have hpos : 0 < ‖A‖ ^ 2 + 1 := by positivity
      filter_upwards [Metric.ball_mem_nhds (0 : H₁) (div_pos hc hpos)] with h hh
      rw [mem_ball_zero_iff] at hh
      have hlin : A (w + h) + B v - b = A h := by
        rw [map_add, show A w + A h + B v - b = (A w + B v - b) + A h by abel, hr, zero_add]
      simp only [hlin, hr, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, map_zero, zero_apply, Real.norm_eq_abs, abs_sq]
      calc ‖A h‖ ^ 2 ≤ (‖A‖ * ‖h‖) ^ 2 := by gcongr; exact A.le_opNorm h
        _ = (‖A‖ ^ 2 * ‖h‖) * ‖h‖ := by ring
        _ ≤ ((‖A‖ ^ 2 + 1) * (c / (‖A‖ ^ 2 + 1))) * ‖h‖ := by
          gcongr
          linarith [norm_nonneg A]
        _ = c * ‖h‖ := by field_simp
    simpa using hsq.const_mul (β / 2)
  have hlin_w : HasGradientAt (fun u ↦ ⟪z, A u + B v - b⟫_ℝ) (A.adjoint z) w := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have heq : (fun u ↦ ⟪z, A u + B v - b⟫_ℝ) =
        fun u ↦ ⟪A.adjoint z, u⟫_ℝ + ⟪z, B v - b⟫_ℝ := funext fun u ↦ by
      rw [show A u + B v - b = A u + (B v - b) by abel, inner_add_right,
        ContinuousLinearMap.adjoint_inner_left]
    rw [heq]
    have hdual : HasFDerivAt (fun u ↦ ⟪A.adjoint z, u⟫_ℝ)
        (InnerProductSpace.toDual ℝ H₁ (A.adjoint z)) w :=
      (InnerProductSpace.toDual ℝ H₁ (A.adjoint z)).hasFDerivAt
    exact hdual.add_const _
  have hgrad_w : HasGradientAt (fun u ↦ nadmmAugLagrangian f g A B b β u v z)
      (gf + A.adjoint z) w := by
    have heq : (fun u ↦ nadmmAugLagrangian f g A B b β u v z) =
        fun u ↦ (f u + ⟪z, A u + B v - b⟫_ℝ + (β / 2) * ‖A u + B v - b‖ ^ 2) + g v :=
      funext fun u ↦ by dsimp only [nadmmAugLagrangian]; ring
    rw [heq, hasGradientAt_iff_hasFDerivAt]
    change HasFDerivAtFilter _ _ _
    have hadd := ((hf.add hlin_w).add hpen_w).add_const (g v)
    convert hadd using 1
    simp only [map_add, map_zero, add_zero]
  have hpen_v : HasGradientAt (fun u ↦ (β / 2) * ‖A w + B u - b‖ ^ 2) 0 v := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsq : HasFDerivAt (fun u ↦ ‖A w + B u - b‖ ^ 2) ((InnerProductSpace.toDual ℝ H₂) 0) v := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      have hpos : 0 < ‖B‖ ^ 2 + 1 := by positivity
      filter_upwards [Metric.ball_mem_nhds (0 : H₂) (div_pos hc hpos)] with h hh
      rw [mem_ball_zero_iff] at hh
      have hlin : A w + B (v + h) - b = B h := by
        rw [map_add, show A w + (B v + B h) - b = (A w + B v - b) + B h by abel, hr, zero_add]
      simp only [hlin, hr, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, map_zero, zero_apply, Real.norm_eq_abs, abs_sq]
      calc ‖B h‖ ^ 2 ≤ (‖B‖ * ‖h‖) ^ 2 := by gcongr; exact B.le_opNorm h
        _ = (‖B‖ ^ 2 * ‖h‖) * ‖h‖ := by ring
        _ ≤ ((‖B‖ ^ 2 + 1) * (c / (‖B‖ ^ 2 + 1))) * ‖h‖ := by
          gcongr
          linarith [norm_nonneg B]
        _ = c * ‖h‖ := by field_simp
    simpa using hsq.const_mul (β / 2)
  have hlin_v : HasGradientAt (fun u ↦ ⟪z, A w + B u - b⟫_ℝ) (B.adjoint z) v := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have heq : (fun u ↦ ⟪z, A w + B u - b⟫_ℝ) =
        fun u ↦ ⟪B.adjoint z, u⟫_ℝ + ⟪z, A w - b⟫_ℝ := funext fun u ↦ by
      rw [show A w + B u - b = B u + (A w - b) by abel, inner_add_right,
        ContinuousLinearMap.adjoint_inner_left]
    rw [heq]
    have hdual : HasFDerivAt (fun u ↦ ⟪B.adjoint z, u⟫_ℝ)
        (InnerProductSpace.toDual ℝ H₂ (B.adjoint z)) v :=
      (InnerProductSpace.toDual ℝ H₂ (B.adjoint z)).hasFDerivAt
    exact hdual.add_const _
  have hgrad_v : HasGradientAt (fun u ↦ nadmmAugLagrangian f g A B b β w u z)
      (gg + B.adjoint z) v := by
    have heq : (fun u ↦ nadmmAugLagrangian f g A B b β w u z) =
        fun u ↦ (g u + ⟪z, A w + B u - b⟫_ℝ + (β / 2) * ‖A w + B u - b‖ ^ 2) + f w :=
      funext fun u ↦ by dsimp only [nadmmAugLagrangian]; ring
    rw [heq, hasGradientAt_iff_hasFDerivAt]
    change HasFDerivAtFilter _ _ _
    have hadd := ((hg.add hlin_v).add hpen_v).add_const (f w)
    convert hadd using 1
    simp only [map_add, map_zero, add_zero]
  have hdw : gf + A.adjoint z = 0 := by
    have hfd := hw_loc.hasFDerivAt_eq_zero hgrad_w.hasFDerivAt
    exact (InnerProductSpace.toDual ℝ H₁).injective (by simpa using hfd)
  have hdv : gg + B.adjoint z = 0 := by
    have hfd := hv_loc.hasFDerivAt_eq_zero hgrad_v.hasFDerivAt
    exact (InnerProductSpace.toDual ℝ H₂).injective (by simpa using hfd)
  exact ⟨hfeas, hdw, hdv⟩

/-- Bridge from a smooth NADMM fixed point in Euclidean coordinates (`EuclideanSpace ℝ (Fin m)`)
to an `Optimization.NonlinearProgram.IsKKTPoint` for the equality-constrained NLP (9)-(10). -/
theorem isNadmmFixedPoint_isKKTPoint_fin {H₁ H₂ : Type*} {m : ℕ}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {f : H₁ → ℝ} {g : H₂ → ℝ}
    (A : H₁ →L[ℝ] EuclideanSpace ℝ (Fin m)) (B : H₂ →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {β lam : ℝ} (hβ : β ≠ 0) (hlam : lam ≠ 0)
    {w : H₁} {v : H₂} {z : EuclideanSpace ℝ (Fin m)}
    (hfix : IsNadmmFixedPoint f g A B b β lam w v z)
    {gf : H₁} {gg : H₂} (hf : HasGradientAt f gf w) (hg : HasGradientAt g gg v) :
    let P : Optimization.NonlinearProgram (WithLp 2 (H₁ × H₂)) (Fin m) Empty :=
      { obj := fun p ↦ f (WithLp.ofLp p).1 + g (WithLp.ofLp p).2
        eqCon := fun k p ↦ (A (WithLp.ofLp p).1 + B (WithLp.ofLp p).2 - b) k
        ineqCon := fun e _ ↦ e.elim }
    P.IsKKTPoint (WithLp.toLp 2 (w, v)) (fun k ↦ -z k) Empty.elim := by
  intro P
  obtain ⟨hfeas, hdw, hdv⟩ := isNadmmFixedPoint_kkt_stationarity hβ hlam hfix hf hg
  rw [Optimization.NonlinearProgram.isKKTPoint_iff]
  refine ⟨⟨fun k ↦ by simp [P, hfeas], fun e ↦ e.elim⟩, fun e ↦ e.elim, fun e ↦ e.elim, ?_⟩
  have hobj_grad : HasGradientAt P.obj (WithLp.toLp 2 (gf, gg)) (WithLp.toLp 2 (w, v)) := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := hf.hasFDerivAt.comp (WithLp.toLp 2 (w, v)) (WithLp.fstL 2 ℝ H₁ H₂).hasFDerivAt
    have h2 := hg.hasFDerivAt.comp (WithLp.toLp 2 (w, v)) (WithLp.sndL 2 ℝ H₁ H₂).hasFDerivAt
    convert h1.add h2 using 1
    · rfl
    · ext p
      simp [WithLp.prod_inner_apply]
  have heq_fderiv : ∀ k : Fin m,
      HasFDerivAt (P.eqCon k)
        (InnerProductSpace.toDual ℝ (WithLp 2 (H₁ × H₂))
          (WithLp.toLp 2 (A.adjoint (EuclideanSpace.single k 1),
            B.adjoint (EuclideanSpace.single k 1))))
        (WithLp.toLp 2 (w, v)) := fun k ↦ by
    let e_k : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single k 1
    have heq : P.eqCon k = fun p ↦
        ⟪WithLp.toLp 2 (A.adjoint e_k, B.adjoint e_k), p⟫_ℝ - b k := funext fun p ↦ by
      simp only [P, PiLp.sub_apply, PiLp.add_apply]
      have hk1 : (A (WithLp.ofLp p).1) k = ⟪A.adjoint e_k, (WithLp.ofLp p).1⟫_ℝ := by
        rw [ContinuousLinearMap.adjoint_inner_left]
        simp [e_k, EuclideanSpace.inner_single_left]
      have hk2 : (B (WithLp.ofLp p).2) k = ⟪B.adjoint e_k, (WithLp.ofLp p).2⟫_ℝ := by
        rw [ContinuousLinearMap.adjoint_inner_left]
        simp [e_k, EuclideanSpace.inner_single_left]
      rw [WithLp.prod_inner_apply, hk1, hk2]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (WithLp 2 (H₁ × H₂)) _).hasFDerivAt.sub_const (b k)
  rw [hobj_grad.hasFDerivAt.fderiv]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  have hsum_eq : (∑ k : Fin m, (-z k) • fderiv ℝ (P.eqCon k) (WithLp.toLp 2 (w, v))) =
      InnerProductSpace.toDual ℝ (WithLp 2 (H₁ × H₂))
        (WithLp.toLp 2 (gf, gg)) := by
    have hcomp : ∀ k : Fin m,
        fderiv ℝ (P.eqCon k) (WithLp.toLp 2 (w, v)) =
          InnerProductSpace.toDual ℝ (WithLp 2 (H₁ × H₂))
            (WithLp.toLp 2 (A.adjoint (EuclideanSpace.single k 1),
              B.adjoint (EuclideanSpace.single k 1))) := fun k ↦ (heq_fderiv k).fderiv
    simp_rw [hcomp, ← map_smul, ← map_sum]
    congr 1
    have h_ofLp : (∑ k : Fin m, (-z k) •
        WithLp.toLp 2 (A.adjoint (EuclideanSpace.single k 1),
          B.adjoint (EuclideanSpace.single k 1))).ofLp = (gf, gg) := by
      apply Prod.ext
      · have hz : z = ∑ k : Fin m, z k • EuclideanSpace.single k (1 : ℝ) := by
          ext j
          simp [Finset.sum_apply, Pi.single_apply]
        have hAz : A.adjoint z = ∑ k : Fin m, z k • A.adjoint (EuclideanSpace.single k 1) := by
          conv_lhs => rw [hz, map_sum]
          simp_rw [map_smul]
        have hsum_fst : (∑ k : Fin m, (-z k) •
            WithLp.toLp 2 (A.adjoint (EuclideanSpace.single k 1),
              B.adjoint (EuclideanSpace.single k 1))).ofLp.1 = -A.adjoint z := by
          simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Prod.fst_sum, hAz,
            Finset.sum_neg_distrib, neg_smul]
        have hgf : gf = -A.adjoint z := eq_neg_of_add_eq_zero_left hdw
        simpa [hgf] using hsum_fst
      · have hz : z = ∑ k : Fin m, z k • EuclideanSpace.single k (1 : ℝ) := by
          ext j
          simp [Finset.sum_apply, Pi.single_apply]
        have hBz : B.adjoint z = ∑ k : Fin m, z k • B.adjoint (EuclideanSpace.single k 1) := by
          conv_lhs => rw [hz, map_sum]
          simp_rw [map_smul]
        have hsum_snd : (∑ k : Fin m, (-z k) •
            WithLp.toLp 2 (A.adjoint (EuclideanSpace.single k 1),
              B.adjoint (EuclideanSpace.single k 1))).ofLp.2 = -B.adjoint z := by
          simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Prod.snd_sum, hBz,
            Finset.sum_neg_distrib, neg_smul]
        have hgg : gg = -B.adjoint z := eq_neg_of_add_eq_zero_left hdv
        simpa [hgg] using hsum_snd
    exact congr_arg (WithLp.toLp 2) h_ofLp
  rw [hsum_eq, sub_self]

end NadmmConvexAndKKT

/-! ### 2. Distributed Consensus MAMP Formulation and Equivalence -/

section DistributedOpt

/-- Feasibility predicate for the distributed consensus MAMP problem with trajectory weights
`W_x` and terminal-time weight `W_t`. -/
def IsDistOptFeasible {K : ℕ} (P : MampProblem K)
    {V_x : (i j : Fin K) → Type*} {V_t : Type*}
    [∀ i j, SeminormedAddCommGroup (V_x i j)] [∀ i j, NormedSpace ℝ (V_x i j)]
    [SeminormedAddCommGroup V_t] [NormedSpace ℝ V_t]
    (W_x : (i j : Fin K) → EuclideanSpace ℝ (Fin (P.stateDim j)) →L[ℝ] V_x i j)
    (W_t : ℝ →L[ℝ] V_t)
    (collisionFun : (i j : Fin K) →
      EuclideanSpace ℝ (Fin (P.stateDim i)) → EuclideanSpace ℝ (Fin (P.stateDim j)) → ℝ)
    (t₀ t_f : ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (xTilde : (i j : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim j)))
    (uTilde : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))
    (tFinal : Fin K → ℝ) : Prop :=
  t₀ ≤ t_f ∧
    (∀ i : Fin K, P.IsAgentTrajFeasible i t₀ (tFinal i) (xTilde i i) (uTilde i)) ∧
    (∀ i j : Fin K, i ≠ j → ∀ t ∈ Icc t₀ (tFinal i),
      collisionFun i j (xTilde i i t) (xTilde i j t) ≤ 0) ∧
    (∀ i j : Fin K, ∀ t ∈ Icc t₀ (tFinal i), W_x i j (xTilde i j t) = W_x i j (x j t)) ∧
    (∀ i : Fin K, W_t (tFinal i) = W_t t_f)

lemma isDistOptFeasible_def {K : ℕ} (P : MampProblem K)
    {V_x : (i j : Fin K) → Type*} {V_t : Type*}
    [∀ i j, SeminormedAddCommGroup (V_x i j)] [∀ i j, NormedSpace ℝ (V_x i j)]
    [SeminormedAddCommGroup V_t] [NormedSpace ℝ V_t]
    (W_x : (i j : Fin K) → EuclideanSpace ℝ (Fin (P.stateDim j)) →L[ℝ] V_x i j)
    (W_t : ℝ →L[ℝ] V_t)
    (collisionFun : (i j : Fin K) →
      EuclideanSpace ℝ (Fin (P.stateDim i)) → EuclideanSpace ℝ (Fin (P.stateDim j)) → ℝ)
    (t₀ t_f : ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (xTilde : (i j : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim j)))
    (uTilde : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))
    (tFinal : Fin K → ℝ) :
    IsDistOptFeasible P W_x W_t collisionFun t₀ t_f x xTilde uTilde tFinal =
      (t₀ ≤ t_f ∧
        (∀ i : Fin K, P.IsAgentTrajFeasible i t₀ (tFinal i) (xTilde i i) (uTilde i)) ∧
        (∀ i j : Fin K, i ≠ j → ∀ t ∈ Icc t₀ (tFinal i),
          collisionFun i j (xTilde i i t) (xTilde i j t) ≤ 0) ∧
        (∀ i j : Fin K, ∀ t ∈ Icc t₀ (tFinal i), W_x i j (xTilde i j t) = W_x i j (x j t)) ∧
        (∀ i : Fin K, W_t (tFinal i) = W_t t_f)) :=
  rfl

@[simp, grind =]
lemma isDistOptFeasible_iff {K : ℕ} (P : MampProblem K)
    {V_x : (i j : Fin K) → Type*} {V_t : Type*}
    [∀ i j, SeminormedAddCommGroup (V_x i j)] [∀ i j, NormedSpace ℝ (V_x i j)]
    [SeminormedAddCommGroup V_t] [NormedSpace ℝ V_t]
    (W_x : (i j : Fin K) → EuclideanSpace ℝ (Fin (P.stateDim j)) →L[ℝ] V_x i j)
    (W_t : ℝ →L[ℝ] V_t)
    (collisionFun : (i j : Fin K) →
      EuclideanSpace ℝ (Fin (P.stateDim i)) → EuclideanSpace ℝ (Fin (P.stateDim j)) → ℝ)
    (t₀ t_f : ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (xTilde : (i j : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim j)))
    (uTilde : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))
    (tFinal : Fin K → ℝ) :
    IsDistOptFeasible P W_x W_t collisionFun t₀ t_f x xTilde uTilde tFinal ↔
      t₀ ≤ t_f ∧
        (∀ i : Fin K, P.IsAgentTrajFeasible i t₀ (tFinal i) (xTilde i i) (uTilde i)) ∧
        (∀ i j : Fin K, i ≠ j → ∀ t ∈ Icc t₀ (tFinal i),
          collisionFun i j (xTilde i i t) (xTilde i j t) ≤ 0) ∧
        (∀ i j : Fin K, ∀ t ∈ Icc t₀ (tFinal i), W_x i j (xTilde i j t) = W_x i j (x j t)) ∧
        (∀ i : Fin K, W_t (tFinal i) = W_t t_f) :=
  Iff.rfl

/-- Total distributed objective `∑ i, P.agentCost i t₀ (tFinal i) (xTilde i i) (uTilde i)`. -/
noncomputable def distOptCost {K : ℕ} (P : MampProblem K) (t₀ : ℝ)
    (xTilde : (i j : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim j)))
    (uTilde : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))
    (tFinal : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, P.agentCost i t₀ (tFinal i) (xTilde i i) (uTilde i)

lemma distOptCost_def {K : ℕ} (P : MampProblem K) (t₀ : ℝ)
    (xTilde : (i j : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim j)))
    (uTilde : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))
    (tFinal : Fin K → ℝ) :
    distOptCost P t₀ xTilde uTilde tFinal =
      ∑ i : Fin K, P.agentCost i t₀ (tFinal i) (xTilde i i) (uTilde i) :=
  rfl

@[simp, grind =]
lemma distOptCost_apply {K : ℕ} (P : MampProblem K) (t₀ : ℝ)
    (xTilde : (i j : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim j)))
    (uTilde : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))
    (tFinal : Fin K → ℝ) :
    distOptCost P t₀ xTilde uTilde tFinal =
      ∑ i : Fin K, P.agentCost i t₀ (tFinal i) (xTilde i i) (uTilde i) :=
  rfl

private lemma isAgentTrajFeasible_congr_Icc {K : ℕ} (P : MampProblem K) (i : Fin K)
    {t₀ t_f : ℝ} {x y : ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))}
    {u : ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))}
    (heq : EqOn x y (Icc t₀ t_f)) (hx : P.IsAgentTrajFeasible i t₀ t_f x u) :
    P.IsAgentTrajFeasible i t₀ t_f y u := by
  rw [MampProblem.isAgentTrajFeasible_iff] at hx ⊢
  rcases hx with ⟨ht, hadm, hgoal, hfree⟩
  rw [Dynamics.isPiecewiseAdmissibleProcess_iff] at hadm
  rcases hadm with ⟨hx0, hcont, hu, hintf, hintl, F, hderiv⟩
  refine ⟨ht, Dynamics.isPiecewiseAdmissibleProcess_iff.mpr ⟨?_, ?_, hu, ?_, ?_, F, ?_⟩, ?_, ?_⟩
  · rw [← heq ⟨le_rfl, ht⟩, hx0]
  · exact hcont.congr fun t htm ↦ (heq htm).symm
  · refine hintf.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t htm
    have htm' : t ∈ Icc t₀ t_f := by
      rw [uIoc_of_le ht] at htm
      exact Ioc_subset_Icc_self htm
    rw [heq htm']
  · refine hintl.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t htm
    have htm' : t ∈ Icc t₀ t_f := by
      rw [uIoc_of_le ht] at htm
      exact Ioc_subset_Icc_self htm
    rw [heq htm']
  · intro t htm
    have htmIoo : t ∈ Ioo t₀ t_f := htm.1
    have hdx := hderiv t htm
    rw [heq (Ioo_subset_Icc_self htmIoo)] at hdx
    refine hdx.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds htmIoo] with s hsm
    exact (heq (Ioo_subset_Icc_self hsm)).symm
  · rw [← heq ⟨ht, le_rfl⟩, hgoal]
  · intro t htm
    rw [← heq htm]
    exact hfree t htm

/-- Any centrally feasible simultaneous-arrival MAMP trajectory lifts canonically to a
distributed feasible tuple for arbitrary weights `W_x`, `W_t`. -/
theorem isDistOptFeasible_of_isSimArrivalFeasible {K : ℕ} (P : MampProblem K)
    {V_x : (i j : Fin K) → Type*} {V_t : Type*}
    [∀ i j, SeminormedAddCommGroup (V_x i j)] [∀ i j, NormedSpace ℝ (V_x i j)]
    [SeminormedAddCommGroup V_t] [NormedSpace ℝ V_t]
    (W_x : (i j : Fin K) → EuclideanSpace ℝ (Fin (P.stateDim j)) →L[ℝ] V_x i j)
    (W_t : ℝ →L[ℝ] V_t)
    (collisionFun : (i j : Fin K) →
      EuclideanSpace ℝ (Fin (P.stateDim i)) → EuclideanSpace ℝ (Fin (P.stateDim j)) → ℝ)
    (hcoll : ∀ i j : Fin K, i ≠ j →
      ∀ xi xj, collisionFun i j xi xj ≤ 0 ↔
        Disjoint ((P.agent i).footprint xi) ((P.agent j).footprint xj))
    {t₀ t_f : ℝ} {x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i))}
    {u : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))}
    (hsim : P.IsSimArrivalFeasible t₀ t_f x u) :
    IsDistOptFeasible P W_x W_t collisionFun t₀ t_f x (fun _ j ↦ x j) u (fun _ ↦ t_f) ∧
      distOptCost P t₀ (fun _ j ↦ x j) u (fun _ ↦ t_f) = P.totalCost t₀ t_f x u := by
  rw [MampProblem.isSimArrivalFeasible_iff] at hsim
  rcases hsim with ⟨ht, hagent, hcf⟩
  rw [MampProblem.isPairwiseCollisionFree_iff] at hcf
  refine ⟨⟨ht, hagent, fun i j hij t htm ↦ (hcoll i j hij _ _).mpr (hcf i j hij t htm),
    fun _ _ _ _ ↦ rfl, fun _ ↦ rfl⟩, ?_⟩
  simp

/-- **Equivalence between distributed consensus MAMP and centralized simultaneous-arrival MAMP**:
when all trajectory consensus weights `W_x i j` and the terminal-time weight `W_t` are injective
and `collisionFun` characterizes pairwise footprint disjointness, distributed feasibility and cost
coincide with `MampProblem.IsSimArrivalFeasible` and `MampProblem.totalCost`. -/
theorem distOpt_equiv_centralized_of_injective {K : ℕ} (P : MampProblem K)
    {V_x : (i j : Fin K) → Type*} {V_t : Type*}
    [∀ i j, SeminormedAddCommGroup (V_x i j)] [∀ i j, NormedSpace ℝ (V_x i j)]
    [SeminormedAddCommGroup V_t] [NormedSpace ℝ V_t]
    (W_x : (i j : Fin K) → EuclideanSpace ℝ (Fin (P.stateDim j)) →L[ℝ] V_x i j)
    (W_t : ℝ →L[ℝ] V_t)
    (hWx_inj : ∀ i j, Function.Injective (W_x i j))
    (hWt_inj : Function.Injective W_t)
    (collisionFun : (i j : Fin K) →
      EuclideanSpace ℝ (Fin (P.stateDim i)) → EuclideanSpace ℝ (Fin (P.stateDim j)) → ℝ)
    (hcoll : ∀ i j : Fin K, i ≠ j →
      ∀ xi xj, collisionFun i j xi xj ≤ 0 ↔
        Disjoint ((P.agent i).footprint xi) ((P.agent j).footprint xj))
    (t₀ t_f : ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (xTilde : (i j : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim j)))
    (uTilde : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))
    (tFinal : Fin K → ℝ) :
    (IsDistOptFeasible P W_x W_t collisionFun t₀ t_f x xTilde uTilde tFinal ↔
      P.IsSimArrivalFeasible t₀ t_f x uTilde ∧ (∀ i, tFinal i = t_f) ∧
        (∀ i j, ∀ t ∈ Icc t₀ t_f, xTilde i j t = x j t)) ∧
      (IsDistOptFeasible P W_x W_t collisionFun t₀ t_f x xTilde uTilde tFinal →
        distOptCost P t₀ xTilde uTilde tFinal = P.totalCost t₀ t_f x uTilde) := by
  have hequiv : IsDistOptFeasible P W_x W_t collisionFun t₀ t_f x xTilde uTilde tFinal ↔
      P.IsSimArrivalFeasible t₀ t_f x uTilde ∧ (∀ i, tFinal i = t_f) ∧
        (∀ i j, ∀ t ∈ Icc t₀ t_f, xTilde i j t = x j t) := by
    constructor
    · intro hdist
      rcases hdist with ⟨ht, hagent, hcol_le, hcons_x, hcons_t⟩
      have ht_eq : ∀ i, tFinal i = t_f := fun i ↦ hWt_inj (hcons_t i)
      have hx_eq : ∀ i j, ∀ t ∈ Icc t₀ t_f, xTilde i j t = x j t := fun i j t htm ↦
        hWx_inj i j (hcons_x i j t (ht_eq i ▸ htm))
      have hagent' : ∀ i, P.IsAgentTrajFeasible i t₀ t_f (x i) (uTilde i) := fun i ↦
        isAgentTrajFeasible_congr_Icc P i (fun t htm ↦ hx_eq i i t htm) (ht_eq i ▸ hagent i)
      have hcf : P.IsPairwiseCollisionFree t₀ t_f x := by
        rw [MampProblem.isPairwiseCollisionFree_iff]
        intro i j hij t htm
        rw [← hx_eq i i t htm, ← hx_eq i j t htm]
        exact (hcoll i j hij _ _).mp (hcol_le i j hij t (ht_eq i ▸ htm))
      exact ⟨(MampProblem.isSimArrivalFeasible_iff ..).mpr ⟨ht, hagent', hcf⟩, ht_eq, hx_eq⟩
    · rintro ⟨hsim, ht_eq, hx_eq⟩
      rw [MampProblem.isSimArrivalFeasible_iff] at hsim
      rcases hsim with ⟨ht, hagent, hcf⟩
      rw [MampProblem.isPairwiseCollisionFree_iff] at hcf
      refine ⟨ht, fun i ↦ ?_, fun i j hij t htm ↦ ?_, fun i j t htm ↦ ?_, fun i ↦ ?_⟩
      · rw [ht_eq i]
        exact isAgentTrajFeasible_congr_Icc P i (fun t htm ↦ (hx_eq i i t htm).symm) (hagent i)
      · rw [ht_eq i] at htm
        rw [hx_eq i i t htm, hx_eq i j t htm]
        exact (hcoll i j hij _ _).mpr (hcf i j hij t htm)
      · rw [ht_eq i] at htm
        rw [hx_eq i j t htm]
      · rw [ht_eq i]
  refine ⟨hequiv, fun hdist ↦ ?_⟩
  obtain ⟨hsim, ht_eq, hx_eq⟩ := hequiv.mp hdist
  have ht : t₀ ≤ t_f := ((MampProblem.isSimArrivalFeasible_iff ..).mp hsim).1
  rw [distOptCost_def, MampProblem.totalCost_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ht_eq i, MampProblem.agentCost_apply, MampProblem.agentCost_apply]
  refine intervalIntegral.integral_congr fun t htm ↦ ?_
  rw [uIcc_of_le ht] at htm
  rw [hx_eq i i t htm]

/-- Global optimality equivalence between the distributed consensus problem (with injective weights)
and `MampProblem.IsSimArrivalOptimal`. -/
theorem distOpt_optimal_iff_simArrivalOptimal_of_injective {K : ℕ} (P : MampProblem K)
    {V_x : (i j : Fin K) → Type*} {V_t : Type*}
    [∀ i j, SeminormedAddCommGroup (V_x i j)] [∀ i j, NormedSpace ℝ (V_x i j)]
    [SeminormedAddCommGroup V_t] [NormedSpace ℝ V_t]
    (W_x : (i j : Fin K) → EuclideanSpace ℝ (Fin (P.stateDim j)) →L[ℝ] V_x i j)
    (W_t : ℝ →L[ℝ] V_t)
    (hWx_inj : ∀ i j, Function.Injective (W_x i j))
    (hWt_inj : Function.Injective W_t)
    (collisionFun : (i j : Fin K) →
      EuclideanSpace ℝ (Fin (P.stateDim i)) → EuclideanSpace ℝ (Fin (P.stateDim j)) → ℝ)
    (hcoll : ∀ i j : Fin K, i ≠ j →
      ∀ xi xj, collisionFun i j xi xj ≤ 0 ↔
        Disjoint ((P.agent i).footprint xi) ((P.agent j).footprint xj))
    (t₀ t_f : ℝ)
    (x : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
    (u : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i))) :
    P.IsSimArrivalOptimal t₀ t_f x u ↔
      IsDistOptFeasible P W_x W_t collisionFun t₀ t_f x (fun _ j ↦ x j) u (fun _ ↦ t_f) ∧
        ∀ (t_f' : ℝ)
          (x' : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim i)))
          (xTilde' : (i j : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.stateDim j)))
          (uTilde' : (i : Fin K) → ℝ → EuclideanSpace ℝ (Fin (P.controlDim i)))
          (tFinal' : Fin K → ℝ),
          IsDistOptFeasible P W_x W_t collisionFun t₀ t_f' x' xTilde' uTilde' tFinal' →
            distOptCost P t₀ (fun _ j ↦ x j) u (fun _ ↦ t_f) ≤
              distOptCost P t₀ xTilde' uTilde' tFinal' := by
  have hbridge :=
    distOpt_equiv_centralized_of_injective P W_x W_t hWx_inj hWt_inj collisionFun hcoll
  rw [MampProblem.isSimArrivalOptimal_iff]
  constructor
  · rintro ⟨hsim, hopt⟩
    refine ⟨(isDistOptFeasible_of_isSimArrivalFeasible P W_x W_t collisionFun hcoll hsim).1,
      fun t_f' x' xTilde' uTilde' tFinal' hdist' ↦ ?_⟩
    obtain ⟨hsim', _, _⟩ := (hbridge t₀ t_f' x' xTilde' uTilde' tFinal').1.mp hdist'
    rw [(isDistOptFeasible_of_isSimArrivalFeasible P W_x W_t collisionFun hcoll hsim).2,
      (hbridge t₀ t_f' x' xTilde' uTilde' tFinal').2 hdist']
    exact hopt t_f' x' uTilde' hsim'
  · rintro ⟨hdist, hopt⟩
    obtain ⟨hsim, _, _⟩ := (hbridge t₀ t_f x (fun _ j ↦ x j) u (fun _ ↦ t_f)).1.mp hdist
    refine ⟨hsim, fun t_f' x' u' hsim' ↦ ?_⟩
    obtain ⟨hdist', hcost'⟩ :=
      isDistOptFeasible_of_isSimArrivalFeasible P W_x W_t collisionFun hcoll hsim'
    have hcost : distOptCost P t₀ (fun _ j ↦ x j) u (fun _ ↦ t_f) = P.totalCost t₀ t_f x u :=
      (isDistOptFeasible_of_isSimArrivalFeasible P W_x W_t collisionFun hcoll hsim).2
    rw [← hcost, ← hcost']
    exact hopt t_f' x' (fun _ j ↦ x' j) u' (fun _ ↦ t_f') hdist'

/-- Indicator collision function `0` when agent footprints are disjoint and `1` otherwise. -/
noncomputable def canonicalCollFun {K : ℕ} (P : MampProblem K) (i j : Fin K)
    (xi : EuclideanSpace ℝ (Fin (P.stateDim i)))
    (xj : EuclideanSpace ℝ (Fin (P.stateDim j))) : ℝ := by
  classical
  exact if Disjoint ((P.agent i).footprint xi) ((P.agent j).footprint xj) then 0 else 1

lemma canonicalCollFun_le_zero_iff {K : ℕ} (P : MampProblem K) (i j : Fin K)
    (xi : EuclideanSpace ℝ (Fin (P.stateDim i)))
    (xj : EuclideanSpace ℝ (Fin (P.stateDim j))) :
    canonicalCollFun P i j xi xj ≤ 0 ↔
      Disjoint ((P.agent i).footprint xi) ((P.agent j).footprint xj) := by
  classical
  dsimp only [canonicalCollFun]
  split_ifs with h
  · exact iff_of_true le_rfl h
  · exact iff_of_false (by norm_num) h

private noncomputable def fastAgentZeroTraj (t : ℝ) : Workspace2D :=
  !₂[-2, 3] + (2 * t) • !₂[4, 0]

private noncomputable def fastAgentZeroCtrl (_ : ℝ) : Workspace2D :=
  !₂[8, 0]

private lemma fastAgentZeroTraj_hasDerivAt (t : ℝ) :
    HasDerivAt fastAgentZeroTraj (fastAgentZeroCtrl t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (2 * s) • (!₂[4, 0] : Workspace2D))
      ((2 : ℝ) • (!₂[4, 0] : Workspace2D)) t := by
    have hs : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    simpa using HasDerivAt.smul_const hs (!₂[4, 0] : Workspace2D)
  have h2 : (2 : ℝ) • (!₂[4, 0] : Workspace2D) = !₂[8, 0] := by
    ext k; fin_cases k <;> simp; norm_num
  have hadd : HasDerivAt (fun s : ℝ ↦ !₂[-2, 3] + (2 * s) • (!₂[4, 0] : Workspace2D))
      ((2 : ℝ) • (!₂[4, 0] : Workspace2D)) t := by
    simpa using HasDerivAt.const_add (!₂[-2, 3] : Workspace2D) h1
  convert hadd using 1
  · rfl
  · exact h2.symm

/-- **Sharpness of injective weights (`W_t = 0` and `W_{ij} = 0`)**:
1. When `W_t = 0` (even with `W_x = id`), `twoAgentCorridorProblem` admits a distributed feasible
   solution with asynchronous arrival times `tFinal 0 = 1/2 ≠ 1 = tFinal 1` that is not
   simultaneously feasible at `t_f = 1` and achieves strictly smaller distributed cost `3/2 < 2`.
2. When `W_x = 0` (even with `W_t = id`), `twoAgentCorridorProblem` admits a distributed feasible
   solution whose global trajectories `x 0` and `x 1` collide (`¬ IsPairwiseCollisionFree`). -/
theorem distOpt_not_equiv_when_weight_zero :
    (∃ (x : (i : Fin 2) → ℝ → Workspace2D)
      (xTilde : (i j : Fin 2) → ℝ → Workspace2D)
      (uTilde : (i : Fin 2) → ℝ → Workspace2D)
      (tFinal : Fin 2 → ℝ),
      IsDistOptFeasible twoAgentCorridorProblem
        (fun _ j ↦ ContinuousLinearMap.id ℝ
          (EuclideanSpace ℝ (Fin (twoAgentCorridorProblem.stateDim j))))
        (0 : ℝ →L[ℝ] ℝ) (canonicalCollFun twoAgentCorridorProblem)
        0 1 x xTilde uTilde tFinal ∧
      tFinal 0 ≠ tFinal 1 ∧
      ¬ twoAgentCorridorProblem.IsSimArrivalFeasible 0 1 x uTilde ∧
      distOptCost twoAgentCorridorProblem 0 xTilde uTilde tFinal <
        twoAgentCorridorProblem.totalCost 0 1 twoAgentCorridorTraj twoAgentCorridorCtrl) ∧
    (∃ (x : (i : Fin 2) → ℝ → Workspace2D)
      (xTilde : (i j : Fin 2) → ℝ → Workspace2D)
      (uTilde : (i : Fin 2) → ℝ → Workspace2D)
      (tFinal : Fin 2 → ℝ),
      IsDistOptFeasible twoAgentCorridorProblem
        (fun _ j ↦ (0 : EuclideanSpace ℝ (Fin (twoAgentCorridorProblem.stateDim j)) →L[ℝ] ℝ))
        (ContinuousLinearMap.id ℝ ℝ) (canonicalCollFun twoAgentCorridorProblem)
        0 1 x xTilde uTilde tFinal ∧
      ¬ twoAgentCorridorProblem.IsPairwiseCollisionFree 0 1 x ∧
      ¬ twoAgentCorridorProblem.IsSimArrivalFeasible 0 1 x uTilde) := by
  refine ⟨?_, ?_⟩
  · let x : (i : Fin 2) → ℝ → Workspace2D := fun i ↦
      if i = 0 then fastAgentZeroTraj else twoAgentCorridorTraj 1
    let xTilde : (i j : Fin 2) → ℝ → Workspace2D := fun _ j ↦ x j
    let uTilde : (i : Fin 2) → ℝ → Workspace2D := fun i ↦
      if i = 0 then fastAgentZeroCtrl else twoAgentCorridorCtrl 1
    let tFinal : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 1
    have hadm0 : twoAgentCorridorProblem.IsAgentTrajFeasible 0 0 (1 / 2)
        fastAgentZeroTraj fastAgentZeroCtrl := by
      refine ⟨by norm_num, ⟨?_, ?_, fun _ _ ↦ Set.mem_univ _, ?_, ?_, ∅, fun t _ ↦ ?_⟩, ?_, ?_⟩
      · rw [twoAgentCorridorProblem_initState]
        ext k
        fin_cases k <;> simp [fastAgentZeroTraj]
      · exact Continuous.continuousOn (continuous_iff_continuousAt.mpr
          fun t ↦ (fastAgentZeroTraj_hasDerivAt t).continuousAt)
      · change IntervalIntegrable (fun _ ↦ (fastAgentZeroCtrl 0 : Workspace2D)) volume 0 (1 / 2)
        exact continuous_const.intervalIntegrable (μ := volume) 0 (1 / 2)
      · change IntervalIntegrable (fun _ ↦ (1 : ℝ)) volume 0 (1 / 2)
        exact continuous_const.intervalIntegrable (μ := volume) 0 (1 / 2)
      · exact fastAgentZeroTraj_hasDerivAt t
      · rw [twoAgentCorridorProblem_goalState]
        ext k
        fin_cases k
        · simp [fastAgentZeroTraj]; norm_num
        · simp [fastAgentZeroTraj]
      · intro t ht
        refine (MampProblem.mem_freeSpace_iff twoAgentCorridorProblem 0 _).mpr ?_
        rw [twoAgentCorridorProblem_workspace, twoAgentCorridorProblem_obstacle,
          twoAgentCorridorProblem_agent, planarBoxAgent_footprint]
        refine ⟨fun q hq ↦ ?_, Set.disjoint_left.mpr fun q hq hq_obs ↦ ?_⟩
        · change |q 0 - fastAgentZeroTraj t 0| ≤ 1 / 2 ∧
            |q 1 - fastAgentZeroTraj t 1| ≤ 1 / 2 at hq
          change |q 0| ≤ 10 ∧ |q 1| ≤ 10
          have hx : fastAgentZeroTraj t 0 = -2 + 8 * t := by
            simp [fastAgentZeroTraj]; ring
          have hy : fastAgentZeroTraj t 1 = 3 := by simp [fastAgentZeroTraj]
          rcases abs_le.mp hq.1 with ⟨_, _⟩
          rcases abs_le.mp hq.2 with ⟨_, _⟩
          exact ⟨abs_le.mpr ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩,
            abs_le.mpr ⟨by linarith, by linarith⟩⟩
        · change |q 0 - fastAgentZeroTraj t 0| ≤ 1 / 2 ∧
            |q 1 - fastAgentZeroTraj t 1| ≤ 1 / 2 at hq
          change |q 0| ≤ 1 ∧ |q 1| ≤ 1 at hq_obs
          have hy : fastAgentZeroTraj t 1 = 3 := by simp [fastAgentZeroTraj]
          rcases abs_le.mp hq.2 with ⟨_, _⟩
          rcases abs_le.mp hq_obs.2 with ⟨_, _⟩
          linarith
    have hagent1 : twoAgentCorridorProblem.IsAgentTrajFeasible 1 0 1
        (twoAgentCorridorTraj 1) (twoAgentCorridorCtrl 1) :=
      twoAgentCorridorProblem_feasible_and_cost.1.2.1 1
    refine ⟨x, xTilde, uTilde, tFinal, ⟨by norm_num, fun i ↦ ?_, fun i j hij t _ ↦ ?_,
      fun _ _ _ _ ↦ rfl, fun _ ↦ rfl⟩, by norm_num [tFinal], ?_, ?_⟩
    · fin_cases i
      · simpa [xTilde, x, uTilde, tFinal] using hadm0
      · simpa [xTilde, x, uTilde, tFinal] using hagent1
    · refine (canonicalCollFun_le_zero_iff twoAgentCorridorProblem i j
        (xTilde i i t) (xTilde i j t)).mpr ?_
      rw [twoAgentCorridorProblem_agent, twoAgentCorridorProblem_agent, planarBoxAgent_footprint]
      refine Set.disjoint_left.mpr fun q hqi hqj ↦ ?_
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · have hqi1 : |q 1 - (xTilde 0 0 t) 1| ≤ 1 / 2 := hqi.2
        have hqj1 : |q 1 - (xTilde 0 1 t) 1| ≤ 1 / 2 := hqj.2
        have hy0 : (xTilde 0 0 t) 1 = 3 := by simp [xTilde, x, fastAgentZeroTraj]
        have hy1 : (xTilde 0 1 t) 1 = -3 := by simp [xTilde, x, twoAgentCorridorTraj_apply]
        rcases abs_le.mp hqi1 with ⟨_, _⟩
        rcases abs_le.mp hqj1 with ⟨_, _⟩
        linarith
      · have hqi1 : |q 1 - (xTilde 1 1 t) 1| ≤ 1 / 2 := hqi.2
        have hqj1 : |q 1 - (xTilde 1 0 t) 1| ≤ 1 / 2 := hqj.2
        have hy1 : (xTilde 1 1 t) 1 = -3 := by simp [xTilde, x, twoAgentCorridorTraj_apply]
        have hy0 : (xTilde 1 0 t) 1 = 3 := by simp [xTilde, x, fastAgentZeroTraj]
        rcases abs_le.mp hqi1 with ⟨_, _⟩
        rcases abs_le.mp hqj1 with ⟨_, _⟩
        linarith
      · exact absurd rfl hij
    · intro hsim
      have hgoal := (hsim.2.1 0).2.2.1
      have h0 : ((x 0 1 : EuclideanSpace ℝ (Fin 2)) (0 : Fin 2)) = 6 := by
        simp [x, fastAgentZeroTraj]; norm_num
      have hg : ((twoAgentCorridorProblem.goalState 0 : EuclideanSpace ℝ (Fin 2)) (0 : Fin 2)) =
          2 := by
        simp [twoAgentCorridorProblem_goalState]
      rw [hgoal] at h0
      linarith
    · rw [twoAgentCorridorProblem_feasible_and_cost.2]
      change (∑ i : Fin 2, twoAgentCorridorProblem.agentCost i 0 (tFinal i)
        (xTilde i i) (uTilde i)) < 2
      rw [Fin.sum_univ_two,
        MampProblem.agentCost_apply twoAgentCorridorProblem 0 0 (tFinal 0) (xTilde 0 0) (uTilde 0),
        MampProblem.agentCost_apply twoAgentCorridorProblem 1 0 (tFinal 1) (xTilde 1 1) (uTilde 1)]
      have ht0 : tFinal 0 = 1 / 2 := rfl
      have ht1 : tFinal 1 = 1 := by simp [tFinal]
      rw [ht0, ht1]
      simp only [twoAgentCorridorProblem_agent, planarBoxAgent_runningCost,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      norm_num
  · let x : (i : Fin 2) → ℝ → Workspace2D := fun _ ↦ twoAgentCorridorTraj 0
    let xTilde : (i j : Fin 2) → ℝ → Workspace2D := fun i j ↦
      if i = j then twoAgentCorridorTraj i else twoAgentCorridorTraj j
    let uTilde : (i : Fin 2) → ℝ → Workspace2D := twoAgentCorridorCtrl
    let tFinal : Fin 2 → ℝ := fun _ ↦ 1
    refine ⟨x, xTilde, uTilde, tFinal, ⟨by norm_num, fun i ↦ ?_, fun i j hij t _ ↦ ?_,
      fun _ _ _ _ ↦ rfl, fun _ ↦ rfl⟩, ?_, fun hsim ↦ ?_⟩
    · simpa [xTilde, uTilde, tFinal] using twoAgentCorridorProblem_feasible_and_cost.1.2.1 i
    · refine (canonicalCollFun_le_zero_iff twoAgentCorridorProblem i j
        (xTilde i i t) (xTilde i j t)).mpr ?_
      rw [twoAgentCorridorProblem_agent, twoAgentCorridorProblem_agent, planarBoxAgent_footprint]
      refine Set.disjoint_left.mpr fun q hqi hqj ↦ ?_
      have hqi1 : |q 1 - (xTilde i i t) 1| ≤ 1 / 2 := hqi.2
      have hqj1 : |q 1 - (xTilde i j t) 1| ≤ 1 / 2 := hqj.2
      rcases abs_le.mp hqi1 with ⟨_, _⟩
      rcases abs_le.mp hqj1 with ⟨_, _⟩
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at *
      · exact absurd rfl hij
      · have hy0 : (xTilde 0 0 t) 1 = 3 := by simp [xTilde, twoAgentCorridorTraj_apply]
        have hy1 : (xTilde 0 1 t) 1 = -3 := by simp [xTilde, twoAgentCorridorTraj_apply]
        linarith
      · have hy1 : (xTilde 1 1 t) 1 = -3 := by simp [xTilde, twoAgentCorridorTraj_apply]
        have hy0 : (xTilde 1 0 t) 1 = 3 := by simp [xTilde, twoAgentCorridorTraj_apply]
        linarith
      · exact absurd rfl hij
    · intro hcf
      have hdisj := hcf 0 1 (by decide) 0 ⟨le_rfl, zero_le_one⟩
      have hmem : !₂[-2, 3] ∈ planarBoxAgent.footprint (x 0 0) ∩
          planarBoxAgent.footprint (x 1 0) := by
        rw [planarBoxAgent_footprint]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · simp [x, twoAgentCorridorTraj_apply]
        · simp [x, twoAgentCorridorTraj_apply]
        · simp [x, twoAgentCorridorTraj_apply]
        · simp [x, twoAgentCorridorTraj_apply]
      exact Set.not_disjoint_iff.mpr ⟨!₂[-2, 3], hmem.1, hmem.2⟩ hdisj
    · exact absurd hsim.2.2 (by
        intro hcf
        have hdisj := hcf 0 1 (by decide) 0 ⟨le_rfl, zero_le_one⟩
        have hmem : !₂[-2, 3] ∈ planarBoxAgent.footprint (x 0 0) ∩
            planarBoxAgent.footprint (x 1 0) := by
          rw [planarBoxAgent_footprint]
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · simp [x, twoAgentCorridorTraj_apply]
          · simp [x, twoAgentCorridorTraj_apply]
          · simp [x, twoAgentCorridorTraj_apply]
          · simp [x, twoAgentCorridorTraj_apply]
        exact Set.not_disjoint_iff.mpr ⟨!₂[-2, 3], hmem.1, hmem.2⟩ hdisj)

end DistributedOpt

end Papers.arxiv_2605_02019
