module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Léa Ninite, Adrien Banse, Guillaume O.
   Berger, Raphaël M. Jungers, "Robust Optimal Control of Arbitrarily Switched Systems: A
   Path-Complete Framework", arXiv:2607.15055, https://arxiv.org/abs/2607.15055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.SwitchedBellman
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Problem Statement and Robust Bellman Inequalities

Formalization of the discrete-time switched optimal control problem statement and the
preliminary robust Bellman theory under arbitrary switching, stated over canonical
`PaperLib.Optimization.Control.SwitchedBellman` and `Mathlib` carriers under standard Lean
axioms.

## Main declarations

- **Standing carriers and notation**: `nonnegStateFun`, `modeIccEquivFin`, `modeIcc_nonempty`,
  `realCostENN`, `finiteHorizonCost` (with `_def`, `_zero`, `_succ`, `_succ_shift`, `_nonneg`).
- **Cost-to-go, closed-loop value, and optimal value**:
  `switchedCostToGo_ofReal_eq_of_summable`, `switchedCostToGo_ofReal_eq_top_iff_not_summable`,
  `finiteHorizonCost_le_switchedCostToGo`, `finiteHorizonCost_le_closedLoopValue`,
  `optimalValue_le_closedLoopValue_and_upper` (and real-valued `.toReal` counterparts), plus
  `closedLoopValue_modeIcc_eq` bridging mode indices `{1, ..., M}` with `Fin M`.
- **Robust Bellman equation**: `robustBellmanEquation` and `robustBellmanEquation_Icc`.
- **Robust Bellman inequality**: `RobustBellmanIneq` (with `_def`, `_iff`, `_iff_forall`),
  telescoping partial-sum bound `finiteHorizonCost_le_sub_of_robustBellmanIneq`,
  infinite-horizon summability and `tsum` bounds, and `robustBellmanInequality` (together with
  finiteness and `.toReal` counterparts).
- **Non-vacuity witness**: `scalarSwitchedBellman_witness` verifying both the robust Bellman
  equation and a strict robust Bellman inequality on a non-degenerate two-mode scalar system.

## Source correspondence

Formalizes `main.tex` (`arXiv:2607.15055v1`, lines 310–428):
- Standing notation and discrete-time switched system (`\label{sec:pb_statement}`,
  `\label{eq:switched_general}`): Section 1.
- Cost-to-go, closed-loop value, optimal value, and upper-bound goal
  (`\label{definition:cost_to_go_val_function_policy}`, `\label{def:optimal-value}`): Section 2.
- Robust Bellman equation (`\label{eq:robust_bellman_phi}`): Section 3.
- Robust Bellman inequality (`\label{prop:bellman-upper}`, `\label{eq:robust_bellman_upper}`):
  Section 4.
- Concrete two-mode scalar verification witness: Section 5.
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2607_15055

/-! ### Section 1: Standing Carriers and Notation -/

section NotationAndFiniteHorizon

/-- Set of nonnegative real-valued functions on `Fin n → ℝ`. -/
def nonnegStateFun (n : ℕ) : Set ((Fin n → ℝ) → ℝ) := { f | ∀ x, 0 ≤ f x }

theorem nonnegStateFun_def (n : ℕ) :
    nonnegStateFun n = { f : (Fin n → ℝ) → ℝ | ∀ x, 0 ≤ f x } := by rfl

@[simp, grind =]
theorem mem_nonnegStateFun_iff {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    f ∈ nonnegStateFun n ↔ ∀ x, 0 ≤ f x := by rfl

/-- Canonical equivalence identifying the integer mode range `{1, ..., M}` with `Fin M`. -/
def modeIccEquivFin (M : ℕ) : ↥(Finset.Icc (1 : ℕ) M) ≃ Fin M where
  toFun i := ⟨i.1 - 1, by have := Finset.mem_Icc.mp i.2; omega⟩
  invFun j := ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos j.1, j.isLt⟩⟩
  left_inv i := Subtype.ext (by have := Finset.mem_Icc.mp i.2; dsimp; omega)
  right_inv j := Fin.ext rfl

@[simp, grind =]
theorem coe_modeIccEquivFin (M : ℕ) (i : ↥(Finset.Icc (1 : ℕ) M)) :
    ((modeIccEquivFin M i : Fin M) : ℕ) = i.1 - 1 := by rfl

@[simp, grind =]
theorem coe_modeIccEquivFin_symm (M : ℕ) (j : Fin M) :
    ((modeIccEquivFin M).symm j : ℕ) = j.1 + 1 := by rfl

/-- When `M ≠ 0`, the mode range `Finset.Icc 1 M` is nonempty. -/
theorem modeIcc_nonempty (M : ℕ) [NeZero M] : (Finset.Icc (1 : ℕ) M).Nonempty :=
  ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero (NeZero.ne M)⟩⟩

/-- Extended-real lift `ENNReal.ofReal (c x u)` of a real-valued stage cost `c`. -/
def realCostENN {n m : ℕ} (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) :
    (Fin n → ℝ) → (Fin m → ℝ) → ℝ≥0∞ :=
  fun x u ↦ ENNReal.ofReal (c x u)

theorem realCostENN_def {n m : ℕ} (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) :
    realCostENN c = fun x u ↦ ENNReal.ofReal (c x u) := by rfl

@[simp, grind =]
theorem realCostENN_apply {n m : ℕ} (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : realCostENN c x u = ENNReal.ofReal (c x u) := by rfl

section FiniteHorizon
variable {M n m : ℕ} (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
  (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (φ : (Fin n → ℝ) → (Fin m → ℝ))
  (σ : ℕ → Fin M) (x : Fin n → ℝ)

/-- Finite-horizon real-valued cumulative stage cost over horizon `H` along the closed-loop
switched trajectory starting at `x` under policy `φ` and switching signal `σ`. -/
def finiteHorizonCost (H : ℕ) : ℝ :=
  ∑ k ∈ Finset.range H,
    c (Dynamics.closedLoopTrajectory f φ x σ k)
      (φ (Dynamics.closedLoopTrajectory f φ x σ k))

theorem finiteHorizonCost_def (H : ℕ) :
    finiteHorizonCost f c φ σ x H = ∑ k ∈ Finset.range H,
      c (Dynamics.closedLoopTrajectory f φ x σ k)
        (φ (Dynamics.closedLoopTrajectory f φ x σ k)) := by rfl

@[simp, grind =]
theorem finiteHorizonCost_zero : finiteHorizonCost f c φ σ x 0 = 0 := by
  simp [finiteHorizonCost_def]

theorem finiteHorizonCost_succ (H : ℕ) :
    finiteHorizonCost f c φ σ x (H + 1) = finiteHorizonCost f c φ σ x H +
      c (Dynamics.closedLoopTrajectory f φ x σ H)
        (φ (Dynamics.closedLoopTrajectory f φ x σ H)) := by
  rw [finiteHorizonCost_def, Finset.sum_range_succ, ← finiteHorizonCost_def]

private lemma closedLoopTrajectory_shift_step {Mode State Input : Type*}
    (g : Mode → State → Input → State) (ψ : State → Input)
    (y : State) (τ : ℕ → Mode) (k : ℕ) :
    Dynamics.closedLoopTrajectory g ψ y τ (k + 1) =
      Dynamics.closedLoopTrajectory g ψ (g (τ 0) y (ψ y)) (fun j ↦ τ (j + 1)) k := by
  rw [Nat.add_comm k 1, Dynamics.closedLoopTrajectory_add,
    Dynamics.closedLoopTrajectory_succ, Dynamics.closedLoopTrajectory_zero]
  congr 1; funext j; rw [Nat.add_comm 1 j]

/-- One-step Bellman split of `finiteHorizonCost` at time zero. -/
theorem finiteHorizonCost_succ_shift (H : ℕ) :
    finiteHorizonCost f c φ σ x (H + 1) = c x (φ x) +
      finiteHorizonCost f c φ (fun k ↦ σ (k + 1)) (f (σ 0) x (φ x)) H := by
  rw [finiteHorizonCost_def, Finset.sum_range_succ', Dynamics.closedLoopTrajectory_zero,
    add_comm, finiteHorizonCost_def]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [closedLoopTrajectory_shift_step]

/-- Nonnegativity of `finiteHorizonCost` when the stage cost `c` is everywhere nonnegative. -/
theorem finiteHorizonCost_nonneg (hc : ∀ y u, 0 ≤ c y u) (H : ℕ) :
    0 ≤ finiteHorizonCost f c φ σ x H := by
  rw [finiteHorizonCost_def]; exact Finset.sum_nonneg fun k _ ↦ hc _ _

end FiniteHorizon

end NotationAndFiniteHorizon

/-! ### Section 2: Cost-to-Go, Closed-Loop Value, and Optimal Value -/

section ValueFunctions

/-- Transporting closed-loop trajectories from `{1, ..., M}` to `Fin M` via `modeIccEquivFin`. -/
theorem closedLoopTrajectory_modeIcc_eq {M n m : ℕ}
    (fIcc : ↥(Finset.Icc (1 : ℕ) M) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (φ : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ)
    (σ : ℕ → ↥(Finset.Icc (1 : ℕ) M)) (k : ℕ) :
    Dynamics.closedLoopTrajectory fIcc φ x σ k =
      Dynamics.closedLoopTrajectory (fun i ↦ fIcc ((modeIccEquivFin M).symm i)) φ x
        (fun j ↦ modeIccEquivFin M (σ j)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Dynamics.closedLoopTrajectory_succ, Dynamics.closedLoopTrajectory_succ, ih,
      Equiv.symm_apply_apply]

/-- Transporting worst-case closed-loop values between `{1, ..., M}` and `Fin M` via
`modeIccEquivFin`. -/
theorem closedLoopValue_modeIcc_eq {M n m : ℕ}
    (fIcc : ↥(Finset.Icc (1 : ℕ) M) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (φ : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    Dynamics.closedLoopValue fIcc (realCostENN c) φ x =
      Dynamics.closedLoopValue
        (fun i ↦ fIcc ((modeIccEquivFin M).symm i)) (realCostENN c) φ x := by
  rw [Dynamics.closedLoopValue_def, Dynamics.closedLoopValue_def]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun σ ↦ ?_
    have hσ : Dynamics.switchedCostToGo fIcc (realCostENN c) φ σ x =
        Dynamics.switchedCostToGo (fun i ↦ fIcc ((modeIccEquivFin M).symm i)) (realCostENN c)
          φ (fun j ↦ modeIccEquivFin M (σ j)) x := by
      rw [Dynamics.switchedCostToGo_def, Dynamics.switchedCostToGo_def]
      exact tsum_congr fun k ↦ by rw [closedLoopTrajectory_modeIcc_eq]
    rw [hσ]
    exact le_iSup (fun τ ↦ Dynamics.switchedCostToGo
      (fun i ↦ fIcc ((modeIccEquivFin M).symm i)) (realCostENN c) φ τ x) _
  · refine iSup_le fun τ ↦ ?_
    have hτ : Dynamics.switchedCostToGo (fun i ↦ fIcc ((modeIccEquivFin M).symm i))
        (realCostENN c) φ τ x =
        Dynamics.switchedCostToGo fIcc (realCostENN c) φ
          (fun j ↦ (modeIccEquivFin M).symm (τ j)) x := by
      rw [Dynamics.switchedCostToGo_def, Dynamics.switchedCostToGo_def]
      exact tsum_congr fun k ↦ by
        rw [closedLoopTrajectory_modeIcc_eq]; simp only [Equiv.apply_symm_apply]
    rw [hτ]; exact le_iSup (fun σ ↦ Dynamics.switchedCostToGo fIcc (realCostENN c) φ σ x) _

section ValueBounds
variable {M n m : ℕ} (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
  (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (φ : (Fin n → ℝ) → (Fin m → ℝ))

/-- When the real stage costs along `σ` are summable, `Dynamics.switchedCostToGo` equals
`ENNReal.ofReal` of the real infinite series. -/
theorem switchedCostToGo_ofReal_eq_of_summable (hc : ∀ y u, 0 ≤ c y u)
    (σ : ℕ → Fin M) (x : Fin n → ℝ)
    (hs : Summable fun k : ℕ ↦
      c (Dynamics.closedLoopTrajectory f φ x σ k)
        (φ (Dynamics.closedLoopTrajectory f φ x σ k))) :
    Dynamics.switchedCostToGo f (realCostENN c) φ σ x =
      ENNReal.ofReal (∑' k : ℕ,
        c (Dynamics.closedLoopTrajectory f φ x σ k)
          (φ (Dynamics.closedLoopTrajectory f φ x σ k))) := by
  rw [Dynamics.switchedCostToGo_def]; simp only [realCostENN_apply]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hc _ _) hs).symm

/-- Finiteness of `Dynamics.switchedCostToGo` under summability of the real stage costs. -/
theorem switchedCostToGo_ofReal_ne_top_of_summable (hc : ∀ y u, 0 ≤ c y u)
    (σ : ℕ → Fin M) (x : Fin n → ℝ)
    (hs : Summable fun k : ℕ ↦
      c (Dynamics.closedLoopTrajectory f φ x σ k)
        (φ (Dynamics.closedLoopTrajectory f φ x σ k))) :
    Dynamics.switchedCostToGo f (realCostENN c) φ σ x ≠ ⊤ := by
  rw [switchedCostToGo_ofReal_eq_of_summable f c φ hc σ x hs]; exact ENNReal.ofReal_ne_top

/-- Under summability of the real stage costs, the `.toReal` value of `Dynamics.switchedCostToGo`
equals the real infinite sum. -/
theorem toReal_switchedCostToGo_ofReal_eq_of_summable (hc : ∀ y u, 0 ≤ c y u)
    (σ : ℕ → Fin M) (x : Fin n → ℝ)
    (hs : Summable fun k : ℕ ↦
      c (Dynamics.closedLoopTrajectory f φ x σ k)
        (φ (Dynamics.closedLoopTrajectory f φ x σ k))) :
    (Dynamics.switchedCostToGo f (realCostENN c) φ σ x).toReal =
      ∑' k : ℕ,
        c (Dynamics.closedLoopTrajectory f φ x σ k)
          (φ (Dynamics.closedLoopTrajectory f φ x σ k)) := by
  rw [switchedCostToGo_ofReal_eq_of_summable f c φ hc σ x hs]
  exact ENNReal.toReal_ofReal (tsum_nonneg fun k ↦ hc _ _)

/-- Equivalence between finiteness of `Dynamics.switchedCostToGo` and summability of the
nonnegative real stage costs along `σ`. -/
theorem switchedCostToGo_ofReal_ne_top_iff_summable (hc : ∀ y u, 0 ≤ c y u)
    (σ : ℕ → Fin M) (x : Fin n → ℝ) :
    Dynamics.switchedCostToGo f (realCostENN c) φ σ x ≠ ⊤ ↔
      Summable fun k : ℕ ↦
        c (Dynamics.closedLoopTrajectory f φ x σ k)
          (φ (Dynamics.closedLoopTrajectory f φ x σ k)) := by
  let g : ℕ → ℝ := fun k ↦
    c (Dynamics.closedLoopTrajectory f φ x σ k)
      (φ (Dynamics.closedLoopTrajectory f φ x σ k))
  constructor
  · intro hne
    have hnn : ∀ k, 0 ≤ g k := fun k ↦ hc _ _
    let gNN : ℕ → ℝ≥0 := fun k ↦ ⟨g k, hnn k⟩
    have hcoe : (∑' k : ℕ, (gNN k : ℝ≥0∞)) ≠ ⊤ := by
      have heq : (fun k : ℕ ↦ (gNN k : ℝ≥0∞)) =
          fun k ↦ realCostENN c (Dynamics.closedLoopTrajectory f φ x σ k)
            (φ (Dynamics.closedLoopTrajectory f φ x σ k)) := by
        funext k; rw [realCostENN_apply, ENNReal.ofReal_eq_coe_nnreal (hnn k)]; rfl
      rw [heq, ← Dynamics.switchedCostToGo_def]; exact hne
    exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hcoe)
  · intro hs; exact switchedCostToGo_ofReal_ne_top_of_summable f c φ hc σ x hs

/-- Divergence convention: `Dynamics.switchedCostToGo` equals `⊤` if and only if the real stage
cost series diverges. -/
theorem switchedCostToGo_ofReal_eq_top_iff_not_summable (hc : ∀ y u, 0 ≤ c y u)
    (σ : ℕ → Fin M) (x : Fin n → ℝ) :
    Dynamics.switchedCostToGo f (realCostENN c) φ σ x = ⊤ ↔
      ¬ Summable fun k : ℕ ↦
        c (Dynamics.closedLoopTrajectory f φ x σ k)
          (φ (Dynamics.closedLoopTrajectory f φ x σ k)) := by
  rw [← not_iff_not, not_not]; exact switchedCostToGo_ofReal_ne_top_iff_summable f c φ hc σ x

private lemma ofReal_sum_range_le (g : ℕ → ℝ) (H : ℕ) :
    ENNReal.ofReal (∑ k ∈ Finset.range H, g k) ≤ ∑ k ∈ Finset.range H, ENNReal.ofReal (g k) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact le_trans ENNReal.ofReal_add_le (add_le_add ih le_rfl)

/-- Every finite-horizon partial sum is bounded above in `ℝ≥0∞` by `Dynamics.switchedCostToGo`. -/
theorem finiteHorizonCost_le_switchedCostToGo (σ : ℕ → Fin M) (x : Fin n → ℝ) (H : ℕ) :
    ENNReal.ofReal (finiteHorizonCost f c φ σ x H) ≤
      Dynamics.switchedCostToGo f (realCostENN c) φ σ x := by
  rw [finiteHorizonCost_def, Dynamics.switchedCostToGo_eq_iSup_sum]
  refine le_trans (ofReal_sum_range_le _ H) ?_; simp only [realCostENN_apply]
  exact le_iSup (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
    ENNReal.ofReal (c (Dynamics.closedLoopTrajectory f φ x σ k)
      (φ (Dynamics.closedLoopTrajectory f φ x σ k)))) H

/-- Every finite-horizon partial sum is bounded above in `ℝ≥0∞` by `Dynamics.closedLoopValue`. -/
theorem finiteHorizonCost_le_closedLoopValue (σ : ℕ → Fin M) (x : Fin n → ℝ) (H : ℕ) :
    ENNReal.ofReal (finiteHorizonCost f c φ σ x H) ≤
      Dynamics.closedLoopValue f (realCostENN c) φ x :=
  le_trans (finiteHorizonCost_le_switchedCostToGo f c φ σ x H)
    (Dynamics.switchedCostToGo_le_closedLoopValue f (realCostENN c) φ σ x)

/-- Real-valued finite-horizon bound when `Dynamics.switchedCostToGo` is finite. -/
theorem finiteHorizonCost_le_toReal_switchedCostToGo (σ : ℕ → Fin M) (x : Fin n → ℝ) (H : ℕ)
    (hfin : Dynamics.switchedCostToGo f (realCostENN c) φ σ x ≠ ⊤) :
    finiteHorizonCost f c φ σ x H ≤
      (Dynamics.switchedCostToGo f (realCostENN c) φ σ x).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp (finiteHorizonCost_le_switchedCostToGo f c φ σ x H)

/-- Real-valued finite-horizon bound when `Dynamics.closedLoopValue` is finite. -/
theorem finiteHorizonCost_le_toReal_closedLoopValue (σ : ℕ → Fin M) (x : Fin n → ℝ) (H : ℕ)
    (hfin : Dynamics.closedLoopValue f (realCostENN c) φ x ≠ ⊤) :
    finiteHorizonCost f c φ σ x H ≤ (Dynamics.closedLoopValue f (realCostENN c) φ x).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp (finiteHorizonCost_le_closedLoopValue f c φ σ x H)

/-- Any upper bound `V x` on `Dynamics.closedLoopValue` for a fixed policy `φ` simultaneously
bounds `Dynamics.optimalValue` via `J⋆(x) ≤ J^φ(x) ≤ V(x)`. -/
theorem optimalValue_le_closedLoopValue_and_upper (V : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hV : Dynamics.closedLoopValue f (realCostENN c) φ x ≤ ENNReal.ofReal (V x)) :
    Dynamics.optimalValue f (realCostENN c) x ≤
      Dynamics.closedLoopValue f (realCostENN c) φ x ∧
      Dynamics.closedLoopValue f (realCostENN c) φ x ≤ ENNReal.ofReal (V x) :=
  ⟨Dynamics.optimalValue_le_closedLoopValue f (realCostENN c) φ x, hV⟩

/-- Real-valued `.toReal` counterpart of `optimalValue_le_closedLoopValue_and_upper`. -/
theorem toReal_optimalValue_le_closedLoopValue_and_upper (V : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hV_nn : 0 ≤ V x)
    (hV : Dynamics.closedLoopValue f (realCostENN c) φ x ≤ ENNReal.ofReal (V x)) :
    (Dynamics.optimalValue f (realCostENN c) x).toReal ≤
      (Dynamics.closedLoopValue f (realCostENN c) φ x).toReal ∧
      (Dynamics.closedLoopValue f (realCostENN c) φ x).toReal ≤ V x := by
  have hfin : Dynamics.closedLoopValue f (realCostENN c) φ x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV
  exact ⟨ENNReal.toReal_mono hfin
      (Dynamics.optimalValue_le_closedLoopValue f (realCostENN c) φ x),
    ENNReal.toReal_le_of_le_ofReal hV_nn hV⟩

end ValueBounds

end ValueFunctions

/-! ### Section 3: Robust Bellman Equation -/

section RobustBellmanEquation

/-- **Robust Bellman equation**: for any nonempty mode set `Fin M` (`NeZero M`) and stationary
feedback policy `φ`, `Dynamics.closedLoopValue` satisfies the worst-case dynamic programming
identity `J^φ(x) = c(x, φ(x)) + max_{i ∈ Fin M} J^φ(f i x (φ x))` in `ℝ≥0∞`. -/
theorem robustBellmanEquation {M n m : ℕ} [NeZero M]
    (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (φ : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    Dynamics.closedLoopValue f (realCostENN c) φ x = realCostENN c x (φ x) +
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin M ↦ Dynamics.closedLoopValue f (realCostENN c) φ (f i x (φ x))) := by
  rw [Dynamics.closedLoopValue_eq_bellman, Finset.sup'_univ_eq_ciSup]

/-- **Robust Bellman equation** indexed directly over the integer mode set `{1, ..., M}`. -/
theorem robustBellmanEquation_Icc {M n m : ℕ} [NeZero M]
    (fIcc : ↥(Finset.Icc (1 : ℕ) M) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (φ : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    Dynamics.closedLoopValue fIcc (realCostENN c) φ x = realCostENN c x (φ x) +
      (Finset.Icc (1 : ℕ) M).attach.sup' (modeIcc_nonempty M).attach
        (fun i ↦ Dynamics.closedLoopValue fIcc (realCostENN c) φ (fIcc i x (φ x))) := by
  have : Nonempty ↥(Finset.Icc (1 : ℕ) M) :=
    ⟨⟨(modeIcc_nonempty M).choose, (modeIcc_nonempty M).choose_spec⟩⟩
  rw [Dynamics.closedLoopValue_eq_bellman]
  congr 1; refine le_antisymm ?_ ?_
  · refine iSup_le fun i ↦ Finset.le_sup' (fun j : ↥(Finset.Icc (1 : ℕ) M) ↦
      Dynamics.closedLoopValue fIcc (realCostENN c) φ (fIcc j x (φ x))) (Finset.mem_attach _ i)
  · refine Finset.sup'_le _ _ fun i _ ↦ le_iSup (fun j : ↥(Finset.Icc (1 : ℕ) M) ↦
      Dynamics.closedLoopValue fIcc (realCostENN c) φ (fIcc j x (φ x))) i

end RobustBellmanEquation

/-! ### Section 4: Robust Bellman Inequality -/

section RobustBellmanInequality
variable {M n m : ℕ} [NeZero M]
  (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
  (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (φ : (Fin n → ℝ) → (Fin m → ℝ)) (V : (Fin n → ℝ) → ℝ)

/-- Pointwise robust Bellman inequality for a real-valued certificate function
`V : (Fin n → ℝ) → ℝ` with respect to switched dynamics `f`, stage cost `c`, and policy `φ`. -/
def RobustBellmanIneq : Prop :=
  ∀ x : Fin n → ℝ,
    c x (φ x) + Finset.univ.sup' Finset.univ_nonempty (fun i : Fin M ↦ V (f i x (φ x))) ≤ V x

theorem robustBellmanIneq_def :
    RobustBellmanIneq f c φ V = (∀ x : Fin n → ℝ,
      c x (φ x) + Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin M ↦ V (f i x (φ x))) ≤ V x) := by rfl

@[grind =]
theorem robustBellmanIneq_iff :
    RobustBellmanIneq f c φ V ↔ ∀ x : Fin n → ℝ,
      c x (φ x) + Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin M ↦ V (f i x (φ x))) ≤ V x := by rfl

/-- Characterization of `RobustBellmanIneq` by mode-wise inequalities across all `i : Fin M`. -/
theorem robustBellmanIneq_iff_forall :
    RobustBellmanIneq f c φ V ↔
      ∀ (x : Fin n → ℝ) (i : Fin M), c x (φ x) + V (f i x (φ x)) ≤ V x := by
  rw [robustBellmanIneq_iff]; refine forall_congr' fun x ↦ ⟨fun hx i ↦ ?_, fun hx ↦ ?_⟩
  · exact le_trans (add_le_add le_rfl
      (Finset.le_sup' (fun j ↦ V (f j x (φ x))) (Finset.mem_univ i))) hx
  · have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin M ↦ V (f i x (φ x))) ≤
        V x - c x (φ x) := Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by linarith [hx i]
    linarith

/-- Telescoping finite-horizon upper bound under `RobustBellmanIneq`:
`∑_{k=0}^{H-1} c(x_k, φ(x_k)) ≤ V(x) - V(x_H)`. -/
theorem finiteHorizonCost_le_sub_of_robustBellmanIneq (hV : RobustBellmanIneq f c φ V)
    (σ : ℕ → Fin M) (x : Fin n → ℝ) (H : ℕ) :
    finiteHorizonCost f c φ σ x H ≤ V x - V (Dynamics.closedLoopTrajectory f φ x σ H) := by
  have hstep : ∀ k : ℕ,
      c (Dynamics.closedLoopTrajectory f φ x σ k) (φ (Dynamics.closedLoopTrajectory f φ x σ k)) ≤
        V (Dynamics.closedLoopTrajectory f φ x σ k) -
          V (Dynamics.closedLoopTrajectory f φ x σ (k + 1)) := fun k ↦ by
    have hk := (robustBellmanIneq_iff_forall f c φ V).mp hV
      (Dynamics.closedLoopTrajectory f φ x σ k) (σ k)
    rw [Dynamics.closedLoopTrajectory_succ]; linarith
  calc finiteHorizonCost f c φ σ x H
      = ∑ k ∈ Finset.range H, c (Dynamics.closedLoopTrajectory f φ x σ k)
          (φ (Dynamics.closedLoopTrajectory f φ x σ k)) := finiteHorizonCost_def f c φ σ x H
    _ ≤ ∑ k ∈ Finset.range H, (V (Dynamics.closedLoopTrajectory f φ x σ k) -
          V (Dynamics.closedLoopTrajectory f φ x σ (k + 1))) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = V (Dynamics.closedLoopTrajectory f φ x σ 0) -
          V (Dynamics.closedLoopTrajectory f φ x σ H) :=
        Finset.sum_range_sub' (fun k ↦ V (Dynamics.closedLoopTrajectory f φ x σ k)) H
    _ = V x - V (Dynamics.closedLoopTrajectory f φ x σ H) := by
        rw [Dynamics.closedLoopTrajectory_zero]

/-- Finite-horizon cost upper bound by `V x` when `V` is nonnegative and satisfies
`RobustBellmanIneq`. -/
theorem finiteHorizonCost_le_of_robustBellmanIneq (hV_nn : ∀ y, 0 ≤ V y)
    (hV : RobustBellmanIneq f c φ V) (σ : ℕ → Fin M) (x : Fin n → ℝ) (H : ℕ) :
    finiteHorizonCost f c φ σ x H ≤ V x := by
  linarith [finiteHorizonCost_le_sub_of_robustBellmanIneq f c φ V hV σ x H,
    hV_nn (Dynamics.closedLoopTrajectory f φ x σ H)]

/-- Summability of real stage costs along every switching signal `σ` under a nonnegative
`RobustBellmanIneq` certificate. -/
theorem summable_cost_of_robustBellmanIneq (hc : ∀ y u, 0 ≤ c y u) (hV_nn : ∀ y, 0 ≤ V y)
    (hV : RobustBellmanIneq f c φ V) (σ : ℕ → Fin M) (x : Fin n → ℝ) :
    Summable fun k : ℕ ↦
      c (Dynamics.closedLoopTrajectory f φ x σ k) (φ (Dynamics.closedLoopTrajectory f φ x σ k)) :=
  summable_of_sum_range_le (fun _ ↦ hc _ _)
    (fun H ↦ finiteHorizonCost_le_of_robustBellmanIneq f c φ V hV_nn hV σ x H)

/-- Infinite-horizon real `tsum` bound along any switching signal `σ` under a nonnegative
`RobustBellmanIneq` certificate. -/
theorem tsum_cost_le_of_robustBellmanIneq (hc : ∀ y u, 0 ≤ c y u) (hV_nn : ∀ y, 0 ≤ V y)
    (hV : RobustBellmanIneq f c φ V) (σ : ℕ → Fin M) (x : Fin n → ℝ) :
    ∑' k : ℕ, c (Dynamics.closedLoopTrajectory f φ x σ k)
      (φ (Dynamics.closedLoopTrajectory f φ x σ k)) ≤ V x :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ hc _ _)
    (fun H ↦ finiteHorizonCost_le_of_robustBellmanIneq f c φ V hV_nn hV σ x H)

/-- Cost-to-go upper bound `J^φ_σ(x) ≤ ENNReal.ofReal (V x)` under a nonnegative
`RobustBellmanIneq` certificate. -/
theorem switchedCostToGo_ofReal_le_of_robustBellmanIneq (hc : ∀ y u, 0 ≤ c y u)
    (hV_nn : ∀ y, 0 ≤ V y) (hV : RobustBellmanIneq f c φ V)
    (σ : ℕ → Fin M) (x : Fin n → ℝ) :
    Dynamics.switchedCostToGo f (realCostENN c) φ σ x ≤ ENNReal.ofReal (V x) := by
  rw [switchedCostToGo_ofReal_eq_of_summable f c φ hc σ x
    (summable_cost_of_robustBellmanIneq f c φ V hc hV_nn hV σ x)]
  exact ENNReal.ofReal_le_ofReal (tsum_cost_le_of_robustBellmanIneq f c φ V hc hV_nn hV σ x)

/-- **Robust Bellman inequality**: any nonnegative function `V` satisfying `RobustBellmanIneq`
bounds the worst-case closed-loop value function `Dynamics.closedLoopValue` everywhere. -/
theorem robustBellmanInequality (hc : ∀ y u, 0 ≤ c y u) (hV_nn : ∀ y, 0 ≤ V y)
    (hV : RobustBellmanIneq f c φ V) (x : Fin n → ℝ) :
    Dynamics.closedLoopValue f (realCostENN c) φ x ≤ ENNReal.ofReal (V x) := by
  rw [Dynamics.closedLoopValue_def]
  exact iSup_le fun σ ↦ switchedCostToGo_ofReal_le_of_robustBellmanIneq f c φ V hc hV_nn hV σ x

/-- Finiteness of `Dynamics.closedLoopValue` under a nonnegative `RobustBellmanIneq`
certificate. -/
theorem closedLoopValue_ne_top_of_robustBellmanIneq (hc : ∀ y u, 0 ≤ c y u)
    (hV_nn : ∀ y, 0 ≤ V y) (hV : RobustBellmanIneq f c φ V) (x : Fin n → ℝ) :
    Dynamics.closedLoopValue f (realCostENN c) φ x ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (robustBellmanInequality f c φ V hc hV_nn hV x)

/-- Real-valued closed-loop value upper bound `(Dynamics.closedLoopValue ...).toReal ≤ V x` under
a nonnegative `RobustBellmanIneq` certificate. -/
theorem toReal_closedLoopValue_le_of_robustBellmanIneq (hc : ∀ y u, 0 ≤ c y u)
    (hV_nn : ∀ y, 0 ≤ V y) (hV : RobustBellmanIneq f c φ V) (x : Fin n → ℝ) :
    (Dynamics.closedLoopValue f (realCostENN c) φ x).toReal ≤ V x :=
  ENNReal.toReal_le_of_le_ofReal (hV_nn x) (robustBellmanInequality f c φ V hc hV_nn hV x)

/-- Optimal value upper bound under a nonnegative `RobustBellmanIneq` certificate. -/
theorem optimalValue_le_of_robustBellmanIneq (hc : ∀ y u, 0 ≤ c y u) (hV_nn : ∀ y, 0 ≤ V y)
    (hV : RobustBellmanIneq f c φ V) (x : Fin n → ℝ) :
    Dynamics.optimalValue f (realCostENN c) x ≤ ENNReal.ofReal (V x) :=
  le_trans (Dynamics.optimalValue_le_closedLoopValue f (realCostENN c) φ x)
    (robustBellmanInequality f c φ V hc hV_nn hV x)

end RobustBellmanInequality

/-! ### Section 5: Non-Vacuity Witness -/

section Witness

/-- Non-vacuity witness on a two-mode scalar switched system with nonzero linear feedback
`φ(x) = -x / 4` and quadratic stage cost `c(x, u) = x ^ 2 + u ^ 2`:
both `RobustBellmanIneq` (for `V(x) = 2 x ^ 2`) and the exact closed-loop value formula
`J^φ(x) = 17 / 12 * x ^ 2` hold simultaneously, satisfying the robust Bellman equation and
strict Bellman upper bound. -/
theorem scalarSwitchedBellman_witness :
    let f : Fin 2 → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun i x u _ ↦
      if i = 0 then (3 / 4 : ℝ) * x 0 + u 0 else (-1 / 4 : ℝ) * x 0 + u 0
    let c : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun x u ↦ (x 0) ^ 2 + (u 0) ^ 2
    let φ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ (-1 / 4 : ℝ) * x 0
    let V : (Fin 1 → ℝ) → ℝ := fun x ↦ 2 * (x 0) ^ 2
    (∀ y u, 0 ≤ c y u) ∧ V ∈ nonnegStateFun 1 ∧ RobustBellmanIneq f c φ V ∧
      (∀ x : Fin 1 → ℝ, Dynamics.closedLoopValue f (realCostENN c) φ x =
        ENNReal.ofReal ((17 / 12 : ℝ) * (x 0) ^ 2)) ∧
      (∀ x : Fin 1 → ℝ, Dynamics.closedLoopValue f (realCostENN c) φ x =
        realCostENN c x (φ x) + Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦
          Dynamics.closedLoopValue f (realCostENN c) φ (f i x (φ x)))) ∧
      (∀ x : Fin 1 → ℝ, (Dynamics.closedLoopValue f (realCostENN c) φ x).toReal ≤ V x) := by
  intro f c φ V
  have hfin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  have hc : ∀ y u, 0 ≤ c y u := fun y u ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hV_mem : V ∈ nonnegStateFun 1 :=
    (mem_nonnegStateFun_iff V).mpr fun x ↦ mul_nonneg (by norm_num) (sq_nonneg _)
  have hV_ineq : RobustBellmanIneq f c φ V := by
    rw [robustBellmanIneq_iff_forall]; intro x i
    rcases hfin2 i with rfl | rfl <;> simp only [f, c, φ, V] <;> norm_num <;>
      nlinarith [sq_nonneg (x 0)]
  have htraj : ∀ (x : Fin 1 → ℝ) (σ : ℕ → Fin 2) (k : ℕ),
      (Dynamics.closedLoopTrajectory f φ x σ k 0) ^ 2 = (1 / 4 : ℝ) ^ k * (x 0) ^ 2 := by
    intro x σ k; induction k with
    | zero => simp [Dynamics.closedLoopTrajectory_zero]
    | succ k ih =>
      rw [Dynamics.closedLoopTrajectory_succ]
      have hstep : (f (σ k) (Dynamics.closedLoopTrajectory f φ x σ k)
          (φ (Dynamics.closedLoopTrajectory f φ x σ k)) 0) ^ 2 =
          (1 / 4 : ℝ) * (Dynamics.closedLoopTrajectory f φ x σ k 0) ^ 2 := by
        rcases hfin2 (σ k) with hσ | hσ <;> simp only [hσ, f, φ] <;> norm_num <;> ring
      rw [hstep, ih]; ring
  have hstage : ∀ (x : Fin 1 → ℝ) (σ : ℕ → Fin 2) (k : ℕ),
      c (Dynamics.closedLoopTrajectory f φ x σ k)
        (φ (Dynamics.closedLoopTrajectory f φ x σ k)) =
        (17 / 16 : ℝ) * (x 0) ^ 2 * (1 / 4 : ℝ) ^ k := by
    intro x σ k
    have hcf : c (Dynamics.closedLoopTrajectory f φ x σ k)
        (φ (Dynamics.closedLoopTrajectory f φ x σ k)) =
        (17 / 16 : ℝ) * (Dynamics.closedLoopTrajectory f φ x σ k 0) ^ 2 := by
      dsimp only [c, φ]; ring
    rw [hcf, htraj x σ k]; ring
  have hval : ∀ x : Fin 1 → ℝ, Dynamics.closedLoopValue f (realCostENN c) φ x =
      ENNReal.ofReal ((17 / 12 : ℝ) * (x 0) ^ 2) := by
    intro x
    have hgeom : Summable fun k : ℕ ↦ (1 / 4 : ℝ) ^ k :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hsum_cost : ∀ σ : ℕ → Fin 2, Summable fun k : ℕ ↦
        c (Dynamics.closedLoopTrajectory f φ x σ k)
          (φ (Dynamics.closedLoopTrajectory f φ x σ k)) := fun σ ↦ by
      simp_rw [hstage]; exact hgeom.mul_left ((17 / 16 : ℝ) * (x 0) ^ 2)
    have htsum : ∀ σ : ℕ → Fin 2, (∑' k : ℕ, c (Dynamics.closedLoopTrajectory f φ x σ k)
        (φ (Dynamics.closedLoopTrajectory f φ x σ k))) = (17 / 12 : ℝ) * (x 0) ^ 2 := fun σ ↦ by
      simp_rw [hstage, tsum_mul_left,
        tsum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)]
      ring
    have hctg : ∀ σ : ℕ → Fin 2, Dynamics.switchedCostToGo f (realCostENN c) φ σ x =
        ENNReal.ofReal ((17 / 12 : ℝ) * (x 0) ^ 2) := fun σ ↦ by
      rw [switchedCostToGo_ofReal_eq_of_summable f c φ hc σ x (hsum_cost σ), htsum σ]
    rw [Dynamics.closedLoopValue_def]; simp_rw [hctg]; exact ciSup_const
  refine ⟨hc, hV_mem, hV_ineq, hval, ?_, ?_⟩
  · exact fun x ↦ robustBellmanEquation f c φ x
  · exact fun x ↦ toReal_closedLoopValue_le_of_robustBellmanIneq f c φ V hc
      ((mem_nonnegStateFun_iff V).mp hV_mem) hV_ineq x

end Witness

end Papers.arxiv_2607_15055
