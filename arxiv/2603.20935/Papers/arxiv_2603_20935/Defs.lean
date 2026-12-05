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

public import PaperLib.Analysis.Calculus.VectorCalculus.Operators
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.Calculus.PeriodicExtension.Gluing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Function.Floor

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-!
# Core Definitions for Switched Control-Affine Systems and Contraction

Shared definitions and basic API for `arXiv:2603.20935v3` (*Periodic solutions of nonlinear
control systems with switching: a Lie-algebraic and contraction approach*):

## Main declarations

* `driftlessVectorField`: switched vector fields `f_k` `\eqref{f_k}` built from canonical
  `ODE.controlAffineField` (`PaperLib.Analysis.ODE.ControlBarrier`).
* `cumWeight`, `switchSubinterval`, `piecewiseVectorField`, `bangBangControl`,
  `periodicExtension`: normalized switching weight partition, bang-bang input `\eqref{u_bangbang}`,
  and `\tau`-periodic extension.
* `IsSwitchedSolution`, `isSwitchedSolution_iff_integral`, `isSwitchedSolution_iff_ae_hasDerivAt`,
  `HasFlowValue`, `HasSwitchedFlow`, `exists_isSwitchedSolution_iff_hasSwitchedFlow`,
  `hasSwitchedFlow_fixed_iff`: switched ODE solutions, Carathéodory characterizations, and
  left-to-right flow-composition characterization `\eqref{flows}`.
* `jacobianMatrix`, `divergence`, `IsLyapunovLMI`: spatial Jacobian, divergence, and uniform
  Lyapunov LMI `\eqref{Lyapunov_LMI}` / `\eqref{LMI_f0}` (Remark 3 `\label{rem3}`).

## Source correspondence (`BCHD_periodic_preprint_revised.tex`, `arXiv:2603.20935v3`)

* Section 2 (`\label{sec_problem}`, `L91-137`): `\eqref{cs_affine}`, `\eqref{u_bangbang}`,
  `\eqref{f_k}`, `\eqref{cs_driftless}`, `\eqref{flows}`.
* Section 3 (`\label{sec_results}`, `L418-439`): Remark 3 (`\label{rem3}`, `\eqref{Lyapunov_LMI}`,
  `\eqref{LMI_f0}`).

## Formalization notes

* `L100-105` define `\alpha_k` as increasing breakpoints while `L136`, `\eqref{F_general}`
  (`L198-206`), `\eqref{F2}`--`\eqref{Fk}`, `\eqref{control_parameters}` (`L523`), Table 1
  (`L542-545`), and `L570` treat `\alpha_k > 0` (`\sum \alpha_k = 1`) as subinterval duration
  weights; `cumWeight` uses normalized duration weights.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Matrix MatrixOrder Topology

namespace Papers.arxiv_2603_20935

noncomputable section

/-! ### 1. Control-Affine Systems and Normalized Switching Partitions -/

section ControlAffine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Switched vector fields `f_k(x) = f₀(x) + ∑ j, (uSeq k j) • g j x` (`\eqref{f_k}`). -/
def driftlessVectorField {m N : ℕ} (f₀ : E → E) (g : Fin m → E → E)
    (uSeq : Fin N → Fin m → ℝ) (k : Fin N) (x : E) : E :=
  ODE.controlAffineField f₀ g (uSeq k) x

/-- Definitional expansion of `driftlessVectorField`. -/
theorem driftlessVectorField_def {m N : ℕ} (f₀ : E → E) (g : Fin m → E → E)
    (uSeq : Fin N → Fin m → ℝ) (k : Fin N) :
    driftlessVectorField f₀ g uSeq k = ODE.controlAffineField f₀ g (uSeq k) := by
  rfl

@[simp]
theorem driftlessVectorField_apply {m N : ℕ} (f₀ : E → E) (g : Fin m → E → E)
    (uSeq : Fin N → Fin m → ℝ) (k : Fin N) (x : E) :
    driftlessVectorField f₀ g uSeq k x = f₀ x + ∑ j : Fin m, uSeq k j • g j x := by
  rfl

/-- `ODE.controlAffineField f₀ g u` is differentiable wherever `f₀` and each `g j` are. -/
theorem differentiableAt_controlAffineField {m : ℕ} {f₀ : E → E} {g : Fin m → E → E}
    {x : E} (hf₀ : DifferentiableAt ℝ f₀ x) (hg : ∀ j, DifferentiableAt ℝ (g j) x)
    (u : Fin m → ℝ) :
    DifferentiableAt ℝ (ODE.controlAffineField f₀ g u) x :=
  hf₀.fun_add (.fun_sum fun j _ ↦ (hg j).const_smul (u j))

/-- Fréchet derivative of `ODE.controlAffineField f₀ g u`. -/
theorem fderiv_controlAffineField {m : ℕ} {f₀ : E → E} {g : Fin m → E → E}
    {x : E} (hf₀ : DifferentiableAt ℝ f₀ x) (hg : ∀ j, DifferentiableAt ℝ (g j) x)
    (u : Fin m → ℝ) :
    fderiv ℝ (ODE.controlAffineField f₀ g u) x =
      fderiv ℝ f₀ x + ∑ j : Fin m, u j • fderiv ℝ (g j) x := by
  have hsum : DifferentiableAt ℝ (fun y ↦ ∑ j : Fin m, u j • g j y) x :=
    .fun_sum fun j _ ↦ (hg j).const_smul (u j)
  have hfin : ODE.controlAffineField f₀ g u =
      f₀ + fun y ↦ ∑ j : Fin m, u j • g j y := rfl
  rw [hfin, fderiv_add hf₀ hsum]
  congr 1
  have hfuns : ∀ j : Fin m, DifferentiableAt ℝ (fun y ↦ u j • g j y) x :=
    fun j ↦ (hg j).const_smul (u j)
  rw [fderiv_fun_sum (fun j _ ↦ hfuns j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact fderiv_const_smul (hg j) (u j)

/-- When every control vector field `g j` is constant, `fderiv ℝ (ODE.controlAffineField f₀ g u)`
equals `fderiv ℝ f₀`. -/
theorem fderiv_controlAffineField_of_const {m : ℕ} {f₀ : E → E} {g : Fin m → E → E}
    {c : Fin m → E} (hg : ∀ j x, g j x = c j) (x : E) (u : Fin m → ℝ) :
    fderiv ℝ (ODE.controlAffineField f₀ g u) x = fderiv ℝ f₀ x := by
  have hfun : ODE.controlAffineField f₀ g u =
      fun y ↦ f₀ y + ∑ j : Fin m, u j • c j := by
    ext y; simp [hg]
  rw [hfun, fderiv_add_const]

/-- Real-analyticity of `ODE.controlAffineField f₀ g u` from analyticity of `f₀` and `g`. -/
theorem analyticOnNhd_controlAffineField {m : ℕ} {f₀ : E → E} {g : Fin m → E → E}
    {D : Set E} (hf₀ : AnalyticOnNhd ℝ f₀ D) (hg : ∀ j, AnalyticOnNhd ℝ (g j) D)
    (u : Fin m → ℝ) :
    AnalyticOnNhd ℝ (ODE.controlAffineField f₀ g u) D := by
  intro x hx
  have hsum : AnalyticAt ℝ (fun y ↦ ∑ j : Fin m, u j • g j y) x :=
    Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ analyticAt_const.smul (hg j x hx)
  exact (hf₀ x hx).add hsum

/-- `C^r`-regularity of `ODE.controlAffineField f₀ g u` on `D`. -/
theorem contDiffOn_controlAffineField {m : ℕ} {r : ℕ∞ω} {f₀ : E → E} {g : Fin m → E → E}
    {D : Set E} (hf₀ : ContDiffOn ℝ r f₀ D) (hg : ∀ j, ContDiffOn ℝ r (g j) D)
    (u : Fin m → ℝ) :
    ContDiffOn ℝ r (ODE.controlAffineField f₀ g u) D := by
  have hsum : ContDiffOn ℝ r (fun y ↦ ∑ j : Fin m, u j • g j y) D :=
    ContDiffOn.sum fun j _ ↦ contDiffOn_const.smul (hg j)
  exact hf₀.add hsum

end ControlAffine

section Partition

/-- Cumulative switching weight `cumWeight α k = ∑_{j < k} α j`.
For positive weights summing to `1`, `cumWeight α 0 = 0`, `cumWeight α N = 1`, and
`cumWeight α (k + 1) - cumWeight α k = α k`. -/
def cumWeight {N : ℕ} (α : Fin N → ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin N, if (j : ℕ) < k then α j else 0

/-- Definitional expansion of `cumWeight`. -/
theorem cumWeight_def {N : ℕ} (α : Fin N → ℝ) (k : ℕ) :
    cumWeight α k = ∑ j : Fin N, if (j : ℕ) < k then α j else 0 := by
  rfl

@[simp]
theorem cumWeight_zero {N : ℕ} (α : Fin N → ℝ) : cumWeight α 0 = 0 := by
  simp [cumWeight]

@[simp]
theorem cumWeight_of_ge {N : ℕ} (α : Fin N → ℝ) {k : ℕ} (hk : N ≤ k) :
    cumWeight α k = ∑ j : Fin N, α j := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le j.isLt hk) h]

/-- Total cumulative weight equals `1` when weights sum to `1`. -/
theorem cumWeight_self_of_sum_eq_one {N : ℕ} {α : Fin N → ℝ} (hsum : ∑ j, α j = 1) :
    cumWeight α N = 1 := by
  rw [cumWeight_of_ge α le_rfl, hsum]

/-- Increment law for cumulative weights. -/
theorem cumWeight_succ {N : ℕ} (α : Fin N → ℝ) (k : Fin N) :
    cumWeight α ((k : ℕ) + 1) = cumWeight α k + α k := by
  classical
  have hdiff : ∀ j : Fin N,
      (if (j : ℕ) < (k : ℕ) + 1 then α j else 0) =
        (if (j : ℕ) < (k : ℕ) then α j else 0) + (if j = k then α j else 0) := fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hjk (Fin.ext h)
      have hlt : ((j : ℕ) < (k : ℕ) + 1) ↔ ((j : ℕ) < (k : ℕ)) := by omega
      simp [hjk, hlt]
  simp only [cumWeight, hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Nonnegativity of `cumWeight` for nonnegative weights. -/
theorem cumWeight_nonneg {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, 0 ≤ α j) (k : ℕ) :
    0 ≤ cumWeight α k :=
  Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hα j; exact le_rfl]

/-- Monotonicity of `cumWeight` for nonnegative weights. -/
theorem cumWeight_mono {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, 0 ≤ α j) {a b : ℕ} (hab : a ≤ b) :
    cumWeight α a ≤ cumWeight α b := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with ha hb hb
  · exact le_rfl
  · omega
  · exact hα j
  · exact le_rfl

/-- Strict monotonicity of `cumWeight` up to `N` for positive weights. -/
theorem cumWeight_strictMono_le {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, 0 < α j)
    {a b : ℕ} (hab : a < b) (hb : b ≤ N) :
    cumWeight α a < cumWeight α b := by
  have haN : a < N := lt_of_lt_of_le hab hb
  have hstep : cumWeight α a < cumWeight α (a + 1) := by
    rw [cumWeight_succ α ⟨a, haN⟩]
    exact lt_add_of_pos_right _ (hα ⟨a, haN⟩)
  exact hstep.trans_le (cumWeight_mono (fun j ↦ (hα j).le) hab)

/-- Upper bound `cumWeight α k ≤ 1` when weights are nonnegative and sum to `1`. -/
theorem cumWeight_le_one {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, 0 ≤ α j) (hsum : ∑ j, α j = 1)
    (k : ℕ) : cumWeight α k ≤ 1 := by
  calc
    cumWeight α k ≤ ∑ j : Fin N, α j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs <;> [exact le_rfl; exact hα j]
    _ = 1 := hsum

/-- Switching subinterval `I_k` on `[0, τ]`: half-open `[t_k, t_{k+1})` for `k + 1 < N` and
closed `[t_{N-1}, t_N]` for the last block (`k + 1 = N`). -/
def switchSubinterval {N : ℕ} (α : Fin N → ℝ) (τ : ℝ) (k : Fin N) : Set ℝ :=
  if (k : ℕ) + 1 = N then
    Icc (cumWeight α k * τ) (cumWeight α ((k : ℕ) + 1) * τ)
  else
    Ico (cumWeight α k * τ) (cumWeight α ((k : ℕ) + 1) * τ)

/-- Definitional expansion of `switchSubinterval`. -/
theorem switchSubinterval_def {N : ℕ} (α : Fin N → ℝ) (τ : ℝ) (k : Fin N) :
    switchSubinterval α τ k =
      if (k : ℕ) + 1 = N then
        Icc (cumWeight α k * τ) (cumWeight α ((k : ℕ) + 1) * τ)
      else
        Ico (cumWeight α k * τ) (cumWeight α ((k : ℕ) + 1) * τ) := by
  rfl

/-- Measurability of every switching subinterval. -/
theorem measurableSet_switchSubinterval {N : ℕ} (α : Fin N → ℝ) (τ : ℝ) (k : Fin N) :
    MeasurableSet (switchSubinterval α τ k) := by
  dsimp [switchSubinterval]
  split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico]

/-- Every switching subinterval lies in `[0, τ]`. -/
theorem switchSubinterval_subset_Icc {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, 0 ≤ α j)
    (hsum : ∑ j, α j = 1) {τ : ℝ} (hτ : 0 ≤ τ) (k : Fin N) :
    switchSubinterval α τ k ⊆ Icc 0 τ := by
  intro t ht
  have h1 : cumWeight α k * τ ≤ t := by
    dsimp [switchSubinterval] at ht
    split_ifs at ht <;> exact ht.1
  have h2 : t ≤ cumWeight α ((k : ℕ) + 1) * τ := by
    dsimp [switchSubinterval] at ht
    split_ifs at ht <;> [exact ht.2; exact ht.2.le]
  exact ⟨(mul_nonneg (cumWeight_nonneg hα k) hτ).trans h1,
    h2.trans (mul_le_of_le_one_left hτ (cumWeight_le_one hα hsum _))⟩

/-- Switching subintervals are pairwise disjoint. -/
theorem pairwiseDisjoint_switchSubinterval {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, 0 ≤ α j)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    Set.PairwiseDisjoint Set.univ (switchSubinterval α τ) := by
  intro i _ j _ hij
  rw [Function.onFun, Set.disjoint_left]
  intro t hti htj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · have hi_not_last : (i : ℕ) + 1 ≠ N := by have := j.isLt; omega
    dsimp [switchSubinterval] at hti htj
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi_not_last)] at hti
    have hj_low : cumWeight α j * τ ≤ t := by
      split_ifs at htj <;> exact htj.1
    have hmono : cumWeight α ((i : ℕ) + 1) * τ ≤ cumWeight α j * τ :=
      mul_le_mul_of_nonneg_right (cumWeight_mono hα hlt) hτ
    linarith [hti.2]
  · have hj_not_last : (j : ℕ) + 1 ≠ N := by have := i.isLt; omega
    dsimp [switchSubinterval] at hti htj
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj_not_last)] at htj
    have hi_low : cumWeight α i * τ ≤ t := by
      split_ifs at hti <;> exact hti.1
    have hmono : cumWeight α ((j : ℕ) + 1) * τ ≤ cumWeight α i * τ :=
      mul_le_mul_of_nonneg_right (cumWeight_mono hα hlt) hτ
    linarith [htj.2]

/-- Every `t ∈ [0, τ]` belongs to a unique switching subinterval `switchSubinterval α τ k`. -/
theorem mem_switchSubinterval_of_mem_Icc {N : ℕ} (hN : 0 < N) {α : Fin N → ℝ}
    (hα : ∀ j, 0 ≤ α j) (hsum : ∑ j, α j = 1) {τ : ℝ} (hτ : 0 ≤ τ)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    ∃! k : Fin N, t ∈ switchSubinterval α τ k := by
  classical
  let S : Finset ℕ := (Finset.range N).filter fun m ↦ cumWeight α m * τ ≤ t
  have h0S : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hN, by simpa using ht.1⟩
  have hSne : S.Nonempty := ⟨0, h0S⟩
  let m := S.max' hSne
  have hm_mem : m ∈ S := Finset.max'_mem S hSne
  have hm_lt : m < N := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
  have hm_le : cumWeight α m * τ ≤ t := (Finset.mem_filter.mp hm_mem).2
  let k : Fin N := ⟨m, hm_lt⟩
  have hk_mem : t ∈ switchSubinterval α τ k := by
    dsimp [switchSubinterval, k]
    split_ifs with hlast
    · refine ⟨hm_le, ?_⟩
      rw [hlast, cumWeight_of_ge α le_rfl, hsum, one_mul]
      exact ht.2
    · refine ⟨hm_le, ?_⟩
      have hsucc_lt : m + 1 < N := by omega
      have hnot : m + 1 ∉ S := fun h ↦ by
        have := Finset.le_max' S (m + 1) h
        omega
      rw [Finset.mem_filter, Finset.mem_range, not_and] at hnot
      exact lt_of_not_ge (hnot hsucc_lt)
  refine ⟨k, hk_mem, fun j hj ↦ ?_⟩
  by_contra hjk
  exact Set.disjoint_left.mp
    (pairwiseDisjoint_switchSubinterval hα hτ (mem_univ j) (mem_univ k) hjk) hj hk_mem

/-- Piecewise-constant driftless RHS `\sum_{k=1}^N \chi_{I_k}(t) f_k(x)`
(`\eqref{cs_driftless}`). -/
def piecewiseVectorField {E : Type*} [AddCommMonoid E]
    {N : ℕ} (α : Fin N → ℝ) (τ : ℝ) (f : Fin N → E → E) (t : ℝ) (x : E) : E :=
  ∑ k : Fin N, (switchSubinterval α τ k).indicator (fun _ ↦ f k x) t

/-- Definitional expansion of `piecewiseVectorField`. -/
theorem piecewiseVectorField_def {E : Type*} [AddCommMonoid E]
    {N : ℕ} (α : Fin N → ℝ) (τ : ℝ) (f : Fin N → E → E) (t : ℝ) (x : E) :
    piecewiseVectorField α τ f t x =
      ∑ k : Fin N, (switchSubinterval α τ k).indicator (fun _ ↦ f k x) t := by
  rfl

/-- Evaluation of `piecewiseVectorField` on the `k`-th switching subinterval. -/
theorem piecewiseVectorField_eq_of_mem {E : Type*} [AddCommMonoid E]
    {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, 0 ≤ α j) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : Fin N → E → E) {k : Fin N} {t : ℝ} (ht : t ∈ switchSubinterval α τ k) (x : E) :
    piecewiseVectorField α τ f t x = f k x := by
  classical
  rw [piecewiseVectorField, Finset.sum_eq_single k]
  · simp [Set.indicator_of_mem ht]
  · intro j _ hjk
    have hnot : t ∉ switchSubinterval α τ j := fun htj ↦
      Set.disjoint_left.mp (pairwiseDisjoint_switchSubinterval hα hτ
        (mem_univ j) (mem_univ k) hjk) htj ht
    simp [Set.indicator_of_notMem hnot]
  · simp

/-- Evaluation of `piecewiseVectorField` on the open interior of the `k`-th block. -/
theorem piecewiseVectorField_eq_of_mem_Ioo {E : Type*} [AddCommMonoid E]
    {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, 0 ≤ α j) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : Fin N → E → E) {k : Fin N} {t : ℝ}
    (ht : t ∈ Ioo (cumWeight α k * τ) (cumWeight α ((k : ℕ) + 1) * τ)) (x : E) :
    piecewiseVectorField α τ f t x = f k x := by
  refine piecewiseVectorField_eq_of_mem hα hτ f ?_ x
  dsimp [switchSubinterval]
  split_ifs <;> [exact Ioo_subset_Icc_self ht; exact Ioo_subset_Ico_self ht]

/-- Bang-bang control `u_τ(t) = u^{(k)}` for `t ∈ I_k` (`\eqref{u_bangbang}`). -/
def bangBangControl {m N : ℕ} (α : Fin N → ℝ) (τ : ℝ)
    (uSeq : Fin N → Fin m → ℝ) (t : ℝ) : Fin m → ℝ :=
  ∑ k : Fin N, (switchSubinterval α τ k).indicator (fun _ ↦ uSeq k) t

/-- Definitional expansion of `bangBangControl`. -/
theorem bangBangControl_def {m N : ℕ} (α : Fin N → ℝ) (τ : ℝ)
    (uSeq : Fin N → Fin m → ℝ) (t : ℝ) :
    bangBangControl α τ uSeq t =
      ∑ k : Fin N, (switchSubinterval α τ k).indicator (fun _ ↦ uSeq k) t := by
  rfl

/-- Evaluation of `bangBangControl` on the `k`-th switching subinterval. -/
theorem bangBangControl_eq_of_mem {m N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, 0 ≤ α j)
    {τ : ℝ} (hτ : 0 ≤ τ) (uSeq : Fin N → Fin m → ℝ) {k : Fin N} {t : ℝ}
    (ht : t ∈ switchSubinterval α τ k) :
    bangBangControl α τ uSeq t = uSeq k := by
  classical
  rw [bangBangControl, Finset.sum_eq_single k]
  · simp [Set.indicator_of_mem ht]
  · intro j _ hjk
    have hnot : t ∉ switchSubinterval α τ j := fun htj ↦
      Set.disjoint_left.mp (pairwiseDisjoint_switchSubinterval hα hτ
        (mem_univ j) (mem_univ k) hjk) htj ht
    simp [Set.indicator_of_notMem hnot]
  · simp

/-- Admissibility of `bangBangControl` in `U` whenever all switching values lie in `U`. -/
theorem bangBangControl_mem {m N : ℕ} (hN : 0 < N) {α : Fin N → ℝ} (hα : ∀ j, 0 ≤ α j)
    (hsum : ∑ j, α j = 1) {τ : ℝ} (hτ : 0 ≤ τ) {U : Set (Fin m → ℝ)}
    {uSeq : Fin N → Fin m → ℝ} (hu : ∀ k, uSeq k ∈ U) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    bangBangControl α τ uSeq t ∈ U := by
  obtain ⟨k, hk, _⟩ := mem_switchSubinterval_of_mem_Icc hN hα hsum hτ ht
  rw [bangBangControl_eq_of_mem hα hτ uSeq hk]
  exact hu k

/-- Equivalence between `\eqref{cs_affine}` with `bangBangControl` and `\eqref{cs_driftless}`
with `driftlessVectorField`. -/
theorem controlAffineField_bangBangControl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m N : ℕ} (hN : 0 < N) {α : Fin N → ℝ} (hα : ∀ j, 0 ≤ α j) (hsum : ∑ j, α j = 1)
    {τ : ℝ} (hτ : 0 ≤ τ) (f₀ : E → E) (g : Fin m → E → E)
    (uSeq : Fin N → Fin m → ℝ) {t : ℝ} (ht : t ∈ Icc 0 τ) (x : E) :
    ODE.controlAffineField f₀ g (bangBangControl α τ uSeq t) x =
      piecewiseVectorField α τ (driftlessVectorField f₀ g uSeq) t x := by
  obtain ⟨k, hk, _⟩ := mem_switchSubinterval_of_mem_Icc hN hα hsum hτ ht
  rw [bangBangControl_eq_of_mem hα hτ uSeq hk,
    piecewiseVectorField_eq_of_mem hα hτ _ hk x]
  rfl

/-- `τ`-periodic extension of `u` from `[0, τ)` to `ℝ` (`BCHD_periodic_preprint_revised.tex`,
Footnote 1, `L115--117`), reusing canonical `PeriodicExtension.periodicExtend`. -/
abbrev periodicExtension {V : Type*} (τ : ℝ) (u : ℝ → V) (t : ℝ) : V :=
  PaperLib.PeriodicExtension.periodicExtend 0 τ u t

/-- Definitional expansion of `periodicExtension`. -/
theorem periodicExtension_def {V : Type*} (τ : ℝ) (u : ℝ → V) (t : ℝ) :
    periodicExtension τ u t = u (t - (⌊t / τ⌋ : ℝ) * τ) := by
  simp [PaperLib.PeriodicExtension.periodicExtend_apply,
    PaperLib.PeriodicExtension.periodicWrap_apply]

/-- `periodicExtension τ u` is `τ`-periodic whenever `τ ≠ 0`. -/
theorem periodicExtension_periodic {V : Type*} {τ : ℝ} (hτ : τ ≠ 0) (u : ℝ → V) :
    Function.Periodic (periodicExtension τ u) τ :=
  PaperLib.PeriodicExtension.periodic_periodicExtend hτ u

/-- `periodicExtension τ u` coincides with `u` on `[0, τ)` whenever `0 < τ`. -/
theorem periodicExtension_eqOn_Ico {V : Type*} {τ : ℝ} (hτ : 0 < τ) (u : ℝ → V) :
    EqOn (periodicExtension τ u) u (Ico 0 τ) := by
  simpa [periodicExtension, zero_add] using
    PaperLib.PeriodicExtension.eqOn_periodicExtend_Ico (a := 0) hτ u

/-- `periodicExtension τ u` preserves values in `U` from `[0, τ)`. -/
theorem periodicExtension_mem {V : Type*} {τ : ℝ} (hτ : 0 < τ) {U : Set V}
    {u : ℝ → V} (hu : ∀ t ∈ Ico 0 τ, u t ∈ U) (t : ℝ) :
    periodicExtension τ u t ∈ U := by
  rw [periodicExtension_def]
  refine hu _ ⟨?_, ?_⟩
  · have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (t / τ)) hτ.le
    rw [div_mul_cancel₀ _ hτ.ne'] at hfl
    linarith
  · have hfl := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / τ)) hτ
    rw [div_mul_cancel₀ _ hτ.ne'] at hfl
    linarith

/-- Measurability transfer to `AEStronglyMeasurable` for `periodicExtension`. -/
theorem aestronglyMeasurable_periodicExtension {V : Type*} [TopologicalSpace V]
    [MeasurableSpace V] [TopologicalSpace.PseudoMetrizableSpace V] [SecondCountableTopology V]
    [OpensMeasurableSpace V] (τ : ℝ) {u : ℝ → V} (hu : Measurable u) :
    AEStronglyMeasurable (periodicExtension τ u) volume := by
  have hm : Measurable (fun t => periodicExtension τ u t) := by
    simp_rw [periodicExtension_def]
    refine hu.comp (measurable_id.sub ?_)
    exact ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
      (measurable_id.div_const τ).floor).mul measurable_const
  exact hm.aestronglyMeasurable

end Partition

/-! ### 2. Switched ODE Solutions and Concatenated Local Flows -/

section Solutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A trajectory `x : ℝ → E` solves the switched system `\eqref{cs_driftless}` on `[0, τ]` inside
`D` if it is continuous on `[0, τ]`, stays in `D`, and satisfies `\dot x(t) = f_k(x(t))` on each
subinterval `[cumWeight α k * τ, cumWeight α (k + 1) * τ]`. -/
def IsSwitchedSolution {N : ℕ} (D : Set E) (α : Fin N → ℝ) (τ : ℝ)
    (f : Fin N → E → E) (x : ℝ → E) : Prop :=
  ContinuousOn x (Icc 0 τ) ∧
    (∀ t ∈ Icc 0 τ, x t ∈ D) ∧
    ∀ k : Fin N, ∀ t ∈ Icc (cumWeight α k * τ) (cumWeight α ((k : ℕ) + 1) * τ),
      HasDerivWithinAt x (f k (x t))
        (Icc (cumWeight α k * τ) (cumWeight α ((k : ℕ) + 1) * τ)) t

/-- Definitional unfolding of `IsSwitchedSolution`. -/
theorem isSwitchedSolution_def {N : ℕ} (D : Set E) (α : Fin N → ℝ) (τ : ℝ)
    (f : Fin N → E → E) (x : ℝ → E) :
    IsSwitchedSolution D α τ f x =
      (ContinuousOn x (Icc 0 τ) ∧
        (∀ t ∈ Icc 0 τ, x t ∈ D) ∧
        ∀ k : Fin N, ∀ t ∈ Icc (cumWeight α k * τ) (cumWeight α ((k : ℕ) + 1) * τ),
          HasDerivWithinAt x (f k (x t))
            (Icc (cumWeight α k * τ) (cumWeight α ((k : ℕ) + 1) * τ)) t) := by
  rfl

omit [NormedSpace ℝ E] in
private lemma integrableOn_piecewiseVectorField {N : ℕ} {D : Set E}
    (α : Fin N → ℝ) (τ : ℝ) {f : Fin N → E → E} (hf : ∀ k, ContinuousOn (f k) D)
    {x : ℝ → E} (hx_cont : ContinuousOn x (Icc 0 τ)) (hxD : ∀ t ∈ Icc 0 τ, x t ∈ D) :
    IntegrableOn (fun s ↦ piecewiseVectorField α τ f s (x s)) (Icc 0 τ) := by
  have hfun : (fun s ↦ piecewiseVectorField α τ f s (x s)) =
      fun s ↦ ∑ k : Fin N, (switchSubinterval α τ k).indicator (fun r ↦ f k (x r)) s := by
    ext s; simp only [piecewiseVectorField_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hs : s ∈ switchSubinterval α τ k <;> simp [hs]
  rw [hfun]
  have hterm : ∀ k : Fin N,
      IntegrableOn (fun s ↦ (switchSubinterval α τ k).indicator (fun r ↦ f k (x r)) s)
        (Icc 0 τ) := fun k ↦
    (((hf k).comp hx_cont hxD).integrableOn_Icc).indicator
      (measurableSet_switchSubinterval α τ k)
  change Integrable (fun s ↦ ∑ k : Fin N,
    (switchSubinterval α τ k).indicator (fun r ↦ f k (x r)) s) (volume.restrict (Icc 0 τ))
  have hsum : ∀ S : Finset (Fin N),
      Integrable (fun s ↦ ∑ k ∈ S,
        (switchSubinterval α τ k).indicator (fun r ↦ f k (x r)) s) (volume.restrict (Icc 0 τ)) := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | @insert k S hk ih =>
      simp only [Finset.sum_insert hk]
      exact (hterm k).add ih
  exact hsum Finset.univ

omit [NormedSpace ℝ E] in
private lemma intervalIntegrable_piecewiseVectorField {N : ℕ} {D : Set E}
    (α : Fin N → ℝ) (τ : ℝ) {f : Fin N → E → E} (hf : ∀ k, ContinuousOn (f k) D)
    {x : ℝ → E} (hx_cont : ContinuousOn x (Icc 0 τ)) (hxD : ∀ t ∈ Icc 0 τ, x t ∈ D)
    {a b : ℝ} (ha : a ∈ Icc 0 τ) (hb : b ∈ Icc 0 τ) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ piecewiseVectorField α τ f s (x s)) volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    ((integrableOn_piecewiseVectorField α τ hf hx_cont hxD).mono_set
      (Icc_subset_Icc ha.1 hb.2))

private lemma integral_piecewise_eq_on_block {N : ℕ}
    {α : Fin N → ℝ} (hα : ∀ j, 0 ≤ α j) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : Fin N → E → E) (x : ℝ → E) (k : Fin N) {a b : ℝ}
    (ha : cumWeight α k * τ ≤ a) (hb : b ≤ cumWeight α ((k : ℕ) + 1) * τ) (hab : a ≤ b) :
    (∫ s in a..b, piecewiseVectorField α τ f s (x s)) = ∫ s in a..b, f k (x s) := by
  let t₀ := cumWeight α k * τ
  let t₁ := cumWeight α ((k : ℕ) + 1) * τ
  have hae : ∀ᵐ s ∂volume, s ∈ Ioc a b →
      piecewiseVectorField α τ f s (x s) = f k (x s) := by
    have h1 : ∀ᵐ s : ℝ, s ≠ t₀ := by simp [ae_iff, measure_singleton]
    have h2 : ∀ᵐ s : ℝ, s ≠ t₁ := by simp [ae_iff, measure_singleton]
    filter_upwards [h1, h2] with s hs0 hs1 hs
    exact piecewiseVectorField_eq_of_mem_Ioo hα hτ f
      ⟨lt_of_le_of_ne (ha.trans hs.1.le) hs0.symm, lt_of_le_of_ne (hs.2.trans hb) hs1⟩ (x s)
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact MeasureTheory.setIntegral_congr_ae measurableSet_Ioc hae

/-- Carathéodory integral characterization of `IsSwitchedSolution` (`\eqref{cs_driftless}`). -/
theorem isSwitchedSolution_iff_integral [CompleteSpace E] {N : ℕ} (_hN : 0 < N)
    {D : Set E} {α : Fin N → ℝ} (hα : ∀ j, 0 < α j) (hsum : ∑ j, α j = 1)
    {τ : ℝ} (hτ : 0 < τ) {f : Fin N → E → E} (hf : ∀ k, ContinuousOn (f k) D) (x : ℝ → E) :
    IsSwitchedSolution D α τ f x ↔
      ContinuousOn x (Icc 0 τ) ∧ (∀ t ∈ Icc 0 τ, x t ∈ D) ∧
        ∀ t ∈ Icc 0 τ, x t = x 0 + ∫ s in (0 : ℝ)..t, piecewiseVectorField α τ f s (x s) := by
  have hα0 : ∀ j, 0 ≤ α j := fun j ↦ (hα j).le
  constructor
  · rintro ⟨hx_cont, hxD, hderiv⟩
    refine ⟨hx_cont, hxD, fun t ht ↦ ?_⟩
    have hblock : ∀ (m : ℕ), m ≤ N → ∀ r ∈ Icc 0 (cumWeight α m * τ),
        x r = x 0 + ∫ s in (0 : ℝ)..r, piecewiseVectorField α τ f s (x s) := by
      intro m hm
      induction m with
      | zero =>
        intro r hr
        rw [cumWeight_zero, zero_mul] at hr
        obtain rfl : r = 0 := le_antisymm hr.2 hr.1
        simp
      | succ m ih =>
        intro r hr
        let k : Fin N := ⟨m, hm⟩
        let tₘ := cumWeight α m * τ
        let tₘ₁ := cumWeight α (m + 1) * τ
        have htm_nn : 0 ≤ tₘ := mul_nonneg (cumWeight_nonneg hα0 m) hτ.le
        have hsub : Icc tₘ tₘ₁ ⊆ Icc 0 τ :=
          fun u hu ↦ ⟨htm_nn.trans hu.1,
            hu.2.trans (mul_le_of_le_one_left hτ.le (cumWeight_le_one hα0 hsum _))⟩
        rcases le_or_gt r tₘ with hle | hgt
        · exact ih (Nat.le_of_lt hm) r ⟨hr.1, hle⟩
        · have htm_Icc : tₘ ∈ Icc 0 τ := hsub ⟨le_rfl, mul_le_mul_of_nonneg_right
            (cumWeight_mono hα0 (Nat.le_succ m)) hτ.le⟩
          have hr_mem : r ∈ Icc tₘ tₘ₁ := ⟨hgt.le, hr.2⟩
          have hr_Icc : r ∈ Icc 0 τ := hsub hr_mem
          have hxm := ih (Nat.le_of_lt hm) tₘ ⟨htm_nn, le_rfl⟩
          have hf_int : IntervalIntegrable (fun s ↦ f k (x s)) volume tₘ r := by
            rw [intervalIntegrable_iff_integrableOn_Icc_of_le hgt.le]
            exact ((hf k).comp (hx_cont.mono ((Icc_subset_Icc_right hr.2).trans hsub))
              fun s hs ↦ hxD s (hsub (Icc_subset_Icc_right hr.2 hs))).integrableOn_Icc
          have hftc : (∫ s in tₘ..r, f k (x s)) = x r - x tₘ := by
            refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hgt.le
              (hx_cont.mono ((Icc_subset_Icc_right hr.2).trans hsub)) ?_ hf_int
            intro s hs
            have hsIcc : s ∈ Icc tₘ tₘ₁ := ⟨hs.1.le, hs.2.le.trans hr.2⟩
            exact (hderiv k s hsIcc).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le hr.2))
          have hpw_eq : (∫ s in tₘ..r, piecewiseVectorField α τ f s (x s)) =
              ∫ s in tₘ..r, f k (x s) :=
            integral_piecewise_eq_on_block hα0 hτ.le f x k le_rfl hr.2 hgt.le
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_piecewiseVectorField α τ hf hx_cont hxD
              ⟨le_rfl, hτ.le⟩ htm_Icc htm_nn)
            (intervalIntegrable_piecewiseVectorField α τ hf hx_cont hxD htm_Icc hr_Icc hgt.le)
          rw [← hadj, hpw_eq, hftc]
          rw [hxm]
          abel
    exact hblock N le_rfl t (by simpa [cumWeight_of_ge α le_rfl, hsum] using ht)
  · rintro ⟨hx_cont, hxD, hint⟩
    refine ⟨hx_cont, hxD, fun k t ht ↦ ?_⟩
    let t₀ := cumWeight α k * τ
    let t₁ := cumWeight α ((k : ℕ) + 1) * τ
    have hsub : Icc t₀ t₁ ⊆ Icc 0 τ :=
      fun u hu ↦ ⟨(mul_nonneg (cumWeight_nonneg hα0 k) hτ.le).trans hu.1,
        hu.2.trans (mul_le_of_le_one_left hτ.le (cumWeight_le_one hα0 hsum _))⟩
    let G : ℝ → E := fun s ↦ f k (x (projIcc 0 τ hτ.le s))
    have hG_cont : Continuous G :=
      ((hf k).comp hx_cont hxD).comp_continuous
        (continuous_subtype_val.comp continuous_projIcc) fun s ↦ (projIcc 0 τ hτ.le s).2
    have hEq : EqOn x (fun u ↦ x t₀ + ∫ s in t₀..u, G s) (Icc t₀ t₁) := by
      intro u hu
      have ht₀_Icc : t₀ ∈ Icc 0 τ := hsub ⟨le_rfl, hu.1.trans hu.2⟩
      have hu_Icc : u ∈ Icc 0 τ := hsub hu
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_piecewiseVectorField α τ hf hx_cont hxD
          ⟨le_rfl, hτ.le⟩ ht₀_Icc ht₀_Icc.1)
        (intervalIntegrable_piecewiseVectorField α τ hf hx_cont hxD ht₀_Icc hu_Icc hu.1)
      have hpw_eq := integral_piecewise_eq_on_block hα0 hτ.le f x k
        le_rfl hu.2 hu.1
      have hG_eq : (∫ s in t₀..u, f k (x s)) = ∫ s in t₀..u, G s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hu.1] at hs
        have hs0τ : s ∈ Icc 0 τ := hsub ⟨hs.1, hs.2.trans hu.2⟩
        simp [G, projIcc_of_mem hτ.le hs0τ]
      have hx0 := hint t₀ ht₀_Icc
      have hxu := hint u hu_Icc
      dsimp only
      rw [← hG_eq, ← hpw_eq, hxu, hx0, ← hadj]
      abel
    have hderivG : HasDerivAt (fun u ↦ x t₀ + ∫ s in t₀..u, G s) (G t) t :=
      (hG_cont.integral_hasStrictDerivAt t₀ t).hasDerivAt.const_add (x t₀)
    have hGt : G t = f k (x t) := by
      simp [G, projIcc_of_mem hτ.le (hsub ht)]
    rw [← hGt]
    exact hderivG.hasDerivWithinAt.congr_of_mem (fun u hu ↦ hEq hu) ht

/-- Almost-everywhere Carathéodory characterization of `IsSwitchedSolution`. -/
theorem isSwitchedSolution_iff_ae_hasDerivAt [CompleteSpace E] {N : ℕ} (hN : 0 < N)
    {D : Set E} {α : Fin N → ℝ} (hα : ∀ j, 0 < α j) (hsum : ∑ j, α j = 1)
    {τ : ℝ} (hτ : 0 < τ) {f : Fin N → E → E} (hf : ∀ k, ContinuousOn (f k) D) (x : ℝ → E) :
    IsSwitchedSolution D α τ f x ↔
      AbsolutelyContinuousOnInterval x 0 τ ∧ (∀ t ∈ Icc 0 τ, x t ∈ D) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 τ),
          HasDerivAt x (piecewiseVectorField α τ f t (x t)) t := by
  rw [isSwitchedSolution_iff_integral hN hα hsum hτ hf]
  constructor
  · rintro ⟨hx_cont, hxD, hint⟩
    have hg_int := integrableOn_piecewiseVectorField α τ hf hx_cont hxD
    have hac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hτ.le hg_int).mpr hint
    exact ⟨hac.1, hxD, hac.2⟩
  · rintro ⟨hx_ac, hxD, hderiv⟩
    have hx_cont : ContinuousOn x (Icc 0 τ) := by
      simpa [uIcc_of_le hτ.le] using hx_ac.continuousOn
    have hg_int := integrableOn_piecewiseVectorField α τ hf hx_cont hxD
    exact ⟨hx_cont, hxD,
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hτ.le hg_int).mp ⟨hx_ac, hderiv⟩⟩

/-- Flow value `x₁ = e^{t f} x₀` inside `D`: there is a curve `γ` on `[0, t]` staying in `D`
with `γ 0 = x₀`, `γ t = x₁`, and solving `γ'(s) = f(γ s)` within `[0, t]`. -/
def HasFlowValue (D : Set E) (f : E → E) (t : ℝ) (x₀ x₁ : E) : Prop :=
  0 ≤ t ∧ ∃ γ : ℝ → E, γ 0 = x₀ ∧ γ t = x₁ ∧ ContinuousOn γ (Icc 0 t) ∧
    (∀ s ∈ Icc 0 t, γ s ∈ D) ∧
    ∀ s ∈ Icc 0 t, HasDerivWithinAt γ (f (γ s)) (Icc 0 t) s

/-- Definitional unfolding of `HasFlowValue`. -/
theorem hasFlowValue_def (D : Set E) (f : E → E) (t : ℝ) (x₀ x₁ : E) :
    HasFlowValue D f t x₀ x₁ =
      (0 ≤ t ∧ ∃ γ : ℝ → E, γ 0 = x₀ ∧ γ t = x₁ ∧ ContinuousOn γ (Icc 0 t) ∧
        (∀ s ∈ Icc 0 t, γ s ∈ D) ∧
        ∀ s ∈ Icc 0 t, HasDerivWithinAt γ (f (γ s)) (Icc 0 t) s) := by
  rfl

/-- Left-to-right composition of local flows `e^{α₁ τ f₁} ⋯ e^{αₙ τ fₙ}` inside `D`
sending `x₀` to `x₁` (`\eqref{flows}`). -/
def HasSwitchedFlow {N : ℕ} (D : Set E) (α : Fin N → ℝ) (τ : ℝ)
    (f : Fin N → E → E) (x₀ x₁ : E) : Prop :=
  ∃ w : Fin (N + 1) → E, w 0 = x₀ ∧ w (Fin.last N) = x₁ ∧
    ∀ k : Fin N, HasFlowValue D (f k) (α k * τ) (w k.castSucc) (w k.succ)

/-- Definitional unfolding of `HasSwitchedFlow`. -/
theorem hasSwitchedFlow_def {N : ℕ} (D : Set E) (α : Fin N → ℝ) (τ : ℝ)
    (f : Fin N → E → E) (x₀ x₁ : E) :
    HasSwitchedFlow D α τ f x₀ x₁ =
      (∃ w : Fin (N + 1) → E, w 0 = x₀ ∧ w (Fin.last N) = x₁ ∧
        ∀ k : Fin N, HasFlowValue D (f k) (α k * τ) (w k.castSucc) (w k.succ)) := by
  rfl

private lemma Icc_zero_cumWeight_eq_biUnion {N : ℕ} (α : Fin N → ℝ) (hα : ∀ j, 0 ≤ α j)
    {τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) (hm : m ≤ N) :
    Icc (0 : ℝ) (cumWeight α m * τ) =
      if m = 0 then {0} else ⋃ (k : Fin N) (_ : (k : ℕ) < m),
        Icc (cumWeight α k * τ) (cumWeight α ((k : ℕ) + 1) * τ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_le : m ≤ N := Nat.le_of_lt hm
    let km : Fin N := ⟨m, hm⟩
    have htm_nn : 0 ≤ cumWeight α m * τ := mul_nonneg (cumWeight_nonneg hα m) hτ
    have htm_le : cumWeight α m * τ ≤ cumWeight α (m + 1) * τ :=
      mul_le_mul_of_nonneg_right (cumWeight_mono hα (Nat.le_succ m)) hτ
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)]
    ext t
    simp only [mem_Icc, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨ht0, ht1⟩
      rcases le_or_gt t (cumWeight α m * τ) with hle | hgt
      · have hprev := ih hm_le
        by_cases hm0 : m = 0
        · subst hm0
          rw [cumWeight_zero, zero_mul] at hle
          refine ⟨km, Nat.zero_lt_succ 0, ?_, ht1⟩
          rw [show (km : ℕ) = 0 from rfl, cumWeight_zero, zero_mul]
          linarith
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0] at hprev
          have ht_in : t ∈ Icc (0 : ℝ) (cumWeight α m * τ) := ⟨ht0, hle⟩
          rw [hprev] at ht_in
          simp only [mem_iUnion, mem_Icc, exists_prop] at ht_in
          obtain ⟨j, hj_lt, hjt⟩ := ht_in
          exact ⟨j, Nat.lt_succ_of_lt hj_lt, hjt⟩
      · exact ⟨km, Nat.lt_succ_self m, hgt.le, ht1⟩
    · rintro ⟨j, hj_lt, hj1, hj2⟩
      exact ⟨(mul_nonneg (cumWeight_nonneg hα j) hτ).trans hj1,
        hj2.trans (mul_le_mul_of_nonneg_right (cumWeight_mono hα (Nat.succ_le_of_lt hj_lt)) hτ)⟩

/-- Equivalence between switched solutions `\eqref{cs_driftless}` joining `x₀` to `x₁` and
left-to-right flow compositions `\eqref{flows}`. -/
theorem exists_isSwitchedSolution_iff_hasSwitchedFlow {N : ℕ} (hN : 0 < N)
    {D : Set E} {α : Fin N → ℝ} (hα : ∀ j, 0 < α j) (hsum : ∑ j, α j = 1)
    {τ : ℝ} (hτ : 0 < τ) (f : Fin N → E → E) (x₀ x₁ : E) :
    (∃ x : ℝ → E, IsSwitchedSolution D α τ f x ∧ x 0 = x₀ ∧ x τ = x₁) ↔
      HasSwitchedFlow D α τ f x₀ x₁ := by
  have hα0 : ∀ j, 0 ≤ α j := fun j ↦ (hα j).le
  constructor
  · rintro ⟨x, ⟨hx_cont, hxD, hderiv⟩, hx0, hxτ⟩
    refine ⟨fun j ↦ x (cumWeight α j * τ), ?_, ?_, fun k ↦ ?_⟩
    · simp [hx0]
    · dsimp only
      rw [Fin.val_last, cumWeight_self_of_sum_eq_one hsum, one_mul, hxτ]
    · have hdur : 0 ≤ α k * τ := mul_nonneg (hα k).le hτ.le
      refine ⟨hdur, fun s ↦ x (cumWeight α k * τ + s), ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · dsimp only
        rw [← add_mul, ← cumWeight_succ α k]
        rfl
      · have hmaps : MapsTo (fun s ↦ cumWeight α k * τ + s)
            (Icc 0 (α k * τ)) (Icc 0 τ) := fun s hs ↦ by
          have hs1 : cumWeight α k * τ + s ≤ cumWeight α ((k : ℕ) + 1) * τ := by
            rw [cumWeight_succ, add_mul]; linarith [hs.2]
          exact ⟨(mul_nonneg (cumWeight_nonneg hα0 k) hτ.le).trans
            (le_add_of_nonneg_right hs.1),
            hs1.trans (mul_le_of_le_one_left hτ.le (cumWeight_le_one hα0 hsum _))⟩
        exact hx_cont.comp (continuous_const.add continuous_id).continuousOn hmaps
      · intro s hs
        have hle_τ : cumWeight α k * τ + s ≤ τ := by
          have hs1 : cumWeight α k * τ + s ≤ cumWeight α ((k : ℕ) + 1) * τ := by
            rw [cumWeight_succ, add_mul]; linarith [hs.2]
          exact hs1.trans (mul_le_of_le_one_left hτ.le (cumWeight_le_one hα0 hsum _))
        exact hxD _ ⟨(mul_nonneg (cumWeight_nonneg hα0 k) hτ.le).trans
          (le_add_of_nonneg_right hs.1), hle_τ⟩
      · intro s hs
        have hmaps : MapsTo (fun r ↦ cumWeight α k * τ + r) (Icc 0 (α k * τ))
            (Icc (cumWeight α k * τ) (cumWeight α ((k : ℕ) + 1) * τ)) := fun r hr ↦ by
          rw [cumWeight_succ, add_mul]
          exact ⟨le_add_of_nonneg_right hr.1, by linarith [hr.2]⟩
        have hd := (hderiv k (cumWeight α k * τ + s) (hmaps hs)).scomp s
          ((hasDerivAt_id' s).const_add (cumWeight α k * τ)).hasDerivWithinAt hmaps
        simpa only [Function.comp_def, one_smul] using hd
  · rintro ⟨w, hw0, hwN, hblocks⟩
    classical
    choose _hατ γ hγ0 hγend hγcont hγD hγderiv using hblocks
    let idx (t : ℝ) : Fin N :=
      if ht : t ∈ Icc 0 τ then
        Classical.choose (mem_switchSubinterval_of_mem_Icc hN hα0 hsum hτ.le ht)
      else ⟨0, hN⟩
    have hidx_mem : ∀ {t : ℝ} (ht : t ∈ Icc 0 τ), t ∈ switchSubinterval α τ (idx t) :=
      fun ht ↦ by
        dsimp only [idx]
        split_ifs
        exact (Classical.choose_spec
          (mem_switchSubinterval_of_mem_Icc hN hα0 hsum hτ.le ht)).1
    have hidx_eq : ∀ {t : ℝ} {k : Fin N}, t ∈ switchSubinterval α τ k → idx t = k :=
      fun {t k} htk ↦ by
        have ht : t ∈ Icc 0 τ := switchSubinterval_subset_Icc hα0 hsum hτ.le k htk
        dsimp only [idx]
        split_ifs
        exact (Classical.choose_spec
          (mem_switchSubinterval_of_mem_Icc hN hα0 hsum hτ.le ht)).2 k htk |>.symm
    let x : ℝ → E := fun t ↦ γ (idx t) (t - cumWeight α (idx t) * τ)
    have hEq_block : ∀ k : Fin N,
        EqOn x (fun t ↦ γ k (t - cumWeight α k * τ))
          (Icc (cumWeight α k * τ) (cumWeight α ((k : ℕ) + 1) * τ)) := by
      intro k t ht
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · have htk : t ∈ switchSubinterval α τ k := by
          dsimp [switchSubinterval]
          split_ifs
          · exact ht
          · exact ⟨ht.1, hlt⟩
        dsimp only [x]
        rw [hidx_eq htk]
      · by_cases hlast : (k : ℕ) + 1 = N
        · have htk : cumWeight α ((k : ℕ) + 1) * τ ∈ switchSubinterval α τ k := by
            dsimp [switchSubinterval]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hlast h]
            exact ht
          dsimp only [x]
          rw [hidx_eq htk]
        · let k' : Fin N := ⟨(k : ℕ) + 1, by omega⟩
          have htk' : cumWeight α ((k : ℕ) + 1) * τ ∈ switchSubinterval α τ k' := by
            dsimp [switchSubinterval, k']
            have hlt' : cumWeight α ((k : ℕ) + 1) * τ <
                cumWeight α ((k : ℕ) + 1 + 1) * τ :=
              mul_lt_mul_of_pos_right
                (cumWeight_strictMono_le hα (Nat.lt_succ_self _) (by omega)) hτ
            split_ifs
            · exact ⟨le_rfl, hlt'.le⟩
            · exact ⟨le_rfl, hlt'⟩
          dsimp only [x]
          rw [hidx_eq htk']
          change γ k' (cumWeight α ((k : ℕ) + 1) * τ - cumWeight α ((k : ℕ) + 1) * τ) =
            γ k (cumWeight α ((k : ℕ) + 1) * τ - cumWeight α k * τ)
          rw [sub_self, hγ0 k', cumWeight_succ, add_mul, add_sub_cancel_left, hγend k]
          rfl
    have hcont_block : ∀ k : Fin N,
        ContinuousOn x (Icc (cumWeight α k * τ) (cumWeight α ((k : ℕ) + 1) * τ)) := by
      intro k
      have hmaps : MapsTo (fun t ↦ t - cumWeight α k * τ)
          (Icc (cumWeight α k * τ) (cumWeight α ((k : ℕ) + 1) * τ)) (Icc 0 (α k * τ)) := by
        intro t ht
        refine ⟨sub_nonneg.mpr ht.1, ?_⟩
        have h := ht.2
        rw [cumWeight_succ, add_mul] at h
        linarith
      exact ((hγcont k).comp (continuous_id.sub continuous_const).continuousOn hmaps).congr
        (hEq_block k)
    have hx_cont : ContinuousOn x (Icc 0 τ) := by
      have hcov : ∀ m : ℕ, m ≤ N → ContinuousOn x (Icc 0 (cumWeight α m * τ)) := by
        intro m hm
        induction m with
        | zero =>
          rw [cumWeight_zero, zero_mul, Icc_self]
          exact continuousOn_singleton x 0
        | succ m ih =>
          have hsplit : Icc (0 : ℝ) (cumWeight α (m + 1) * τ) =
              Icc 0 (cumWeight α m * τ) ∪
                Icc (cumWeight α m * τ) (cumWeight α (m + 1) * τ) := by
            ext t
            have h0m : 0 ≤ cumWeight α m * τ := mul_nonneg (cumWeight_nonneg hα0 m) hτ.le
            have hmm1 : cumWeight α m * τ ≤ cumWeight α (m + 1) * τ :=
              mul_le_mul_of_nonneg_right (cumWeight_mono hα0 (Nat.le_succ m)) hτ.le
            simp only [mem_Icc, mem_union]
            constructor
            · rintro ⟨h0, h1⟩
              rcases le_total t (cumWeight α m * τ) with hle | hge
              · exact Or.inl ⟨h0, hle⟩
              · exact Or.inr ⟨hge, h1⟩
            · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
              · exact ⟨h0, h1.trans hmm1⟩
              · exact ⟨h0m.trans h0, h1⟩
          rw [hsplit]
          exact (ih (Nat.le_of_lt hm)).union_of_isClosed (hcont_block ⟨m, hm⟩)
            isClosed_Icc isClosed_Icc
      have hcovN := hcov N le_rfl
      rwa [cumWeight_self_of_sum_eq_one hsum, one_mul] at hcovN
    refine ⟨x, ⟨hx_cont, ?_, ?_⟩, ?_, ?_⟩
    · intro t ht
      let k := idx t
      have htk := hidx_mem ht
      have hk_block : t ∈ Icc (cumWeight α k * τ) (cumWeight α ((k : ℕ) + 1) * τ) := by
        dsimp [switchSubinterval] at htk
        split_ifs at htk <;> [exact htk; exact Ico_subset_Icc_self htk]
      have hsub_len : t - cumWeight α k * τ ∈ Icc 0 (α k * τ) := by
        refine ⟨sub_nonneg.mpr hk_block.1, ?_⟩
        have h := hk_block.2
        rw [cumWeight_succ, add_mul] at h
        linarith
      exact hγD k _ hsub_len
    · intro k t ht
      have hmaps : MapsTo (fun s ↦ s - cumWeight α k * τ)
          (Icc (cumWeight α k * τ) (cumWeight α ((k : ℕ) + 1) * τ)) (Icc 0 (α k * τ)) := by
        intro s hs
        refine ⟨sub_nonneg.mpr hs.1, ?_⟩
        have h := hs.2
        rw [cumWeight_succ, add_mul] at h
        linarith
      have hd := (hγderiv k (t - cumWeight α k * τ) (hmaps ht)).scomp t
        ((hasDerivAt_id' t).sub_const (cumWeight α k * τ)).hasDerivWithinAt hmaps
      have hd' : HasDerivWithinAt (fun s ↦ γ k (s - cumWeight α k * τ))
          (f k (x t)) (Icc (cumWeight α k * τ) (cumWeight α ((k : ℕ) + 1) * τ)) t := by
        rw [hEq_block k ht]
        simpa only [Function.comp_def, one_smul] using hd
      exact hd'.congr_of_mem (hEq_block k) ht
    · let k₀ : Fin N := ⟨0, hN⟩
      have h0_mem : (0 : ℝ) ∈ Icc (cumWeight α k₀ * τ) (cumWeight α ((k₀ : ℕ) + 1) * τ) := by
        dsimp only [k₀]
        simp only [cumWeight_zero, zero_mul, mem_Icc, le_refl, true_and]
        exact mul_nonneg (cumWeight_nonneg hα0 1) hτ.le
      rw [hEq_block k₀ h0_mem]
      simp [k₀, hγ0 k₀, hw0]
    · let kL : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
      have hL_succ : (kL : ℕ) + 1 = N := Nat.sub_add_cancel hN
      have hτ_mem : τ ∈ Icc (cumWeight α kL * τ) (cumWeight α ((kL : ℕ) + 1) * τ) := by
        rw [hL_succ, cumWeight_self_of_sum_eq_one hsum, one_mul]
        exact ⟨mul_le_of_le_one_left hτ.le (cumWeight_le_one hα0 hsum _), le_rfl⟩
      have hτ_diff : τ - cumWeight α kL * τ = α kL * τ := by
        have h1 : cumWeight α kL * τ + α kL * τ = τ := by
          rw [← add_mul, ← cumWeight_succ α kL, hL_succ, cumWeight_self_of_sum_eq_one hsum, one_mul]
        linarith
      rw [hEq_block kL hτ_mem]
      dsimp only
      rw [hτ_diff, hγend kL, show kL.succ = Fin.last N from Fin.ext hL_succ, hwN]

/-- Fixed-point characterization of `τ`-periodic switched solutions (`\eqref{flows}`). -/
theorem hasSwitchedFlow_fixed_iff {N : ℕ} (hN : 0 < N)
    {D : Set E} {α : Fin N → ℝ} (hα : ∀ j, 0 < α j) (hsum : ∑ j, α j = 1)
    {τ : ℝ} (hτ : 0 < τ) (f : Fin N → E → E) (x₀ : E) :
    HasSwitchedFlow D α τ f x₀ x₀ ↔
      ∃ x : ℝ → E, IsSwitchedSolution D α τ f x ∧ x 0 = x₀ ∧ x τ = x₀ :=
  (exists_isSwitchedSolution_iff_hasSwitchedFlow hN hα hsum hτ f x₀ x₀).symm

end Solutions

/-! ### 3. Spatial Jacobian, Divergence, Contraction, and Lyapunov LMI -/

section ContractionDefs

/-- Spatial Jacobian matrix `∂f/∂x(x)` of `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`,
reusing canonical `Matrix.deformationMatrix` (`PaperLib.Analysis.Matrix.ContinuumStrain`). -/
abbrev jacobianMatrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.deformationMatrix f x

/-- Definitional expansion of `jacobianMatrix` in the standard orthonormal basis. -/
theorem jacobianMatrix_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMatrix f x =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ f x).toLinearMap := by
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun v => ?_
  dsimp only [jacobianMatrix]
  rw [Matrix.deformationMatrix_mulVec]
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix,
    ContinuousLinearMap.coe_coe]

@[simp]
theorem jacobianMatrix_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    jacobianMatrix f x i j = fderiv ℝ f x (EuclideanSpace.single j 1) i := by
  rw [jacobianMatrix_def, LinearMap.toMatrix_apply]
  simp [EuclideanSpace.basisFun_apply]

/-- When every control vector field `g j` is constant, `jacobianMatrix` of `\eqref{cs_affine}`
equals `jacobianMatrix f₀`. -/
theorem jacobianMatrix_controlAffineField_of_const {n m : ℕ}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} (hg : ∀ j x, g j x = c j)
    (x : EuclideanSpace ℝ (Fin n)) (u : Fin m → ℝ) :
    jacobianMatrix (ODE.controlAffineField f₀ g u) x = jacobianMatrix f₀ x := by
  dsimp only [jacobianMatrix]
  rw [Matrix.deformationMatrix_def, fderiv_controlAffineField_of_const hg x u,
    ← Matrix.deformationMatrix_def]

/-- Spatial divergence `div F(x)`, reusing canonical `EuclideanSpace.divergence`
(`PaperLib.Analysis.Calculus.VectorCalculus.Operators`). -/
abbrev divergence {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  EuclideanSpace.divergence F x

/-- Definitional trace expansion of `divergence` via `jacobianMatrix`. -/
theorem divergence_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    divergence F x = (jacobianMatrix F x).trace := by
  dsimp only [divergence]
  rw [EuclideanSpace.divergence_eq_matrix_trace_toMatrix, ← jacobianMatrix_def]

/-- Coordinate-free trace characterization of `divergence`. -/
theorem divergence_eq_trace {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    divergence F x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ F x).toLinearMap :=
  EuclideanSpace.divergence_eq_linearMap_trace F x

/-- Uniform quadratic Lyapunov LMI condition (`M.PosDef`, `0 < β`, and
`M * J_{f₀}(x) + J_{f₀}(x)ᵀ * M ≤ -(β • 1)` for all `x ∈ D₀`; Remark 3 `\label{rem3}`,
`\eqref{Lyapunov_LMI}` / `\eqref{LMI_f0}`, `L426-436` of `BCHD_periodic_preprint_revised.tex`,
`arXiv:2603.20935v3`). -/
def IsLyapunovLMI {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (D₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  M.PosDef ∧ 0 < β ∧ ∀ x ∈ D₀,
    let J := jacobianMatrix f₀ x
    M * J + Jᵀ * M ≤ -(β • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Definitional unfolding of `IsLyapunovLMI`. -/
theorem isLyapunovLMI_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (D₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsLyapunovLMI M β D₀ f₀ =
      (M.PosDef ∧ 0 < β ∧ ∀ x ∈ D₀,
        let J := jacobianMatrix f₀ x
        M * J + Jᵀ * M ≤ -(β • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  rfl

@[simp]
theorem isLyapunovLMI_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (β : ℝ)
    (D₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsLyapunovLMI M β D₀ f₀ ↔
      M.PosDef ∧ 0 < β ∧ ∀ x ∈ D₀,
        let J := jacobianMatrix f₀ x
        M * J + Jᵀ * M ≤ -(β • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rfl

end ContractionDefs

end
end Papers.arxiv_2603_20935
