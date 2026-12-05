module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Płociniczak, Hubert Woszczek,
   "Error of discretization of Caputo fractional derivative in weighted spaces",
   arXiv:2604.22470, https://arxiv.org/abs/2604.22470. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22470.Defs
public import Papers.arxiv_2604_22470.TruncationError
public import Papers.arxiv_2604_22470.WeightExamples

import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.IntervalFractional
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Discrete L1 Stability and Global Convergence for Linear Caputo Fractional ODEs

This module formalizes Section 3 of Płociniczak and Woszczek (`arXiv:2604.22470`), applying the L1
discretization of the Caputo fractional derivative to the linear fractional initial value problem
$D^\alpha y(t) + \lambda y(t) = f(t)$ on $(0, T]$ with $y(0) = y_0$ and $\lambda \ge 0$:

* The discrete grid L1 operator `l1GridScheme` acting on grid sequences `U : ℕ → ℝ`, its
  linearity properties, and its coincidence with `l1Scheme` on sampled functions.
* Predicates `IsExactFractionalODESol` and `IsDiscreteL1ODESol` for the continuous and discrete
  initial value problems, together with the explicit constructive solver `discreteL1ODESol` and a
  non-constant joint solvability witness.
* The discrete error equation `discrete_error_equation` relating the global grid error
  `e n = y (t_n) - Y n` to the L1 truncation error `R_n(y)`.
* The unconditional discrete stability bound `discrete_l1_stability` bounding `|e n|` by
  `(t_N ^ α / Γ(1 + α)) * max_{1 ≤ m ≤ N} |δ_τ^α e_m + λ e_m|`, proved via the discrete
  barrier `u(t) = t ^ α / Γ(1 + α)`.
* The global convergence bound `fractional_ode_l1_convergence_of_truncationBound` combining the
  error equation, discrete stability, and uniform truncation error estimates.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2604_22470

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Discrete Grid L1 Discretization Operator -/

section DiscreteGridL1

/-- The discrete L1 operator $\delta_\tau^\alpha U_n$ acting on a grid sequence
$U : \mathbb{N} \to \mathbb{R}$ on the uniform mesh $t_n = n(T/N)$, set to $0$ at $n = 0$. -/
noncomputable def l1GridScheme (α T : ℝ) (N : ℕ) (U : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else ((T / (N : ℝ)) ^ (-α) / Real.Gamma (2 - α)) *
    (U n - l1Weight α (n - 1) * U 0 -
      ∑ i ∈ Finset.Ico 1 n, (l1Weight α (n - i - 1) - l1Weight α (n - i)) * U i)

/-- Definitional unfolding of `l1GridScheme`. -/
theorem l1GridScheme_def (α T : ℝ) (N : ℕ) (U : ℕ → ℝ) (n : ℕ) :
    l1GridScheme α T N U n =
      if n = 0 then 0
      else ((T / (N : ℝ)) ^ (-α) / Real.Gamma (2 - α)) *
        (U n - l1Weight α (n - 1) * U 0 -
          ∑ i ∈ Finset.Ico 1 n, (l1Weight α (n - i - 1) - l1Weight α (n - i)) * U i) := by
  unfold l1GridScheme; rfl

/-- At $n = 0$, `l1GridScheme` evaluates to $0$. -/
@[simp]
theorem l1GridScheme_zero (α T : ℝ) (N : ℕ) (U : ℕ → ℝ) : l1GridScheme α T N U 0 = 0 := by
  simp [l1GridScheme_def]

/-- Additivity of `l1GridScheme` in the grid sequence argument. -/
theorem l1GridScheme_add (α T : ℝ) (N : ℕ) (U V : ℕ → ℝ) (n : ℕ) :
    l1GridScheme α T N (U + V) n = l1GridScheme α T N U n + l1GridScheme α T N V n := by
  rw [l1GridScheme_def, l1GridScheme_def, l1GridScheme_def]
  split_ifs with hn
  · simp
  · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

/-- Subtractivity of `l1GridScheme` in the grid sequence argument. -/
theorem l1GridScheme_sub (α T : ℝ) (N : ℕ) (U V : ℕ → ℝ) (n : ℕ) :
    l1GridScheme α T N (U - V) n = l1GridScheme α T N U n - l1GridScheme α T N V n := by
  rw [l1GridScheme_def, l1GridScheme_def, l1GridScheme_def]
  split_ifs with hn
  · simp
  · simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring

/-- Homogeneity of `l1GridScheme` under real scalar multiplication. -/
theorem l1GridScheme_const_smul (α T c : ℝ) (N : ℕ) (U : ℕ → ℝ) (n : ℕ) :
    l1GridScheme α T N (c • U) n = c * l1GridScheme α T N U n := by
  rw [l1GridScheme_def, l1GridScheme_def]
  split_ifs with hn
  · simp
  · simp only [Pi.smul_apply, smul_eq_mul]
    have hsum : (∑ i ∈ Finset.Ico 1 n,
        (l1Weight α (n - i - 1) - l1Weight α (n - i)) * (c * U i)) =
        c * ∑ i ∈ Finset.Ico 1 n,
          (l1Weight α (n - i - 1) - l1Weight α (n - i)) * U i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; ring

/-- On grid samples $U_k = y(t_k)$, `l1Scheme` agrees identically with `l1GridScheme`. -/
theorem l1Scheme_eq_l1GridScheme (α T : ℝ) (N : ℕ) (y : ℝ → ℝ) (n : ℕ) :
    l1Scheme α T N y n = l1GridScheme α T N (fun k ↦ y (gridPoint T N k)) n := by
  rw [l1Scheme_def, l1GridScheme_def, gridPoint_zero]

end DiscreteGridL1

/-! ### 2. Exact Fractional ODE IVP and Discrete L1 Scheme -/

section FractionalODEProblem

/-- Predicate asserting that $y : \mathbb{R} \to \mathbb{R}$ solves the linear Caputo fractional
initial value problem $D^\alpha y(t) + \lambda y(t) = f(t)$ on $(0, T]$ with $y(0) = y_0$. -/
def IsExactFractionalODESol (α T lam y0 : ℝ) (f y : ℝ → ℝ) : Prop :=
  y 0 = y0 ∧ ∀ t ∈ Ioc 0 T, MeasureTheory.caputoDeriv α 0 y t + lam * y t = f t

/-- Definitional unfolding of `IsExactFractionalODESol`. -/
theorem isExactFractionalODESol_def (α T lam y0 : ℝ) (f y : ℝ → ℝ) :
    IsExactFractionalODESol α T lam y0 f y =
      (y 0 = y0 ∧ ∀ t ∈ Ioc 0 T, MeasureTheory.caputoDeriv α 0 y t + lam * y t = f t) := by
  unfold IsExactFractionalODESol; rfl

/-- Unfolding equivalence for `IsExactFractionalODESol`. -/
@[simp, grind =]
theorem isExactFractionalODESol_iff {α T lam y0 : ℝ} {f y : ℝ → ℝ} :
    IsExactFractionalODESol α T lam y0 f y ↔
      (y 0 = y0 ∧ ∀ t ∈ Ioc 0 T, MeasureTheory.caputoDeriv α 0 y t + lam * y t = f t) := by
  unfold IsExactFractionalODESol; exact Iff.rfl

/-- Predicate asserting that $Y : \mathbb{N} \to \mathbb{R}$ solves the discrete L1 scheme
$\delta_\tau^\alpha Y_n + \lambda Y_n = f(t_n)$ for $1 \le n \le N$ with $Y_0 = y_0$. -/
def IsDiscreteL1ODESol (α T lam y0 : ℝ) (f : ℝ → ℝ) (N : ℕ) (Y : ℕ → ℝ) : Prop :=
  Y 0 = y0 ∧ ∀ n ∈ Finset.Icc 1 N, l1GridScheme α T N Y n + lam * Y n = f (gridPoint T N n)

/-- Definitional unfolding of `IsDiscreteL1ODESol`. -/
theorem isDiscreteL1ODESol_def (α T lam y0 : ℝ) (f : ℝ → ℝ) (N : ℕ) (Y : ℕ → ℝ) :
    IsDiscreteL1ODESol α T lam y0 f N Y =
      (Y 0 = y0 ∧ ∀ n ∈ Finset.Icc 1 N,
        l1GridScheme α T N Y n + lam * Y n = f (gridPoint T N n)) := by
  unfold IsDiscreteL1ODESol; rfl

/-- Unfolding equivalence for `IsDiscreteL1ODESol`. -/
@[simp, grind =]
theorem isDiscreteL1ODESol_iff {α T lam y0 : ℝ} {f : ℝ → ℝ} {N : ℕ} {Y : ℕ → ℝ} :
    IsDiscreteL1ODESol α T lam y0 f N Y ↔
      (Y 0 = y0 ∧ ∀ n ∈ Finset.Icc 1 N,
        l1GridScheme α T N Y n + lam * Y n = f (gridPoint T N n)) := by
  unfold IsDiscreteL1ODESol; exact Iff.rfl

/-- Explicit time-marching solution of the discrete L1 scheme defined by strong recursion on the
step index $n$. -/
noncomputable def discreteL1ODESol (α T lam y0 : ℝ) (f : ℝ → ℝ) (N : ℕ) : ℕ → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun m ih ↦
    if m = 0 then y0
    else
      (f (gridPoint T N m) + ((T / (N : ℝ)) ^ (-α) / Real.Gamma (2 - α)) *
        (l1Weight α (m - 1) * y0 +
          ∑ i ∈ (Finset.Ico 1 m).attach,
            (l1Weight α (m - i.1 - 1) - l1Weight α (m - i.1)) *
              ih i.1 (Finset.mem_Ico.mp i.2).2)) /
      ((T / (N : ℝ)) ^ (-α) / Real.Gamma (2 - α) + lam)

/-- At $n = 0$, `discreteL1ODESol` equals the initial value $y_0$. -/
@[simp]
theorem discreteL1ODESol_zero (α T lam y0 : ℝ) (f : ℝ → ℝ) (N : ℕ) :
    discreteL1ODESol α T lam y0 f N 0 = y0 := by
  unfold discreteL1ODESol
  rw [WellFounded.fix_eq]
  simp

/-- One-step recurrence for `discreteL1ODESol` at any nonzero step $n \ne 0$. -/
theorem discreteL1ODESol_of_ne_zero (α T lam y0 : ℝ) (f : ℝ → ℝ) (N : ℕ) {n : ℕ} (hn : n ≠ 0) :
    discreteL1ODESol α T lam y0 f N n =
      (f (gridPoint T N n) + ((T / (N : ℝ)) ^ (-α) / Real.Gamma (2 - α)) *
        (l1Weight α (n - 1) * y0 +
          ∑ i ∈ Finset.Ico 1 n,
            (l1Weight α (n - i - 1) - l1Weight α (n - i)) *
              discreteL1ODESol α T lam y0 f N i)) /
      ((T / (N : ℝ)) ^ (-α) / Real.Gamma (2 - α) + lam) := by
  unfold discreteL1ODESol
  rw [WellFounded.fix_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
  refine congrArg
    (fun s ↦ (f (gridPoint T N n) + ((T / (N : ℝ)) ^ (-α) / Real.Gamma (2 - α)) *
      (l1Weight α (n - 1) * y0 + s)) /
      ((T / (N : ℝ)) ^ (-α) / Real.Gamma (2 - α) + lam))
    (Finset.sum_attach (Finset.Ico 1 n) fun i ↦
      (l1Weight α (n - i - 1) - l1Weight α (n - i)) *
        WellFounded.fix Nat.lt_wfRel.wf (fun m ih ↦
          if m = 0 then y0
          else
            (f (gridPoint T N m) + ((T / (N : ℝ)) ^ (-α) / Real.Gamma (2 - α)) *
              (l1Weight α (m - 1) * y0 +
                ∑ j ∈ (Finset.Ico 1 m).attach,
                  (l1Weight α (m - j.1 - 1) - l1Weight α (m - j.1)) *
                    ih j.1 (Finset.mem_Ico.mp j.2).2)) /
            ((T / (N : ℝ)) ^ (-α) / Real.Gamma (2 - α) + lam)) i)

/-- For $0 < \alpha < 1$, $0 < T$, $0 < N$, and $\lambda \ge 0$, the explicit time-marching
sequence `discreteL1ODESol` solves the discrete L1 scheme `IsDiscreteL1ODESol`. -/
theorem isDiscreteL1ODESol_discreteL1ODESol {α T lam y0 : ℝ} {f : ℝ → ℝ} {N : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hN : 0 < N) (hlam : 0 ≤ lam) :
    IsDiscreteL1ODESol α T lam y0 f N (discreteL1ODESol α T lam y0 f N) := by
  have _ := hα0
  rw [isDiscreteL1ODESol_iff]
  refine ⟨discreteL1ODESol_zero α T lam y0 f N, fun n hn ↦ ?_⟩
  have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  have hτ : 0 < T / (N : ℝ) := div_pos hT (Nat.cast_pos.mpr hN)
  have hG : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  set c : ℝ := (T / (N : ℝ)) ^ (-α) / Real.Gamma (2 - α)
  have hc : 0 < c := div_pos (Real.rpow_pos_of_pos hτ _) hG
  have hclam : c + lam ≠ 0 := (add_pos_of_pos_of_nonneg hc hlam).ne'
  set Y : ℕ → ℝ := discreteL1ODESol α T lam y0 f N
  have hYn : Y n =
      (f (gridPoint T N n) + c * (l1Weight α (n - 1) * y0 +
        ∑ i ∈ Finset.Ico 1 n, (l1Weight α (n - i - 1) - l1Weight α (n - i)) * Y i)) /
      (c + lam) :=
    discreteL1ODESol_of_ne_zero α T lam y0 f N hn0
  have hY0 : Y 0 = y0 := discreteL1ODESol_zero α T lam y0 f N
  rw [l1GridScheme_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn0)]
  change c * (Y n - l1Weight α (n - 1) * Y 0 -
      ∑ i ∈ Finset.Ico 1 n, (l1Weight α (n - i - 1) - l1Weight α (n - i)) * Y i) +
    lam * Y n = f (gridPoint T N n)
  rw [hY0]
  calc c * (Y n - l1Weight α (n - 1) * y0 -
          ∑ i ∈ Finset.Ico 1 n, (l1Weight α (n - i - 1) - l1Weight α (n - i)) * Y i) +
        lam * Y n
      = (c + lam) * Y n - c * (l1Weight α (n - 1) * y0 +
          ∑ i ∈ Finset.Ico 1 n, (l1Weight α (n - i - 1) - l1Weight α (n - i)) * Y i) := by
        ring
    _ = f (gridPoint T N n) := by
        rw [hYn, mul_div_cancel₀ _ hclam]; ring

/-- Non-vacuity witness: for $0 < \alpha < 1$, $0 < T$, $0 < N$, and $\lambda \ge 0$, the linear
function $y(t) = t$ and its corresponding continuous forcing
$f(t) = \frac{t^{1-\alpha}}{\Gamma(2-\alpha)} + \lambda t$ admit both an exact solution and a
discrete L1 solution. -/
theorem exists_exactFractionalODESol_and_discreteL1ODESol {α T lam : ℝ} {N : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hN : 0 < N) (hlam : 0 ≤ lam) :
    ∃ (f y : ℝ → ℝ) (Y : ℕ → ℝ),
      ContinuousOn f (Icc 0 T) ∧
      IsExactFractionalODESol α T lam 0 f y ∧
      IsDiscreteL1ODESol α T lam 0 f N Y := by
  let f : ℝ → ℝ := fun t ↦ (1 / Real.Gamma (2 - α)) * t ^ (1 - α) + lam * t
  let y : ℝ → ℝ := fun t ↦ t
  refine ⟨f, y, discreteL1ODESol α T lam 0 f N, ?_, ?_,
    isDiscreteL1ODESol_discreteL1ODESol hα0 hα1 hT hN hlam⟩
  · refine (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t _ ↦
      Or.inr (sub_pos.mpr hα1).le)).add (continuousOn_const.mul continuousOn_id)
  · rw [isExactFractionalODESol_iff]
    refine ⟨rfl, fun t ht ↦ ?_⟩
    have hpow : MeasureTheory.caputoDeriv α 0 (fun s : ℝ ↦ (s - 0) ^ (1 : ℝ)) t =
        Real.Gamma (1 + 1) / Real.Gamma (1 + 1 - α) * (t - 0) ^ (1 - α) :=
      MeasureTheory.caputoDeriv_sub_rpow hα1 zero_lt_one ht.1
    have hy_eq : y = fun s : ℝ ↦ (s - 0) ^ (1 : ℝ) := by
      ext s; simp [y]
    rw [hy_eq, hpow]
    simp only [sub_zero, show (1 : ℝ) + 1 = 2 by ring, Real.Gamma_two, Real.rpow_one]
    dsimp only [f]

end FractionalODEProblem

/-! ### 3. Discrete Error Equation -/

section DiscreteErrorEquation

/-- **Discrete error equation**: if $y$ solves the exact fractional ODE IVP and $Y$ solves the
discrete L1 scheme with the same initial datum $y_0$, then the global error $e_n = y(t_n) - Y_n$
vanishes at $n = 0$ and satisfies $\delta_\tau^\alpha e_n + \lambda e_n = -(D^\alpha y(t_n) -
\delta_\tau^\alpha y(t_n))$ for all $1 \le n \le N$. -/
theorem discrete_error_equation {α T lam y0 : ℝ} {f y : ℝ → ℝ} {N : ℕ} {Y : ℕ → ℝ}
    (hT : 0 < T) (hN : 0 < N)
    (hy : IsExactFractionalODESol α T lam y0 f y)
    (hY : IsDiscreteL1ODESol α T lam y0 f N Y) :
    (fun n ↦ y (gridPoint T N n) - Y n) 0 = 0 ∧
      ∀ n ∈ Finset.Icc 1 N,
        l1GridScheme α T N (fun n ↦ y (gridPoint T N n) - Y n) n +
          lam * (y (gridPoint T N n) - Y n) =
        -(MeasureTheory.caputoDeriv α 0 y (gridPoint T N n) - l1Scheme α T N y n) := by
  rw [isExactFractionalODESol_iff] at hy
  rw [isDiscreteL1ODESol_iff] at hY
  refine ⟨?_, fun n hn ↦ ?_⟩
  · simp [gridPoint_zero, hy.1, hY.1]
  · obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have htn_pos : 0 < gridPoint T N n := by
      rw [gridPoint_def]
      exact mul_pos (Nat.cast_pos.mpr (by omega)) (div_pos hT (Nat.cast_pos.mpr hN))
    have htn_mem : gridPoint T N n ∈ Ioc 0 T :=
      ⟨htn_pos, (gridPoint_mem_Icc hT.le hnN).2⟩
    have hexact := hy.2 (gridPoint T N n) htn_mem
    have hdisc := hY.2 n hn
    have he_sub : (fun k ↦ y (gridPoint T N k) - Y k) = (fun k ↦ y (gridPoint T N k)) - Y := rfl
    rw [he_sub, l1GridScheme_sub, ← l1Scheme_eq_l1GridScheme]
    linarith

end DiscreteErrorEquation

/-! ### 4. Unconditional Discrete Stability of the L1 Scheme -/

section DiscreteStability

/-- Continuous barrier function $u(t) = t^\alpha / \Gamma(1 + \alpha)$ satisfying
$D_{0^+}^\alpha u(t) = 1$ for $t > 0$. -/
private noncomputable def barrierFun (α t : ℝ) : ℝ :=
  t ^ α / Real.Gamma (1 + α)

/-- Derivative $u'(t) = t^{\alpha - 1} / \Gamma(\alpha)$ of the barrier function for $t > 0$. -/
private noncomputable def barrierDeriv (α t : ℝ) : ℝ :=
  (1 / Real.Gamma α) * t ^ (α - 1)

/-- Grid samples $\tilde{u}_k = k^\alpha / \Gamma(1 + \alpha)$ of the barrier function. -/
private noncomputable def gridBarrier (α : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) ^ α / Real.Gamma (1 + α)

private lemma hasDerivAt_barrierFun {α t : ℝ} (hα0 : 0 < α) (ht : 0 < t) :
    HasDerivAt (barrierFun α) (barrierDeriv α t) t := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ α / Real.Gamma (1 + α))
      ((1 * α * t ^ (α - 1)) / Real.Gamma (1 + α)) t :=
    ((hasDerivAt_id' t).rpow_const (p := α) (Or.inl ht.ne')).div_const _
  convert hd using 1
  · rfl
  · unfold barrierDeriv
    rw [show 1 + α = α + 1 by ring, Real.Gamma_add_one hα0.ne']
    field_simp [hα0.ne', hG.ne']

private lemma caputoDeriv_barrier_at_nat {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    MeasureTheory.caputoDeriv α 0 (barrierFun α) (n : ℝ) = 1 := by
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hderiv_eq : deriv (barrierFun α) =
      (1 / Real.Gamma (1 + α)) • deriv (fun t : ℝ ↦ (t - 0) ^ α) := by
    ext t
    have hfun : barrierFun α = fun s : ℝ ↦ (1 / Real.Gamma (1 + α)) * (s - 0) ^ α := by
      ext s; simp [barrierFun, div_eq_inv_mul]
    rw [hfun, deriv_const_mul_field, Pi.smul_apply, smul_eq_mul]
  rw [MeasureTheory.caputoDeriv_def, hderiv_eq, MeasureTheory.riemannLiouvilleIntegral_const_smul,
    ← MeasureTheory.caputoDeriv_def,
    MeasureTheory.caputoDeriv_sub_rpow hα1 hα0 (Nat.cast_pos.mpr (by omega)),
    sub_zero, sub_self, Real.rpow_zero, mul_one, show α + 1 - α = 1 by ring, Real.Gamma_one,
    div_one, show 1 + α = α + 1 by ring, smul_eq_mul, one_div_mul_cancel hG.ne']

private lemma integrableOn_barrier_kernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun s : ℝ ↦ ((n : ℝ) - s) ^ (-α) * deriv (barrierFun α) s)
      (Ioo 0 (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbeta0 := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow
    (a := α) (b := 1 - α) (by linarith) (by linarith)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hbeta : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1) * (1 - u) ^ (-α)) volume 0 1 := by
    simpa only [show (1 - α) - 1 = -α by ring] using hbeta0
  have hdiv := IntervalIntegrable.comp_mul_right (c := (n : ℝ)⁻¹) hbeta
  simp only [zero_div, one_div, inv_inv] at hdiv
  have hcongr : IntegrableOn (fun s : ℝ ↦ ((n : ℝ) - s) ^ (-α) * barrierDeriv α s)
      (Ioo 0 (n : ℝ)) := by
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hn_pos.le).mp
      (hdiv.const_mul ((1 / Real.Gamma α) * (n : ℝ) ^ (-1 : ℝ)))).congr_fun
      (fun s hs ↦ ?_) measurableSet_Ioo
    have hs0 : 0 < s := hs.1
    have hns : 0 < (n : ℝ) - s := sub_pos.mpr hs.2
    have h2 : 1 - s * (n : ℝ)⁻¹ = ((n : ℝ) - s) * (n : ℝ)⁻¹ := by
      field_simp [hn_pos.ne']
    dsimp only [barrierDeriv]
    rw [h2, Real.mul_rpow hs0.le (inv_nonneg.mpr hn_pos.le),
      Real.mul_rpow hns.le (inv_nonneg.mpr hn_pos.le)]
    have hinv : ((n : ℝ)⁻¹) ^ (α - 1) * ((n : ℝ)⁻¹) ^ (-α) = (n : ℝ) := by
      rw [← Real.rpow_add (inv_pos.mpr hn_pos), show α - 1 + -α = -1 by ring,
        Real.rpow_neg_one, inv_inv]
    calc (1 / Real.Gamma α) * (n : ℝ) ^ (-1 : ℝ) *
          (s ^ (α - 1) * ((n : ℝ)⁻¹) ^ (α - 1) * (((n : ℝ) - s) ^ (-α) * ((n : ℝ)⁻¹) ^ (-α)))
        = (1 / Real.Gamma α) * ((n : ℝ) ^ (-1 : ℝ) *
            (((n : ℝ)⁻¹) ^ (α - 1) * ((n : ℝ)⁻¹) ^ (-α))) *
            (((n : ℝ) - s) ^ (-α) * s ^ (α - 1)) := by ring
      _ = ((n : ℝ) - s) ^ (-α) * ((1 / Real.Gamma α) * s ^ (α - 1)) := by
          rw [hinv, Real.rpow_neg_one, inv_mul_cancel₀ hn_pos.ne']; ring
  refine hcongr.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
  rw [(hasDerivAt_barrierFun hα0 hs.1).deriv]

private lemma cell_barrier_kernel_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n j : ℕ} (hj : j < n) :
    (∫ s in (j : ℝ)..((j + 1 : ℕ) : ℝ), ((n : ℝ) - s) ^ (-α) * deriv (barrierFun α) s) ≤
      (barrierFun α ((j + 1 : ℕ) : ℝ) - barrierFun α (j : ℝ)) *
        ∫ s in (j : ℝ)..((j + 1 : ℕ) : ℝ), ((n : ℝ) - s) ^ (-α) := by
  have hn1 : 1 ≤ n := by omega
  let a : ℝ := (j : ℝ)
  let b : ℝ := ((j + 1 : ℕ) : ℝ)
  have hab : a < b := Nat.cast_lt.mpr (Nat.lt_succ_self j)
  have hba1 : b - a = 1 := by dsimp only [a, b]; push_cast; ring
  have ha0 : 0 ≤ a := Nat.cast_nonneg j
  have hbn : b ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
  have hsub_Ioo : Ioo a b ⊆ Ioo 0 (n : ℝ) :=
    Ioo_subset_Ioo ha0 hbn
  have hcont : ContinuousOn (barrierFun α) (Icc a b) := by
    refine (ContinuousOn.rpow_const continuousOn_id fun t _ ↦ Or.inr hα0.le).div_const _
  obtain ⟨sj, hsj, hslope⟩ := exists_hasDerivAt_eq_slope (barrierFun α) (barrierDeriv α) hab
    hcont (fun t ht ↦ hasDerivAt_barrierFun hα0 (ha0.trans_lt ht.1))
  rw [hba1, div_one] at hslope
  set Δu : ℝ := barrierFun α b - barrierFun α a
  set c_j : ℝ := ((n : ℝ) - sj) ^ (-α)
  have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hint_lhs : IntervalIntegrable
      (fun s : ℝ ↦ ((n : ℝ) - s) ^ (-α) * deriv (barrierFun α) s) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr
      ((integrableOn_barrier_kernel hα0 hα1 hn1).mono_set hsub_Ioo)
  have hint_k : IntervalIntegrable (fun s : ℝ ↦ ((n : ℝ) - s) ^ (-α)) volume a b := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume ((n : ℝ) - b) ((n : ℝ) - a) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    simpa using (h0.comp_sub_left (n : ℝ)).symm
  have hint_d : IntervalIntegrable (barrierDeriv α) volume a b := by
    have h0 : IntervalIntegrable (fun s : ℝ ↦ s ^ (α - 1)) volume a b :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact h0.const_mul (1 / Real.Gamma α)
  have hftc : (∫ s in a..b, barrierDeriv α s) = Δu :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hcont
      (fun s hs ↦ hasDerivAt_barrierFun hα0 (ha0.trans_lt hs.1)) hint_d
  have hint_d_eq : (∫ s in a..b, deriv (barrierFun α) s) = Δu := by
    rw [← hftc, intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      (hasDerivAt_barrierFun hα0 (ha0.trans_lt hs.1)).deriv
  have hd_ae : IntervalIntegrable (deriv (barrierFun α)) volume a b := by
    refine IntervalIntegrable.congr_ae hint_d ?_
    rw [Filter.EventuallyEq, uIoc_of_le hab.le, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with s hs
    exact (hasDerivAt_barrierFun hα0 (ha0.trans_lt hs.1)).deriv.symm
  have hint_rhs : IntervalIntegrable
      (fun s : ℝ ↦ ((n : ℝ) - s) ^ (-α) * Δu + c_j * (deriv (barrierFun α) s - Δu))
      volume a b :=
    (hint_k.mul_const Δu).add ((hd_ae.sub intervalIntegrable_const).const_mul c_j)
  have hpt : ∀ s ∈ Ioo a b,
      ((n : ℝ) - s) ^ (-α) * deriv (barrierFun α) s ≤
        ((n : ℝ) - s) ^ (-α) * Δu + c_j * (deriv (barrierFun α) s - Δu) := by
    intro s hs
    have hs_pos : 0 < s := ha0.trans_lt hs.1
    have hsj_pos : 0 < sj := ha0.trans_lt hsj.1
    have hns_pos : 0 < (n : ℝ) - s := sub_pos.mpr (hs.2.trans_le hbn)
    have hnsj_pos : 0 < (n : ℝ) - sj := sub_pos.mpr (hsj.2.trans_le hbn)
    have hd_s : deriv (barrierFun α) s = barrierDeriv α s :=
      (hasDerivAt_barrierFun hα0 hs_pos).deriv
    rw [hd_s, ← hslope]
    have hprod : (((n : ℝ) - s) ^ (-α) - ((n : ℝ) - sj) ^ (-α)) *
        (barrierDeriv α s - barrierDeriv α sj) ≤ 0 := by
      rcases le_total s sj with hssj | hsjs
      · refine mul_nonpos_of_nonpos_of_nonneg ?_ ?_
        · exact sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hnsj_pos
            (sub_le_sub_left hssj (n : ℝ)) (by linarith))
        · dsimp only [barrierDeriv]
          exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hs_pos hssj (by linarith)) (by positivity))
      · refine mul_nonpos_of_nonneg_of_nonpos ?_ ?_
        · exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hns_pos
            (sub_le_sub_left hsjs (n : ℝ)) (by linarith))
        · dsimp only [barrierDeriv]
          exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hsj_pos hsjs (by linarith)) (by positivity))
    dsimp only [c_j]
    linarith [show (((n : ℝ) - s) ^ (-α) - ((n : ℝ) - sj) ^ (-α)) *
        (barrierDeriv α s - barrierDeriv α sj) =
      ((n : ℝ) - s) ^ (-α) * barrierDeriv α s -
        (((n : ℝ) - s) ^ (-α) * barrierDeriv α sj +
          ((n : ℝ) - sj) ^ (-α) * (barrierDeriv α s - barrierDeriv α sj)) by ring]
  have hmono : (∫ s in a..b, ((n : ℝ) - s) ^ (-α) * deriv (barrierFun α) s) ≤
      ∫ s in a..b, (((n : ℝ) - s) ^ (-α) * Δu + c_j * (deriv (barrierFun α) s - Δu)) := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hint_lhs)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hint_rhs)
      measurableSet_Ioo hpt
  rw [intervalIntegral.integral_add (hint_k.mul_const Δu)
      ((hd_ae.sub intervalIntegrable_const).const_mul c_j),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hd_ae intervalIntegrable_const, hint_d_eq,
    intervalIntegral.integral_const, smul_eq_mul, hba1, one_mul, sub_self, mul_zero,
    add_zero, mul_comm _ Δu] at hmono
  exact hmono

private lemma one_le_l1GridScheme_unit_barrier {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ l1GridScheme α 1 1 (gridBarrier α) n := by
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hgrid_n : ∀ k : ℕ, gridPoint (n : ℝ) n k = (k : ℝ) := fun k ↦ by
    rw [gridPoint_def, div_self hn_pos.ne', mul_one]
  have hscheme_eq : l1GridScheme α 1 1 (gridBarrier α) n =
      l1Scheme α (n : ℝ) n (barrierFun α) n := by
    rw [l1GridScheme_def, l1Scheme_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hn0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hn0),
      div_self hn_pos.ne', Nat.cast_one, div_one]
    simp only [hgrid_n, gridBarrier, barrierFun, Nat.cast_zero]
  rw [hscheme_eq, l1Scheme_eq_piecewise_integral hα0 hα1 hn_pos (by omega)]
  simp only [div_self hn_pos.ne', div_one, hgrid_n]
  have hcap : (1 : ℝ) = (1 / Real.Gamma (1 - α)) *
      ∑ j ∈ Finset.range n,
        ∫ s in (j : ℝ)..((j + 1 : ℕ) : ℝ), ((n : ℝ) - s) ^ (-α) * deriv (barrierFun α) s := by
    nth_rw 1 [← caputoDeriv_barrier_at_nat hα0 hα1 hn]
    rw [MeasureTheory.caputoDeriv_def,
      MeasureTheory.riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hn_pos.le]
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ (k : ℝ)) (n := n) fun k hk ↦ by
        have hsub : Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Ioo 0 (n : ℝ) :=
          Ioo_subset_Ioo (Nat.cast_nonneg k) (Nat.cast_le.mpr (by omega))
        exact (intervalIntegrable_iff_integrableOn_Ioo_of_le
          (Nat.cast_le.mpr (Nat.le_succ k))).mpr
          ((integrableOn_barrier_kernel hα0 hα1 hn).mono_set hsub)
    simp only [Nat.cast_zero] at hsum
    rw [hsum, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [smul_eq_mul, show (1 - α) - 1 = -α by ring]
    ring
  nth_rw 1 [hcap]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_)
    (div_nonneg zero_le_one hG1α.le)
  exact cell_barrier_kernel_le hα0 hα1 (Finset.mem_range.mp hj)

private lemma gridBarrier_step_ineq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.Gamma (2 - α) +
      ∑ i ∈ Finset.Ico 1 n, (l1Weight α (n - i - 1) - l1Weight α (n - i)) * gridBarrier α i ≤
      gridBarrier α n := by
  have hn0 : n ≠ 0 := by omega
  have hG : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have h1 := one_le_l1GridScheme_unit_barrier hα0 hα1 hn
  rw [l1GridScheme_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn0)] at h1
  have h0 : gridBarrier α 0 = 0 := by
    simp [gridBarrier, Real.zero_rpow hα0.ne']
  rw [h0, mul_zero, sub_zero] at h1
  simp only [Nat.cast_one, div_one, Real.one_rpow] at h1
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hG, one_mul] at h1
  linarith

/-- **Unconditional discrete stability of the L1 scheme**: for $0 < \alpha < 1$, $0 < T$,
$0 < N$, $\lambda \ge 0$, and any grid error sequence $e : \mathbb{N} \to \mathbb{R}$ with
$e_0 = 0$, every $1 \le n \le N$ satisfies
$|e_n| \le \frac{t_N^\alpha}{\Gamma(1 + \alpha)} \max_{1 \le m \le N}
|\delta_\tau^\alpha e_m + \lambda e_m|$. -/
theorem discrete_l1_stability {α T lam : ℝ} {N : ℕ} {e : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hN : 0 < N) (hlam : 0 ≤ lam)
    (he0 : e 0 = 0) :
    ∀ n ∈ Finset.Icc 1 N,
      |e n| ≤ ((gridPoint T N N) ^ α / Real.Gamma (1 + α)) *
        (Finset.Icc 1 N).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
          (fun m ↦ |l1GridScheme α T N e m + lam * e m|) := by
  let τ : ℝ := T / (N : ℝ)
  have hτ : 0 < τ := div_pos hT (Nat.cast_pos.mpr hN)
  have hG2α : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG1α : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  let c : ℝ := τ ^ (-α) / Real.Gamma (2 - α)
  have hc : 0 < c := div_pos (Real.rpow_pos_of_pos hτ _) hG2α
  let M : ℝ := (Finset.Icc 1 N).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
    (fun m ↦ |l1GridScheme α T N e m + lam * e m|)
  have hM_nn : 0 ≤ M :=
    (abs_nonneg _).trans (Finset.le_sup' (fun m ↦ |l1GridScheme α T N e m + lam * e m|)
      (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))
  have hind : ∀ n : ℕ, 1 ≤ n → n ≤ N → |e n| ≤ gridBarrier α n * τ ^ α * M := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn1 hnN
      have hn0 : n ≠ 0 := by omega
      have hres_le : |l1GridScheme α T N e n + lam * e n| ≤ M :=
        Finset.le_sup' (fun m ↦ |l1GridScheme α T N e m + lam * e m|)
          (Finset.mem_Icc.mpr ⟨hn1, hnN⟩)
      have hl1 : l1GridScheme α T N e n =
          c * (e n -
            ∑ i ∈ Finset.Ico 1 n, (l1Weight α (n - i - 1) - l1Weight α (n - i)) * e i) := by
        rw [l1GridScheme_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn0), he0, mul_zero, sub_zero]
      have hdecomp : (c + lam) * e n =
          (l1GridScheme α T N e n + lam * e n) +
            c * ∑ i ∈ Finset.Ico 1 n, (l1Weight α (n - i - 1) - l1Weight α (n - i)) * e i := by
        rw [hl1]; ring
      have hsum_le :
          (∑ i ∈ Finset.Ico 1 n, |(l1Weight α (n - i - 1) - l1Weight α (n - i)) * e i|) ≤
            (∑ i ∈ Finset.Ico 1 n,
              (l1Weight α (n - i - 1) - l1Weight α (n - i)) * gridBarrier α i) *
              (τ ^ α * M) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        obtain ⟨hi1, hin⟩ := Finset.mem_Ico.mp hi
        have hw_pos : 0 < l1Weight α (n - i - 1) - l1Weight α (n - i) :=
          sub_pos.mpr (l1Weight_strictAnti hα0 hα1 (by omega))
        rw [abs_mul, abs_of_pos hw_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((ih i hin hi1 (hin.le.trans hnN)).trans_eq (mul_assoc _ _ _)) hw_pos.le
      have hclam_abs : c * |e n| ≤ (c + lam) * |e n| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have htri : (c + lam) * |e n| ≤
          M + c * ((∑ i ∈ Finset.Ico 1 n,
            (l1Weight α (n - i - 1) - l1Weight α (n - i)) * gridBarrier α i) * (τ ^ α * M)) := by
        have h1 : (c + lam) * |e n| = |(c + lam) * e n| := by
          rw [abs_mul, abs_of_pos (add_pos_of_pos_of_nonneg hc hlam)]
        rw [h1, hdecomp]
        calc |(l1GridScheme α T N e n + lam * e n) +
                c * ∑ i ∈ Finset.Ico 1 n,
                  (l1Weight α (n - i - 1) - l1Weight α (n - i)) * e i|
            ≤ |l1GridScheme α T N e n + lam * e n| +
                |c * ∑ i ∈ Finset.Ico 1 n,
                  (l1Weight α (n - i - 1) - l1Weight α (n - i)) * e i| := abs_add_le _ _
          _ ≤ M + c * ∑ i ∈ Finset.Ico 1 n,
                |(l1Weight α (n - i - 1) - l1Weight α (n - i)) * e i| := by
              rw [abs_mul, abs_of_pos hc]
              exact add_le_add hres_le
                (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hc.le)
          _ ≤ M + c * ((∑ i ∈ Finset.Ico 1 n,
                (l1Weight α (n - i - 1) - l1Weight α (n - i)) * gridBarrier α i) *
                (τ ^ α * M)) := by
              gcongr
      have hM_id : M = c * (Real.Gamma (2 - α) * (τ ^ α * M)) := by
        dsimp only [c]
        have hτ_pow : τ ^ (-α) * τ ^ α = 1 := by
          rw [← Real.rpow_add hτ, neg_add_cancel, Real.rpow_zero]
        calc M = (τ ^ (-α) * τ ^ α) * (Real.Gamma (2 - α) / Real.Gamma (2 - α)) * M := by
              rw [hτ_pow, div_self hG2α.ne', one_mul, one_mul]
          _ = (τ ^ (-α) / Real.Gamma (2 - α)) * (Real.Gamma (2 - α) * (τ ^ α * M)) := by ring
      have hstep := gridBarrier_step_ineq hα0 hα1 hn1
      have hcomb : c * |e n| ≤ c * (gridBarrier α n * (τ ^ α * M)) := by
        calc c * |e n| ≤ (c + lam) * |e n| := hclam_abs
          _ ≤ M + c * ((∑ i ∈ Finset.Ico 1 n,
                (l1Weight α (n - i - 1) - l1Weight α (n - i)) * gridBarrier α i) *
                (τ ^ α * M)) := htri
          _ = c * (Real.Gamma (2 - α) * (τ ^ α * M)) +
                c * ((∑ i ∈ Finset.Ico 1 n,
                  (l1Weight α (n - i - 1) - l1Weight α (n - i)) * gridBarrier α i) *
                  (τ ^ α * M)) := by
              nth_rw 1 [hM_id]
          _ = c * ((Real.Gamma (2 - α) + ∑ i ∈ Finset.Ico 1 n,
                (l1Weight α (n - i - 1) - l1Weight α (n - i)) * gridBarrier α i) *
                (τ ^ α * M)) := by
              ring
          _ ≤ c * (gridBarrier α n * (τ ^ α * M)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hstep (mul_nonneg (Real.rpow_nonneg hτ.le _) hM_nn))
                hc.le
      exact (le_of_mul_le_mul_left hcomb hc).trans_eq (by ring)
  intro n hn
  obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
  have hbn : gridBarrier α n * τ ^ α ≤ (gridPoint T N N) ^ α / Real.Gamma (1 + α) := by
    have hmul : gridBarrier α n * τ ^ α = (gridPoint T N n) ^ α / Real.Gamma (1 + α) := by
      dsimp only [gridBarrier, τ]
      rw [gridPoint_def, Real.mul_rpow (Nat.cast_nonneg n) hτ.le, div_mul_eq_mul_div]
    rw [hmul]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (gridPoint_mem_Icc hT.le (hnN.trans le_rfl)).1
        ((gridPoint_strictMono hT hN).monotone hnN) hα0.le)
      hG1α.le
  exact (hind n hn1 hnN).trans (mul_le_mul_of_nonneg_right hbn hM_nn)

end DiscreteStability

/-! ### 5. Global Convergence Theorem for the Fractional ODE -/

section GlobalConvergence

/-- **Global convergence for the linear Caputo fractional ODE**: if $y$ solves
$D^\alpha y(t) + \lambda y(t) = f(t)$ on $(0, T]$ with $y(0) = y_0$, $Y$ solves the discrete L1
scheme with $Y_0 = y_0$, and the truncation error satisfies $R_n(y) \le M$ for all $1 \le n \le N$,
then for every $1 \le n \le N$,
$|y(t_n) - Y_n| \le \frac{T^\alpha}{\Gamma(1 + \alpha)} M$. -/
theorem fractional_ode_l1_convergence_of_truncationBound {α T lam y0 M : ℝ} {f y : ℝ → ℝ}
    {N : ℕ} {Y : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hN : 0 < N) (hlam : 0 ≤ lam)
    (hy : IsExactFractionalODESol α T lam y0 f y)
    (hY : IsDiscreteL1ODESol α T lam y0 f N Y)
    (hR : ∀ n ∈ Finset.Icc 1 N, truncationError α T N y n ≤ M) :
    ∀ n ∈ Finset.Icc 1 N,
      |y (gridPoint T N n) - Y n| ≤ (T ^ α / Real.Gamma (1 + α)) * M := by
  obtain ⟨he0, he_eq⟩ := discrete_error_equation hT hN hy hY
  have hsup : (Finset.Icc 1 N).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
      (fun m ↦ |l1GridScheme α T N (fun k ↦ y (gridPoint T N k) - Y k) m +
        lam * (y (gridPoint T N m) - Y m)|) ≤ M := by
    refine Finset.sup'_le _ _ fun m hm ↦ ?_
    rw [he_eq m hm, abs_neg, ← truncationError_def]
    exact hR m hm
  have hgridN : gridPoint T N N = T := by
    rw [gridPoint_def, mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne')]
  have hcoeff_nn : 0 ≤ T ^ α / Real.Gamma (1 + α) :=
    div_nonneg (Real.rpow_nonneg hT.le _) (Real.Gamma_pos_of_pos (by linarith)).le
  intro n hn
  have hstab := discrete_l1_stability (e := fun k ↦ y (gridPoint T N k) - Y k)
    hα0 hα1 hT hN hlam he0 n hn
  rw [hgridN] at hstab
  exact hstab.trans (mul_le_mul_of_nonneg_left hsup hcoeff_nn)

/-- **Theorem 2 (Global convergence for the linear Caputo fractional ODE in weighted Sobolev
spaces)**:
Let $0 < \alpha < 1$, $1 < p < \infty$, $0 < T$, $\lambda \ge 0$, and $\omega \in A_p(0, T)$.
If $y \in W^{2,p}_\omega(0, T)$ solves the exact fractional ODE
$D^\alpha y(t) + \lambda y(t) = f(t)$ on $(0, T]$ with $y(0) = y_0$ and $Y$ solves the discrete L1
scheme $\delta_\tau^\alpha Y_n + \lambda Y_n = f(t_n)$ ($1 \le n \le N$) with $Y_0 = y_0$, then
there exists a constant $C > 0$ independent of $N$ and $n$ such that for all $N \ge 1$ and
$1 \le n \le N$ ($\tau = T / N$),
$$|y(t_n) - Y_n| \le C \tau^{2 - \alpha - 1/p} \Lambda(\omega, \tau)
\|y\|_{W^{2,p}_\omega(0, T)}.$$ -/
theorem fractional_ode_l1_convergence {α T p lam y0 : ℝ} {f y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hp : 1 < p) (hT : 0 < T) (hlam : 0 ≤ lam)
    {ω : ℝ → ℝ} (hω : IsIntervalMuckenhouptWeight T p ω)
    (hy_sob : MemWeightedSobolev T 2 p ω y)
    (hy_sol : IsExactFractionalODESol α T lam y0 f y) :
    ∃ C > 0, ∀ {N : ℕ} {Y : ℕ → ℝ}, 0 < N →
      IsDiscreteL1ODESol α T lam y0 f N Y →
      ∀ n ∈ Finset.Icc 1 N,
        |y (gridPoint T N n) - Y n| ≤
          C * (T / (N : ℝ)) ^ (2 - α - 1 / p) * weightModulus T p N ω *
            weightedSobolevNorm T 2 p ω y := by
  obtain ⟨C₀, hC₀_pos, hThm1⟩ := l1_truncation_error_bound hα0 hα1 hp
  have hG1α : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨(T ^ α / Real.Gamma (1 + α)) * C₀, by positivity, fun {N Y} hN hY n hn ↦ ?_⟩
  have hconv := fractional_ode_l1_convergence_of_truncationBound hα0 hα1 hT hN hlam hy_sol hY
    (M := C₀ * (T / (N : ℝ)) ^ (2 - α - 1 / p) * weightModulus T p N ω *
      weightedSobolevNorm T 2 p ω y)
    fun m hm ↦ hThm1 hT hω hN (Finset.mem_Icc.mp hm).2 hy_sob
  refine (hconv n hn).trans_eq ?_
  ring

/-- **Joint non-vacuity witness on a genuine singular fractional ODE solution**:
With $T = 1$, $p = 3$, $\omega(t) = t^1 \in A_3(0, 1)$, $\alpha = 1/2$, $\lambda = 1$, and
$y_0 = 0$, the non-smooth fractional power function $y(t) = t^{3/2}$ ($t \ge 0$) belongs to the
weighted Sobolev space $W^{2,3}_{t^1}(0, 1)$ while failing to belong to the unweighted Sobolev
space $W^{2,3}(0, 1)$, and solves $D^{1/2} y(t) + y(t) = f(t)$ on $(0, 1]$ alongside its discrete
L1 approximations $Y^{(N)}$ for all $N \ge 1$. -/
theorem exists_singular_weightedSobolev_fractionalODESol :
    ∃ (f y : ℝ → ℝ),
      IsIntervalMuckenhouptWeight 1 3 (powerWeight 1) ∧
      MemWeightedSobolev 1 2 3 (powerWeight 1) y ∧
      ¬ MemWeightedSobolev 1 2 3 (fun _ ↦ 1) y ∧
      IsExactFractionalODESol (1 / 2) 1 1 0 f y ∧
      ∀ {N : ℕ}, 0 < N →
        IsDiscreteL1ODESol (1 / 2) 1 1 0 f N (discreteL1ODESol (1 / 2) 1 1 0 f N) := by
  let y : ℝ → ℝ := fun t ↦ if 0 ≤ t then t ^ ((3 : ℝ) / 2) else 0
  let f : ℝ → ℝ := fun t ↦ (Real.Gamma ((3 : ℝ) / 2 + 1) / Real.Gamma 2) * t ^ (1 : ℝ) +
    t ^ ((3 : ℝ) / 2)
  have hω : IsIntervalMuckenhouptWeight 1 3 (powerWeight 1) :=
    isIntervalMuckenhouptWeight_powerWeight zero_lt_one (by norm_num) zero_le_one (by norm_num)
  have hy_nonneg : ∀ {t : ℝ}, 0 ≤ t → y t = t ^ ((3 : ℝ) / 2) := fun {t} ht ↦ by
    simp only [y, ht, ↓reduceIte]
  have hy_nhds : ∀ {t : ℝ}, 0 < t → y =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ ((3 : ℝ) / 2) := fun {t} ht ↦
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun _ hs ↦ hy_nonneg hs.le
  have hd1 : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt y (((3 : ℝ) / 2) * t ^ ((1 : ℝ) / 2)) t := by
    intro t ht
    refine HasDerivAt.congr_of_eventuallyEq ?_ (hy_nhds ht.1)
    convert (hasDerivAt_id' t).rpow_const (p := (3 : ℝ) / 2) (Or.inl ht.1.ne') using 1
    norm_num
  have hd2 : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ ((3 : ℝ) / 2) * s ^ ((1 : ℝ) / 2))
        (((3 : ℝ) / 4) * t ^ (-(1 : ℝ) / 2)) t := by
    intro t ht
    convert ((hasDerivAt_id' t).rpow_const (p := (1 : ℝ) / 2)
      (Or.inl ht.1.ne')).const_mul ((3 : ℝ) / 2) using 1
    ring_nf
  have hd0 : HasDerivAt y 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hy0 : y 0 = 0 := by simp [y]
    have hbound : ∀ h : ℝ, ‖h⁻¹ • (y h - y 0)‖ ≤ |h| ^ ((1 : ℝ) / 2) := by
      intro h
      rw [hy0, sub_zero, smul_eq_mul, Real.norm_eq_abs]
      rcases lt_trichotomy h 0 with hlt | rfl | hgt
      · simp only [y, hlt.not_ge, ↓reduceIte, mul_zero, abs_zero]
        exact Real.rpow_nonneg (abs_nonneg h) _
      · simp
      · have hpos : 0 ≤ h⁻¹ * y h := by
          rw [hy_nonneg hgt.le]; positivity
        rw [abs_of_nonneg hpos, abs_of_pos hgt, hy_nonneg hgt.le]
        have hpow_split : h ^ ((3 : ℝ) / 2) = h * h ^ ((1 : ℝ) / 2) := by
          nth_rw 2 [← Real.rpow_one h]
          rw [← Real.rpow_add hgt]
          congr 1; norm_num
        rw [hpow_split, ← mul_assoc, inv_mul_cancel₀ hgt.ne', one_mul]
    have htend : Filter.Tendsto (fun h : ℝ ↦ |h| ^ ((1 : ℝ) / 2)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun h : ℝ ↦ |h| ^ ((1 : ℝ) / 2)) :=
        Continuous.rpow_const continuous_abs fun _ ↦ Or.inr (by norm_num)
      have h0 : |0| ^ ((1 : ℝ) / 2) = (0 : ℝ) := by norm_num
      have ht0 : Filter.Tendsto (fun h : ℝ ↦ |h| ^ ((1 : ℝ) / 2)) (𝓝 0) (𝓝 0) := by
        convert hc.tendsto 0 using 2
        norm_num
      exact ht0.mono_left nhdsWithin_le_nhds
    simpa only [zero_add] using squeeze_zero_norm hbound htend
  have hderiv1_Icc : EqOn (iteratedDeriv 1 y) (fun t : ℝ ↦ ((3 : ℝ) / 2) * t ^ ((1 : ℝ) / 2))
      (Icc 0 1) := by
    intro t ht
    rw [iteratedDeriv_one]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [hd0.deriv]
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · have hd_at1 : HasDerivAt y (((3 : ℝ) / 2) * (1 : ℝ) ^ ((1 : ℝ) / 2)) 1 := by
          refine HasDerivAt.congr_of_eventuallyEq ?_ (hy_nhds zero_lt_one)
          convert (hasDerivAt_id' (1 : ℝ)).rpow_const (p := (3 : ℝ) / 2)
            (Or.inl one_ne_zero) using 1
          norm_num
        exact hd_at1.deriv
      · exact (hd1 t ⟨ht0, ht1⟩).deriv
  have hderiv2 : EqOn (iteratedDeriv 2 y) (fun t : ℝ ↦ ((3 : ℝ) / 4) * t ^ (-(1 : ℝ) / 2))
      (Ioo 0 1) := by
    intro t ht
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hcongr : deriv (deriv y) t = deriv (fun s : ℝ ↦ ((3 : ℝ) / 2) * s ^ ((1 : ℝ) / 2)) t :=
      Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)
        fun s hs ↦ (hd1 s hs).deriv)
    rw [hcongr]
    exact (hd2 t ht).deriv
  have hint_rpow : ∀ β : ℝ, -1 < β → IntegrableOn (fun t : ℝ ↦ t ^ β) (Ioo 0 1) := fun β hβ ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hβ)
  have hmemLp_of_int : ∀ {g : ℝ → ℝ},
      AEStronglyMeasurable g (volume.restrict (Ioo 0 1)) →
      IntegrableOn (fun t ↦ |g t| ^ (3 : ℝ) * powerWeight 1 t) (Ioo 0 1) →
      MemWeightedLp 1 3 (powerWeight 1) g := by
    intro g hg_meas hint
    have hg_meas_w : AEStronglyMeasurable g
        ((volume.restrict (Ioo 0 1)).withDensity fun t ↦ ENNReal.ofReal (powerWeight 1 t)) :=
      hg_meas.mono_ac (withDensity_absolutelyContinuous _ _)
    rw [memWeightedLp_iff, MemLp, weightedIntervalMeasure_def,
      eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofReal_ne_top hg_meas_w,
      eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal (by norm_num)]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul₀' hω.aemeasurable_ofReal
        (hg_meas_w.eNorm.pow_const (3 : ℝ))]
    simp only [Pi.mul_apply]
    have hae : (fun t ↦ ENNReal.ofReal (powerWeight 1 t) * ‖g t‖ₑ ^ (3 : ℝ)) =ᵐ[
        volume.restrict (Ioo 0 1)] fun t ↦ ENNReal.ofReal (|g t| ^ (3 : ℝ) * powerWeight 1 t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        mul_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) 3)]
    rw [lintegral_congr_ae hae,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) 3) (hω.nonneg_on t ht))]
    exact ENNReal.ofReal_ne_top
  have hcont0 : ContinuousOn (iteratedDeriv 0 y) (Icc 0 1) := by
    rw [iteratedDeriv_zero]
    exact (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by norm_num)).congr
      fun _ ht ↦ hy_nonneg ht.1
  have hcont1 : ContinuousOn (iteratedDeriv 1 y) (Icc 0 1) :=
    ((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun _ _ ↦ Or.inr (by norm_num))).congr hderiv1_Icc)
  have hy_sob : MemWeightedSobolev 1 2 3 (powerWeight 1) y := by
    refine memWeightedSobolev_of_hasDerivAt ?_ ?_ ?_ ?_
    · intro k hk
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · refine hmemLp_of_int
          ((hcont0.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ?_
        refine IntegrableOn.congr_fun (hint_rpow ((11 : ℝ) / 2) (by norm_num))
          (fun t ht ↦ ?_) measurableSet_Ioo
        have hy_t : iteratedDeriv 0 y t = t ^ ((3 : ℝ) / 2) := by
          rw [iteratedDeriv_zero]; exact hy_nonneg ht.1.le
        have hnn : 0 ≤ t ^ ((3 : ℝ) / 2) := Real.rpow_nonneg ht.1.le _
        rw [hy_t, abs_of_nonneg hnn, powerWeight_apply, Real.rpow_one,
          ← Real.rpow_mul ht.1.le]
        have hrhs : t ^ ((3 : ℝ) / 2 * 3) * t = t ^ ((11 : ℝ) / 2) := by
          nth_rw 2 [← Real.rpow_one t]
          rw [← Real.rpow_add ht.1]
          congr 1; norm_num
        exact hrhs.symm
      · refine hmemLp_of_int
          ((hcont1.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ?_
        refine IntegrableOn.congr_fun
          ((hint_rpow ((5 : ℝ) / 2) (by norm_num)).const_mul (((3 : ℝ) / 2) ^ (3 : ℝ)))
          (fun t ht ↦ ?_) measurableSet_Ioo
        rw [hderiv1_Icc (Ioo_subset_Icc_self ht)]
        have hnn : 0 ≤ ((3 : ℝ) / 2) * t ^ ((1 : ℝ) / 2) :=
          mul_nonneg (by norm_num) (Real.rpow_nonneg ht.1.le _)
        rw [abs_of_nonneg hnn, Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht.1.le _),
          powerWeight_apply, Real.rpow_one, ← Real.rpow_mul ht.1.le, mul_assoc]
        congr 1
        have hrhs : t ^ ((1 : ℝ) / 2 * 3) * t = t ^ ((5 : ℝ) / 2) := by
          nth_rw 2 [← Real.rpow_one t]
          rw [← Real.rpow_add ht.1]
          congr 1; norm_num
        exact hrhs.symm
      · have hmeas2 : AEStronglyMeasurable (iteratedDeriv 2 y) (volume.restrict (Ioo 0 1)) := by
          have hc2 : ContinuousOn (fun t : ℝ ↦ ((3 : ℝ) / 4) * t ^ (-(1 : ℝ) / 2)) (Ioo 0 1) :=
            continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
              fun _ ht ↦ Or.inl ht.1.ne')
          refine (hc2.aestronglyMeasurable measurableSet_Ioo).congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact (hderiv2 ht).symm
        refine hmemLp_of_int hmeas2 ?_
        refine IntegrableOn.congr_fun
          ((hint_rpow (-(1 : ℝ) / 2) (by norm_num)).const_mul (((3 : ℝ) / 4) ^ (3 : ℝ)))
          (fun t ht ↦ ?_) measurableSet_Ioo
        rw [hderiv2 ht]
        have hnn : 0 ≤ ((3 : ℝ) / 4) * t ^ (-(1 : ℝ) / 2) :=
          mul_nonneg (by norm_num) (Real.rpow_nonneg ht.1.le _)
        rw [abs_of_nonneg hnn, Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht.1.le _),
          powerWeight_apply, Real.rpow_one, ← Real.rpow_mul ht.1.le, mul_assoc]
        congr 1
        have hrhs : t ^ (-(1 : ℝ) / 2 * 3) * t = t ^ (-(1 : ℝ) / 2) := by
          nth_rw 2 [← Real.rpow_one t]
          rw [← Real.rpow_add ht.1]
          congr 1; norm_num
        exact hrhs.symm
    · intro k hk
      have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl
      · exact hcont0
      · exact hcont1
    · intro k hk
      have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl
      · intro t ht
        rw [iteratedDeriv_zero, zero_add, hderiv1_Icc (Ioo_subset_Icc_self ht)]
        exact hd1 t ht
      · intro t ht
        have hcongr : iteratedDeriv 1 y =ᶠ[𝓝 t] fun s : ℝ ↦ ((3 : ℝ) / 2) * s ^ ((1 : ℝ) / 2) :=
          Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)
            fun s hs ↦ hderiv1_Icc (Ioo_subset_Icc_self hs)
        rw [hderiv2 ht]
        exact (hd2 t ht).congr_of_eventuallyEq hcongr
    · intro k hk
      have hk_cases : k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl
      · refine IntegrableOn.congr_fun
          ((hint_rpow ((1 : ℝ) / 2) (by norm_num)).const_mul ((3 : ℝ) / 2))
          (fun t ht ↦ ?_) measurableSet_Ioo
        rw [zero_add, hderiv1_Icc (Ioo_subset_Icc_self ht)]
      · refine IntegrableOn.congr_fun
          ((hint_rpow (-(1 : ℝ) / 2) (by norm_num)).const_mul ((3 : ℝ) / 4))
          (fun t ht ↦ ?_) measurableSet_Ioo
        rw [show (1 : ℕ) + 1 = 2 from rfl, hderiv2 ht]
  have hy_not_unweighted : ¬ MemWeightedSobolev 1 2 3 (fun _ ↦ 1) y := by
    intro hmem
    have hlp2 := (memWeightedSobolev_iff.mp hmem).1 2 le_rfl
    rw [memWeightedLp_iff, MemLp, weightedIntervalMeasure_def] at hlp2
    have hrest1 : (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun _ ↦ ENNReal.ofReal 1) =
        volume.restrict (Ioo 0 1) := by simp
    rw [hrest1] at hlp2
    have hmeas2 : AEStronglyMeasurable (iteratedDeriv 2 y) (volume.restrict (Ioo 0 1)) := by
      have hc2 : ContinuousOn (fun t : ℝ ↦ ((3 : ℝ) / 4) * t ^ (-(1 : ℝ) / 2)) (Ioo 0 1) :=
        continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun _ ht ↦ Or.inl ht.1.ne')
      refine (hc2.aestronglyMeasurable measurableSet_Ioo).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (hderiv2 ht).symm
    rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofReal_ne_top hmeas2,
      eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal (by norm_num)] at hlp2
    have hlint_lt : (∫⁻ t in Ioo (0 : ℝ) 1, ‖iteratedDeriv 2 y t‖ₑ ^ (3 : ℝ)) < ⊤ := by
      by_contra hge; rw [not_lt, top_le_iff] at hge
      rw [hge, ENNReal.top_rpow_of_pos (by norm_num)] at hlp2
      exact lt_irrefl ⊤ hlp2
    have hint_norm3 : IntegrableOn (fun t : ℝ ↦ ‖iteratedDeriv 2 y t‖ ^ (3 : ℝ)) (Ioo 0 1) := by
      refine ⟨(hmeas2.norm.aemeasurable.pow_const _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) hlint_lt
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
      rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        ofReal_norm]
    have hcongr : IntegrableOn (fun t : ℝ ↦ ((3 : ℝ) / 4) ^ (3 : ℝ) * t ^ (-(3 : ℝ) / 2))
        (Ioo 0 1) := by
      refine IntegrableOn.congr_fun hint_norm3 (fun t ht ↦ ?_) measurableSet_Ioo
      rw [hderiv2 ht]
      have hnn : 0 ≤ ((3 : ℝ) / 4) * t ^ (-(1 : ℝ) / 2) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg ht.1.le _)
      rw [Real.norm_of_nonneg hnn, Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht.1.le _),
        ← Real.rpow_mul ht.1.le]
      congr 2; norm_num
    have hint_bad : IntegrableOn (fun t : ℝ ↦ t ^ (-(3 : ℝ) / 2)) (Ioo 0 1) := by
      have h1 := hcongr.const_mul ((((3 : ℝ) / 4) ^ (3 : ℝ))⁻¹)
      simp only [← mul_assoc, inv_mul_cancel₀ (by positivity : ((3 : ℝ) / 4) ^ (3 : ℝ) ≠ 0),
        one_mul] at h1
      exact h1
    set M : ℝ := ∫ t in Ioo (0 : ℝ) 1, t ^ (-(3 : ℝ) / 2)
    have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      Real.rpow_nonneg ht.1.le _
    set ε : ℝ := 1 / (M + 4) ^ (2 : ℕ)
    have hε0 : 0 < ε := by dsimp [ε]; positivity
    have hε1 : ε < 1 := by
      dsimp [ε]
      rw [div_lt_one (by positivity)]
      nlinarith
    have h0_not_mem : (0 : ℝ) ∉ uIcc ε 1 := by
      rw [uIcc_of_le hε1.le, mem_Icc]; intro h0; linarith [h0.1]
    have hsub_le : (∫ t in ε..1, t ^ (-(3 : ℝ) / 2)) ≤ M := by
      rw [intervalIntegral.integral_of_le hε1.le, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_set hint_bad
        (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ Real.rpow_nonneg ht.1.le _)
        (ae_of_all _ fun _ ht ↦ Ioo_subset_Ioo hε0.le le_rfl ht)
    have hval : (∫ t in ε..1, t ^ (-(3 : ℝ) / 2)) = 2 * (M + 4) - 2 := by
      rw [integral_rpow (Or.inr ⟨by norm_num, h0_not_mem⟩), Real.one_rpow]
      have hexp : -(3 : ℝ) / 2 + 1 = -(1 : ℝ) / 2 := by norm_num
      rw [hexp]
      have hε_pow : ε ^ (-(1 : ℝ) / 2) = M + 4 := by
        dsimp [ε]
        rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity)]
        norm_num
        rw [Real.rpow_neg_one, inv_inv]
      rw [hε_pow]
      ring
    linarith
  refine ⟨f, y, hω, hy_sob, hy_not_unweighted, ?_, fun hN ↦
    isDiscreteL1ODESol_discreteL1ODESol (by norm_num) (by norm_num) zero_lt_one hN zero_le_one⟩
  rw [isExactFractionalODESol_iff]
  refine ⟨by simp [y], fun t ht ↦ ?_⟩
  have hpow : MeasureTheory.caputoDeriv (1 / 2) 0 (fun s : ℝ ↦ (s - 0) ^ ((3 : ℝ) / 2)) t =
      Real.Gamma ((3 : ℝ) / 2 + 1) / Real.Gamma ((3 : ℝ) / 2 + 1 - 1 / 2) *
        (t - 0) ^ ((3 : ℝ) / 2 - 1 / 2) :=
    MeasureTheory.caputoDeriv_sub_rpow (by norm_num) (by norm_num) ht.1
  have hcongr_cap : MeasureTheory.caputoDeriv (1 / 2) 0 y t =
      MeasureTheory.caputoDeriv (1 / 2) 0 (fun s : ℝ ↦ (s - 0) ^ ((3 : ℝ) / 2)) t := by
    simp only [MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    congr 1
    have hs1 : s ∈ Icc 0 1 := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hderiv_rhs : deriv (fun r : ℝ ↦ (r - 0) ^ ((3 : ℝ) / 2)) s =
        ((3 : ℝ) / 2) * s ^ ((1 : ℝ) / 2) := by
      have hd := (hasDerivAt_id' s).rpow_const (p := (3 : ℝ) / 2) (Or.inl hs.1.ne')
      simpa [sub_zero, show (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 by norm_num] using hd.deriv
    rw [← iteratedDeriv_one, hderiv1_Icc hs1, hderiv_rhs]
  rw [hcongr_cap, hpow, hy_nonneg ht.1.le]
  simp only [sub_zero, one_mul, show (3 : ℝ) / 2 + 1 - 1 / 2 = 2 by norm_num,
    show (3 : ℝ) / 2 - 1 / 2 = 1 by norm_num]
  dsimp only [f]

end GlobalConvergence

end Papers.arxiv_2604_22470

end
