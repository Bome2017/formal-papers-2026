module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshuai Chu, Pingyao Feng, Vadim A.
   Kolotilov, Alexander Kurganov, Vladimir V. Ostapenko, "Novel Adaptive Methods for Hyperbolic
   Conservation Laws Based on New Quasi-Linear Seventh- and Ninth-Order Schemes",
   arXiv:2607.16918, https://arxiv.org/abs/2607.16918v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Basic
public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Taylor
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Conservation Laws, Stencil Weights, and Spatial Central Operators

This module formalizes the one-dimensional hyperbolic conservation law predicate, uniform 1-D cell
meshes, central-difference stencil weights of order $2\ell$ ($\ell \ge 1$) with existence and
uniqueness, conservative numerical-flux weights $b_i$ with telescoping and explicit rational
evaluations for $\ell \in \{2, 3, 4, 5\}$, and the high-order central-difference and artificial-
viscosity operators with Taylor consistency, all proved under standard Lean axioms.

## Main declarations

* **One-dimensional conservation laws and uniform meshes**:
  `IsClassicalConservationLaw1D`, `isClassicalConservationLaw1D_iff`,
  `isClassicalConservationLaw1D_const`, `isClassicalConservationLaw1D_linear_travelingWave`,
  `isClassicalConservationLaw1D_unit_advection`, `cellLeftEdge1D`, `cellRightEdge1D`,
  `cellCenter1D`, `cellRightEdge1D_sub_cellLeftEdge1D`,
  `cellLeftEdge1D_add_cellRightEdge1D_div_two`, `cellLeftEdge1D_add_one`.
* **Central-difference stencil system and conservative flux weights**:
  `IsCentralDiffWeights`, `qlDiffWeight`, `isCentralDiffWeights_qlDiffWeight`,
  `eq_qlDiffWeight_of_isCentralDiffWeights`, `qlFluxWeight`, `qlFluxWeight_natCast_of_mem_Icc`,
  `qlFluxWeight_one_sub`, `qlFluxWeight_eq_zero_of_not_mem_Icc`, `sum_qlFluxWeight_eq_one`,
  `qlFluxWeight_sub_succ_pos`, `qlFluxWeight_sub_succ_zero`, `qlFluxWeight_sub_succ_neg`,
  together with explicit rational evaluations for $\ell \in \{2, 3, 4, 5\}$.
* **Spatial central-difference and artificial-viscosity operators**:
  `qlCentralFluxDeriv`, `qlCentralFluxDeriv_poly_exact`, `qlCentralFluxDeriv_sub_deriv_isBigO`,
  `qlViscosityDiff`, `qlViscosityDiff_eq_sum_Icc`, `qlViscosityDiff_eq_evenCenteredDiff`,
  `qlViscosityDiff_sub_iteratedDeriv_isBigO`, `eval_add_mul_taylor_isBigO`, `isBigO_fun_sum`.

## Source correspondence

`Chu_Feng_Kolotilov_Kurganov_Ostapenko.tex`:
* `\label{1.1}`, `\label{Neum1}`: `IsClassicalConservationLaw1D`,
  `isClassicalConservationLaw1D_linear_travelingWave`, `cellLeftEdge1D`, `cellRightEdge1D`,
  `cellCenter1D`.
* `\label{sec21}`, `\label{2.1dd}`: `IsCentralDiffWeights`, `qlDiffWeight`,
  `isCentralDiffWeights_qlDiffWeight`, `eq_qlDiffWeight_of_isCentralDiffWeights`, `qlFluxWeight`.
* `\label{2.1b}` and line 301: `qlCentralFluxDeriv`, `qlViscosityDiff`.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Asymptotics Topology

namespace Papers.arxiv_2607_16918

/-! ### 1. One-Dimensional Conservation Laws and Uniform Cell Meshes -/

section ConservationLawAndMesh1D

/-- Classical smooth solution predicate for the one-dimensional system of conservation laws
$\partial_t U + \partial_x F(U) = 0$ on $\mathbb{R}^d$. -/
def IsClassicalConservationLaw1D {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (U : ℝ → ℝ → (Fin d → ℝ)) : Prop :=
  (∀ x, Differentiable ℝ fun t ↦ U x t) ∧
    (∀ t, Differentiable ℝ fun x ↦ F (U x t)) ∧
    ∀ x t (m : Fin d), deriv (fun s ↦ U x s m) t + deriv (fun y ↦ F (U y t) m) x = 0

lemma isClassicalConservationLaw1D_def {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (U : ℝ → ℝ → (Fin d → ℝ)) :
    IsClassicalConservationLaw1D F U =
      ((∀ x, Differentiable ℝ fun t ↦ U x t) ∧
        (∀ t, Differentiable ℝ fun x ↦ F (U x t)) ∧
        ∀ x t (m : Fin d), deriv (fun s ↦ U x s m) t + deriv (fun y ↦ F (U y t) m) x = 0) := rfl

/-- Unfolding characterization of `IsClassicalConservationLaw1D`. -/
@[simp, grind =] theorem isClassicalConservationLaw1D_iff {d : ℕ}
    {F : (Fin d → ℝ) → (Fin d → ℝ)} {U : ℝ → ℝ → (Fin d → ℝ)} :
    IsClassicalConservationLaw1D F U ↔
      (∀ x, Differentiable ℝ fun t ↦ U x t) ∧
        (∀ t, Differentiable ℝ fun x ↦ F (U x t)) ∧
        ∀ x t (m : Fin d), deriv (fun s ↦ U x s m) t + deriv (fun y ↦ F (U y t) m) x = 0 :=
  Iff.rfl

/-- Every spatially and temporally constant state solves the one-dimensional conservation law for
any flux $F$. -/
theorem isClassicalConservationLaw1D_const {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ))
    (u₀ : Fin d → ℝ) :
    IsClassicalConservationLaw1D F (fun _ _ ↦ u₀) := by
  refine ⟨fun _ ↦ differentiable_const u₀, fun _ ↦ differentiable_const (F u₀), fun _ _ _ ↦ ?_⟩
  simp

/-- Smooth traveling-wave solutions $U(x, t) = \varphi(x - c t)$ solve the linear-advection
conservation law with flux $F(v) = c \cdot v$ for any wave speed $c \in \mathbb{R}$. -/
theorem isClassicalConservationLaw1D_linear_travelingWave {d : ℕ} (c : ℝ)
    {φ : ℝ → (Fin d → ℝ)} (hφ : Differentiable ℝ φ) :
    IsClassicalConservationLaw1D (fun v ↦ c • v) (fun x t ↦ φ (x - c * t)) := by
  refine ⟨fun x ↦ ?_, fun t ↦ ?_, fun x t m ↦ ?_⟩
  · exact hφ.comp (differentiable_const x |>.sub (differentiable_const c |>.mul differentiable_id))
  · exact (hφ.comp (differentiable_id.sub (differentiable_const (c * t)))).const_smul c
  · let gm : ℝ → ℝ := fun z ↦ φ z m
    have hgm : Differentiable ℝ gm := fun z ↦ differentiableAt_pi.mp (hφ z) m
    have hin_t : HasDerivAt (fun s : ℝ ↦ x - c * s) (-c) t := by
      simpa using (hasDerivAt_id t |>.const_mul c).const_sub x
    have hdt := HasDerivAt.comp t (hgm (x - c * t)).hasDerivAt hin_t
    have hin_x : HasDerivAt (fun y : ℝ ↦ y - c * t) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (c * t)
    have hdx := (HasDerivAt.comp x (hgm (x - c * t)).hasDerivAt hin_x).const_mul c
    have h1 : deriv (fun s ↦ φ (x - c * s) m) t = deriv gm (x - c * t) * (-c) := hdt.deriv
    have h2 : deriv (fun y ↦ (c • φ (y - c * t)) m) x = c * (deriv gm (x - c * t) * 1) := hdx.deriv
    rw [h1, h2]; ring

/-- Unit-speed traveling waves $U(x, t) = \varphi(x - t)$ solve $\partial_t U + \partial_x U = 0$.
-/
theorem isClassicalConservationLaw1D_unit_advection {d : ℕ}
    {φ : ℝ → (Fin d → ℝ)} (hφ : Differentiable ℝ φ) :
    IsClassicalConservationLaw1D id (fun x t ↦ φ (x - t)) := by
  simpa [one_smul, one_mul] using isClassicalConservationLaw1D_linear_travelingWave (1 : ℝ) hφ

/-- Left interface coordinate $x_{j - 1/2} = x_0 + (j - 1/2)\Delta x$ of the $j$-th uniform 1-D
mesh cell. -/
noncomputable def cellLeftEdge1D (x₀ dx : ℝ) (j : ℤ) : ℝ :=
  x₀ + ((j : ℝ) - 1 / 2) * dx

/-- Right interface coordinate $x_{j + 1/2} = x_0 + (j + 1/2)\Delta x$ of the $j$-th uniform 1-D
mesh cell. -/
noncomputable def cellRightEdge1D (x₀ dx : ℝ) (j : ℤ) : ℝ :=
  x₀ + ((j : ℝ) + 1 / 2) * dx

/-- Cell-center coordinate $x_j = x_0 + j\Delta x$ of the $j$-th uniform 1-D mesh cell. -/
def cellCenter1D (x₀ dx : ℝ) (j : ℤ) : ℝ :=
  x₀ + (j : ℝ) * dx

lemma cellLeftEdge1D_def (x₀ dx : ℝ) (j : ℤ) :
    cellLeftEdge1D x₀ dx j = x₀ + ((j : ℝ) - 1 / 2) * dx := rfl

lemma cellRightEdge1D_def (x₀ dx : ℝ) (j : ℤ) :
    cellRightEdge1D x₀ dx j = x₀ + ((j : ℝ) + 1 / 2) * dx := rfl

lemma cellCenter1D_def (x₀ dx : ℝ) (j : ℤ) :
    cellCenter1D x₀ dx j = x₀ + (j : ℝ) * dx := rfl

/-- Uniform cell width identity $x_{j + 1/2} - x_{j - 1/2} = \Delta x$. -/
@[simp, grind =] theorem cellRightEdge1D_sub_cellLeftEdge1D (x₀ dx : ℝ) (j : ℤ) :
    cellRightEdge1D x₀ dx j - cellLeftEdge1D x₀ dx j = dx := by
  simp only [cellRightEdge1D, cellLeftEdge1D]; ring

/-- Cell-midpoint identity $(x_{j - 1/2} + x_{j + 1/2}) / 2 = x_j$. -/
@[simp, grind =] theorem cellLeftEdge1D_add_cellRightEdge1D_div_two (x₀ dx : ℝ) (j : ℤ) :
    (cellLeftEdge1D x₀ dx j + cellRightEdge1D x₀ dx j) / 2 = cellCenter1D x₀ dx j := by
  simp only [cellLeftEdge1D, cellRightEdge1D, cellCenter1D]; ring

/-- Adjacent-cell interface sharing $x_{(j + 1) - 1/2} = x_{j + 1/2}$. -/
@[simp, grind =] theorem cellLeftEdge1D_add_one (x₀ dx : ℝ) (j : ℤ) :
    cellLeftEdge1D x₀ dx (j + 1) = cellRightEdge1D x₀ dx j := by
  simp only [cellLeftEdge1D, cellRightEdge1D, Int.cast_add, Int.cast_one]; ring

end ConservationLawAndMesh1D

/-! ### 2. Central-Difference Stencil Weights and Conservative Flux Weights -/

section StencilWeights1D

/-- Order-$(2\ell)$ central-difference moment system $\sum_{i=1}^\ell a_i i = 1/2$ and
$\sum_{i=1}^\ell a_i i^{2s+1} = 0$ for $1 \le s \le \ell - 1$. -/
def IsCentralDiffWeights (ℓ : ℕ) (a : ℕ → ℝ) : Prop :=
  (∑ i ∈ Finset.Icc 1 ℓ, a i * (i : ℝ) = 1 / 2) ∧
    ∀ s, 1 ≤ s → s + 1 ≤ ℓ → ∑ i ∈ Finset.Icc 1 ℓ, a i * (i : ℝ) ^ (2 * s + 1) = 0

lemma isCentralDiffWeights_def (ℓ : ℕ) (a : ℕ → ℝ) :
    IsCentralDiffWeights ℓ a =
      ((∑ i ∈ Finset.Icc 1 ℓ, a i * (i : ℝ) = 1 / 2) ∧
        ∀ s, 1 ≤ s → s + 1 ≤ ℓ → ∑ i ∈ Finset.Icc 1 ℓ, a i * (i : ℝ) ^ (2 * s + 1) = 0) := rfl

@[simp, grind =] theorem isCentralDiffWeights_iff {ℓ : ℕ} {a : ℕ → ℝ} :
    IsCentralDiffWeights ℓ a ↔
      (∑ i ∈ Finset.Icc 1 ℓ, a i * (i : ℝ) = 1 / 2) ∧
        ∀ s, 1 ≤ s → s + 1 ≤ ℓ → ∑ i ∈ Finset.Icc 1 ℓ, a i * (i : ℝ) ^ (2 * s + 1) = 0 :=
  Iff.rfl

/-- Closed-form central-difference weight
$a_i = \frac{(-1)^{i - 1} (\ell!)^2}{i (\ell - i)! (\ell + i)!}$ for $1 \le i \le \ell$, and $0$
outside $[1, \ell]$. -/
noncomputable def qlDiffWeight (ℓ i : ℕ) : ℝ :=
  if 1 ≤ i ∧ i ≤ ℓ then
    (-1 : ℝ) ^ (i - 1) * (ℓ.factorial : ℝ) ^ 2 /
      ((i : ℝ) * ((ℓ - i).factorial : ℝ) * ((ℓ + i).factorial : ℝ))
  else 0

lemma qlDiffWeight_def (ℓ i : ℕ) :
    qlDiffWeight ℓ i =
      if 1 ≤ i ∧ i ≤ ℓ then
        (-1 : ℝ) ^ (i - 1) * (ℓ.factorial : ℝ) ^ 2 /
          ((i : ℝ) * ((ℓ - i).factorial : ℝ) * ((ℓ + i).factorial : ℝ))
      else 0 := rfl

theorem qlDiffWeight_of_mem_Icc {ℓ i : ℕ} (hi1 : 1 ≤ i) (hiℓ : i ≤ ℓ) :
    qlDiffWeight ℓ i =
      (-1 : ℝ) ^ (i - 1) * (ℓ.factorial : ℝ) ^ 2 /
        ((i : ℝ) * ((ℓ - i).factorial : ℝ) * ((ℓ + i).factorial : ℝ)) := by
  simp [qlDiffWeight, hi1, hiℓ]

theorem qlDiffWeight_eq_zero_of_not_mem {ℓ i : ℕ} (h : ¬ (1 ≤ i ∧ i ≤ ℓ)) :
    qlDiffWeight ℓ i = 0 := by
  simp [qlDiffWeight, h]

@[simp, grind =] theorem qlDiffWeight_zero_right (ℓ : ℕ) : qlDiffWeight ℓ 0 = 0 := by
  simp [qlDiffWeight]

private lemma sq_nodes_injOn (ℓ : ℕ) :
    Set.InjOn (fun i : ℕ ↦ (i : ℝ) ^ 2) ↑(Finset.Icc 1 ℓ) := fun i hi j hj hij ↦ by
  simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
  rcases mul_eq_zero.mp (by nlinarith [hij] : ((i : ℝ) - j) * ((i : ℝ) + j) = 0) with h1 | h2
  · exact Nat.cast_injective (R := ℝ) (sub_eq_zero.mp h1)
  · exfalso; linarith [(by exact_mod_cast hi.1 : (0 : ℝ) < i),
      (by exact_mod_cast hj.1 : (0 : ℝ) < j)]

private lemma prod_Ico_add_self (i : ℕ) (hi1 : 1 ≤ i) :
    (i.factorial : ℝ) * (∏ j ∈ Finset.Ico 1 i, ((j : ℝ) + i)) * (2 * (i : ℝ)) =
      ((2 * i).factorial : ℝ) := by
  have hbij : ∏ j ∈ Finset.Ico 1 i, ((j : ℝ) + i) =
      ∏ k ∈ Finset.range (i - 1), (((i + k + 1 : ℕ) : ℝ)) := by
    refine Finset.prod_nbij (fun j ↦ j - 1)
      (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega)
      (fun a ha b hb hab ↦ by
        simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp at hab; omega)
      (fun k hk ↦ ⟨k + 1, by
        simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega,
        Nat.add_sub_cancel k 1⟩)
      fun j hj ↦ ?_
    simp only [Finset.mem_Ico] at hj; rw [show i + (j - 1) + 1 = j + i by omega]; push_cast; ring
  have hstep : ∀ n : ℕ, (i.factorial : ℝ) * ∏ k ∈ Finset.range n, (((i + k + 1 : ℕ) : ℝ)) =
      ((i + n).factorial : ℝ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih, show i + (n + 1) = (i + n) + 1 by omega,
        Nat.factorial_succ]; push_cast; ring
  have h2i : (i : ℝ) + ((i - 1 : ℕ) : ℝ) + 1 = 2 * (i : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi1
    simp only [Nat.add_sub_cancel]; push_cast; ring
  rw [hbij, hstep (i - 1), show 2 * i = (i + (i - 1)) + 1 by omega, Nat.factorial_succ]
  push_cast; rw [h2i]; ring

private lemma prod_erase_sq_sub_eq {ℓ i : ℕ} (hi1 : 1 ≤ i) (hiℓ : i ≤ ℓ) :
    ∏ j ∈ (Finset.Icc 1 ℓ).erase i, ((j : ℝ) ^ 2 - (i : ℝ) ^ 2) =
      (-1 : ℝ) ^ (i - 1) * ((ℓ - i).factorial : ℝ) * ((ℓ + i).factorial : ℝ) /
        (2 * (i : ℝ) ^ 2) := by
  have hpart : (Finset.Icc 1 ℓ).erase i = Finset.Ico 1 i ∪ Finset.Ioc i ℓ := by
    ext j; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico,
      Finset.mem_Ioc]; omega
  rw [hpart, Finset.prod_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    simp only [Finset.mem_Ico, Finset.mem_Ioc] at h1 h2; omega)]
  have hsplit : ∀ s : Finset ℕ, ∏ j ∈ s, ((j : ℝ) ^ 2 - (i : ℝ) ^ 2) =
      (∏ j ∈ s, ((j : ℝ) - i)) * (∏ j ∈ s, ((j : ℝ) + i)) := fun s ↦ by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by ring
  rw [hsplit (Finset.Ico 1 i), hsplit (Finset.Ioc i ℓ)]
  have hleft_sub : ∏ j ∈ Finset.Ico 1 i, ((j : ℝ) - i) =
      (-1 : ℝ) ^ (i - 1) * ((i - 1).factorial : ℝ) := by
    rw [show ∏ j ∈ Finset.Ico 1 i, ((j : ℝ) - i) =
        ∏ k ∈ Finset.range (i - 1), (-(((k + 1 : ℕ) : ℝ))) from
      Finset.prod_nbij (fun j ↦ i - 1 - j)
        (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega)
        (fun a ha b hb hab ↦ by
          simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp at hab; omega)
        (fun k hk ↦ ⟨i - 1 - k, by simp only [Finset.mem_coe, Finset.mem_range,
            Finset.mem_Ico] at hk ⊢; omega,
          by simp only [Finset.mem_coe, Finset.mem_range] at hk; dsimp; omega⟩)
        fun j hj ↦ by
          simp only [Finset.mem_Ico] at hj
          rw [show i - 1 - j + 1 = i - j by omega, Nat.cast_sub hj.2.le]; ring]
    have hfac : ∀ m : ℕ, ∏ k ∈ Finset.range m, (-(((k + 1 : ℕ) : ℝ))) =
        (-1 : ℝ) ^ m * (m.factorial : ℝ) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, pow_succ]; push_cast; ring
    exact hfac (i - 1)
  have hright_sub : ∏ j ∈ Finset.Ioc i ℓ, ((j : ℝ) - i) = ((ℓ - i).factorial : ℝ) := by
    rw [show ∏ j ∈ Finset.Ioc i ℓ, ((j : ℝ) - i) =
        ∏ k ∈ Finset.range (ℓ - i), (((k + 1 : ℕ) : ℝ)) from
      Finset.prod_nbij (fun j ↦ j - i - 1)
        (fun j hj ↦ by simp only [Finset.mem_Ioc, Finset.mem_range] at hj ⊢; omega)
        (fun a ha b hb hab ↦ by
          simp only [Finset.mem_coe, Finset.mem_Ioc] at ha hb; dsimp at hab; omega)
        (fun k hk ↦ ⟨k + i + 1, by simp only [Finset.mem_coe, Finset.mem_range,
            Finset.mem_Ioc] at hk ⊢; omega,
          by simp only [Finset.mem_coe, Finset.mem_range] at hk; dsimp; omega⟩)
        fun j hj ↦ by
          simp only [Finset.mem_Ioc] at hj
          rw [show j - i - 1 + 1 = j - i by omega, Nat.cast_sub hj.1.le]]
    have hfac : ∀ m : ℕ, ∏ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ)) = (m.factorial : ℝ) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
    exact hfac (ℓ - i)
  have hadd_prod : ((i : ℝ) * ((i - 1).factorial : ℝ)) *
      (∏ j ∈ Finset.Ico 1 i, ((j : ℝ) + i)) * ((2 * (i : ℝ)) *
      (∏ j ∈ Finset.Ioc i ℓ, ((j : ℝ) + i))) = ((ℓ + i).factorial : ℝ) := by
    have hfac_i : (i : ℝ) * ((i - 1).factorial : ℝ) = (i.factorial : ℝ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi1
      simp only [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
    have hright_add : ((2 * i).factorial : ℝ) *
        ∏ j ∈ Finset.Ioc i ℓ, ((j : ℝ) + i) = ((ℓ + i).factorial : ℝ) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hiℓ
      clear hiℓ hfac_i hleft_sub hright_sub hpart hsplit
      induction d with
      | zero => simp [two_mul]
      | succ d ih =>
        rw [show Finset.Ioc i (i + (d + 1)) = insert (i + d + 1) (Finset.Ioc i (i + d)) by
          ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp), ← mul_assoc, mul_comm ((2 * i).factorial : ℝ), mul_assoc,
          ih, show i + (d + 1) + i = (i + d + i) + 1 by omega, Nat.factorial_succ]
        push_cast; ring
    rw [hfac_i]
    calc (i.factorial : ℝ) * (∏ j ∈ Finset.Ico 1 i, ((j : ℝ) + i)) *
          (2 * (i : ℝ) * ∏ j ∈ Finset.Ioc i ℓ, ((j : ℝ) + i))
        = ((i.factorial : ℝ) * (∏ j ∈ Finset.Ico 1 i, ((j : ℝ) + i)) * (2 * (i : ℝ))) *
            ∏ j ∈ Finset.Ioc i ℓ, ((j : ℝ) + i) := by ring
      _ = ((ℓ + i).factorial : ℝ) := by rw [prod_Ico_add_self i hi1, hright_add]
  have hi_ne : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  have hfac_im1_ne : ((i - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hleft_sub, hright_sub]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hi_ne)) hfac_im1_ne)
  calc 2 * (i : ℝ) ^ 2 * ((i - 1).factorial : ℝ) *
        ((-1 : ℝ) ^ (i - 1) * ((i - 1).factorial : ℝ) * (∏ j ∈ Finset.Ico 1 i, ((j : ℝ) + i)) *
          (((ℓ - i).factorial : ℝ) * ∏ j ∈ Finset.Ioc i ℓ, ((j : ℝ) + i)))
      = (-1 : ℝ) ^ (i - 1) * ((i - 1).factorial : ℝ) * ((ℓ - i).factorial : ℝ) *
        (((i : ℝ) * ((i - 1).factorial : ℝ)) * (∏ j ∈ Finset.Ico 1 i, ((j : ℝ) + i)) *
          ((2 * (i : ℝ)) * (∏ j ∈ Finset.Ioc i ℓ, ((j : ℝ) + i)))) := by ring
    _ = 2 * (i : ℝ) ^ 2 * ((i - 1).factorial : ℝ) *
        ((-1 : ℝ) ^ (i - 1) * ((ℓ - i).factorial : ℝ) * ((ℓ + i).factorial : ℝ) /
          (2 * (i : ℝ) ^ 2)) := by rw [hadd_prod]; field_simp [hi_ne]

private lemma lagrange_basis_eval_zero_eq_two_mul_qlDiffWeight {ℓ i : ℕ}
    (hi1 : 1 ≤ i) (hiℓ : i ≤ ℓ) :
    (Lagrange.basis (Finset.Icc 1 ℓ) (fun j : ℕ ↦ (j : ℝ) ^ 2) i).eval 0 =
      2 * qlDiffWeight ℓ i * (i : ℝ) := by
  rw [Lagrange.basis, Polynomial.eval_prod]
  have hterm : ∏ j ∈ (Finset.Icc 1 ℓ).erase i,
        (Lagrange.basisDivisor ((i : ℝ) ^ 2) ((j : ℝ) ^ 2)).eval 0 =
      (∏ j ∈ (Finset.Icc 1 ℓ).erase i, (j : ℝ) ^ 2) /
        (∏ j ∈ (Finset.Icc 1 ℓ).erase i, ((j : ℝ) ^ 2 - (i : ℝ) ^ 2)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hij : (j : ℝ) ^ 2 - (i : ℝ) ^ 2 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1
      (sq_nodes_injOn ℓ (Finset.mem_of_mem_erase hj) (Finset.mem_Icc.mpr ⟨hi1, hiℓ⟩)
        (sub_eq_zero.mp h0))
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, zero_sub]
    field_simp [hij, show (i : ℝ) ^ 2 - (j : ℝ) ^ 2 ≠ 0 from fun h ↦ hij (by linarith)]; ring
  have hnum : (i : ℝ) ^ 2 * ∏ j ∈ (Finset.Icc 1 ℓ).erase i, (j : ℝ) ^ 2 =
      (ℓ.factorial : ℝ) ^ 2 := by
    rw [Finset.mul_prod_erase (Finset.Icc 1 ℓ) (fun j : ℕ ↦ (j : ℝ) ^ 2)
      (Finset.mem_Icc.mpr ⟨hi1, hiℓ⟩), Finset.prod_pow]; congr 1
    clear hiℓ hterm
    induction ℓ with
    | zero => simp
    | succ m ih =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp), ih, Nat.factorial_succ]; push_cast; ring
  have hi_ne : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  have hfac_sub_ne : ((ℓ - i).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_add_ne : ((ℓ + i).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsign_ne : (-1 : ℝ) ^ (i - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsign_sq : (-1 : ℝ) ^ (i - 1) * (-1 : ℝ) ^ (i - 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [hterm, prod_erase_sq_sub_eq hi1 hiℓ, qlDiffWeight_of_mem_Icc hi1 hiℓ,
    show ∏ j ∈ (Finset.Icc 1 ℓ).erase i, (j : ℝ) ^ 2 = (ℓ.factorial : ℝ) ^ 2 / (i : ℝ) ^ 2 by
      rw [← hnum]; field_simp [hi_ne]]
  field_simp [hi_ne, hfac_sub_ne, hfac_add_ne, hsign_ne]; nlinarith [hsign_sq]

/-- Existence theorem: for every $\ell \ge 1$, the closed-form coefficients `qlDiffWeight ℓ` solve
the $(2\ell)$-th order central-difference linear system `IsCentralDiffWeights ℓ`. -/
theorem isCentralDiffWeights_qlDiffWeight {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IsCentralDiffWeights ℓ (qlDiffWeight ℓ) := by
  have hinj := sq_nodes_injOn ℓ
  have hne : (Finset.Icc 1 ℓ).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hℓ⟩⟩
  refine ⟨?_, fun s hs1 hsℓ ↦ ?_⟩
  · have hsum_basis := congrArg (Polynomial.eval 0) (Lagrange.sum_basis hinj hne)
    rw [Polynomial.eval_finsetSum, Polynomial.eval_one] at hsum_basis
    have hrew : ∑ j ∈ Finset.Icc 1 ℓ,
          (Lagrange.basis (Finset.Icc 1 ℓ) (fun k : ℕ ↦ (k : ℝ) ^ 2) j).eval 0 =
        2 * ∑ j ∈ Finset.Icc 1 ℓ, qlDiffWeight ℓ j * (j : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [lagrange_basis_eval_zero_eq_two_mul_qlDiffWeight hj.1 hj.2]; ring
    linarith
  · have hdeg : (X ^ s : ℝ[X]).degree < (Finset.Icc 1 ℓ).card := by
      rw [degree_X_pow, show (Finset.Icc 1 ℓ).card = ℓ by simp, Nat.cast_lt]; omega
    have hinterp := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate hinj hdeg)
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_pow,
      Polynomial.eval_X, zero_pow (by omega : s ≠ 0)] at hinterp
    have hrew : ∑ i ∈ Finset.Icc 1 ℓ,
          (C ((X ^ s : ℝ[X]).eval ((i : ℝ) ^ 2)) *
            Lagrange.basis (Finset.Icc 1 ℓ) (fun k : ℕ ↦ (k : ℝ) ^ 2) i).eval 0 =
        2 * ∑ i ∈ Finset.Icc 1 ℓ, qlDiffWeight ℓ i * (i : ℝ) ^ (2 * s + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        lagrange_basis_eval_zero_eq_two_mul_qlDiffWeight hi.1 hi.2, ← pow_mul, pow_succ]; ring
    linarith

/-- Uniqueness theorem: any solution $a$ of `IsCentralDiffWeights ℓ a` coincides on $1 \le i \le
\ell$ with `qlDiffWeight ℓ i`. -/
theorem eq_qlDiffWeight_of_isCentralDiffWeights {ℓ : ℕ} {a : ℕ → ℝ}
    (ha : IsCentralDiffWeights ℓ a) {i : ℕ} (hi1 : 1 ≤ i) (hiℓ : i ≤ ℓ) :
    a i = qlDiffWeight ℓ i := by
  have hql := isCentralDiffWeights_qlDiffWeight (hi1.trans hiℓ)
  let node : Fin ℓ → ℝ := fun k ↦ (((k : ℕ) + 1 : ℕ) : ℝ) ^ 2
  let diffVec : Fin ℓ → ℝ := fun k ↦
    (a ((k : ℕ) + 1) - qlDiffWeight ℓ ((k : ℕ) + 1)) * (((k : ℕ) + 1 : ℕ) : ℝ)
  have hinj : Function.Injective node := fun k₁ k₂ hk ↦ Fin.ext <| by
    have heq := sq_nodes_injOn ℓ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hk
    omega
  have hsum_zero : ∀ m : Fin ℓ, ∑ k : Fin ℓ, diffVec k * node k ^ (m : ℕ) = 0 := fun m ↦ by
    have hbij : ∑ k : Fin ℓ, diffVec k * node k ^ (m : ℕ) =
        (∑ j ∈ Finset.Icc 1 ℓ, a j * (j : ℝ) ^ (2 * (m : ℕ) + 1)) -
          (∑ j ∈ Finset.Icc 1 ℓ, qlDiffWeight ℓ j * (j : ℝ) ^ (2 * (m : ℕ) + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_nbij (fun k : Fin ℓ ↦ (k : ℕ) + 1)
        (fun k _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ hk ↦ Fin.ext (by dsimp at hk; omega))
        (fun j hj ↦ ⟨⟨j - 1, by simp only [Finset.mem_coe, Finset.mem_Icc] at hj; omega⟩,
          Finset.mem_univ _, by simp only [Finset.mem_coe, Finset.mem_Icc] at hj; dsimp; omega⟩)
        fun k _ ↦ by dsimp only [diffVec, node]; rw [← pow_mul, pow_succ]; ring
    rw [hbij]
    rcases eq_or_ne (m : ℕ) 0 with hm0 | hm_ne
    · rw [hm0]; simp only [mul_zero, zero_add, pow_one, ha.1, hql.1, sub_self]
    · rw [ha.2 (m : ℕ) (Nat.one_le_iff_ne_zero.mpr hm_ne) m.2,
        hql.2 (m : ℕ) (Nat.one_le_iff_ne_zero.mpr hm_ne) m.2, sub_self]
  have hk_zero := congrFun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj hsum_zero)
    ⟨i - 1, by omega⟩
  simp only [diffVec, Pi.zero_apply, show i - 1 + 1 = i by omega] at hk_zero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hk_zero).resolve_right
    (by exact_mod_cast (by omega : i ≠ 0)))

/-- Explicit rational central-difference weights for $\ell = 2$ ($r = 3$, fourth-order central
flux derivative). -/
theorem qlDiffWeight_two_values :
    qlDiffWeight 2 1 = 2 / 3 ∧ qlDiffWeight 2 2 = -1 / 12 := by
  norm_num [qlDiffWeight, Nat.factorial]

/-- Explicit rational central-difference weights for $\ell = 3$ ($r = 5$, sixth-order central
flux derivative). -/
theorem qlDiffWeight_three_values :
    qlDiffWeight 3 1 = 3 / 4 ∧ qlDiffWeight 3 2 = -3 / 20 ∧ qlDiffWeight 3 3 = 1 / 60 := by
  norm_num [qlDiffWeight, Nat.factorial]

/-- Explicit rational central-difference weights for $\ell = 4$ ($r = 7$, eighth-order central
flux derivative). -/
theorem qlDiffWeight_four_values :
    qlDiffWeight 4 1 = 4 / 5 ∧ qlDiffWeight 4 2 = -1 / 5 ∧
      qlDiffWeight 4 3 = 4 / 105 ∧ qlDiffWeight 4 4 = -1 / 280 := by
  norm_num [qlDiffWeight, Nat.factorial]

/-- Explicit rational central-difference weights for $\ell = 5$ ($r = 9$, tenth-order central
flux derivative). -/
theorem qlDiffWeight_five_values :
    qlDiffWeight 5 1 = 5 / 6 ∧ qlDiffWeight 5 2 = -5 / 21 ∧
      qlDiffWeight 5 3 = 5 / 84 ∧ qlDiffWeight 5 4 = -5 / 504 ∧
      qlDiffWeight 5 5 = 1 / 1260 := by
  norm_num [qlDiffWeight, Nat.factorial]

/-- Conservative numerical-flux reconstruction weights
$b_i = \sum_{m \in [1, \ell],\, 1 - m \le i \le m} a_m$ on $i \in \mathbb{Z}$. -/
noncomputable def qlFluxWeight (ℓ : ℕ) (i : ℤ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ℓ, if i ≤ (m : ℤ) ∧ 1 - (m : ℤ) ≤ i then qlDiffWeight ℓ m else 0

lemma qlFluxWeight_def (ℓ : ℕ) (i : ℤ) :
    qlFluxWeight ℓ i =
      ∑ m ∈ Finset.Icc 1 ℓ, if i ≤ (m : ℤ) ∧ 1 - (m : ℤ) ≤ i then qlDiffWeight ℓ m else 0 := rfl

/-- Tail-sum formula $b_i = \sum_{m=i}^\ell a_m$ for $1 \le i \le \ell$. -/
theorem qlFluxWeight_natCast_of_mem_Icc {ℓ i : ℕ} (hi1 : 1 ≤ i) (_hiℓ : i ≤ ℓ) :
    qlFluxWeight ℓ (i : ℤ) = ∑ m ∈ Finset.Icc i ℓ, qlDiffWeight ℓ m := by
  rw [qlFluxWeight, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

/-- Reflection symmetry $b_{1 - i} = b_i$ of the conservative flux weights for all $i \in
\mathbb{Z}$. -/
@[simp, grind =] theorem qlFluxWeight_one_sub (ℓ : ℕ) (i : ℤ) :
    qlFluxWeight ℓ (1 - i) = qlFluxWeight ℓ i := by
  simp only [qlFluxWeight]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have heq : (1 - i ≤ (m : ℤ) ∧ 1 - (m : ℤ) ≤ 1 - i) ↔ (i ≤ (m : ℤ) ∧ 1 - (m : ℤ) ≤ i) := by
    omega
  simp only [heq]

/-- Support vanishing: $b_i = 0$ outside the stencil interval $[1 - \ell, \ell]$. -/
theorem qlFluxWeight_eq_zero_of_not_mem_Icc {ℓ : ℕ} {i : ℤ}
    (hi : i ∉ Finset.Icc (1 - (ℓ : ℤ)) (ℓ : ℤ)) :
    qlFluxWeight ℓ i = 0 := by
  rw [Finset.mem_Icc] at hi
  rw [qlFluxWeight]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [ite_eq_right (by omega)]

/-- Partition of unity $\sum_{i=1-\ell}^\ell b_i = 1$ for every $\ell \ge 1$. -/
theorem sum_qlFluxWeight_eq_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ i ∈ Finset.Icc (1 - (ℓ : ℤ)) (ℓ : ℤ), qlFluxWeight ℓ i = 1 := by
  simp only [qlFluxWeight]
  rw [Finset.sum_comm]
  have hinner : ∀ m ∈ Finset.Icc 1 ℓ,
      (∑ i ∈ Finset.Icc (1 - (ℓ : ℤ)) (ℓ : ℤ),
        if i ≤ (m : ℤ) ∧ 1 - (m : ℤ) ≤ i then qlDiffWeight ℓ m else 0) =
      2 * (qlDiffWeight ℓ m * (m : ℝ)) := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc (1 - (ℓ : ℤ)) (ℓ : ℤ)).filter
          (fun i : ℤ ↦ i ≤ (m : ℤ) ∧ 1 - (m : ℤ) ≤ i) =
        Finset.Icc (1 - (m : ℤ)) (m : ℤ) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    have hbij_card : (Finset.Icc (1 - (m : ℤ)) (m : ℤ)).card = 2 * m := by
      let emb : ℕ ↪ ℤ := ⟨fun k : ℕ ↦ (k : ℤ) + 1 - (m : ℤ), fun a b hab ↦ by dsimp at hab; omega⟩
      have heq_set : Finset.Icc (1 - (m : ℤ)) (m : ℤ) = (Finset.range (2 * m)).map emb := by
        ext z
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
        constructor
        · intro hz
          refine ⟨(z + (m : ℤ) - 1).natAbs, by omega, ?_⟩
          change ((z + (m : ℤ) - 1).natAbs : ℤ) + 1 - (m : ℤ) = z
          omega
        · rintro ⟨k, hk, rfl⟩
          change 1 - (m : ℤ) ≤ (k : ℤ) + 1 - (m : ℤ) ∧ (k : ℤ) + 1 - (m : ℤ) ≤ (m : ℤ)
          omega
      rw [heq_set, Finset.card_map, Finset.card_range]
    rw [hbij_card]; push_cast; ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, (isCentralDiffWeights_qlDiffWeight hℓ).1]
  norm_num

/-- Telescoping identity $b_k - b_{k + 1} = a_k$ for positive stencil offsets $1 \le k \le \ell$. -/
theorem qlFluxWeight_sub_succ_pos {ℓ k : ℕ} (hk1 : 1 ≤ k) (hkℓ : k ≤ ℓ) :
    qlFluxWeight ℓ (k : ℤ) - qlFluxWeight ℓ ((k : ℤ) + 1) = qlDiffWeight ℓ k := by
  simp only [qlFluxWeight, ← Finset.sum_sub_distrib]
  have hsingle : ∀ m ∈ Finset.Icc 1 ℓ, m ≠ k →
      (if (k : ℤ) ≤ (m : ℤ) ∧ 1 - (m : ℤ) ≤ (k : ℤ) then qlDiffWeight ℓ m else 0) -
        (if (k : ℤ) + 1 ≤ (m : ℤ) ∧ 1 - (m : ℤ) ≤ (k : ℤ) + 1 then qlDiffWeight ℓ m else 0) = 0 :=
    fun m hm hne ↦ by
      rw [Finset.mem_Icc] at hm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), sub_self]
  rw [Finset.sum_eq_single k hsingle (fun hnot ↦ (hnot (Finset.mem_Icc.mpr ⟨hk1, hkℓ⟩)).elim),
    ite_eq_left (by omega), ite_eq_right (by omega), sub_zero]

/-- Central telescoping cancellation $b_0 - b_1 = 0$. -/
@[simp, grind =] theorem qlFluxWeight_sub_succ_zero (ℓ : ℕ) :
    qlFluxWeight ℓ 0 - qlFluxWeight ℓ 1 = 0 := by
  have hsym := qlFluxWeight_one_sub ℓ 1
  norm_num at hsym
  linarith

/-- Telescoping identity $b_{-k} - b_{-k + 1} = -a_k$ for negative stencil offsets $-k$ with
$1 \le k \le \ell$. -/
theorem qlFluxWeight_sub_succ_neg {ℓ k : ℕ} (hk1 : 1 ≤ k) (hkℓ : k ≤ ℓ) :
    qlFluxWeight ℓ (-(k : ℤ)) - qlFluxWeight ℓ (-(k : ℤ) + 1) = -qlDiffWeight ℓ k := by
  have h1 : qlFluxWeight ℓ (-(k : ℤ)) = qlFluxWeight ℓ ((k : ℤ) + 1) := by
    rw [← qlFluxWeight_one_sub ℓ ((k : ℤ) + 1)]; congr 1; ring
  have h2 : qlFluxWeight ℓ (-(k : ℤ) + 1) = qlFluxWeight ℓ (k : ℤ) := by
    rw [← qlFluxWeight_one_sub ℓ (k : ℤ)]; congr 1; ring
  rw [h1, h2]
  linarith [qlFluxWeight_sub_succ_pos hk1 hkℓ]

/-- Explicit seventh-order ($\ell = 4$) conservative flux weights
$[-3, 29, -139, 533, 533, -139, 29, -3] / 840$. -/
theorem qlFluxWeight_four_values :
    qlFluxWeight 4 (-3) = -3 / 840 ∧ qlFluxWeight 4 (-2) = 29 / 840 ∧
      qlFluxWeight 4 (-1) = -139 / 840 ∧ qlFluxWeight 4 0 = 533 / 840 ∧
      qlFluxWeight 4 1 = 533 / 840 ∧ qlFluxWeight 4 2 = -139 / 840 ∧
      qlFluxWeight 4 3 = 29 / 840 ∧ qlFluxWeight 4 4 = -3 / 840 := by
  have hIcc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  simp only [qlFluxWeight, hIcc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton]
  norm_num [qlDiffWeight, Nat.factorial]

/-- Explicit ninth-order ($\ell = 5$) conservative flux weights
$[2, -23, 127, -473, 1627, 1627, -473, 127, -23, 2] / 2520$. -/
theorem qlFluxWeight_five_values :
    qlFluxWeight 5 (-4) = 2 / 2520 ∧ qlFluxWeight 5 (-3) = -23 / 2520 ∧
      qlFluxWeight 5 (-2) = 127 / 2520 ∧ qlFluxWeight 5 (-1) = -473 / 2520 ∧
      qlFluxWeight 5 0 = 1627 / 2520 ∧ qlFluxWeight 5 1 = 1627 / 2520 ∧
      qlFluxWeight 5 2 = -473 / 2520 ∧ qlFluxWeight 5 3 = 127 / 2520 ∧
      qlFluxWeight 5 4 = -23 / 2520 ∧ qlFluxWeight 5 5 = 2 / 2520 := by
  have hIcc : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
  simp only [qlFluxWeight, hIcc,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)), Finset.sum_singleton]
  norm_num [qlDiffWeight, Nat.factorial]

end StencilWeights1D

/-! ### 3. High-Order Spatial Central-Difference and Artificial-Viscosity Operators -/

section SpatialOperators1D

section PolymorphicModule

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Order-$(2\ell)$ central-difference flux-derivative approximation
$(F_x)_j = \frac{1}{\Delta x}\sum_{i=1}^\ell a_i (F(U_{j+i}) - F(U_{j-i}))$. -/
noncomputable def qlCentralFluxDeriv (ℓ : ℕ) (dx : ℝ) (F : V → V) (U : ℤ → V) (j : ℤ) : V :=
  dx⁻¹ • ∑ i ∈ Finset.Icc 1 ℓ, qlDiffWeight ℓ i • (F (U (j + (i : ℤ))) - F (U (j - (i : ℤ))))

lemma qlCentralFluxDeriv_def (ℓ : ℕ) (dx : ℝ) (F : V → V) (U : ℤ → V) (j : ℤ) :
    qlCentralFluxDeriv ℓ dx F U j =
      dx⁻¹ • ∑ i ∈ Finset.Icc 1 ℓ,
        qlDiffWeight ℓ i • (F (U (j + (i : ℤ))) - F (U (j - (i : ℤ)))) := rfl

@[simp] theorem qlCentralFluxDeriv_const (ℓ : ℕ) (dx : ℝ) (F : V → V) (u₀ : V) (j : ℤ) :
    qlCentralFluxDeriv ℓ dx F (fun _ ↦ u₀) j = 0 := by
  simp [qlCentralFluxDeriv]

/-- Second-order centered approximation $(D_x^{2\ell} U)_j$ of $\partial_x^{2\ell} U(x_j)$ with
binomial stencil weights $(-1)^q \binom{2\ell}{q}$ for $0 \le q \le 2\ell$. -/
noncomputable def qlViscosityDiff (ℓ : ℕ) (dx : ℝ) (U : ℤ → V) (j : ℤ) : V :=
  (dx ^ (2 * ℓ))⁻¹ • ∑ q ∈ Finset.range (2 * ℓ + 1),
    ((-1 : ℝ) ^ q * (Nat.choose (2 * ℓ) q : ℝ)) • U (j + (q : ℤ) - (ℓ : ℤ))

lemma qlViscosityDiff_def (ℓ : ℕ) (dx : ℝ) (U : ℤ → V) (j : ℤ) :
    qlViscosityDiff ℓ dx U j =
      (dx ^ (2 * ℓ))⁻¹ • ∑ q ∈ Finset.range (2 * ℓ + 1),
        ((-1 : ℝ) ^ q * (Nat.choose (2 * ℓ) q : ℝ)) • U (j + (q : ℤ) - (ℓ : ℤ)) := rfl

/-- Equivalence of `qlViscosityDiff` with the symmetric integer-interval stencil sum over
$i \in [-\ell, \ell]$ using `zpow` signs $(-1)^{i + \ell}$ and `Int.natAbs (i + ℓ)`. -/
theorem qlViscosityDiff_eq_sum_Icc (ℓ : ℕ) (dx : ℝ) (U : ℤ → V) (j : ℤ) :
    qlViscosityDiff ℓ dx U j =
      (dx ^ (2 * ℓ))⁻¹ • ∑ i ∈ Finset.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
        ((-1 : ℝ) ^ (i + (ℓ : ℤ)) * (Nat.choose (2 * ℓ) (i + (ℓ : ℤ)).natAbs : ℝ)) • U (j + i) := by
  rw [qlViscosityDiff]
  congr 1
  refine Finset.sum_nbij (fun q : ℕ ↦ (q : ℤ) - (ℓ : ℤ))
    (fun q hq ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hq ⊢; omega)
    (fun q₁ _ q₂ _ hq ↦ by dsimp at hq; omega)
    (fun i hi ↦ ⟨(i + (ℓ : ℤ)).natAbs,
      by simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega,
      by simp only [Finset.mem_coe, Finset.mem_Icc] at hi; dsimp; omega⟩)
    fun q _ ↦ ?_
  have hadd : (q : ℤ) - (ℓ : ℤ) + (ℓ : ℤ) = (q : ℤ) := sub_add_cancel _ _
  rw [hadd, zpow_natCast, Int.natAbs_natCast, ← add_sub_assoc]

/-- Equivalence of `qlViscosityDiff` with the iterated even centered difference operator
`NumericalAnalysis.evenCenteredDiff ℓ 1 U j`. -/
theorem qlViscosityDiff_eq_evenCenteredDiff (ℓ : ℕ) (dx : ℝ) (U : ℤ → V) (j : ℤ) :
    qlViscosityDiff ℓ dx U j =
      (dx ^ (2 * ℓ))⁻¹ • NumericalAnalysis.evenCenteredDiff ℓ 1 U j := by
  rw [qlViscosityDiff, NumericalAnalysis.evenCenteredDiff_eq_sum_choose]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hidx : j + ((q : ℤ) - (ℓ : ℤ)) • (1 : ℤ) = j + (q : ℤ) - (ℓ : ℤ) := by simp; ring
  rw [hidx, ← Int.cast_smul_eq_zsmul ℝ]
  congr 1
  push_cast; rfl

@[simp] theorem qlViscosityDiff_const {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (dx : ℝ) (u₀ : V) (j : ℤ) :
    qlViscosityDiff ℓ dx (fun _ ↦ u₀) j = 0 := by
  rw [qlViscosityDiff_eq_evenCenteredDiff, NumericalAnalysis.evenCenteredDiff_const hℓ, smul_zero]

end PolymorphicModule

section ScalarConsistency

lemma isBigO_fun_sum {ι α : Type*} {l : Filter α} {s : Finset ι}
    {f : ι → α → ℝ} {g : α → ℝ} (h : ∀ i ∈ s, f i =O[l] g) :
    (fun x ↦ ∑ i ∈ s, f i x) =O[l] g :=
  (Asymptotics.IsBigO.sum h).congr_left fun x ↦ Finset.sum_apply x s f

lemma eval_add_mul_taylor_isBigO {u : ℝ → ℝ} {N : ℕ}
    (hu : ContDiff ℝ (N + 1) u) (x c : ℝ) :
    (fun h : ℝ ↦ u (x + c * h) - ∑ r ∈ Finset.range (N + 1),
      ((r.factorial : ℝ)⁻¹ * iteratedDeriv r u x) * (c * h) ^ r)
      =O[𝓝 0] (fun h : ℝ ↦ h ^ (N + 1)) := by
  have htay_O : (fun y : ℝ ↦ u y - taylorWithinEval u N univ x y) =O[𝓝 x]
      (fun y : ℝ ↦ (y - x) ^ (N + 1)) := by
    refine ((taylor_isLittleO_univ hu).isBigO.add ((Asymptotics.isBigO_refl _ _).const_mul_left
      (((N + 1).factorial : ℝ)⁻¹ * iteratedDeriv (N + 1) u x))).congr_left fun _ ↦ ?_
    rw [taylorWithinEval_succ, iteratedDerivWithin_univ, smul_eq_mul, Nat.factorial_succ]
    push_cast; ring
  have htend : Tendsto (fun h : ℝ ↦ x + c * h) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun h : ℝ ↦ x + c * h) :=
      continuous_const.add (continuous_const.mul continuous_id)
    simpa using hc.tendsto 0
  have hpow : (fun h : ℝ ↦ (x + c * h - x) ^ (N + 1)) =O[𝓝 0] (fun h : ℝ ↦ h ^ (N + 1)) := by
    rw [show (fun h : ℝ ↦ (x + c * h - x) ^ (N + 1)) = fun h ↦ c ^ (N + 1) * h ^ (N + 1) by
      ext h; rw [add_sub_cancel_left, mul_pow]]
    exact (Asymptotics.isBigO_refl _ _).const_mul_left _
  refine ((htay_O.comp_tendsto htend).trans hpow).congr_left fun _ ↦ ?_
  simp only [Function.comp_apply, taylor_within_apply]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [iteratedDerivWithin_univ, add_sub_cancel_left, smul_eq_mul]; ring

private lemma sum_qlDiffWeight_sub_neg_pow {ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (hr : r ≤ 2 * ℓ) :
    ∑ i ∈ Finset.Icc 1 ℓ, qlDiffWeight ℓ i * ((i : ℝ) ^ r - (-(i : ℝ)) ^ r) =
      if r = 1 then 1 else 0 := by
  have hw := isCentralDiffWeights_qlDiffWeight hℓ
  rcases Nat.even_or_odd r with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · rw [Finset.sum_eq_zero fun i _ ↦ by
      rw [← two_mul, Even.neg_pow ⟨s, two_mul s⟩, sub_self, mul_zero],
      ite_eq_right (by omega)]
  · have hodd : ∀ i ∈ Finset.Icc 1 ℓ,
        qlDiffWeight ℓ i * ((i : ℝ) ^ (2 * s + 1) - (-(i : ℝ)) ^ (2 * s + 1)) =
          2 * (qlDiffWeight ℓ i * (i : ℝ) ^ (2 * s + 1)) := fun i _ ↦ by
      rw [Odd.neg_pow ⟨s, rfl⟩]; ring
    rw [Finset.sum_congr rfl hodd, ← Finset.mul_sum]
    rcases eq_or_ne s 0 with rfl | hs0
    · simp only [mul_zero, zero_add, pow_one, hw.1, ↓reduceIte]; norm_num
    · rw [hw.2 s (Nat.one_le_iff_ne_zero.mpr hs0) (by omega), mul_zero, ite_eq_right (by omega)]

private lemma qlCentralFluxDeriv_monomial_exact {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : m ≤ 2 * ℓ)
    {dx : ℝ} (hdx : dx ≠ 0) (x : ℝ) :
    qlCentralFluxDeriv ℓ dx id (fun j ↦ (x + (j : ℝ) * dx) ^ m) 0 =
      (m : ℝ) * x ^ (m - 1) := by
  simp only [qlCentralFluxDeriv, id_eq, zero_add, zero_sub, Int.cast_neg, Int.cast_natCast,
    smul_eq_mul]
  have hexpand : ∀ i ∈ Finset.Icc 1 ℓ,
      qlDiffWeight ℓ i * ((x + (i : ℝ) * dx) ^ m - (x + -(i : ℝ) * dx) ^ m) =
        ∑ k ∈ Finset.range (m + 1),
          (Nat.choose m k : ℝ) * x ^ (m - k) * dx ^ k *
            (qlDiffWeight ℓ i * ((i : ℝ) ^ k - (-(i : ℝ)) ^ k)) := fun i _ ↦ by
    rw [add_comm x ((i : ℝ) * dx), add_comm x (-(i : ℝ) * dx), add_pow, add_pow,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, mul_pow]; ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range (m + 1),
      (∑ i ∈ Finset.Icc 1 ℓ, (Nat.choose m k : ℝ) * x ^ (m - k) * dx ^ k *
        (qlDiffWeight ℓ i * ((i : ℝ) ^ k - (-(i : ℝ)) ^ k))) =
      if k = 1 then (m : ℝ) * x ^ (m - 1) * dx else 0 := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    rw [← Finset.mul_sum, sum_qlDiffWeight_sub_neg_pow hℓ (by omega)]
    split_ifs with hk1
    · subst hk1; simp [Nat.choose_one_right]
    · ring
  rw [Finset.sum_congr rfl hinner]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · rw [Finset.sum_ite_eq' (Finset.range (m + 1)) 1,
      ite_eq_left (Finset.mem_range.mpr (by omega : 1 < m + 1))]
    field_simp [hdx]

/-- Exactness of `qlCentralFluxDeriv` on all polynomials $p \in \mathbb{R}[X]$ with
$\deg p \le 2\ell$ for $\ell \ge 1$ and $\Delta x \neq 0$. -/
theorem qlCentralFluxDeriv_poly_exact {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {dx : ℝ} (hdx : dx ≠ 0)
    (p : ℝ[X]) (hp : p.degree ≤ (2 * ℓ : ℕ)) (x : ℝ) :
    qlCentralFluxDeriv ℓ dx id (fun j ↦ p.eval (x + (j : ℝ) * dx)) 0 =
      p.derivative.eval x := by
  have hp_mem : p ∈ Polynomial.degreeLT ℝ (2 * ℓ + 1) :=
    Polynomial.mem_degreeLT.mpr (lt_of_le_of_lt hp (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)))
  have heval_eq : ∀ y : ℝ, p.eval y =
      ∑ m ∈ Finset.range (2 * ℓ + 1), p.coeff m * y ^ m := fun y ↦ by
    rw [Polynomial.eval_eq_sum_degreeLTEquiv hp_mem,
      ← Fin.sum_univ_eq_sum_range (fun m ↦ p.coeff m * y ^ m)]; rfl
  have hderiv_eq : p.derivative.eval x =
      ∑ m ∈ Finset.range (2 * ℓ + 1), p.coeff m * ((m : ℝ) * x ^ (m - 1)) := by
    have hdp_mem : p.derivative ∈ Polynomial.degreeLT ℝ (2 * ℓ + 1) :=
      Polynomial.mem_degreeLT.mpr
        (lt_of_le_of_lt Polynomial.degree_derivative_le (Polynomial.mem_degreeLT.mp hp_mem))
    have hdp_sum : p.derivative.eval x =
        ∑ k ∈ Finset.range (2 * ℓ + 1), p.derivative.coeff k * x ^ k := by
      rw [Polynomial.eval_eq_sum_degreeLTEquiv hdp_mem,
        ← Fin.sum_univ_eq_sum_range (fun k ↦ p.derivative.coeff k * x ^ k)]; rfl
    have htop : p.derivative.coeff (2 * ℓ) = 0 := by
      rw [Polynomial.coeff_derivative,
        Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.mp hp_mem), zero_mul]
    rw [hdp_sum, Finset.sum_range_succ _ (2 * ℓ), htop, zero_mul, add_zero,
      Finset.sum_range_succ' _ (2 * ℓ), Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeff_derivative, Nat.add_sub_cancel]; push_cast; ring
  simp only [qlCentralFluxDeriv, id_eq, zero_add, zero_sub, Int.cast_neg, Int.cast_natCast,
    smul_eq_mul, heval_eq]
  have hswap : ∑ i ∈ Finset.Icc 1 ℓ, qlDiffWeight ℓ i *
        ((∑ m ∈ Finset.range (2 * ℓ + 1), p.coeff m * (x + (i : ℝ) * dx) ^ m) -
          ∑ m ∈ Finset.range (2 * ℓ + 1), p.coeff m * (x + -(i : ℝ) * dx) ^ m) =
      ∑ m ∈ Finset.range (2 * ℓ + 1), p.coeff m *
        ∑ i ∈ Finset.Icc 1 ℓ, qlDiffWeight ℓ i *
          ((x + (i : ℝ) * dx) ^ m - (x + -(i : ℝ) * dx) ^ m) := by
    have h1 : ∀ i ∈ Finset.Icc 1 ℓ,
        qlDiffWeight ℓ i *
          ((∑ m ∈ Finset.range (2 * ℓ + 1), p.coeff m * (x + (i : ℝ) * dx) ^ m) -
            ∑ m ∈ Finset.range (2 * ℓ + 1), p.coeff m * (x + -(i : ℝ) * dx) ^ m) =
        ∑ m ∈ Finset.range (2 * ℓ + 1), p.coeff m *
          (qlDiffWeight ℓ i * ((x + (i : ℝ) * dx) ^ m - (x + -(i : ℝ) * dx) ^ m)) := fun i _ ↦ by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap, Finset.mul_sum, hderiv_eq]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmono := qlCentralFluxDeriv_monomial_exact hℓ (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
    hdx x
  simp only [qlCentralFluxDeriv, id_eq, zero_add, zero_sub, Int.cast_neg, Int.cast_natCast,
    smul_eq_mul] at hmono
  calc dx⁻¹ * (p.coeff m * ∑ i ∈ Finset.Icc 1 ℓ,
          qlDiffWeight ℓ i * ((x + (i : ℝ) * dx) ^ m - (x + -(i : ℝ) * dx) ^ m))
      = p.coeff m * (dx⁻¹ * ∑ i ∈ Finset.Icc 1 ℓ,
          qlDiffWeight ℓ i * ((x + (i : ℝ) * dx) ^ m - (x + -(i : ℝ) * dx) ^ m)) := by ring
    _ = p.coeff m * ((m : ℝ) * x ^ (m - 1)) := by rw [hmono]

/-- Order-$(2\ell)$ asymptotic Taylor consistency of `qlCentralFluxDeriv` for $C^{2\ell + 1}$
functions $f : \mathbb{R} \to \mathbb{R}$ as $\Delta x \to 0$ with $\Delta x \neq 0$. -/
theorem qlCentralFluxDeriv_sub_deriv_isBigO {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (2 * ℓ + 1) f) (x : ℝ) :
    (fun dx : ℝ ↦ qlCentralFluxDeriv ℓ dx id (fun j ↦ f (x + (j : ℝ) * dx)) 0 - deriv f x)
      =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx ^ (2 * ℓ)) := by
  have hf' : ContDiff ℝ ((2 * ℓ : ℕ) + 1) f := by convert hf using 1; push_cast; ring
  have hnum_O : (fun dx : ℝ ↦
        (∑ i ∈ Finset.Icc 1 ℓ, qlDiffWeight ℓ i * (f (x + (i : ℝ) * dx) - f (x - (i : ℝ) * dx))) -
          deriv f x * dx) =O[𝓝 0] (fun dx : ℝ ↦ dx ^ (2 * ℓ + 1)) := by
    refine (isBigO_fun_sum (s := Finset.Icc 1 ℓ) fun i _ ↦
      ((eval_add_mul_taylor_isBigO hf' x (i : ℝ)).sub
        (eval_add_mul_taylor_isBigO hf' x (-(i : ℝ)))).const_mul_left
        (qlDiffWeight ℓ i)).congr_left fun dx ↦ ?_
    have hrew_sub : ∀ i ∈ Finset.Icc 1 ℓ,
        qlDiffWeight ℓ i *
          (f (x + (i : ℝ) * dx) -
            (∑ r ∈ Finset.range (2 * ℓ + 1),
              ((r.factorial : ℝ)⁻¹ * iteratedDeriv r f x) * ((i : ℝ) * dx) ^ r) -
          (f (x + -(i : ℝ) * dx) -
            ∑ r ∈ Finset.range (2 * ℓ + 1),
              ((r.factorial : ℝ)⁻¹ * iteratedDeriv r f x) * (-(i : ℝ) * dx) ^ r)) =
        qlDiffWeight ℓ i * (f (x + (i : ℝ) * dx) - f (x - (i : ℝ) * dx)) -
          ∑ r ∈ Finset.range (2 * ℓ + 1),
            ((r.factorial : ℝ)⁻¹ * iteratedDeriv r f x) * dx ^ r *
              (qlDiffWeight ℓ i * ((i : ℝ) ^ r - (-(i : ℝ)) ^ r)) := fun i _ ↦ by
      rw [show x + -(i : ℝ) * dx = x - (i : ℝ) * dx by ring]
      have h1 : qlDiffWeight ℓ i *
            ((∑ r ∈ Finset.range (2 * ℓ + 1),
              ((r.factorial : ℝ)⁻¹ * iteratedDeriv r f x) * ((i : ℝ) * dx) ^ r) -
            ∑ r ∈ Finset.range (2 * ℓ + 1),
              ((r.factorial : ℝ)⁻¹ * iteratedDeriv r f x) * (-(i : ℝ) * dx) ^ r) =
          ∑ r ∈ Finset.range (2 * ℓ + 1),
            ((r.factorial : ℝ)⁻¹ * iteratedDeriv r f x) * dx ^ r *
              (qlDiffWeight ℓ i * ((i : ℝ) ^ r - (-(i : ℝ)) ^ r)) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_pow, mul_pow]; ring
      linarith [h1]
    rw [Finset.sum_congr rfl hrew_sub, Finset.sum_sub_distrib]; congr 1
    rw [Finset.sum_comm]
    have hinner : ∀ r ∈ Finset.range (2 * ℓ + 1),
        (∑ i ∈ Finset.Icc 1 ℓ,
          ((r.factorial : ℝ)⁻¹ * iteratedDeriv r f x) * dx ^ r *
            (qlDiffWeight ℓ i * ((i : ℝ) ^ r - (-(i : ℝ)) ^ r))) =
        if r = 1 then deriv f x * dx else 0 := fun r hr ↦ by
      rw [Finset.mem_range] at hr
      rw [← Finset.mul_sum, sum_qlDiffWeight_sub_neg_pow hℓ (by omega)]
      split_ifs with hr1
      · subst hr1; simp [iteratedDeriv_one]
      · ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range (2 * ℓ + 1)) 1,
      ite_eq_left (Finset.mem_range.mpr (by omega : 1 < 2 * ℓ + 1))]
  refine ((Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx⁻¹) (𝓝[≠] 0)).mul
    (hnum_O.mono nhdsWithin_le_nhds)).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with dx (hdx : dx ≠ 0)
    simp only [qlCentralFluxDeriv, id_eq, zero_add, zero_sub, Int.cast_neg, Int.cast_natCast,
      smul_eq_mul]
    have harg : ∑ i ∈ Finset.Icc 1 ℓ,
          qlDiffWeight ℓ i * (f (x + (i : ℝ) * dx) - f (x + -(i : ℝ) * dx)) =
        ∑ i ∈ Finset.Icc 1 ℓ,
          qlDiffWeight ℓ i * (f (x + (i : ℝ) * dx) - f (x - (i : ℝ) * dx)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [show x + -(i : ℝ) * dx = x - (i : ℝ) * dx by ring]
    rw [harg, mul_sub]; field_simp [hdx]
  · filter_upwards [self_mem_nhdsWithin] with dx (hdx : dx ≠ 0)
    rw [pow_succ, ← mul_assoc, mul_comm dx⁻¹ (dx ^ (2 * ℓ)), mul_assoc, inv_mul_cancel₀ hdx,
      mul_one]

/-- Second-order $\mathcal{O}((\Delta x)^2)$ Taylor consistency of `qlViscosityDiff` against
$\partial_x^{2\ell} u(x)$ for $C^{2\ell + 2}$ functions $u : \mathbb{R} \to \mathbb{R}$ as
$\Delta x \to 0$ ($\Delta x \neq 0$). -/
theorem qlViscosityDiff_sub_iteratedDeriv_isBigO {ℓ : ℕ} {u : ℝ → ℝ}
    (hu : ContDiff ℝ (2 * ℓ + 2) u) (x : ℝ) :
    (fun dx : ℝ ↦ qlViscosityDiff ℓ dx (fun j ↦ u (x + (j : ℝ) * dx)) 0 -
      iteratedDeriv (2 * ℓ) u x) =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx ^ 2) := by
  have hecd_O : (fun dx : ℝ ↦
        NumericalAnalysis.evenCenteredDiff ℓ dx u x - iteratedDeriv (2 * ℓ) u x * dx ^ (2 * ℓ))
      =O[𝓝 0] (fun dx : ℝ ↦ dx ^ (2 * ℓ + 2)) := by
    refine (NumericalAnalysis.evenCenteredDiff_taylor_isBigO (p := ℓ) (k := ℓ) hu le_rfl
      x).congr_left fun dx ↦ ?_
    simp [NumericalAnalysis.evenCenteredDiffPolyCoeff_self]
  have hgrid : ∀ dx : ℝ,
      qlViscosityDiff ℓ dx (fun j ↦ u (x + (j : ℝ) * dx)) 0 =
        (dx ^ (2 * ℓ))⁻¹ * NumericalAnalysis.evenCenteredDiff ℓ dx u x := fun dx ↦ by
    rw [qlViscosityDiff, NumericalAnalysis.evenCenteredDiff_eq_sum_choose, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [zero_add, smul_eq_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_natCast, Int.cast_sub]
  refine ((Asymptotics.isBigO_refl (fun dx : ℝ ↦ (dx ^ (2 * ℓ))⁻¹) (𝓝[≠] 0)).mul
    (hecd_O.mono nhdsWithin_le_nhds)).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with dx (hdx : dx ≠ 0)
    rw [hgrid dx, mul_sub]
    congr 1
    rw [mul_comm (iteratedDeriv (2 * ℓ) u x) (dx ^ (2 * ℓ)),
      inv_mul_cancel_left₀ (pow_ne_zero (2 * ℓ) hdx)]
  · filter_upwards [self_mem_nhdsWithin] with dx (hdx : dx ≠ 0)
    rw [pow_add, inv_mul_cancel_left₀ (pow_ne_zero (2 * ℓ) hdx)]

end ScalarConsistency

end SpatialOperators1D

end Papers.arxiv_2607_16918
