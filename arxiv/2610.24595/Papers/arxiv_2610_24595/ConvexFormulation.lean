module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iva Bačić, Carsten Hartmann, Philipp C.
   Böttcher, David Gross, Andrea Benigni, Dirk Witthaut, "Linear Approximations Provide Rigorous
   Conditions for Phase Locking in Oscillator Networks and Power Grids", arXiv:2610.24595 (v1),
   https://arxiv.org/abs/2610.24595. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24595.CycleProjection
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-!
# Convex Flow Formulation of Nonlinear Network Equilibria

Formalizes Section 4 (and the gradient/Hessian definitions of Section 5) of
*Linear Approximations Provide Rigorous Conditions for Phase Locking in Oscillator Networks
and Power Grids* (`arXiv:2610.24595v1`):

- Periodic branch index `periodicBranchIndex`
  ($n_e = \lfloor (f_e / K_e + 1) / 2 \rfloor$), reduced flow `reducedFlow`
  ($\tilde f_e = f_e - 2 n_e K_e$), edge objective `edgeObjective` ($\mathcal{F}_e(f_e)$),
  and total separable objective `networkObjective` ($\mathcal{F}(\boldsymbol{f}) =
  \sum_{e \in \mathcal{E}} \mathcal{F}_e(f_e)$).
- Gradient `networkGradient` ($g_e(\boldsymbol{f}) = \arcsin(f_e/K_e - 2n_e) + \pi n_e$) and
  diagonal Hessian `networkHessian`
  ($H_{e,e'}(\boldsymbol{f}) = \delta_{e,e'} (K_e^2 - \tilde f_e^2)^{-1/2} \succeq K_e^{-1}$).
- Continuous differentiability of $\mathcal{F}_e$, $K_e^{-1}$-strong monotonicity of $g_e$,
  global strong convexity inequality `networkObjective_strong_convex_ineq`, strict convexity
  `strictConvexOn_networkObjective`, existence and uniqueness of the constrained minimizer
  `existsUnique_minimizer`, and first-order optimality `isMinOn_feasible_iff_grad_orth_ker`.
- **Theorem 1** (`phaseCohesive_iff_minimizer_bounded`,
  `exists_phaseCohesiveSolution_iff_exists_bounded_minimizer`, `thm:realpower1`): equivalence for
  $0 \le \gamma < \pi/2$ between phase-cohesive zero-winding nonlinear solutions
  $|\theta_{\mathrm{src}(e)} - \theta_{\mathrm{tgt}(e)}| \le \gamma$ and unique minimizers of
  $\mathcal{F}$ satisfying $|f_e| \le K_e \sin\gamma$.

## Main declarations
- `periodicBranchIndex`, `reducedFlow`, `edgeObjective`, `networkObjective`: convex objective.
- `edgeGradient`, `networkGradient`, `networkHessian`: first and second derivatives.
- `networkObjective_strong_convex_ineq`, `strictConvexOn_networkObjective`,
  `existsUnique_minimizer`, `isMinOn_feasible_iff_grad_orth_ker`: convexity and optimality.
- `phaseCohesive_iff_minimizer_bounded`,
  `exists_phaseCohesiveSolution_iff_exists_bounded_minimizer`: Theorem 1 (`thm:realpower1`).

## Source correspondence
Compiled TeX `main.tex` (`arXiv:2610.24595v1`):
- `\label{opt:realpower1}`, `\label{opt:affine}`, `\label{eq:objective-fun}`,
  `\label{opt:objfunc}`: periodic convex optimization problem.
- `\label{thm:realpower1}` (lines 257–282): equivalence of phase-cohesive solutions and
  bounded unique minimizers.
- Lines 292–304: gradient $\boldsymbol{g}(\boldsymbol{f})$ and Hessian
  $\boldsymbol{H}(\boldsymbol{f}) \succeq \boldsymbol{K}^{-1}$.

## Formalization notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2610_24595

open scoped BigOperators Matrix

section ScalarObjective

/-- Periodic branch index $n_e(f_e) = \lfloor (f_e / K_e + 1) / 2 \rfloor$. -/
noncomputable def periodicBranchIndex (Ke f : ℝ) : ℤ :=
  ⌊(f / Ke + 1) / 2⌋

/-- Definitional unfolding of `periodicBranchIndex`. -/
lemma periodicBranchIndex_def (Ke f : ℝ) :
    periodicBranchIndex Ke f = ⌊(f / Ke + 1) / 2⌋ := rfl

/-- Reduced flow $\tilde f_e = f_e - 2 n_e K_e \in [-K_e, K_e)$. -/
noncomputable def reducedFlow (Ke f : ℝ) : ℝ :=
  f - 2 * (periodicBranchIndex Ke f : ℝ) * Ke

/-- Definitional unfolding of `reducedFlow`. -/
lemma reducedFlow_def (Ke f : ℝ) :
    reducedFlow Ke f = f - 2 * (periodicBranchIndex Ke f : ℝ) * Ke := rfl

/-- Periodically extended strictly convex edge potential $\mathcal{F}_e(f_e)$ in Eq. (13):
$\tilde f_e \arcsin(\tilde f_e / K_e) + \sqrt{K_e^2 - \tilde f_e^2} + \pi n_e(f_e - n_e K_e)$. -/
noncomputable def edgeObjective (Ke f : ℝ) : ℝ :=
  let n := periodicBranchIndex Ke f
  let ft := reducedFlow Ke f
  ft * Real.arcsin (ft / Ke) + Real.sqrt (Ke ^ 2 - ft ^ 2) +
    Real.pi * (n : ℝ) * (f - (n : ℝ) * Ke)

/-- Definitional unfolding of `edgeObjective`. -/
lemma edgeObjective_def (Ke f : ℝ) :
    edgeObjective Ke f =
      reducedFlow Ke f * Real.arcsin (reducedFlow Ke f / Ke) +
        Real.sqrt (Ke ^ 2 - (reducedFlow Ke f) ^ 2) +
        Real.pi * (periodicBranchIndex Ke f : ℝ) *
          (f - (periodicBranchIndex Ke f : ℝ) * Ke) := rfl

/-- Edge gradient $g_e(f_e) = \arcsin(f_e / K_e - 2 n_e) + \pi n_e$. -/
noncomputable def edgeGradient (Ke f : ℝ) : ℝ :=
  let n := periodicBranchIndex Ke f
  Real.arcsin (f / Ke - 2 * (n : ℝ)) + Real.pi * (n : ℝ)

/-- Definitional unfolding of `edgeGradient`. -/
lemma edgeGradient_def (Ke f : ℝ) :
    edgeGradient Ke f =
      Real.arcsin (f / Ke - 2 * (periodicBranchIndex Ke f : ℝ)) +
        Real.pi * (periodicBranchIndex Ke f : ℝ) := rfl

/-- Lower bound $-K_e \le \tilde f_e$ when $K_e > 0$. -/
theorem reducedFlow_ge_neg {Ke : ℝ} (hK : 0 < Ke) (f : ℝ) :
    -Ke ≤ reducedFlow Ke f := by
  have hfl : (periodicBranchIndex Ke f : ℝ) ≤ (f / Ke + 1) / 2 :=
    Int.floor_le ((f / Ke + 1) / 2)
  have h1 : 2 * (periodicBranchIndex Ke f : ℝ) * Ke ≤ (f / Ke + 1) * Ke := by
    nlinarith
  have h2 : (f / Ke + 1) * Ke = f + Ke := by
    field_simp [ne_of_gt hK]
  rw [reducedFlow_def]
  linarith

/-- Strict upper bound $\tilde f_e < K_e$ when $K_e > 0$. -/
theorem reducedFlow_lt {Ke : ℝ} (hK : 0 < Ke) (f : ℝ) :
    reducedFlow Ke f < Ke := by
  have hfl : (f / Ke + 1) / 2 < (periodicBranchIndex Ke f : ℝ) + 1 :=
    Int.lt_floor_add_one ((f / Ke + 1) / 2)
  have h1 : (f / Ke + 1) * Ke < (2 * (periodicBranchIndex Ke f : ℝ) + 2) * Ke := by
    nlinarith
  have h2 : (f / Ke + 1) * Ke = f + Ke := by
    field_simp [ne_of_gt hK]
  rw [reducedFlow_def]
  linarith

/-- Normalized reduced flow satisfies $|\tilde f_e / K_e| \le 1$. -/
theorem abs_reducedFlow_div_le_one {Ke : ℝ} (hK : 0 < Ke) (f : ℝ) :
    |reducedFlow Ke f / Ke| ≤ 1 := by
  rw [abs_div, abs_of_pos hK, div_le_one hK, abs_le]
  exact ⟨reducedFlow_ge_neg hK f, le_of_lt (reducedFlow_lt hK f)⟩

/-- On the principal branch $|f_e| < K_e$, the periodic index $n_e$ vanishes. -/
theorem periodicBranchIndex_eq_zero_of_abs_lt {Ke : ℝ} (hK : 0 < Ke) {f : ℝ} (hf : |f| < Ke) :
    periodicBranchIndex Ke f = 0 := by
  rw [abs_lt] at hf
  rw [periodicBranchIndex_def, Int.floor_eq_iff]
  constructor
  · have h1 : -1 < f / Ke := (lt_div_iff₀ hK).mpr (by linarith [hf.1])
    linarith
  · have h2 : f / Ke < 1 := (div_lt_iff₀ hK).mpr (by linarith [hf.2])
    linarith

/-- On the principal branch $|f_e| < K_e$, $\tilde f_e = f_e$. -/
theorem reducedFlow_eq_self_of_abs_lt {Ke : ℝ} (hK : 0 < Ke) {f : ℝ} (hf : |f| < Ke) :
    reducedFlow Ke f = f := by
  rw [reducedFlow_def, periodicBranchIndex_eq_zero_of_abs_lt hK hf]
  simp

/-- On the principal branch $|f_e| < K_e$, $g_e(f_e) = \arcsin(f_e / K_e)$. -/
theorem edgeGradient_eq_of_abs_lt {Ke : ℝ} (hK : 0 < Ke) {f : ℝ} (hf : |f| < Ke) :
    edgeGradient Ke f = Real.arcsin (f / Ke) := by
  rw [edgeGradient_def, periodicBranchIndex_eq_zero_of_abs_lt hK hf]
  simp

private lemma periodicBranchIndex_of_mem_Ico {Ke : ℝ} (hK : 0 < Ke) (n : ℤ) {x : ℝ}
    (hx1 : (2 * (n : ℝ) - 1) * Ke ≤ x) (hx2 : x < (2 * (n : ℝ) + 1) * Ke) :
    periodicBranchIndex Ke x = n := by
  rw [periodicBranchIndex_def, Int.floor_eq_iff]
  constructor
  · have h1 : 2 * (n : ℝ) - 1 ≤ x / Ke := (le_div_iff₀ hK).mpr hx1
    linarith
  · have h2 : x / Ke < 2 * (n : ℝ) + 1 := (div_lt_iff₀ hK).mpr hx2
    linarith

private lemma edgeGradient_of_mem_Ico {Ke : ℝ} (hK : 0 < Ke) (n : ℤ) {x : ℝ}
    (hx1 : (2 * (n : ℝ) - 1) * Ke ≤ x) (hx2 : x < (2 * (n : ℝ) + 1) * Ke) :
    edgeGradient Ke x = Real.arcsin (x / Ke - 2 * (n : ℝ)) + Real.pi * (n : ℝ) := by
  rw [edgeGradient_def, periodicBranchIndex_of_mem_Ico hK n hx1 hx2]

private lemma edgeObjective_of_mem_Ico {Ke : ℝ} (hK : 0 < Ke) (n : ℤ) {x : ℝ}
    (hx1 : (2 * (n : ℝ) - 1) * Ke ≤ x) (hx2 : x < (2 * (n : ℝ) + 1) * Ke) :
    edgeObjective Ke x =
      (x - 2 * (n : ℝ) * Ke) * Real.arcsin ((x - 2 * (n : ℝ) * Ke) / Ke) +
        Real.sqrt (Ke ^ 2 - (x - 2 * (n : ℝ) * Ke) ^ 2) +
        Real.pi * (n : ℝ) * (x - (n : ℝ) * Ke) := by
  rw [edgeObjective_def, reducedFlow_def, periodicBranchIndex_of_mem_Ico hK n hx1 hx2]

private lemma edgeGradient_at_boundary {Ke : ℝ} (hK : 0 < Ke) (n : ℤ) :
    edgeGradient Ke ((2 * (n : ℝ) - 1) * Ke) = Real.pi * ((n : ℝ) - 1 / 2) := by
  rw [edgeGradient_of_mem_Ico hK n le_rfl (by nlinarith)]
  have harg : (2 * (n : ℝ) - 1) * Ke / Ke - 2 * (n : ℝ) = -1 := by
    field_simp [ne_of_gt hK]; ring
  rw [harg, Real.arcsin_neg_one]
  ring

private lemma edgeObjective_at_boundary {Ke : ℝ} (hK : 0 < Ke) (n : ℤ) :
    edgeObjective Ke ((2 * (n : ℝ) - 1) * Ke) =
      Real.pi * Ke * (1 / 2 + (n : ℝ) * ((n : ℝ) - 1)) := by
  rw [edgeObjective_of_mem_Ico hK n le_rfl (by nlinarith)]
  have hsub : (2 * (n : ℝ) - 1) * Ke - 2 * (n : ℝ) * Ke = -Ke := by ring
  have hdiv : -Ke / Ke = -1 := by field_simp [ne_of_gt hK]
  rw [hsub, hdiv, Real.arcsin_neg_one]
  have hsq : Ke ^ 2 - (-Ke) ^ 2 = 0 := by ring
  rw [hsq, Real.sqrt_zero]
  ring

private lemma periodicBranchIndex_bounds {Ke : ℝ} (hK : 0 < Ke) (x : ℝ) :
    (2 * (periodicBranchIndex Ke x : ℝ) - 1) * Ke ≤ x ∧
      x < (2 * (periodicBranchIndex Ke x : ℝ) + 1) * Ke := by
  let n := periodicBranchIndex Ke x
  have hx1 : (2 * (n : ℝ) - 1) * Ke ≤ x := by
    have hfl : (n : ℝ) ≤ (x / Ke + 1) / 2 := Int.floor_le _
    have h1 : 2 * (n : ℝ) * Ke ≤ (x / Ke + 1) * Ke := by nlinarith
    have h2 : (x / Ke + 1) * Ke = x + Ke := by field_simp [ne_of_gt hK]
    linarith
  have hx2 : x < (2 * (n : ℝ) + 1) * Ke := by
    have hfl : (x / Ke + 1) / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : (x / Ke + 1) * Ke < (2 * (n : ℝ) + 2) * Ke := by nlinarith
    have h2 : (x / Ke + 1) * Ke = x + Ke := by field_simp [ne_of_gt hK]
    linarith
  exact ⟨hx1, hx2⟩

/-- Global continuity of the edge gradient $g_e : \mathbb{R} \to \mathbb{R}$ when $K_e > 0$. -/
theorem continuous_edgeGradient {Ke : ℝ} (hK : 0 < Ke) :
    Continuous (edgeGradient Ke) := by
  rw [continuous_iff_continuousAt]
  intro x
  let n := periodicBranchIndex Ke x
  obtain ⟨hx1, hx2⟩ := periodicBranchIndex_bounds hK x
  rcases lt_or_eq_of_le hx1 with hlt | h_eq
  · have hopen : Set.Ioo ((2 * (n : ℝ) - 1) * Ke) ((2 * (n : ℝ) + 1) * Ke) ∈ nhds x :=
      Ioo_mem_nhds hlt hx2
    have heq : edgeGradient Ke =ᶠ[nhds x]
        fun y ↦ Real.arcsin (y / Ke - 2 * (n : ℝ)) + Real.pi * (n : ℝ) := by
      filter_upwards [hopen] with y hy
      exact edgeGradient_of_mem_Ico hK n (le_of_lt hy.1) hy.2
    refine ContinuousAt.congr ?_ heq.symm
    fun_prop
  · set x₀ := (2 * (n : ℝ) - 1) * Ke
    rw [← h_eq]
    have hR : ContinuousWithinAt (edgeGradient Ke) (Set.Ici x₀) x₀ := by
      have heq : Set.EqOn (edgeGradient Ke)
          (fun y ↦ Real.arcsin (y / Ke - 2 * (n : ℝ)) + Real.pi * (n : ℝ))
          (Set.Ico x₀ ((2 * (n : ℝ) + 1) * Ke)) :=
        fun y hy ↦ edgeGradient_of_mem_Ico hK n hy.1 hy.2
      have hmem : Set.Ico x₀ ((2 * (n : ℝ) + 1) * Ke) ∈ nhdsWithin x₀ (Set.Ici x₀) :=
        Ico_mem_nhdsGE (by nlinarith)
      have hcont : ContinuousAt
          (fun y ↦ Real.arcsin (y / Ke - 2 * (n : ℝ)) + Real.pi * (n : ℝ)) x₀ := by
        fun_prop
      exact (hcont.continuousWithinAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem hmem heq)
        (edgeGradient_of_mem_Ico hK n le_rfl (by nlinarith)))
    have hL : ContinuousWithinAt (edgeGradient Ke) (Set.Iic x₀) x₀ := by
      rw [← Set.insert_Iio, continuousWithinAt_insert_self]
      have heq : Set.EqOn (edgeGradient Ke)
          (fun y ↦ Real.arcsin (y / Ke - 2 * ((n - 1 : ℤ) : ℝ)) + Real.pi * ((n - 1 : ℤ) : ℝ))
          (Set.Ioo ((2 * ((n - 1 : ℤ) : ℝ) - 1) * Ke) x₀) := by
        intro y hy
        refine edgeGradient_of_mem_Ico hK (n - 1) (le_of_lt hy.1) ?_
        have hup : (2 * ((n - 1 : ℤ) : ℝ) + 1) * Ke = x₀ := by push_cast; dsimp only [x₀]; ring
        rw [hup]; exact hy.2
      have hmem : Set.Ioo ((2 * ((n - 1 : ℤ) : ℝ) - 1) * Ke) x₀ ∈ nhdsWithin x₀ (Set.Iio x₀) :=
        Ioo_mem_nhdsLT (by push_cast; dsimp only [x₀]; nlinarith)
      have hcont : ContinuousAt
          (fun y ↦ Real.arcsin (y / Ke - 2 * ((n - 1 : ℤ) : ℝ)) + Real.pi * ((n - 1 : ℤ) : ℝ))
          x₀ := by
        fun_prop
      have hval : Real.arcsin (x₀ / Ke - 2 * ((n - 1 : ℤ) : ℝ)) + Real.pi * ((n - 1 : ℤ) : ℝ) =
          edgeGradient Ke x₀ := by
        rw [edgeGradient_at_boundary hK n]
        have harg : x₀ / Ke - 2 * ((n - 1 : ℤ) : ℝ) = 1 := by
          push_cast; dsimp only [x₀]; field_simp [ne_of_gt hK]; ring
        rw [harg, Real.arcsin_one]
        push_cast; ring
      exact (hcont.continuousWithinAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem hmem heq) hval.symm)
    exact continuousAt_iff_continuous_left_right.mpr ⟨hL, hR⟩

private lemma hasDerivAt_edgeObjective_on_Ioo {Ke : ℝ} (hK : 0 < Ke) (n : ℤ) {x : ℝ}
    (hx1 : (2 * (n : ℝ) - 1) * Ke < x) (hx2 : x < (2 * (n : ℝ) + 1) * Ke) :
    HasDerivAt (edgeObjective Ke) (edgeGradient Ke x) x := by
  let u : ℝ → ℝ := fun y ↦ (y - 2 * (n : ℝ) * Ke) / Ke
  have hu_lt1 : u x < 1 := by
    dsimp only [u]; rw [div_lt_one hK]; linarith
  have hu_gt_neg1 : -1 < u x := by
    dsimp only [u]; rw [lt_div_iff₀ hK]; linarith
  have hsq_pos : 0 < 1 - (u x) ^ 2 := by nlinarith
  have hKsq_pos : 0 < Ke ^ 2 - (x - 2 * (n : ℝ) * Ke) ^ 2 := by nlinarith
  have hu_deriv : HasDerivAt u Ke⁻¹ x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y - 2 * (n : ℝ) * Ke) 1 x := (hasDerivAt_id x).sub_const _
    simpa [u, div_eq_mul_inv] using h1.mul_const Ke⁻¹
  have harcsin : HasDerivAt (fun y ↦ Real.arcsin (u y))
      ((1 / Real.sqrt (1 - (u x) ^ 2)) * Ke⁻¹) x :=
    (Real.hasDerivAt_arcsin (ne_of_gt hu_gt_neg1) (ne_of_lt hu_lt1)).comp x hu_deriv
  have hprod : HasDerivAt (fun y ↦ (y - 2 * (n : ℝ) * Ke) * Real.arcsin (u y))
      (1 * Real.arcsin (u x) +
        (x - 2 * (n : ℝ) * Ke) * ((1 / Real.sqrt (1 - (u x) ^ 2)) * Ke⁻¹)) x :=
    ((hasDerivAt_id x).sub_const _).mul harcsin
  have hinside : HasDerivAt (fun y : ℝ ↦ Ke ^ 2 - (y - 2 * (n : ℝ) * Ke) ^ 2)
      (-(2 * (x - 2 * (n : ℝ) * Ke) ^ 1 * 1)) x := by
    have hpow := ((hasDerivAt_id' x).sub_const (2 * (n : ℝ) * Ke)).pow 2
    exact ((hasDerivAt_const x (Ke ^ 2)).sub hpow).congr_deriv (by simp)
  have hsqrt : HasDerivAt (fun y ↦ Real.sqrt (Ke ^ 2 - (y - 2 * (n : ℝ) * Ke) ^ 2))
      ((-(2 * (x - 2 * (n : ℝ) * Ke) ^ 1 * 1)) /
        (2 * Real.sqrt (Ke ^ 2 - (x - 2 * (n : ℝ) * Ke) ^ 2))) x :=
    hinside.sqrt (ne_of_gt hKsq_pos)
  have hlin : HasDerivAt (fun y ↦ Real.pi * (n : ℝ) * (y - (n : ℝ) * Ke))
      (Real.pi * (n : ℝ) * 1) x :=
    ((hasDerivAt_id x).sub_const _).const_mul _
  have htot := (hprod.add hsqrt).add hlin
  have hsqrt_rel : Real.sqrt (Ke ^ 2 - (x - 2 * (n : ℝ) * Ke) ^ 2) =
      Ke * Real.sqrt (1 - (u x) ^ 2) := by
    have heq : Ke ^ 2 - (x - 2 * (n : ℝ) * Ke) ^ 2 = Ke ^ 2 * (1 - (u x) ^ 2) := by
      dsimp only [u]; field_simp [ne_of_gt hK]
    rw [heq, Real.sqrt_mul (sq_nonneg Ke), Real.sqrt_sq (le_of_lt hK)]
  have hderiv_eq :
      1 * Real.arcsin (u x) +
          (x - 2 * (n : ℝ) * Ke) * ((1 / Real.sqrt (1 - (u x) ^ 2)) * Ke⁻¹) +
          (-(2 * (x - 2 * (n : ℝ) * Ke) ^ 1 * 1)) /
            (2 * Real.sqrt (Ke ^ 2 - (x - 2 * (n : ℝ) * Ke) ^ 2)) +
          Real.pi * (n : ℝ) * 1 =
        edgeGradient Ke x := by
    rw [hsqrt_rel, edgeGradient_of_mem_Ico hK n (le_of_lt hx1) hx2]
    have hdiv_eq : u x = x / Ke - 2 * (n : ℝ) := by
      dsimp only [u]; field_simp [ne_of_gt hK]
    rw [hdiv_eq]
    have hs_ne : Real.sqrt (1 - (u x) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsq_pos)
    field_simp [ne_of_gt hK, hs_ne]
    ring
  rw [hderiv_eq] at htot
  have hopen : Set.Ioo ((2 * (n : ℝ) - 1) * Ke) ((2 * (n : ℝ) + 1) * Ke) ∈ nhds x :=
    Ioo_mem_nhds hx1 hx2
  refine htot.congr_of_eventuallyEq ?_
  filter_upwards [hopen] with y hy
  exact edgeObjective_of_mem_Ico hK n (le_of_lt hy.1) hy.2

private lemma continuous_edgeObjective {Ke : ℝ} (hK : 0 < Ke) :
    Continuous (edgeObjective Ke) := by
  rw [continuous_iff_continuousAt]
  intro x
  let n := periodicBranchIndex Ke x
  obtain ⟨hx1, hx2⟩ := periodicBranchIndex_bounds hK x
  rcases lt_or_eq_of_le hx1 with hlt | h_eq
  · exact (hasDerivAt_edgeObjective_on_Ioo hK n hlt hx2).continuousAt
  · set x₀ := (2 * (n : ℝ) - 1) * Ke
    rw [← h_eq]
    have hR : ContinuousWithinAt (edgeObjective Ke) (Set.Ici x₀) x₀ := by
      have heq : Set.EqOn (edgeObjective Ke)
          (fun y ↦ (y - 2 * (n : ℝ) * Ke) * Real.arcsin ((y - 2 * (n : ℝ) * Ke) / Ke) +
            Real.sqrt (Ke ^ 2 - (y - 2 * (n : ℝ) * Ke) ^ 2) +
            Real.pi * (n : ℝ) * (y - (n : ℝ) * Ke))
          (Set.Ico x₀ ((2 * (n : ℝ) + 1) * Ke)) :=
        fun y hy ↦ edgeObjective_of_mem_Ico hK n hy.1 hy.2
      have hmem : Set.Ico x₀ ((2 * (n : ℝ) + 1) * Ke) ∈ nhdsWithin x₀ (Set.Ici x₀) :=
        Ico_mem_nhdsGE (by nlinarith)
      have hc : ContinuousAt
          (fun y ↦ (y - 2 * (n : ℝ) * Ke) * Real.arcsin ((y - 2 * (n : ℝ) * Ke) / Ke) +
            Real.sqrt (Ke ^ 2 - (y - 2 * (n : ℝ) * Ke) ^ 2) +
            Real.pi * (n : ℝ) * (y - (n : ℝ) * Ke)) x₀ := by
        fun_prop
      exact hc.continuousWithinAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem hmem heq)
        (edgeObjective_of_mem_Ico hK n le_rfl (by nlinarith))
    have hL : ContinuousWithinAt (edgeObjective Ke) (Set.Iic x₀) x₀ := by
      rw [← Set.insert_Iio, continuousWithinAt_insert_self]
      have heq : Set.EqOn (edgeObjective Ke)
          (fun y ↦ (y - 2 * ((n - 1 : ℤ) : ℝ) * Ke) *
            Real.arcsin ((y - 2 * ((n - 1 : ℤ) : ℝ) * Ke) / Ke) +
            Real.sqrt (Ke ^ 2 - (y - 2 * ((n - 1 : ℤ) : ℝ) * Ke) ^ 2) +
            Real.pi * ((n - 1 : ℤ) : ℝ) * (y - ((n - 1 : ℤ) : ℝ) * Ke))
          (Set.Ioo ((2 * ((n - 1 : ℤ) : ℝ) - 1) * Ke) x₀) := by
        intro y hy
        refine edgeObjective_of_mem_Ico hK (n - 1) (le_of_lt hy.1) ?_
        have hup : (2 * ((n - 1 : ℤ) : ℝ) + 1) * Ke = x₀ := by push_cast; dsimp only [x₀]; ring
        rw [hup]; exact hy.2
      have hmem : Set.Ioo ((2 * ((n - 1 : ℤ) : ℝ) - 1) * Ke) x₀ ∈ nhdsWithin x₀ (Set.Iio x₀) :=
        Ioo_mem_nhdsLT (by push_cast; dsimp only [x₀]; nlinarith)
      have hc : ContinuousAt
          (fun y ↦ (y - 2 * ((n - 1 : ℤ) : ℝ) * Ke) *
            Real.arcsin ((y - 2 * ((n - 1 : ℤ) : ℝ) * Ke) / Ke) +
            Real.sqrt (Ke ^ 2 - (y - 2 * ((n - 1 : ℤ) : ℝ) * Ke) ^ 2) +
            Real.pi * ((n - 1 : ℤ) : ℝ) * (y - ((n - 1 : ℤ) : ℝ) * Ke)) x₀ := by
        fun_prop
      have hval :
          (x₀ - 2 * ((n - 1 : ℤ) : ℝ) * Ke) *
              Real.arcsin ((x₀ - 2 * ((n - 1 : ℤ) : ℝ) * Ke) / Ke) +
            Real.sqrt (Ke ^ 2 - (x₀ - 2 * ((n - 1 : ℤ) : ℝ) * Ke) ^ 2) +
            Real.pi * ((n - 1 : ℤ) : ℝ) * (x₀ - ((n - 1 : ℤ) : ℝ) * Ke) =
          edgeObjective Ke x₀ := by
        rw [edgeObjective_at_boundary hK n]
        have hsub : x₀ - 2 * ((n - 1 : ℤ) : ℝ) * Ke = Ke := by
          push_cast; dsimp only [x₀]; ring
        have hdiv : Ke / Ke = 1 := by field_simp [ne_of_gt hK]
        rw [hsub, hdiv, Real.arcsin_one]
        have hsq : Ke ^ 2 - Ke ^ 2 = 0 := by ring
        rw [hsq, Real.sqrt_zero]
        push_cast; dsimp only [x₀]; ring
      exact hc.continuousWithinAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem hmem heq) hval.symm
    exact continuousAt_iff_continuous_left_right.mpr ⟨hL, hR⟩

/-- Global differentiability of $\mathcal{F}_e$ with derivative $\mathcal{F}_e'(f_e) = g_e(f_e)$. -/
theorem hasDerivAt_edgeObjective {Ke : ℝ} (hK : 0 < Ke) (x : ℝ) :
    HasDerivAt (edgeObjective Ke) (edgeGradient Ke x) x := by
  let n := periodicBranchIndex Ke x
  obtain ⟨hx1, hx2⟩ := periodicBranchIndex_bounds hK x
  rcases lt_or_eq_of_le hx1 with hlt | h_eq
  · exact hasDerivAt_edgeObjective_on_Ioo hK n hlt hx2
  · set x₀ := (2 * (n : ℝ) - 1) * Ke
    rw [← h_eq]
    rw [hasDerivAt_iff_tendsto_slope_left_right]
    have hcont_obj : Continuous (edgeObjective Ke) := continuous_edgeObjective hK
    have hgrad_cont : Continuous (edgeGradient Ke) := continuous_edgeGradient hK
    refine ⟨?_, ?_⟩
    · have hmem : Set.Ioo ((2 * ((n - 1 : ℤ) : ℝ) - 1) * Ke) x₀ ∈ nhdsWithin x₀ (Set.Iio x₀) :=
        Ioo_mem_nhdsLT (by push_cast; dsimp only [x₀]; nlinarith)
      have hex (y : ℝ) (hy : y ∈ Set.Ioo ((2 * ((n - 1 : ℤ) : ℝ) - 1) * Ke) x₀) :
          ∃ c ∈ Set.Ioo y x₀, slope (edgeObjective Ke) x₀ y = edgeGradient Ke c := by
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (edgeObjective Ke) (edgeGradient Ke)
          hy.2 hcont_obj.continuousOn fun z hz ↦ by
            have hz1 : (2 * ((n - 1 : ℤ) : ℝ) - 1) * Ke < z := lt_trans hy.1 hz.1
            have hz2 : z < (2 * ((n - 1 : ℤ) : ℝ) + 1) * Ke := by
              have hup : (2 * ((n - 1 : ℤ) : ℝ) + 1) * Ke = x₀ := by
                push_cast; dsimp only [x₀]; ring
              rw [hup]; exact hz.2
            exact hasDerivAt_edgeObjective_on_Ioo hK (n - 1) hz1 hz2
        refine ⟨c, hc, ?_⟩
        rw [slope_comm, slope_def_field]
        exact hslope.symm
      choose c hc using hex
      let c' : ℝ → ℝ := fun y ↦ if h : y ∈ Set.Ioo ((2 * ((n - 1 : ℤ) : ℝ) - 1) * Ke) x₀
        then c y h else x₀
      have hc_tendsto : Filter.Tendsto c' (nhdsWithin x₀ (Set.Iio x₀)) (nhds x₀) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun y ↦ y) (h := fun _ ↦ x₀)
          (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt.tendsto)
          tendsto_const_nhds ?_ ?_
        · filter_upwards [hmem] with y hy
          simp only [c', hy, ↓reduceDIte]
          exact le_of_lt (hc y hy).1.1
        · filter_upwards [hmem] with y hy
          simp only [c', hy, ↓reduceDIte]
          exact le_of_lt (hc y hy).1.2
      have hcomp := (hgrad_cont.continuousAt (x := x₀)).tendsto.comp hc_tendsto
      refine hcomp.congr' ?_
      filter_upwards [hmem] with y hy
      simp only [Function.comp_apply, c', hy, ↓reduceDIte, (hc y hy).2]
    · have hmem : Set.Ioo x₀ ((2 * (n : ℝ) + 1) * Ke) ∈ nhdsWithin x₀ (Set.Ioi x₀) :=
        Ioo_mem_nhdsGT (by nlinarith)
      have hex (y : ℝ) (hy : y ∈ Set.Ioo x₀ ((2 * (n : ℝ) + 1) * Ke)) :
          ∃ c ∈ Set.Ioo x₀ y, slope (edgeObjective Ke) x₀ y = edgeGradient Ke c := by
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (edgeObjective Ke) (edgeGradient Ke)
          hy.1 hcont_obj.continuousOn fun z hz ↦
            hasDerivAt_edgeObjective_on_Ioo hK n hz.1 (lt_trans hz.2 hy.2)
        refine ⟨c, hc, ?_⟩
        rw [slope_def_field]
        exact hslope.symm
      choose c hc using hex
      let c' : ℝ → ℝ := fun y ↦ if h : y ∈ Set.Ioo x₀ ((2 * (n : ℝ) + 1) * Ke)
        then c y h else x₀
      have hc_tendsto : Filter.Tendsto c' (nhdsWithin x₀ (Set.Ioi x₀)) (nhds x₀) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ x₀) (h := fun y ↦ y)
          tendsto_const_nhds
          (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt.tendsto) ?_ ?_
        · filter_upwards [hmem] with y hy
          simp only [c', hy, ↓reduceDIte]
          exact le_of_lt (hc y hy).1.1
        · filter_upwards [hmem] with y hy
          simp only [c', hy, ↓reduceDIte]
          exact le_of_lt (hc y hy).1.2
      have hcomp := (hgrad_cont.continuousAt (x := x₀)).tendsto.comp hc_tendsto
      refine hcomp.congr' ?_
      filter_upwards [hmem] with y hy
      simp only [Function.comp_apply, c', hy, ↓reduceDIte, (hc y hy).2]

private lemma edgeGradient_strong_mono_branch {Ke : ℝ} (hK : 0 < Ke) (n : ℤ) {a b : ℝ}
    (ha : (2 * (n : ℝ) - 1) * Ke ≤ a) (hab : a ≤ b) (hb : b ≤ (2 * (n : ℝ) + 1) * Ke) :
    Ke⁻¹ * (b - a) ≤ edgeGradient Ke b - edgeGradient Ke a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hcont : ContinuousOn (edgeGradient Ke) (Set.Icc a b) :=
      (continuous_edgeGradient hK).continuousOn
    have hderiv : ∀ x ∈ Set.Ioo a b,
        HasDerivAt (edgeGradient Ke)
          ((Real.sqrt (Ke ^ 2 - (x - 2 * (n : ℝ) * Ke) ^ 2))⁻¹) x := by
      intro x hx
      let u : ℝ → ℝ := fun y ↦ y / Ke - 2 * (n : ℝ)
      have hu_lt1 : u x < 1 := by
        dsimp only [u]; rw [sub_lt_iff_lt_add, div_lt_iff₀ hK]; linarith [hx.2]
      have hu_gt_neg1 : -1 < u x := by
        dsimp only [u]; rw [lt_sub_iff_add_lt, lt_div_iff₀ hK]; linarith [hx.1]
      have hu_deriv : HasDerivAt u Ke⁻¹ x := by
        have h1 : HasDerivAt (fun y : ℝ ↦ y / Ke) Ke⁻¹ x := by
          simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const Ke⁻¹
        exact h1.sub_const _
      have hd := ((Real.hasDerivAt_arcsin (ne_of_gt hu_gt_neg1) (ne_of_lt hu_lt1)).comp x
        hu_deriv).add_const (Real.pi * (n : ℝ))
      have hopen : Set.Ioo ((2 * (n : ℝ) - 1) * Ke) ((2 * (n : ℝ) + 1) * Ke) ∈ nhds x :=
        Ioo_mem_nhds (lt_of_le_of_lt ha hx.1) (lt_of_lt_of_le hx.2 hb)
      have hd' : HasDerivAt (edgeGradient Ke)
          ((1 / Real.sqrt (1 - (u x) ^ 2)) * Ke⁻¹) x := by
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [hopen] with y hy
        dsimp only [u, Function.comp_apply]
        exact edgeGradient_of_mem_Ico hK n (le_of_lt hy.1) hy.2
      have hsqrt_rel : Ke * Real.sqrt (1 - (u x) ^ 2) =
          Real.sqrt (Ke ^ 2 - (x - 2 * (n : ℝ) * Ke) ^ 2) := by
        have heq : Ke ^ 2 - (x - 2 * (n : ℝ) * Ke) ^ 2 = Ke ^ 2 * (1 - (u x) ^ 2) := by
          dsimp only [u]; field_simp [ne_of_gt hK]
        rw [heq, Real.sqrt_mul (sq_nonneg Ke), Real.sqrt_sq (le_of_lt hK)]
      have heq_d : (1 / Real.sqrt (1 - (u x) ^ 2)) * Ke⁻¹ =
          (Real.sqrt (Ke ^ 2 - (x - 2 * (n : ℝ) * Ke) ^ 2))⁻¹ := by
        rw [← hsqrt_rel, one_div, mul_inv, mul_comm]
      rwa [heq_d] at hd'
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (edgeGradient Ke) _ hlt hcont hderiv
    have hc_pos : 0 < Real.sqrt (Ke ^ 2 - (c - 2 * (n : ℝ) * Ke) ^ 2) := by
      apply Real.sqrt_pos.mpr
      have h1 : (2 * (n : ℝ) - 1) * Ke < c := lt_of_le_of_lt ha hc.1
      have h2 : c < (2 * (n : ℝ) + 1) * Ke := lt_of_lt_of_le hc.2 hb
      nlinarith
    have hc_le : Real.sqrt (Ke ^ 2 - (c - 2 * (n : ℝ) * Ke) ^ 2) ≤ Ke := by
      calc
        Real.sqrt (Ke ^ 2 - (c - 2 * (n : ℝ) * Ke) ^ 2)
          ≤ Real.sqrt (Ke ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (c - 2 * (n : ℝ) * Ke)])
        _ = Ke := Real.sqrt_sq (le_of_lt hK)
    have hinv : Ke⁻¹ ≤ (Real.sqrt (Ke ^ 2 - (c - 2 * (n : ℝ) * Ke) ^ 2))⁻¹ :=
      inv_anti₀ hc_pos hc_le
    rw [eq_div_iff (ne_of_gt (sub_pos.mpr hlt))] at hslope
    rw [← hslope]
    exact mul_le_mul_of_nonneg_right hinv (le_of_lt (sub_pos.mpr hlt))

private lemma edgeGradient_strong_mono_nat {Ke : ℝ} (hK : 0 < Ke) (k : ℕ) :
    ∀ (nx : ℤ) {x y : ℝ},
      (2 * (nx : ℝ) - 1) * Ke ≤ x → x ≤ (2 * (nx : ℝ) + 1) * Ke → x ≤ y →
      y ≤ (2 * ((nx + k : ℤ) : ℝ) + 1) * Ke →
      Ke⁻¹ * (y - x) ≤ edgeGradient Ke y - edgeGradient Ke x := by
  induction k with
  | zero =>
    intro nx x y hx _ hxy hy
    simp only [Nat.cast_zero, add_zero] at hy
    exact edgeGradient_strong_mono_branch hK nx hx hxy hy
  | succ k ih =>
    intro nx x y hx hx_hi hxy hy
    let m : ℝ := (2 * (nx : ℝ) + 1) * Ke
    rcases le_total y m with hym | hmy
    · exact edgeGradient_strong_mono_branch hK nx hx hxy hym
    · have hxm : x ≤ m := hx_hi
      have hm_lo : (2 * ((nx + 1 : ℤ) : ℝ) - 1) * Ke ≤ m := by
        push_cast; dsimp only [m]; linarith
      have hm_hi : m ≤ (2 * ((nx + 1 : ℤ) : ℝ) + 1) * Ke := by
        push_cast; dsimp only [m]; nlinarith
      have hy' : y ≤ (2 * (((nx + 1) + k : ℤ) : ℝ) + 1) * Ke := by
        push_cast at hy ⊢; linarith
      have h1 := edgeGradient_strong_mono_branch hK nx hx hxm le_rfl
      have h2 := ih (nx + 1) hm_lo hm_hi hmy hy'
      linarith [show Ke⁻¹ * (y - x) = Ke⁻¹ * (m - x) + Ke⁻¹ * (y - m) by ring,
        show edgeGradient Ke y - edgeGradient Ke x =
          (edgeGradient Ke m - edgeGradient Ke x) + (edgeGradient Ke y - edgeGradient Ke m) by ring]

/-- Global $K_e^{-1}$-strong monotonicity of the edge gradient:
$K_e^{-1}(y - x) \le g_e(y) - g_e(x)$ for all $x \le y$. -/
theorem edgeGradient_strong_mono {Ke : ℝ} (hK : 0 < Ke) {x y : ℝ} (hxy : x ≤ y) :
    Ke⁻¹ * (y - x) ≤ edgeGradient Ke y - edgeGradient Ke x := by
  let nx := periodicBranchIndex Ke x
  let ny := periodicBranchIndex Ke y
  have hnx_le : nx ≤ ny := Int.floor_mono (by
    have hdiv : x / Ke ≤ y / Ke := div_le_div_of_nonneg_right hxy (le_of_lt hK)
    linarith)
  have hx_lo : (2 * (nx : ℝ) - 1) * Ke ≤ x := by
    have hfl : (nx : ℝ) ≤ (x / Ke + 1) / 2 := Int.floor_le _
    have h1 : 2 * (nx : ℝ) * Ke ≤ (x / Ke + 1) * Ke := by nlinarith
    have h2 : (x / Ke + 1) * Ke = x + Ke := by field_simp [ne_of_gt hK]
    linarith
  have hx_hi : x ≤ (2 * (nx : ℝ) + 1) * Ke := by
    have hfl : (x / Ke + 1) / 2 < (nx : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : (x / Ke + 1) * Ke < (2 * (nx : ℝ) + 2) * Ke := by nlinarith
    have h2 : (x / Ke + 1) * Ke = x + Ke := by field_simp [ne_of_gt hK]
    linarith
  have hy_hi : y ≤ (2 * (ny : ℝ) + 1) * Ke := by
    have hfl : (y / Ke + 1) / 2 < (ny : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : (y / Ke + 1) * Ke < (2 * (ny : ℝ) + 2) * Ke := by nlinarith
    have h2 : (y / Ke + 1) * Ke = y + Ke := by field_simp [ne_of_gt hK]
    linarith
  obtain ⟨k, hk⟩ := Int.exists_add_of_le hnx_le
  rw [hk] at hy_hi
  exact edgeGradient_strong_mono_nat hK k nx hx_lo hx_hi hxy hy_hi

/-- Global quadratic lower bound ($K_e^{-1}$-strong convexity) for the edge potential:
$\mathcal{F}_e(y) \ge \mathcal{F}_e(x) + g_e(x)(y - x) + \frac{1}{2K_e}(y - x)^2$. -/
theorem edgeObjective_strong_convex_ineq {Ke : ℝ} (hK : 0 < Ke) (x y : ℝ) :
    edgeObjective Ke x + edgeGradient Ke x * (y - x) + (2 * Ke)⁻¹ * (y - x) ^ 2 ≤
      edgeObjective Ke y := by
  let φ : ℝ → ℝ := fun t ↦
    edgeObjective Ke (x + t * (y - x)) - edgeObjective Ke x -
      t * edgeGradient Ke x * (y - x) - (2 * Ke)⁻¹ * t ^ 2 * (y - x) ^ 2
  have hφ_deriv : ∀ t : ℝ,
      HasDerivAt φ
        ((edgeGradient Ke (x + t * (y - x)) - edgeGradient Ke x) * (y - x) -
          Ke⁻¹ * t * (y - x) ^ 2) t := by
    intro t
    have harg : HasDerivAt (fun s : ℝ ↦ x + s * (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).mul_const (y - x)).add_const x
    have h1 := (hasDerivAt_edgeObjective hK (x + t * (y - x))).comp t harg
    have h2 : HasDerivAt (fun s : ℝ ↦ s * edgeGradient Ke x * (y - x))
        (edgeGradient Ke x * (y - x)) t := by
      simpa using ((hasDerivAt_id t).mul_const (edgeGradient Ke x)).mul_const (y - x)
    have h3 : HasDerivAt (fun s : ℝ ↦ (2 * Ke)⁻¹ * s ^ 2 * (y - x) ^ 2)
        ((2 * Ke)⁻¹ * ((2 : ℕ) * t ^ (2 - 1) * 1) * (y - x) ^ 2) t :=
      (((hasDerivAt_id' t).pow 2).const_mul (2 * Ke)⁻¹).mul_const ((y - x) ^ 2)
    have hcomb := ((h1.sub (hasDerivAt_const t (edgeObjective Ke x))).sub h2).sub h3
    refine hcomb.congr_deriv ?_
    have h2K : (2 * Ke)⁻¹ * 2 = Ke⁻¹ := by field_simp [ne_of_gt hK]
    calc
      edgeGradient Ke (x + t * (y - x)) * (y - x) - 0 - edgeGradient Ke x * (y - x) -
          (2 * Ke)⁻¹ * ((2 : ℕ) * t ^ (2 - 1) * 1) * (y - x) ^ 2
        = (edgeGradient Ke (x + t * (y - x)) - edgeGradient Ke x) * (y - x) -
            ((2 * Ke)⁻¹ * 2) * t * (y - x) ^ 2 := by
          norm_num; ring
      _ = (edgeGradient Ke (x + t * (y - x)) - edgeGradient Ke x) * (y - x) -
            Ke⁻¹ * t * (y - x) ^ 2 := by rw [h2K]
  have hmono : MonotoneOn φ (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hφ_deriv t).deriv, sub_nonneg]
    rcases le_total x y with hxy | hyx
    · have hle : x ≤ x + t * (y - x) := by nlinarith [ht.1]
      have hg := edgeGradient_strong_mono hK hle
      have hsub : x + t * (y - x) - x = t * (y - x) := by ring
      rw [hsub] at hg
      nlinarith [sub_nonneg.mpr hxy]
    · have hle : x + t * (y - x) ≤ x := by nlinarith [ht.1]
      have hg := edgeGradient_strong_mono hK hle
      have hsub : x - (x + t * (y - x)) = t * (x - y) := by ring
      rw [hsub] at hg
      nlinarith [sub_nonneg.mpr hyx]
  have h01 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  dsimp only [φ] at h01
  simp only [zero_mul, add_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, one_mul, one_pow, add_sub_cancel] at h01
  linarith

end ScalarObjective

section NetworkOptimization

variable {V : Type*}

/-- Total separable convex network objective
$\mathcal{F}(\boldsymbol{f}) = \sum_{e \in \mathcal{E}} \mathcal{F}_e(f_e)$. -/
noncomputable def networkObjective [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (K : G.edgeSet → ℝ) (f : G.edgeSet → ℝ) : ℝ :=
  ∑ e : G.edgeSet, edgeObjective (K e) (f e)

/-- Definitional unfolding of `networkObjective`. -/
lemma networkObjective_def [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (K : G.edgeSet → ℝ) (f : G.edgeSet → ℝ) :
    networkObjective K f = ∑ e : G.edgeSet, edgeObjective (K e) (f e) := rfl

/-- Gradient vector $\boldsymbol{g}(\boldsymbol{f}) = \nabla \mathcal{F}(\boldsymbol{f})$. -/
noncomputable def networkGradient {G : SimpleGraph V}
    (K : G.edgeSet → ℝ) (f : G.edgeSet → ℝ) (e : G.edgeSet) : ℝ :=
  edgeGradient (K e) (f e)

/-- Definitional unfolding of `networkGradient`. -/
lemma networkGradient_def {G : SimpleGraph V}
    (K : G.edgeSet → ℝ) (f : G.edgeSet → ℝ) (e : G.edgeSet) :
    networkGradient K f e = edgeGradient (K e) (f e) := rfl

/-- Diagonal Hessian $\boldsymbol{H}(\boldsymbol{f})$ in Eq. (16):
$H_{e,e'}(\boldsymbol{f}) = \delta_{e,e'} (K_e^2 - \tilde f_e^2)^{-1/2}$. -/
noncomputable def networkHessian {G : SimpleGraph V}
    (K : G.edgeSet → ℝ) (f : G.edgeSet → ℝ) : Matrix G.edgeSet G.edgeSet ℝ := by
  classical
  exact Matrix.diagonal fun e ↦ (Real.sqrt ((K e) ^ 2 - (reducedFlow (K e) (f e)) ^ 2))⁻¹

/-- Definitional unfolding of `networkHessian`. -/
lemma networkHessian_def {G : SimpleGraph V}
    (K : G.edgeSet → ℝ) (f : G.edgeSet → ℝ) :
    networkHessian K f = by
      classical
      exact Matrix.diagonal fun e ↦ (Real.sqrt ((K e) ^ 2 - (reducedFlow (K e) (f e)) ^ 2))⁻¹ :=
  rfl

/-- Diagonal Hessian lower bound $\boldsymbol{H}(\boldsymbol{f}) \succeq \boldsymbol{K}^{-1}$
on the interior of each branch ($|\tilde f_e| < K_e$). -/
theorem networkHessian_diag_ge_inv {G : SimpleGraph V}
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    (f : G.edgeSet → ℝ) (e : G.edgeSet) (he : |reducedFlow (K e) (f e)| < K e) :
    (K e)⁻¹ ≤ networkHessian K f e e := by
  classical
  rw [networkHessian_def, Matrix.diagonal_apply_eq]
  rw [abs_lt] at he
  have hpos : 0 < Real.sqrt ((K e) ^ 2 - (reducedFlow (K e) (f e)) ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith)
  have hle : Real.sqrt ((K e) ^ 2 - (reducedFlow (K e) (f e)) ^ 2) ≤ K e := by
    calc
      Real.sqrt ((K e) ^ 2 - (reducedFlow (K e) (f e)) ^ 2)
        ≤ Real.sqrt ((K e) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (reducedFlow (K e) (f e))])
      _ = K e := Real.sqrt_sq (le_of_lt (hK e))
  exact inv_anti₀ hpos hle

variable [Fintype V]

/-- Global strong convexity inequality for $\mathcal{F}$:
$\mathcal{F}(\boldsymbol{f}') \ge \mathcal{F}(\boldsymbol{f}) +
\boldsymbol{g}(\boldsymbol{f})^\top (\boldsymbol{f}' - \boldsymbol{f}) +
\frac{1}{2} \|\boldsymbol{f}' - \boldsymbol{f}\|_K^2$. -/
theorem networkObjective_strong_convex_ineq {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    (f f' : G.edgeSet → ℝ) :
    networkObjective K f +
        ∑ e : G.edgeSet, networkGradient K f e * (f' e - f e) +
        (1 / 2) * kNormSq K (f' - f) ≤
      networkObjective K f' := by
  rw [networkObjective_def, networkObjective_def, kNormSq_def, kInner_def, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have he := edgeObjective_strong_convex_ineq (hK e) (f e) (f' e)
  have hterm : (1 / 2) * ((K e)⁻¹ * (f' - f) e * (f' - f) e) =
      (2 * K e)⁻¹ * (f' e - f e) ^ 2 := by
    simp only [Pi.sub_apply]; field_simp [ne_of_gt (hK e)]
  rw [networkGradient_def, hterm]
  exact he

/-- Strict convexity of $\mathcal{F}$ on $\mathbb{R}^{\mathcal{E}}$. -/
theorem strictConvexOn_networkObjective {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e) :
    StrictConvexOn ℝ Set.univ (networkObjective K) := by
  refine ⟨convex_univ, fun f _ f' _ hne a b ha hb hab ↦ ?_⟩
  let z := a • f + b • f'
  have h1 := networkObjective_strong_convex_ineq hK z f
  have h2 := networkObjective_strong_convex_ineq hK z f'
  have ha_mul := mul_le_mul_of_nonneg_left h1 (le_of_lt ha)
  have hb_mul := mul_le_mul_of_nonneg_left h2 (le_of_lt hb)
  have hlin : a * (∑ e : G.edgeSet, networkGradient K z e * (f e - z e)) +
      b * (∑ e : G.edgeSet, networkGradient K z e * (f' e - z e)) = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hz : z e = a * f e + b * f' e := rfl
    have hab1 : a * (f e - (a * f e + b * f' e)) + b * (f' e - (a * f e + b * f' e)) =
        (1 - (a + b)) * (a * f e + b * f' e) := by ring
    rw [hz]
    calc
      a * (networkGradient K z e * (f e - (a * f e + b * f' e))) +
          b * (networkGradient K z e * (f' e - (a * f e + b * f' e)))
        = networkGradient K z e *
            (a * (f e - (a * f e + b * f' e)) + b * (f' e - (a * f e + b * f' e))) := by ring
      _ = networkGradient K z e * ((1 - (a + b)) * (a * f e + b * f' e)) := by rw [hab1]
      _ = 0 := by rw [hab]; ring
  have hfz_ne : f - z ≠ 0 := by
    intro h0
    apply hne
    have hfz : f = z := sub_eq_zero.mp h0
    ext e
    have he := congrFun hfz e
    dsimp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he
    have hb_eq : b * f e = b * f' e := by
      calc
        b * f e = (a + b) * f e - a * f e := by ring
        _ = 1 * f e - a * f e := by rw [hab]
        _ = f e - a * f e := by ring
        _ = b * f' e := by linarith
    exact mul_left_cancel₀ (ne_of_gt hb) hb_eq
  have hpos1 : 0 < kNormSq K (f - z) :=
    lt_of_le_of_ne (kNormSq_nonneg hK _) (Ne.symm (mt (kNormSq_eq_zero_iff hK _).mp hfz_ne))
  have hnonneg2 : 0 ≤ kNormSq K (f' - z) := kNormSq_nonneg hK _
  have hab_sum : a * networkObjective K z + b * networkObjective K z = networkObjective K z := by
    rw [← add_mul, hab, one_mul]
  have hq1 : 0 < a * (1 / 2 * kNormSq K (f - z)) :=
    mul_pos ha (mul_pos (by norm_num) hpos1)
  have hq2 : 0 ≤ b * (1 / 2 * kNormSq K (f' - z)) :=
    mul_nonneg (le_of_lt hb) (mul_nonneg (by norm_num) hnonneg2)
  change networkObjective K z < a * networkObjective K f + b * networkObjective K f'
  linarith

/-- First-order optimality characterization on the affine feasible subspace
$\{\boldsymbol{f}' \mid \boldsymbol{E}\boldsymbol{f}' = \boldsymbol{p}\}$:
a feasible $\boldsymbol{f}$ minimizes $\mathcal{F}$ on the feasible set if and only if
$\boldsymbol{g}(\boldsymbol{f}) \perp \ker(\boldsymbol{E})$. -/
theorem isMinOn_feasible_iff_grad_orth_ker {G : SimpleGraph V} [DecidableRel G.Adj]
    (src tgt : G.edgeSet → V) {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    {p : V → ℝ} {f : G.edgeSet → ℝ} (hf : incidenceMatrix G src tgt *ᵥ f = p) :
    IsMinOn (networkObjective K) {f' | incidenceMatrix G src tgt *ᵥ f' = p} f ↔
      ∀ ξ : G.edgeSet → ℝ, incidenceMatrix G src tgt *ᵥ ξ = 0 →
        ∑ e : G.edgeSet, networkGradient K f e * ξ e = 0 := by
  constructor
  · intro hmin ξ hξ
    let φ : ℝ → ℝ := fun t ↦ networkObjective K (f + t • ξ)
    have hfeas (t : ℝ) : incidenceMatrix G src tgt *ᵥ (f + t • ξ) = p := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hf, hξ, smul_zero, add_zero]
    have hloc : IsLocalMin φ 0 := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      have h0 : φ 0 = networkObjective K f := by dsimp only [φ]; rw [zero_smul, add_zero]
      rw [h0]
      exact hmin (hfeas t)
    have hderiv : HasDerivAt φ (∑ e : G.edgeSet, networkGradient K f e * ξ e) 0 := by
      have hsum : HasDerivAt (fun t : ℝ ↦ ∑ e : G.edgeSet, edgeObjective (K e) (f e + t * ξ e))
          (∑ e : G.edgeSet, networkGradient K f e * ξ e) (0 : ℝ) := by
        have hall : ∀ e ∈ (Finset.univ : Finset G.edgeSet),
            HasDerivAt (fun t : ℝ ↦ edgeObjective (K e) (f e + t * ξ e))
              (networkGradient K f e * ξ e) (0 : ℝ) := by
          intro e _
          have harg : HasDerivAt (fun t : ℝ ↦ f e + t * ξ e) (ξ e) (0 : ℝ) := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ξ e)).add_const (f e)
          have h1 := (hasDerivAt_edgeObjective (hK e) (f e + (0 : ℝ) * ξ e)).comp (0 : ℝ) harg
          have h2 : HasDerivAt (fun t : ℝ ↦ edgeObjective (K e) (f e + t * ξ e))
              (edgeGradient (K e) (f e + (0 : ℝ) * ξ e) * ξ e) (0 : ℝ) := h1
          exact h2.congr_deriv (by simp [networkGradient_def])
        have hs := HasDerivAt.sum hall
        have hfun_sum : (∑ i : G.edgeSet, fun t : ℝ ↦ edgeObjective (K i) (f i + t * ξ i)) =
            fun t : ℝ ↦ ∑ e : G.edgeSet, edgeObjective (K e) (f e + t * ξ e) := by
          ext t; simp [Finset.sum_apply]
        rwa [hfun_sum] at hs
      have hfun : (fun t : ℝ ↦ ∑ e : G.edgeSet, edgeObjective (K e) (f e + t * ξ e)) = φ := by
        ext t; simp [φ, networkObjective_def]
      rwa [hfun] at hsum
    exact IsLocalMin.hasDerivAt_eq_zero hloc hderiv
  · intro horth f' hf'
    have hker : incidenceMatrix G src tgt *ᵥ (f' - f) = 0 := by
      rw [Matrix.mulVec_sub, hf', hf, sub_self]
    have hsc := networkObjective_strong_convex_ineq hK f f'
    have horth' : ∑ e : G.edgeSet, networkGradient K f e * (f' e - f e) = 0 :=
      horth (f' - f) hker
    rw [horth', add_zero] at hsc
    have hnn : 0 ≤ (1 / 2) * kNormSq K (f' - f) := by
      linarith [kNormSq_nonneg hK (f' - f)]
    change networkObjective K f ≤ networkObjective K f'
    linarith

private lemma edgeObjective_ge_quad {Ke : ℝ} (hK : 0 < Ke) (x : ℝ) :
    Ke + (2 * Ke)⁻¹ * x ^ 2 ≤ edgeObjective Ke x := by
  have hsc := edgeObjective_strong_convex_ineq hK 0 x
  have h0 : edgeObjective Ke 0 = Ke := by
    rw [edgeObjective_def, reducedFlow_eq_self_of_abs_lt hK (by simpa [abs_zero] using hK),
      periodicBranchIndex_eq_zero_of_abs_lt hK (by simpa [abs_zero] using hK)]
    simp [Real.sqrt_sq (le_of_lt hK)]
  have hg0 : edgeGradient Ke 0 = 0 := by
    rw [edgeGradient_eq_of_abs_lt hK (by simpa [abs_zero] using hK)]
    simp
  rw [h0, hg0] at hsc
  simpa using hsc

private lemma continuous_networkObjective {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e) :
    Continuous (networkObjective K) := by
  classical
  change Continuous fun f : G.edgeSet → ℝ ↦ ∑ e : G.edgeSet, edgeObjective (K e) (f e)
  induction (Finset.univ : Finset G.edgeSet) using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_cont : Continuous fun f : G.edgeSet → ℝ ↦ edgeObjective (K a) (f a) :=
      continuous_iff_continuousAt.mpr fun f ↦
        ContinuousAt.comp (g := edgeObjective (K a))
          (hasDerivAt_edgeObjective (hK a) (f a)).continuousAt
          (continuous_apply a).continuousAt
    exact ha_cont.add ih

/-- Existence and uniqueness of the global minimizer $\boldsymbol{f}^*$ of the strictly convex
objective $\mathcal{F}$ on the affine subspace
$\{\boldsymbol{f}' \mid \boldsymbol{E}\boldsymbol{f}' = \boldsymbol{p}\}$
for any balanced nodal injection vector $\sum_{n \in \mathcal{V}} p_n = 0$. -/
theorem existsUnique_minimizer {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    {p : V → ℝ} (hp : ∑ n : V, p n = 0) :
    ∃! f_star : G.edgeSet → ℝ,
      incidenceMatrix G src tgt *ᵥ f_star = p ∧
        IsMinOn (networkObjective K) {f' | incidenceMatrix G src tgt *ᵥ f' = p} f_star := by
  classical
  let S : Set (G.edgeSet → ℝ) := {f' | incidenceMatrix G src tgt *ᵥ f' = p}
  let f₀ : G.edgeSet → ℝ := dcFlow G src tgt K p
  have hf₀ : f₀ ∈ S := incidenceMatrix_mulVec_dcFlow hG h_edge hK hp
  let M : ℝ := networkObjective K f₀
  have hM_nonneg : 0 ≤ M := by
    dsimp only [M]
    rw [networkObjective_def]
    refine Finset.sum_nonneg fun e _ ↦ ?_
    have hq := edgeObjective_ge_quad (hK e) (f₀ e)
    have hq2 : 0 ≤ (2 * K e)⁻¹ * (f₀ e) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (by linarith [hK e])) (sq_nonneg _)
    linarith [hK e]
  let R : ℝ := ∑ e : G.edgeSet, (2 * K e * M + 1)
  let B : Set (G.edgeSet → ℝ) := Set.pi Set.univ fun _ : G.edgeSet ↦ Set.Icc (-R) R
  have hmem_B {f' : G.edgeSet → ℝ} (hf'M : networkObjective K f' ≤ M) : f' ∈ B := by
    intro e _
    have hle_sum : edgeObjective (K e) (f' e) ≤ networkObjective K f' := by
      rw [networkObjective_def]
      refine Finset.single_le_sum (f := fun e' : G.edgeSet ↦ edgeObjective (K e') (f' e'))
        (fun e' _ ↦ ?_) (Finset.mem_univ e)
      have hq := edgeObjective_ge_quad (hK e') (f' e')
      have hq2 : 0 ≤ (2 * K e')⁻¹ * (f' e') ^ 2 :=
        mul_nonneg (inv_nonneg.mpr (by linarith [hK e'])) (sq_nonneg _)
      linarith [hK e']
    have hquad : (2 * K e)⁻¹ * (f' e) ^ 2 ≤ M := by
      linarith [edgeObjective_ge_quad (hK e) (f' e), hK e]
    have hsq : (f' e) ^ 2 ≤ 2 * K e * M := by
      have hpos : 0 < 2 * K e := by linarith [hK e]
      have hmul := mul_le_mul_of_nonneg_left hquad (le_of_lt hpos)
      have hcancel : (2 * K e) * ((2 * K e)⁻¹ * (f' e) ^ 2) = (f' e) ^ 2 := by
        calc
          (2 * K e) * ((2 * K e)⁻¹ * (f' e) ^ 2)
            = ((2 * K e) * (2 * K e)⁻¹) * (f' e) ^ 2 := by ring
          _ = 1 * (f' e) ^ 2 := by rw [mul_inv_cancel₀ (ne_of_gt hpos)]
          _ = (f' e) ^ 2 := one_mul _
      linarith
    have habs_sq : |f' e| ≤ (f' e) ^ 2 + 1 := by
      have h1 : 0 ≤ (|f' e| - 1) ^ 2 := sq_nonneg _
      have h2 : |f' e| ^ 2 = (f' e) ^ 2 := sq_abs _
      nlinarith
    have hle_R : 2 * K e * M + 1 ≤ R := by
      dsimp only [R]
      refine Finset.single_le_sum (f := fun e' : G.edgeSet ↦ 2 * K e' * M + 1)
        (fun e' _ ↦ ?_) (Finset.mem_univ e)
      have hprod : 0 ≤ 2 * K e' * M :=
        mul_nonneg (mul_nonneg zero_le_two (le_of_lt (hK e'))) hM_nonneg
      linarith
    rw [Set.mem_Icc, ← abs_le]
    linarith
  have hS_closed : IsClosed S :=
    isClosed_eq (Matrix.mulVecLin (incidenceMatrix G src tgt)).continuous_of_finiteDimensional
      continuous_const
  have hB_compact : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hSB_compact : IsCompact (S ∩ B) := hB_compact.inter_left hS_closed
  have hSB_ne : (S ∩ B).Nonempty := ⟨f₀, hf₀, hmem_B le_rfl⟩
  obtain ⟨f_star, hf_star_mem, hf_star_min⟩ :=
    hSB_compact.exists_isMinOn hSB_ne (continuous_networkObjective hK).continuousOn
  have hmin_S : IsMinOn (networkObjective K) S f_star := by
    intro f' hf'S
    rcases le_total (networkObjective K f_star) (networkObjective K f') with hle | hlt
    · exact hle
    · have hf'M : networkObjective K f' ≤ M :=
        hlt.trans (hf_star_min ⟨hf₀, hmem_B le_rfl⟩)
      exact hf_star_min ⟨hf'S, hmem_B hf'M⟩
  refine ⟨f_star, ⟨hf_star_mem.1, hmin_S⟩, ?_⟩
  rintro f₁ ⟨hf₁S, hf₁_min⟩
  have horth := (isMinOn_feasible_iff_grad_orth_ker src tgt hK hf₁S).mp hf₁_min
  have hker : incidenceMatrix G src tgt *ᵥ (f_star - f₁) = 0 := by
    rw [Matrix.mulVec_sub, hf_star_mem.1, hf₁S, sub_self]
  have hsc := networkObjective_strong_convex_ineq hK f₁ f_star
  have horth' : ∑ e : G.edgeSet, networkGradient K f₁ e * (f_star e - f₁ e) = 0 :=
    horth (f_star - f₁) hker
  rw [horth', add_zero] at hsc
  have hle_val : networkObjective K f_star ≤ networkObjective K f₁ := hmin_S hf₁S
  have hkn_le : kNormSq K (f_star - f₁) ≤ 0 := by linarith
  have hkn0 : kNormSq K (f_star - f₁) = 0 := le_antisymm hkn_le (kNormSq_nonneg hK _)
  have hsub0 : f_star - f₁ = 0 := (kNormSq_eq_zero_iff hK _).mp hkn0
  exact (sub_eq_zero.mp hsub0).symm

private lemma abs_sin_le_sin {x γ : ℝ} (hγ : γ ≤ Real.pi / 2)
    (hx : |x| ≤ γ) :
    |Real.sin x| ≤ Real.sin γ := by
  have hx' := abs_le.mp hx
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · rw [← Real.sin_neg]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) hx'.1
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hγ hx'.2

private lemma abs_arcsin_le {y γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ Real.pi / 2)
    (hy : |y| ≤ Real.sin γ) :
    |Real.arcsin y| ≤ γ := by
  have hy' := abs_le.mp hy
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : Real.arcsin (-Real.sin γ) ≤ Real.arcsin y := Real.arcsin_le_arcsin hy'.1
    rw [Real.arcsin_neg, Real.arcsin_sin (by linarith [Real.pi_pos]) hγ] at h1
    exact h1
  · have h2 : Real.arcsin y ≤ Real.arcsin (Real.sin γ) := Real.arcsin_le_arcsin hy'.2
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) hγ] at h2

/-- **Theorem 1** (`thm:realpower1`, principal-branch trajectory form): for $0 \le \gamma < \pi/2$
and any phase vector $\boldsymbol{\theta}$ in the principal domain
$|\theta_{\mathrm{src}(e)} - \theta_{\mathrm{tgt}(e)}| \le \pi/2$, $\boldsymbol{\theta}$ solves
Eq. (1) with zero winding vector ($\boldsymbol{z} = \boldsymbol{0}$) and
$|\theta_{\mathrm{src}(e)} - \theta_{\mathrm{tgt}(e)}| \le \gamma$ on every edge $e \in \mathcal{E}$
if and only if the associated flow
$f_e = K_e \sin(\theta_{\mathrm{src}(e)} - \theta_{\mathrm{tgt}(e)})$ is the unique minimizer of
Eq. (11) on $\{\boldsymbol{f}' \mid \boldsymbol{E}\boldsymbol{f}' = \boldsymbol{p}\}$ and
satisfies $|f_e| \le K_e \sin\gamma$ for all $e \in \mathcal{E}$. -/
theorem phaseCohesive_iff_minimizer_bounded {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {src tgt : G.edgeSet → V}
    (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    (p : V → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < Real.pi / 2)
    {θ : V → ℝ} (hθ_prin : ∀ e : G.edgeSet, |θ (src e) - θ (tgt e)| ≤ Real.pi / 2) :
    let f : G.edgeSet → ℝ := fun e ↦ K e * Real.sin (θ (src e) - θ (tgt e))
    (incidenceMatrix G src tgt *ᵥ f = p ∧
      IsZeroWinding G hG h_edge K f ∧
      ∀ e : G.edgeSet, |θ (src e) - θ (tgt e)| ≤ γ) ↔
    (incidenceMatrix G src tgt *ᵥ f = p ∧
      IsMinOn (networkObjective K) {f' | incidenceMatrix G src tgt *ᵥ f' = p} f ∧
      (∀ f' : G.edgeSet → ℝ, incidenceMatrix G src tgt *ᵥ f' = p →
        IsMinOn (networkObjective K) {f'' | incidenceMatrix G src tgt *ᵥ f'' = p} f' →
        f' = f) ∧
      ∀ e : G.edgeSet, |f e| ≤ K e * Real.sin γ) := by
  intro f
  have hsin_lt_one : Real.sin γ < 1 := by
    calc
      Real.sin γ < Real.sin (Real.pi / 2) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hγ
      _ = 1 := Real.sin_pi_div_two
  have h_arcsin_eq : ∀ e : G.edgeSet,
      Real.arcsin ((K e)⁻¹ * f e) = θ (src e) - θ (tgt e) := by
    intro e
    dsimp only [f]
    have hmul : (K e)⁻¹ * (K e * Real.sin (θ (src e) - θ (tgt e))) =
        Real.sin (θ (src e) - θ (tgt e)) :=
      inv_mul_cancel_left₀ (ne_of_gt (hK e)) _
    rw [hmul]
    exact Real.arcsin_sin (by linarith [(abs_le.mp (hθ_prin e)).1])
      (by linarith [(abs_le.mp (hθ_prin e)).2])
  have hzw : IsZeroWinding G hG h_edge K f :=
    (isZeroWinding_iff_exists_phases G hG h_edge K f).mpr ⟨θ, h_arcsin_eq⟩
  constructor
  · rintro ⟨hf_eq, _, hθ_bound⟩
    have hf_bound : ∀ e : G.edgeSet, |f e| ≤ K e * Real.sin γ := by
      intro e
      dsimp only [f]
      rw [abs_mul, abs_of_pos (hK e)]
      exact mul_le_mul_of_nonneg_left
        (abs_sin_le_sin (le_of_lt hγ) (hθ_bound e)) (le_of_lt (hK e))
    have hgrad_eq : ∀ e : G.edgeSet, networkGradient K f e = θ (src e) - θ (tgt e) := by
      intro e
      have hf_lt : |f e| < K e := by
        calc
          |f e| ≤ K e * Real.sin γ := hf_bound e
          _ < K e * 1 := mul_lt_mul_of_pos_left hsin_lt_one (hK e)
          _ = K e := mul_one _
      rw [networkGradient_def, edgeGradient_eq_of_abs_lt (hK e) hf_lt, div_eq_inv_mul]
      exact h_arcsin_eq e
    have hmin : IsMinOn (networkObjective K) {f' | incidenceMatrix G src tgt *ᵥ f' = p} f := by
      rw [isMinOn_feasible_iff_grad_orth_ker src tgt hK hf_eq]
      intro ξ hξ
      have hdot : ∑ e : G.edgeSet, networkGradient K f e * ξ e =
          θ ⬝ᵥ (incidenceMatrix G src tgt *ᵥ ξ) := by
        simp only [dotProduct, Matrix.mulVec]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have htr := incidenceMatrix_transpose_mulVec_apply h_edge θ e
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at htr
        rw [hgrad_eq e, ← htr, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      rw [hdot, hξ, dotProduct_zero]
    refine ⟨hf_eq, hmin, ?_, hf_bound⟩
    intro f' hf' hmin'
    have horth := (isMinOn_feasible_iff_grad_orth_ker src tgt hK hf').mp hmin'
    have hker : incidenceMatrix G src tgt *ᵥ (f - f') = 0 := by
      rw [Matrix.mulVec_sub, hf_eq, hf', sub_self]
    have hsc := networkObjective_strong_convex_ineq hK f' f
    have horth' : ∑ e : G.edgeSet, networkGradient K f' e * (f e - f' e) = 0 :=
      horth (f - f') hker
    rw [horth', add_zero] at hsc
    have hle_val : networkObjective K f ≤ networkObjective K f' := hmin hf'
    have hkn_le : kNormSq K (f - f') ≤ 0 := by linarith
    have hkn0 : kNormSq K (f - f') = 0 := le_antisymm hkn_le (kNormSq_nonneg hK _)
    exact (sub_eq_zero.mp ((kNormSq_eq_zero_iff hK _).mp hkn0)).symm
  · rintro ⟨hf_eq, _, _, hf_bound⟩
    refine ⟨hf_eq, hzw, fun e ↦ ?_⟩
    have habs_div : |(K e)⁻¹ * f e| ≤ Real.sin γ := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr (hK e))]
      have hmul := mul_le_mul_of_nonneg_left (hf_bound e) (le_of_lt (inv_pos.mpr (hK e)))
      have hcancel : (K e)⁻¹ * (K e * Real.sin γ) = Real.sin γ :=
        inv_mul_cancel_left₀ (ne_of_gt (hK e)) _
      linarith
    rw [← h_arcsin_eq e]
    exact abs_arcsin_le hγ0 (le_of_lt hγ) habs_div

/-- **Theorem 1** (`thm:realpower1`, existence equivalence): for $0 \le \gamma < \pi/2$, there
exists a zero-winding phase-cohesive equilibrium $\boldsymbol{\theta}$ satisfying
$|\theta_{\mathrm{src}(e)} - \theta_{\mathrm{tgt}(e)}| \le \gamma$ on all edges if and only if
there exists a feasible minimizer $\boldsymbol{f}^*$ of $\mathcal{F}$ satisfying
$|f^*_e| \le K_e \sin\gamma$ for all $e \in \mathcal{E}$. -/
theorem exists_phaseCohesiveSolution_iff_exists_bounded_minimizer
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {src tgt : G.edgeSet → V} (h_edge : ∀ e : G.edgeSet, s(src e, tgt e) = e.1)
    {K : G.edgeSet → ℝ} (hK : ∀ e : G.edgeSet, 0 < K e)
    (p : V → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ < Real.pi / 2) :
    (∃ θ : V → ℝ,
      let f : G.edgeSet → ℝ := fun e ↦ K e * Real.sin (θ (src e) - θ (tgt e))
      incidenceMatrix G src tgt *ᵥ f = p ∧
        IsZeroWinding G hG h_edge K f ∧
        ∀ e : G.edgeSet, |θ (src e) - θ (tgt e)| ≤ γ) ↔
    (∃ f_star : G.edgeSet → ℝ,
      incidenceMatrix G src tgt *ᵥ f_star = p ∧
        IsMinOn (networkObjective K) {f' | incidenceMatrix G src tgt *ᵥ f' = p} f_star ∧
        ∀ e : G.edgeSet, |f_star e| ≤ K e * Real.sin γ) := by
  have hsin_lt_one : Real.sin γ < 1 := by
    calc
      Real.sin γ < Real.sin (Real.pi / 2) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hγ
      _ = 1 := Real.sin_pi_div_two
  constructor
  · rintro ⟨θ, hf_eq, hzw, hθ_bound⟩
    have hθ_prin : ∀ e : G.edgeSet, |θ (src e) - θ (tgt e)| ≤ Real.pi / 2 :=
      fun e ↦ (hθ_bound e).trans (le_of_lt hγ)
    obtain ⟨hf_eq', hmin, _, hf_bound⟩ :=
      (phaseCohesive_iff_minimizer_bounded hG h_edge hK p hγ0 hγ hθ_prin).mp ⟨hf_eq, hzw, hθ_bound⟩
    exact ⟨_, hf_eq', hmin, hf_bound⟩
  · rintro ⟨f_star, hf_eq, hmin, hf_bound⟩
    have hf_lt : ∀ e : G.edgeSet, |f_star e| < K e := by
      intro e
      calc
        |f_star e| ≤ K e * Real.sin γ := hf_bound e
        _ < K e * 1 := mul_lt_mul_of_pos_left hsin_lt_one (hK e)
        _ = K e := mul_one _
    have hgrad_eq : ∀ e : G.edgeSet,
        networkGradient K f_star e = Real.arcsin ((K e)⁻¹ * f_star e) := by
      intro e
      rw [networkGradient_def, edgeGradient_eq_of_abs_lt (hK e) (hf_lt e), div_eq_inv_mul]
    have horth := (isMinOn_feasible_iff_grad_orth_ker src tgt hK hf_eq).mp hmin
    have hzw : IsZeroWinding G hG h_edge K f_star := by
      rw [isZeroWinding_def]
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
      have hcol_ker : incidenceMatrix G src tgt *ᵥ
          (fun e ↦ cycleBasisMatrix G hG h_edge e i) = 0 := by
        ext n
        have h := congrFun (congrFun (incidenceMatrix_mul_cycleBasisMatrix G hG h_edge) n) i
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
      have h0 := horth (fun e ↦ cycleBasisMatrix G hG h_edge e i) hcol_ker
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hgrad_eq e, mul_comm]
    rcases (isZeroWinding_iff_exists_phases G hG h_edge K f_star).mp hzw with ⟨θ, hθ⟩
    have hθ_bound : ∀ e : G.edgeSet, |θ (src e) - θ (tgt e)| ≤ γ := by
      intro e
      have habs_div : |(K e)⁻¹ * f_star e| ≤ Real.sin γ := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr (hK e))]
        have hmul := mul_le_mul_of_nonneg_left (hf_bound e) (le_of_lt (inv_pos.mpr (hK e)))
        have hcancel : (K e)⁻¹ * (K e * Real.sin γ) = Real.sin γ :=
          inv_mul_cancel_left₀ (ne_of_gt (hK e)) _
        linarith
      rw [← hθ e]
      exact abs_arcsin_le hγ0 (le_of_lt hγ) habs_div
    have hf_match : (fun e : G.edgeSet ↦ K e * Real.sin (θ (src e) - θ (tgt e))) = f_star := by
      ext e
      rw [← hθ e]
      have habs_le_one : |(K e)⁻¹ * f_star e| ≤ 1 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr (hK e))]
        have hmul := mul_le_mul_of_nonneg_left (le_of_lt (hf_lt e))
          (le_of_lt (inv_pos.mpr (hK e)))
        have hcancel : (K e)⁻¹ * K e = 1 := inv_mul_cancel₀ (ne_of_gt (hK e))
        linarith
      rw [Real.sin_arcsin (by linarith [(abs_le.mp habs_le_one).1])
        (by linarith [(abs_le.mp habs_le_one).2])]
      exact mul_inv_cancel_left₀ (ne_of_gt (hK e)) _
    refine ⟨θ, ?_⟩
    dsimp only
    rw [hf_match]
    exact ⟨hf_eq, hzw, hθ_bound⟩

end NetworkOptimization

end Papers.arxiv_2610_24595
