module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, "A New Fractional Step
   Structure Preserving Method for The Landau-Lifshitz-Gilbert Equation", arXiv:2603.17477 (v1),
   https://arxiv.org/abs/2603.17477. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17477.CayleyAndSpectral
public import Papers.arxiv_2603_17477.EllipticResolvent

import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Crank–Nicolson Schemes for the Undamped LLG Equation

Formalization of the midpoint and trapezoidal Crank–Nicolson schemes for the 1D periodic undamped
Landau–Lifshitz–Gilbert (LLG) equation (`arXiv:2603.17477v1`), proved under standard Lean axioms:

1. **Midpoint Crank–Nicolson conservation**: `periodicMagLap1D`, `IsMidpointCNStep1D`,
   `discreteDirichletEnergy1D`, pointwise norm conservation, orthogonality with
   `Δ_h (m^{n+1} + m^n)`, summation by parts, and conservation of discrete Dirichlet energy.
2. **Trapezoidal Crank–Nicolson, diagonal cancellation & Cramer solve**: `IsTrapezoidalCNStep1D`,
   `tildeScalarLap1D`, `tildeMagLap1D`, coordinate and vector diagonal-cancellation identities,
   equivalence with `step3CoeffMatrix` and `cramerSolve`, and spectral/norm bounds.
3. **Midpoint Crank–Nicolson `O(dt^2 + h^2)` local truncation error**: quantitative bounds
   `norm_midpointCNLocalTruncation1D_le` and `abs_midpointCNLocalTruncation1D_apply_le`.
4. **Trapezoidal Crank–Nicolson error equation, erratum counterexample & CFL stability**:
   `trapezoidalCN_error_eq`, the 4-periodic counterexample
   `not_uniform_trapezoidalCN_oneStep_l2_bound`, `discrete_gronwall_sq`/`discrete_gronwall_sqrt`,
   inverse/Sobolev inequalities, and the repaired CFL one-step `L^2_h` bound
   `trapezoidalCN_oneStep_l2_bound_of_cfl`.

## Main declarations

* `Papers.arxiv_2603_17477.periodicMagLap1D`, `IsMidpointCNStep1D`,
  `discreteDirichletEnergy1D`, `norm_eq_of_isMidpointCNStep1D`,
  `inner_sub_periodicMagLap1D_add_eq_zero`, `sum_inner_sub_periodicMagLap1D_add`,
  `discreteDirichletEnergy1D_conserved_of_isMidpointCNStep1D`,
  `sum_two_inner_neighbor_conserved_of_isMidpointCNStep1D`.
* `Papers.arxiv_2603_17477.IsTrapezoidalCNStep1D`, `tildeScalarLap1D`, `tildeMagLap1D`,
  `cancel_cross_periodicMagLap1D`, `cancel_coord_first`, `cancel_coord_second`,
  `cancel_coord_third`, `isTrapezoidalCNStep1D_iff_step3CoeffMatrix`,
  `isTrapezoidalCNStep1D_iff_cramerSolve`.
* `Papers.arxiv_2603_17477.midpointCNLocalTruncation1D`, `norm_midpointCNLocalTruncation1D_le`,
  `abs_midpointCNLocalTruncation1D_apply_le`,
  `exists_midpointCNLocalTruncation1D_order_two_bound`.
* `Papers.arxiv_2603_17477.trapezoidalCNResidual1D`, `trapezoidalCN_error_eq`,
  `not_uniform_trapezoidalCN_oneStep_l2_bound`, `discrete_gronwall_sq`, `discrete_gronwall_sqrt`,
  `discrete_sobolev_linf_sq_le`, `trapezoidalCN_oneStep_l2_bound_of_cfl`.

## Source correspondence

* `draft1_simulation_v1.tex` (`arXiv:2603.17477v1`), Section 3,
  Remark 2 (lines 599–809): midpoint CN conservation,
  trapezoidal CN diagonal cancellation and Cramer solve (`\label{eq-8-tr}`,
  `\label{eq:cancel1}`–`\label{eq:cancel3}`), midpoint truncation error, and
  trapezoidal error analysis.

## Formalization Notes

* `arXiv:2603.17477v1`, Section 3, Remark 2 (line 793) claims a uniform one-step discrete-`L^2`
  bound `‖e^{n+1}‖_{L^2}^2 ≤ ‖e^n‖_{L^2}^2 + C Δt (‖τ^n‖_{L^2}^2 + ‖e^n‖_{L^2}^2)` with `C`
  independent of `Δt` and `h`. `not_uniform_trapezoidalCN_oneStep_l2_bound` refutes this on
  `ZMod (4 * M)` (`M ≥ 1`) with `h = 1 / (4 * M)`, `Δt = 2 h^2`, stationary `m_ex ≡ (0, 0, 1)`,
  and 4-periodic `m^0` giving `‖e^0‖_{L^2}^2 = 1` and `‖e^1‖_{L^2}^2 = 67 / 49 > 1`. Also
  `\label{eq-8-tr}` (line 630) omits a minus sign relative to `\label{eq-11}` (line 634), and
  line 789 writes `+ τ^n` after defining `+ τ^n` on the right-hand side of line 784.
-/

@[expose] public section

namespace Papers.arxiv_2603_17477

open scoped BigOperators InnerProductSpace Matrix

private lemma magVec_ext {u v : MagVec} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by ext i; fin_cases i <;> assumption

private lemma abs_magVec_apply_le (v : MagVec) (c : Fin 3) : |v c| ≤ ‖v‖ := by
  have hsq : v c ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_magVec]; fin_cases c <;> dsimp <;>
      linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg v))

private lemma norm_magVec_le_sqrt_three_mul {v : MagVec} {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ c : Fin 3, |v c| ≤ r) : ‖v‖ ≤ Real.sqrt 3 * r := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt 3 * r) ^ 2 := by
    rw [norm_sq_magVec, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith [sq_le_sq' (abs_le.mp (hv 0)).1 (abs_le.mp (hv 0)).2,
      sq_le_sq' (abs_le.mp (hv 1)).1 (abs_le.mp (hv 1)).2,
      sq_le_sq' (abs_le.mp (hv 2)).1 (abs_le.mp (hv 2)).2]
  exact (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp hsq

/-! ### Part 1: Midpoint Crank–Nicolson Norm & Discrete Dirichlet Energy Conservation -/

/-- 1D periodic vector finite-difference Laplacian via `periodicFDLaplacian1D N h`. -/
noncomputable def periodicMagLap1D (N : ℕ) [NeZero N] (h : ℝ)
    (m : ZMod N → MagVec) (i : ZMod N) : MagVec :=
  magVecOf ((periodicFDLaplacian1D N h *ᵥ fun j ↦ m j 0) i)
    ((periodicFDLaplacian1D N h *ᵥ fun j ↦ m j 1) i)
    ((periodicFDLaplacian1D N h *ᵥ fun j ↦ m j 2) i)

/-- Definitional unfolding of `periodicMagLap1D`. -/
theorem periodicMagLap1D_def (N : ℕ) [NeZero N] (h : ℝ) (m : ZMod N → MagVec) (i : ZMod N) :
    periodicMagLap1D N h m i = magVecOf ((periodicFDLaplacian1D N h *ᵥ fun j ↦ m j 0) i)
      ((periodicFDLaplacian1D N h *ᵥ fun j ↦ m j 1) i)
      ((periodicFDLaplacian1D N h *ᵥ fun j ↦ m j 2) i) := rfl

/-- Componentwise evaluation of `periodicMagLap1D`. -/
@[simp, grind =]
theorem periodicMagLap1D_apply (N : ℕ) [NeZero N] (h : ℝ) (m : ZMod N → MagVec)
    (i : ZMod N) (c : Fin 3) :
    periodicMagLap1D N h m i c = (periodicFDLaplacian1D N h *ᵥ fun j ↦ m j c) i := by
  fin_cases c <;> rfl

/-- Three-point centered periodic finite-difference stencil formula for `periodicMagLap1D`. -/
theorem periodicMagLap1D_eq_stencil (N : ℕ) [NeZero N] (h : ℝ) (m : ZMod N → MagVec)
    (i : ZMod N) :
    periodicMagLap1D N h m i = (1 / h ^ 2) • (m (i + 1) - (2 : ℝ) • m i + m (i - 1)) := by
  apply magVec_ext <;> simp only [periodicMagLap1D_apply, periodicFDLaplacian1D_mulVec,
    PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul] <;> ring

/-- Zero-preservation of `periodicMagLap1D`. -/
@[simp] theorem periodicMagLap1D_zero (N : ℕ) [NeZero N] (h : ℝ) (i : ZMod N) :
    periodicMagLap1D N h 0 i = 0 := by rw [periodicMagLap1D_eq_stencil]; simp

/-- Additivity of `periodicMagLap1D`. -/
theorem periodicMagLap1D_add (N : ℕ) [NeZero N] (h : ℝ) (u v : ZMod N → MagVec) (i : ZMod N) :
    periodicMagLap1D N h (u + v) i = periodicMagLap1D N h u i + periodicMagLap1D N h v i := by
  simp only [periodicMagLap1D_eq_stencil]; apply magVec_ext <;> simp <;> ring

/-- Subtraction distributivity of `periodicMagLap1D`. -/
theorem periodicMagLap1D_sub (N : ℕ) [NeZero N] (h : ℝ) (u v : ZMod N → MagVec) (i : ZMod N) :
    periodicMagLap1D N h (u - v) i = periodicMagLap1D N h u i - periodicMagLap1D N h v i := by
  simp only [periodicMagLap1D_eq_stencil]; apply magVec_ext <;> simp <;> ring

/-- Negation preservation of `periodicMagLap1D`. -/
theorem periodicMagLap1D_neg (N : ℕ) [NeZero N] (h : ℝ) (u : ZMod N → MagVec) (i : ZMod N) :
    periodicMagLap1D N h (-u) i = -periodicMagLap1D N h u i := by
  simp only [periodicMagLap1D_eq_stencil]; apply magVec_ext <;> simp <;> ring

/-- Scalar homogeneity of `periodicMagLap1D`. -/
theorem periodicMagLap1D_smul (N : ℕ) [NeZero N] (h c : ℝ) (u : ZMod N → MagVec) (i : ZMod N) :
    periodicMagLap1D N h (c • u) i = c • periodicMagLap1D N h u i := by
  simp only [periodicMagLap1D_eq_stencil]; apply magVec_ext <;> simp <;> ring

/-- Spatially constant magnetization fields lie in the kernel of `periodicMagLap1D`. -/
@[simp] theorem periodicMagLap1D_const (N : ℕ) [NeZero N] (h : ℝ) (v : MagVec) (i : ZMod N) :
    periodicMagLap1D N h (fun _ ↦ v) i = 0 := by
  rw [periodicMagLap1D_eq_stencil]; apply magVec_ext <;> simp <;> ring

/-- Midpoint Crank–Nicolson step for the 1D periodic undamped LLG equation. -/
def IsMidpointCNStep1D (N : ℕ) [NeZero N] (h dt : ℝ) (mCurr mNext : ZMod N → MagVec) : Prop :=
  ∀ i : ZMod N, mNext i - mCurr i = -dt • magCross ((1 / 2 : ℝ) • (mNext i + mCurr i))
    (periodicMagLap1D N h (fun j ↦ (1 / 2 : ℝ) • (mNext j + mCurr j)) i)

/-- Definitional unfolding of `IsMidpointCNStep1D`. -/
theorem isMidpointCNStep1D_def (N : ℕ) [NeZero N] (h dt : ℝ) (mCurr mNext : ZMod N → MagVec) :
    IsMidpointCNStep1D N h dt mCurr mNext ↔ ∀ i : ZMod N, mNext i - mCurr i =
      -dt • magCross ((1 / 2 : ℝ) • (mNext i + mCurr i))
        (periodicMagLap1D N h (fun j ↦ (1 / 2 : ℝ) • (mNext j + mCurr j)) i) := Iff.rfl

/-- Divided-difference form of `IsMidpointCNStep1D` when `dt ≠ 0`. -/
theorem isMidpointCNStep1D_iff_div (N : ℕ) [NeZero N] (h : ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    (mCurr mNext : ZMod N → MagVec) :
    IsMidpointCNStep1D N h dt mCurr mNext ↔ ∀ i : ZMod N, (1 / dt) • (mNext i - mCurr i) =
      -magCross ((1 / 2 : ℝ) • (mNext i + mCurr i))
        (periodicMagLap1D N h (fun j ↦ (1 / 2 : ℝ) • (mNext j + mCurr j)) i) :=
  forall_congr' fun i ↦ isCNPrecessionStep_iff_div hdt (mCurr i) (mNext i)

/-- Discrete one-dimensional periodic Dirichlet energy `(1 / h) * ∑ i, ‖m (i + 1) - m i‖ ^ 2`. -/
noncomputable def discreteDirichletEnergy1D (N : ℕ) [NeZero N] (h : ℝ)
    (m : ZMod N → MagVec) : ℝ :=
  (1 / h) * ∑ i : ZMod N, ‖m (i + 1) - m i‖ ^ 2

/-- Definitional unfolding of `discreteDirichletEnergy1D`. -/
theorem discreteDirichletEnergy1D_def (N : ℕ) [NeZero N] (h : ℝ) (m : ZMod N → MagVec) :
    discreteDirichletEnergy1D N h m = (1 / h) * ∑ i : ZMod N, ‖m (i + 1) - m i‖ ^ 2 := rfl

/-- Nonnegativity of `discreteDirichletEnergy1D` whenever `0 ≤ h`. -/
theorem discreteDirichletEnergy1D_nonneg (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 ≤ h)
    (m : ZMod N → MagVec) : 0 ≤ discreteDirichletEnergy1D N h m :=
  mul_nonneg (one_div_nonneg.mpr hh) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact pointwise squared-norm conservation across a midpoint Crank–Nicolson step. -/
theorem norm_sq_eq_of_isMidpointCNStep1D {N : ℕ} [NeZero N] {h dt : ℝ}
    {mCurr mNext : ZMod N → MagVec} (hstep : IsMidpointCNStep1D N h dt mCurr mNext) :
    ∀ i : ZMod N, ‖mNext i‖ ^ 2 = ‖mCurr i‖ ^ 2 := fun i ↦
  norm_sq_eq_of_isCNPrecessionStep (hstep i)

/-- Exact pointwise Euclidean norm conservation across a midpoint Crank–Nicolson step. -/
theorem norm_eq_of_isMidpointCNStep1D {N : ℕ} [NeZero N] {h dt : ℝ}
    {mCurr mNext : ZMod N → MagVec} (hstep : IsMidpointCNStep1D N h dt mCurr mNext) :
    ∀ i : ZMod N, ‖mNext i‖ = ‖mCurr i‖ := fun i ↦ norm_eq_of_isCNPrecessionStep (hstep i)

/-- Pointwise orthogonality between `mNext i - mCurr i` and `Δ_h (mNext + mCurr) i`. -/
theorem inner_sub_periodicMagLap1D_add_eq_zero {N : ℕ} [NeZero N] {h dt : ℝ}
    {mCurr mNext : ZMod N → MagVec} (hstep : IsMidpointCNStep1D N h dt mCurr mNext) :
    ∀ i : ZMod N,
      ⟪mNext i - mCurr i, periodicMagLap1D N h (fun j ↦ mNext j + mCurr j) i⟫_ℝ = 0 := fun i ↦ by
  have hlin : periodicMagLap1D N h (fun j ↦ (1 / 2 : ℝ) • (mNext j + mCurr j)) i =
      (1 / 2 : ℝ) • periodicMagLap1D N h (fun j ↦ mNext j + mCurr j) i :=
    periodicMagLap1D_smul N h (1 / 2 : ℝ) (fun j ↦ mNext j + mCurr j) i
  rw [hstep i, hlin, magCross_smul_right, smul_smul, real_inner_smul_left,
    inner_magCross_self_right, mul_zero]

private lemma scalar_symm_diff_dotProduct_add {N : ℕ} [NeZero N] (h : ℝ) (a b : ZMod N → ℝ) :
    dotProduct (a - b) (periodicFDLaplacian1D N h *ᵥ (a + b)) =
      -(1 / h ^ 2) * ∑ i : ZMod N, ((a (i + 1) - a i) ^ 2 - (b (i + 1) - b i) ^ 2) := by
  let L := periodicFDLaplacian1D N h
  have hsymm : Lᵀ = L := (isNegSemidefLaplacian_periodicFDLaplacian1D N h).isSymm.eq
  have hcross : dotProduct a (L *ᵥ b) = dotProduct b (L *ᵥ a) := by
    conv_lhs => rw [Matrix.dotProduct_mulVec, ← hsymm, Matrix.vecMul_transpose, dotProduct_comm]
  have hquad : dotProduct (a - b) (L *ᵥ (a + b)) =
      dotProduct a (L *ᵥ a) - dotProduct b (L *ᵥ b) := by
    rw [Matrix.mulVec_add, sub_dotProduct, dotProduct_add, dotProduct_add, hcross]; ring
  rw [hquad, dotProduct_periodicFDLaplacian1D_mulVec, dotProduct_periodicFDLaplacian1D_mulVec,
    ← mul_sub, ← Finset.sum_sub_distrib]

/-- Periodic discrete summation by parts for `⟪u i - v i, periodicMagLap1D N h (u + v) i⟫_ℝ`. -/
theorem sum_inner_sub_periodicMagLap1D_add (N : ℕ) [NeZero N] (h : ℝ) (u v : ZMod N → MagVec) :
    ∑ i : ZMod N, ⟪u i - v i, periodicMagLap1D N h (fun j ↦ u j + v j) i⟫_ℝ =
      -(1 / h ^ 2) * ∑ i : ZMod N, (‖u (i + 1) - u i‖ ^ 2 - ‖v (i + 1) - v i‖ ^ 2) := by
  have hlhs : ∑ i : ZMod N, ⟪u i - v i, periodicMagLap1D N h (fun j ↦ u j + v j) i⟫_ℝ =
      ∑ c : Fin 3, dotProduct (fun j ↦ u j c - v j c)
        (periodicFDLaplacian1D N h *ᵥ fun j ↦ u j c + v j c) := by
    simp only [inner_magVec, PiLp.add_apply, PiLp.sub_apply, periodicMagLap1D_apply, dotProduct]
    rw [Fin.sum_univ_three]; simp only [Finset.sum_add_distrib]
  have hcomp : ∀ c : Fin 3, dotProduct (fun j ↦ u j c - v j c)
        (periodicFDLaplacian1D N h *ᵥ fun j ↦ u j c + v j c) =
      -(1 / h ^ 2) * ∑ i : ZMod N, ((u (i + 1) c - u i c) ^ 2 - (v (i + 1) c - v i c) ^ 2) :=
    fun c ↦ scalar_symm_diff_dotProduct_add h (fun j ↦ u j c) (fun j ↦ v j c)
  rw [hlhs]; simp_rw [hcomp]; rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [norm_sq_magVec, norm_sq_magVec, Fin.sum_univ_three]; simp only [PiLp.sub_apply]; ring

private lemma sum_diff_norm_sq_conserved_of_isMidpointCNStep1D {N : ℕ} [NeZero N] {h dt : ℝ}
    (hh : h ≠ 0) (hdt : dt ≠ 0) {mCurr mNext : ZMod N → MagVec}
    (hstep : IsMidpointCNStep1D N h dt mCurr mNext) :
    ∑ i : ZMod N, (‖mNext (i + 1) - mNext i‖ ^ 2 - ‖mCurr (i + 1) - mCurr i‖ ^ 2) = 0 := by
  have hdiv := (isMidpointCNStep1D_iff_div N h hdt mCurr mNext).mp hstep
  have hsum_zero : ∑ i : ZMod N, ⟪(1 / dt) • (mNext i - mCurr i),
      periodicMagLap1D N h (fun j ↦ mNext j + mCurr j) i⟫_ℝ = 0 := Finset.sum_eq_zero fun i _ ↦ by
    have hlin : periodicMagLap1D N h (fun j ↦ (1 / 2 : ℝ) • (mNext j + mCurr j)) i =
        (1 / 2 : ℝ) • periodicMagLap1D N h (fun j ↦ mNext j + mCurr j) i :=
      periodicMagLap1D_smul N h (1 / 2 : ℝ) (fun j ↦ mNext j + mCurr j) i
    rw [hdiv i, hlin, magCross_smul_right, inner_neg_left, real_inner_smul_left,
      inner_magCross_self_right, mul_zero, neg_zero]
  simp_rw [real_inner_smul_left, ← Finset.mul_sum] at hsum_zero
  have hsum := (mul_eq_zero.mp hsum_zero).resolve_left (one_div_ne_zero hdt)
  rw [sum_inner_sub_periodicMagLap1D_add] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left (neg_ne_zero.mpr (one_div_ne_zero (pow_ne_zero 2 hh)))

/-- Exact conservation of `discreteDirichletEnergy1D` across a midpoint Crank–Nicolson step. -/
theorem discreteDirichletEnergy1D_conserved_of_isMidpointCNStep1D {N : ℕ} [NeZero N] {h dt : ℝ}
    (hh : h ≠ 0) (hdt : dt ≠ 0) {mCurr mNext : ZMod N → MagVec}
    (hstep : IsMidpointCNStep1D N h dt mCurr mNext) :
    discreteDirichletEnergy1D N h mNext = discreteDirichletEnergy1D N h mCurr := by
  have hdiff := sum_diff_norm_sq_conserved_of_isMidpointCNStep1D hh hdt hstep
  rw [Finset.sum_sub_distrib, sub_eq_zero] at hdiff
  rw [discreteDirichletEnergy1D_def, discreteDirichletEnergy1D_def, hdiff]

/-- Exact conservation of the neighbor inner-product sum across a midpoint Crank–Nicolson step. -/
theorem sum_two_inner_neighbor_conserved_of_isMidpointCNStep1D {N : ℕ} [NeZero N] {h dt : ℝ}
    (hh : h ≠ 0) (hdt : dt ≠ 0) {mCurr mNext : ZMod N → MagVec}
    (hstep : IsMidpointCNStep1D N h dt mCurr mNext) :
    ∑ i : ZMod N, (2 * ⟪mNext i, mNext (i + 1)⟫_ℝ - 2 * ⟪mCurr i, mCurr (i + 1)⟫_ℝ) = 0 := by
  have hdiff := sum_diff_norm_sq_conserved_of_isMidpointCNStep1D hh hdt hstep
  have hnorm := norm_sq_eq_of_isMidpointCNStep1D hstep
  have hterm : ∀ i : ZMod N, ‖mNext (i + 1) - mNext i‖ ^ 2 - ‖mCurr (i + 1) - mCurr i‖ ^ 2 =
      -(2 * ⟪mNext i, mNext (i + 1)⟫_ℝ - 2 * ⟪mCurr i, mCurr (i + 1)⟫_ℝ) := fun i ↦ by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_comm (mNext (i + 1)) (mNext i),
      real_inner_comm (mCurr (i + 1)) (mCurr i), hnorm i, hnorm (i + 1)]; ring
  simp_rw [hterm, Finset.sum_neg_distrib, neg_eq_zero] at hdiff; exact hdiff

/-! ### Part 2: Trapezoidal Crank–Nicolson, Diagonal Cancellation & Cramer System -/

/-- Trapezoidal Crank–Nicolson step for the 1D periodic undamped LLG equation. -/
def IsTrapezoidalCNStep1D (N : ℕ) [NeZero N] (h dt : ℝ) (mCurr mNext : ZMod N → MagVec) : Prop :=
  ∀ i : ZMod N, mNext i + (dt / 2) • magCross (mNext i) (periodicMagLap1D N h mNext i) =
    mCurr i - (dt / 2) • magCross (mCurr i) (periodicMagLap1D N h mCurr i)

/-- Definitional unfolding of `IsTrapezoidalCNStep1D`. -/
theorem isTrapezoidalCNStep1D_def (N : ℕ) [NeZero N] (h dt : ℝ)
    (mCurr mNext : ZMod N → MagVec) :
    IsTrapezoidalCNStep1D N h dt mCurr mNext ↔ ∀ i : ZMod N,
      mNext i + (dt / 2) • magCross (mNext i) (periodicMagLap1D N h mNext i) =
        mCurr i - (dt / 2) • magCross (mCurr i) (periodicMagLap1D N h mCurr i) := Iff.rfl

/-- Divided-difference form of `IsTrapezoidalCNStep1D` when `dt ≠ 0`. -/
theorem isTrapezoidalCNStep1D_iff_div (N : ℕ) [NeZero N] (h : ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    (mCurr mNext : ZMod N → MagVec) :
    IsTrapezoidalCNStep1D N h dt mCurr mNext ↔ ∀ i : ZMod N, (1 / dt) • (mNext i - mCurr i) =
      -(1 / 2 : ℝ) • (magCross (mNext i) (periodicMagLap1D N h mNext i) +
        magCross (mCurr i) (periodicMagLap1D N h mCurr i)) := by
  refine forall_congr' fun i ↦ ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hsub : mNext i - mCurr i = -(dt / 2) • (magCross (mNext i) (periodicMagLap1D N h mNext i) +
        magCross (mCurr i) (periodicMagLap1D N h mCurr i)) := by
      ext c; have hc := congrArg (fun v : MagVec ↦ v c) heq
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hc ⊢; linarith
    rw [hsub, smul_smul, show (1 / dt) * -(dt / 2) = -(1 / 2 : ℝ) by field_simp [hdt], neg_smul]
  · have hmul := congrArg (fun v : MagVec ↦ dt • v) heq
    simp only [smul_smul, mul_one_div_cancel hdt, one_smul, smul_neg, neg_smul] at hmul
    ext c; have hc := congrArg (fun v : MagVec ↦ v c) hmul
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul] at hc ⊢; linarith

/-- Shifted periodic neighbor-sum scalar operator `(w (i - 1) + w (i + 1)) / h ^ 2`. -/
noncomputable def tildeScalarLap1D (N : ℕ) (h : ℝ) (w : ZMod N → ℝ)
    (i : ZMod N) : ℝ := (w (i - 1) + w (i + 1)) / h ^ 2

/-- Definitional unfolding of `tildeScalarLap1D`. -/
theorem tildeScalarLap1D_def (N : ℕ) (h : ℝ) (w : ZMod N → ℝ) (i : ZMod N) :
    tildeScalarLap1D N h w i = (w (i - 1) + w (i + 1)) / h ^ 2 := rfl

/-- Shifted periodic neighbor-sum vector operator `(1 / h ^ 2) • (m (i - 1) + m (i + 1))`. -/
noncomputable def tildeMagLap1D (N : ℕ) (h : ℝ) (m : ZMod N → MagVec)
    (i : ZMod N) : MagVec := (1 / h ^ 2) • (m (i - 1) + m (i + 1))

/-- Definitional unfolding of `tildeMagLap1D`. -/
theorem tildeMagLap1D_def (N : ℕ) (h : ℝ) (m : ZMod N → MagVec) (i : ZMod N) :
    tildeMagLap1D N h m i = (1 / h ^ 2) • (m (i - 1) + m (i + 1)) := rfl

/-- Componentwise evaluation of `tildeMagLap1D` agrees with `tildeScalarLap1D`. -/
@[simp, grind =] theorem tildeMagLap1D_apply (N : ℕ) (h : ℝ) (m : ZMod N → MagVec)
    (i : ZMod N) (c : Fin 3) :
    tildeMagLap1D N h m i c = tildeScalarLap1D N h (fun j ↦ m j c) i := by
  simp only [tildeMagLap1D_def, tildeScalarLap1D_def, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  ring

/-- Decomposition `periodicMagLap1D N h m i = tildeMagLap1D N h m i - (2 / h ^ 2) • m i`. -/
theorem periodicMagLap1D_eq_tildeMagLap1D_sub (N : ℕ) [NeZero N] (h : ℝ)
    (m : ZMod N → MagVec) (i : ZMod N) :
    periodicMagLap1D N h m i = tildeMagLap1D N h m i - (2 / h ^ 2) • m i := by
  rw [periodicMagLap1D_eq_stencil, tildeMagLap1D_def]; apply magVec_ext <;> simp <;> ring

/-- General scalar diagonal-cancellation identity for 1D periodic second differences. -/
theorem cancel_scalar_periodicFDLaplacian1D (N : ℕ) [NeZero N] (h : ℝ)
    (v w : ZMod N → ℝ) (i : ZMod N) :
    v i * (periodicFDLaplacian1D N h *ᵥ w) i - w i * (periodicFDLaplacian1D N h *ᵥ v) i =
      v i * tildeScalarLap1D N h w i - w i * tildeScalarLap1D N h v i := by
  rw [periodicFDLaplacian1D_mulVec, periodicFDLaplacian1D_mulVec, tildeScalarLap1D_def,
    tildeScalarLap1D_def]; ring

/-- First component diagonal-cancellation identity `v_i Δ_h w_i - w_i Δ_h v_i`. -/
theorem cancel_coord_first (N : ℕ) [NeZero N] (h : ℝ) (v w : ZMod N → ℝ) (i : ZMod N) :
    v i * (periodicFDLaplacian1D N h *ᵥ w) i - w i * (periodicFDLaplacian1D N h *ᵥ v) i =
      v i * tildeScalarLap1D N h w i - w i * tildeScalarLap1D N h v i :=
  cancel_scalar_periodicFDLaplacian1D N h v w i

/-- Second component diagonal-cancellation identity `w_i Δ_h u_i - u_i Δ_h w_i`. -/
theorem cancel_coord_second (N : ℕ) [NeZero N] (h : ℝ) (u w : ZMod N → ℝ) (i : ZMod N) :
    w i * (periodicFDLaplacian1D N h *ᵥ u) i - u i * (periodicFDLaplacian1D N h *ᵥ w) i =
      w i * tildeScalarLap1D N h u i - u i * tildeScalarLap1D N h w i :=
  cancel_scalar_periodicFDLaplacian1D N h w u i

/-- Third component diagonal-cancellation identity `u_i Δ_h v_i - v_i Δ_h u_i`. -/
theorem cancel_coord_third (N : ℕ) [NeZero N] (h : ℝ) (u v : ZMod N → ℝ) (i : ZMod N) :
    u i * (periodicFDLaplacian1D N h *ᵥ v) i - v i * (periodicFDLaplacian1D N h *ᵥ u) i =
      u i * tildeScalarLap1D N h v i - v i * tildeScalarLap1D N h u i :=
  cancel_scalar_periodicFDLaplacian1D N h u v i

/-- Vector cross-product diagonal-cancellation identity. -/
theorem cancel_cross_periodicMagLap1D (N : ℕ) [NeZero N] (h : ℝ)
    (m : ZMod N → MagVec) (i : ZMod N) :
    magCross (m i) (periodicMagLap1D N h m i) = magCross (m i) (tildeMagLap1D N h m i) := by
  rw [periodicMagLap1D_eq_tildeMagLap1D_sub, magCross_sub_right, magCross_smul_right,
    magCross_self, smul_zero, sub_zero]

/-- First coordinate of `magCross (m i) (periodicMagLap1D N h m i)` in cancelled form. -/
theorem magCross_periodicMagLap1D_apply_zero (N : ℕ) [NeZero N] (h : ℝ)
    (m : ZMod N → MagVec) (i : ZMod N) :
    magCross (m i) (periodicMagLap1D N h m i) 0 =
      m i 1 * tildeScalarLap1D N h (fun j ↦ m j 2) i -
        m i 2 * tildeScalarLap1D N h (fun j ↦ m j 1) i := by
  rw [cancel_cross_periodicMagLap1D, magCross_apply_zero, tildeMagLap1D_apply, tildeMagLap1D_apply]

/-- Second coordinate of `magCross (m i) (periodicMagLap1D N h m i)` in cancelled form. -/
theorem magCross_periodicMagLap1D_apply_one (N : ℕ) [NeZero N] (h : ℝ)
    (m : ZMod N → MagVec) (i : ZMod N) :
    magCross (m i) (periodicMagLap1D N h m i) 1 =
      m i 2 * tildeScalarLap1D N h (fun j ↦ m j 0) i -
        m i 0 * tildeScalarLap1D N h (fun j ↦ m j 2) i := by
  rw [cancel_cross_periodicMagLap1D, magCross_apply_one, tildeMagLap1D_apply, tildeMagLap1D_apply]

/-- Third coordinate of `magCross (m i) (periodicMagLap1D N h m i)` in cancelled form. -/
theorem magCross_periodicMagLap1D_apply_two (N : ℕ) [NeZero N] (h : ℝ)
    (m : ZMod N → MagVec) (i : ZMod N) :
    magCross (m i) (periodicMagLap1D N h m i) 2 =
      m i 0 * tildeScalarLap1D N h (fun j ↦ m j 1) i -
        m i 1 * tildeScalarLap1D N h (fun j ↦ m j 0) i := by
  rw [cancel_cross_periodicMagLap1D, magCross_apply_two, tildeMagLap1D_apply, tildeMagLap1D_apply]

/-- Equivalence between `IsTrapezoidalCNStep1D` and the nodewise `3 × 3` linear system. -/
theorem isTrapezoidalCNStep1D_iff_step3CoeffMatrix (N : ℕ) [NeZero N] (h dt : ℝ)
    (mCurr mNext : ZMod N → MagVec) :
    IsTrapezoidalCNStep1D N h dt mCurr mNext ↔
      ∀ i : ZMod N,
        step3CoeffMatrix
          ((dt / 2) * tildeScalarLap1D N h (fun j ↦ mNext j 0) i)
          ((dt / 2) * tildeScalarLap1D N h (fun j ↦ mNext j 1) i)
          ((dt / 2) * tildeScalarLap1D N h (fun j ↦ mNext j 2) i) *ᵥ WithLp.ofLp (mNext i) =
        WithLp.ofLp (mCurr i - (dt / 2) • magCross (mCurr i) (periodicMagLap1D N h mCurr i)) := by
  refine forall_congr' fun i ↦ ?_
  have hvec : magVecOf
      ((dt / 2) * tildeScalarLap1D N h (fun j ↦ mNext j 0) i)
      ((dt / 2) * tildeScalarLap1D N h (fun j ↦ mNext j 1) i)
      ((dt / 2) * tildeScalarLap1D N h (fun j ↦ mNext j 2) i) =
      (dt / 2) • tildeMagLap1D N h mNext i := by apply magVec_ext <;> simp
  have hmul : step3CoeffMatrix
      ((dt / 2) * tildeScalarLap1D N h (fun j ↦ mNext j 0) i)
      ((dt / 2) * tildeScalarLap1D N h (fun j ↦ mNext j 1) i)
      ((dt / 2) * tildeScalarLap1D N h (fun j ↦ mNext j 2) i) *ᵥ WithLp.ofLp (mNext i) =
      WithLp.ofLp (mNext i + (dt / 2) • magCross (mNext i) (periodicMagLap1D N h mNext i)) := by
    rw [← (WithLp.toLp_injective 2).eq_iff, WithLp.toLp_ofLp,
      step3CoeffMatrix_eq_one_add_crossSkewMatrix, Matrix.add_mulVec, Matrix.one_mulVec,
      WithLp.toLp_add, WithLp.toLp_ofLp, toLp_crossSkewMatrix_mulVec, hvec,
      magCross_smul_right, cancel_cross_periodicMagLap1D]
  rw [← (WithLp.ofLp_injective 2).eq_iff, hmul]

/-- Equivalence between `IsTrapezoidalCNStep1D` and the closed-form Cramer-rule equation. -/
theorem isTrapezoidalCNStep1D_iff_cramerSolve (N : ℕ) [NeZero N] (h dt : ℝ)
    (mCurr mNext : ZMod N → MagVec) :
    IsTrapezoidalCNStep1D N h dt mCurr mNext ↔
      ∀ i : ZMod N,
        WithLp.ofLp (mNext i) =
          cramerSolve
            ((dt / 2) * tildeScalarLap1D N h (fun j ↦ mNext j 0) i)
            ((dt / 2) * tildeScalarLap1D N h (fun j ↦ mNext j 1) i)
            ((dt / 2) * tildeScalarLap1D N h (fun j ↦ mNext j 2) i)
            (WithLp.ofLp
              (mCurr i - (dt / 2) • magCross (mCurr i) (periodicMagLap1D N h mCurr i))) := by
  rw [isTrapezoidalCNStep1D_iff_step3CoeffMatrix]
  exact forall_congr' fun i ↦ step3CoeffMatrix_mulVec_eq_iff _ _ _ _ _

/-- Spectral stability of the inverse nodewise trapezoidal coefficient matrix `(A_i)⁻¹`. -/
theorem trapezoidalCN_step3CoeffMatrix_inv_eigenvalue_norm_eq_and_le (N : ℕ)
    (h dt : ℝ) (mNext : ZMod N → MagVec) (i : ZMod N) {z : ℂ}
    (hz : ((step3CoeffMatrix
      ((dt / 2) * tildeScalarLap1D N h (fun j ↦ mNext j 0) i)
      ((dt / 2) * tildeScalarLap1D N h (fun j ↦ mNext j 1) i)
      ((dt / 2) * tildeScalarLap1D N h (fun j ↦ mNext j 2) i))⁻¹.map Complex.ofReal -
        z • 1).det = 0) :
    (‖z‖ = 1 ∨
      ‖z‖ = 1 / Real.sqrt (1 +
        ((dt / 2) * tildeScalarLap1D N h (fun j ↦ mNext j 0) i) ^ 2 +
        ((dt / 2) * tildeScalarLap1D N h (fun j ↦ mNext j 1) i) ^ 2 +
        ((dt / 2) * tildeScalarLap1D N h (fun j ↦ mNext j 2) i) ^ 2)) ∧ ‖z‖ ≤ 1 :=
  step3CoeffMatrix_inv_eigenvalue_norm_eq_and_le hz

/-- Euclidean non-expansiveness `‖cramerSolve a b c rhs‖ ≤ ‖rhs‖` of the nodewise linear solve. -/
theorem norm_toLp_cramerSolve_le (a b c : ℝ) (rhs : Fin 3 → ℝ) :
    ‖WithLp.toLp 2 (cramerSolve a b c rhs)‖ ≤ ‖WithLp.toLp 2 rhs‖ := by
  let u : MagVec := WithLp.toLp 2 (cramerSolve a b c rhs)
  have hmul : step3CoeffMatrix a b c *ᵥ WithLp.ofLp u = rhs :=
    (step3CoeffMatrix_mulVec_eq_iff a b c (WithLp.ofLp u) rhs).mpr rfl
  have hvec : u + magCross u (magVecOf a b c) = WithLp.toLp 2 rhs := by
    rw [← hmul, step3CoeffMatrix_eq_one_add_crossSkewMatrix, Matrix.add_mulVec, Matrix.one_mulVec,
      WithLp.toLp_add, WithLp.toLp_ofLp, toLp_crossSkewMatrix_mulVec]
  have hsq : ‖u‖ ^ 2 ≤ ‖WithLp.toLp 2 rhs‖ ^ 2 := by
    rw [← hvec, norm_add_sq_real, inner_self_magCross_left, mul_zero, add_zero]
    linarith [sq_nonneg ‖magCross u (magVecOf a b c)‖]
  exact (sq_le_sq₀ (norm_nonneg u) (norm_nonneg _)).mp hsq

/-! ### Part 3: Midpoint Crank–Nicolson `O(dt^2 + h^2)` Local Truncation Error -/

/-- Local truncation error of the 1D midpoint Crank–Nicolson scheme. -/
noncomputable def midpointCNLocalTruncation1D (m : ℝ → ℝ → MagVec) (dt h x t : ℝ) : MagVec :=
  (1 / dt) • (m x (t + dt) - m x t) +
    magCross ((1 / 2 : ℝ) • (m x (t + dt) + m x t)) ((1 / (2 * h ^ 2)) •
      ((m (x + h) (t + dt) - (2 : ℝ) • m x (t + dt) + m (x - h) (t + dt)) +
        (m (x + h) t - (2 : ℝ) • m x t + m (x - h) t)))

/-- Definitional unfolding of `midpointCNLocalTruncation1D`. -/
theorem midpointCNLocalTruncation1D_def (m : ℝ → ℝ → MagVec) (dt h x t : ℝ) :
    midpointCNLocalTruncation1D m dt h x t = (1 / dt) • (m x (t + dt) - m x t) +
      magCross ((1 / 2 : ℝ) • (m x (t + dt) + m x t)) ((1 / (2 * h ^ 2)) •
        ((m (x + h) (t + dt) - (2 : ℝ) • m x (t + dt) + m (x - h) (t + dt)) +
          (m (x + h) t - (2 : ℝ) • m x t + m (x - h) t))) := rfl

/-- Componentwise formula for `midpointCNLocalTruncation1D`. -/
theorem midpointCNLocalTruncation1D_apply (m : ℝ → ℝ → MagVec) (dt h x t : ℝ) (c : Fin 3) :
    midpointCNLocalTruncation1D m dt h x t c = (m x (t + dt) c - m x t c) / dt +
      magCross ((1 / 2 : ℝ) • (m x (t + dt) + m x t)) ((1 / (2 * h ^ 2)) •
        ((m (x + h) (t + dt) - (2 : ℝ) • m x (t + dt) + m (x - h) (t + dt)) +
          (m (x + h) t - (2 : ℝ) • m x t + m (x - h) t))) c := by
  simp [midpointCNLocalTruncation1D_def, div_eq_mul_inv, mul_comm]

private lemma deriv_magVec_apply {g : ℝ → MagVec} {s₀ : ℝ}
    (hg : ∀ c : Fin 3, DifferentiableAt ℝ (fun s ↦ g s c) s₀) (c : Fin 3) :
    deriv g s₀ c = deriv (fun s ↦ g s c) s₀ := by
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have hg_diff : DifferentiableAt ℝ g s₀ :=
    (E.symm.differentiableAt.comp s₀ (differentiableAt_pi.mpr hg) :
      DifferentiableAt ℝ (fun s ↦ E.symm (fun c' ↦ g s c')) s₀)
  exact ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) c).hasFDerivAt.comp_hasDerivAt s₀
    hg_diff.hasDerivAt).deriv.symm

private lemma iteratedDeriv_two_magVec_apply {f : ℝ → MagVec} {x : ℝ}
    (hf : ∀ c : Fin 3, ContDiffAt ℝ 2 (fun y ↦ f y c) x) (c : Fin 3) :
    iteratedDeriv 2 f x c = iteratedDeriv 2 (fun y ↦ f y c) x := by
  let P : MagVec →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) c
  have heval := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℝ) ℝ ↦
    M (fun _ ↦ (1 : ℝ))) (P.iteratedFDeriv_comp_left (contDiffAt_piLp' (p := 2) hf) (i := 2) le_rfl)
  dsimp only [P] at heval
  simpa only [iteratedDeriv_eq_iteratedFDeriv, Function.comp_def,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, PiLp.proj_apply] using heval.symm

private lemma abs_theta_midpoint_le {g : ℝ → ℝ} {t dt M : ℝ} (hdt : 0 < dt)
    (hg : ContDiffOn ℝ 2 g (Set.Icc t (t + dt)))
    (hM : ∀ s ∈ Set.Icc t (t + dt), |iteratedDeriv 2 g s| ≤ M) :
    |(1 / 2 : ℝ) * (g t + g (t + dt)) - g (t + dt / 2)| ≤ M / 8 * dt ^ 2 := by
  have hth := NumericalAnalysis.abs_thetaWeight_sub_eval_le (f := g) (t₀ := t) (dt := dt)
    (θ := 0) (n := 0) ⟨by norm_num, by norm_num⟩ hdt.le (by simpa using hg) (by simpa using hM)
  simp only [NumericalAnalysis.thetaWeight_zero, NumericalAnalysis.thetaTime_zero, Nat.cast_zero,
    zero_mul, add_zero, zero_add, Nat.cast_one, one_mul, smul_eq_mul] at hth
  norm_num at hth; linarith

/-- Unconditional `O(dt^2 + h^2 + dt^2 * (dt^2 + h^2))` local truncation error bound. -/
theorem norm_midpointCNLocalTruncation1D_le_unconditional
    {m : ℝ → ℝ → MagVec} {dt h x t M_tt M_ttt M_xxxx M_xxtt B_m B_xx : ℝ} (hdt : 0 < dt)
    (hh : 0 < h) (hpde : deriv (fun s ↦ m x s) (t + dt / 2) +
      magCross (m x (t + dt / 2)) (iteratedDeriv 2 (fun y ↦ m y (t + dt / 2)) x) = 0)
    (hm_t : ∀ c : Fin 3, ContDiffOn ℝ 3 (fun s ↦ m x s c) (Set.Icc t (t + dt)))
    (hM_tt : ∀ c : Fin 3, ∀ s ∈ Set.Icc t (t + dt), |iteratedDeriv 2 (fun u ↦ m x u c) s| ≤ M_tt)
    (hM_ttt : ∀ c : Fin 3, ∀ s ∈ Set.Icc t (t + dt),
      |iteratedDeriv 3 (fun u ↦ m x u c) s| ≤ M_ttt)
    (hm_x0 : ∀ c : Fin 3, ContDiffOn ℝ 4 (fun y ↦ m y t c) (Set.Icc (x - h) (x + h)))
    (hm_x1 : ∀ c : Fin 3, ContDiffOn ℝ 4 (fun y ↦ m y (t + dt) c) (Set.Icc (x - h) (x + h)))
    (hM_xxxx0 : ∀ c : Fin 3, ∀ y ∈ Set.Icc (x - h) (x + h),
      |iteratedDeriv 4 (fun z ↦ m z t c) y| ≤ M_xxxx)
    (hM_xxxx1 : ∀ c : Fin 3, ∀ y ∈ Set.Icc (x - h) (x + h),
      |iteratedDeriv 4 (fun z ↦ m z (t + dt) c) y| ≤ M_xxxx)
    (hm_mid_x : ∀ c : Fin 3, ContDiffAt ℝ 2 (fun y ↦ m y (t + dt / 2) c) x)
    (hm_xxt : ∀ c : Fin 3,
      ContDiffOn ℝ 2 (fun s ↦ iteratedDeriv 2 (fun y ↦ m y s c) x) (Set.Icc t (t + dt)))
    (hM_xxtt : ∀ c : Fin 3, ∀ s ∈ Set.Icc t (t + dt),
      |iteratedDeriv 2 (fun u ↦ iteratedDeriv 2 (fun y ↦ m y u c) x) s| ≤ M_xxtt)
    (hB_m : ‖m x (t + dt / 2)‖ ≤ B_m)
    (hB_xx : ‖iteratedDeriv 2 (fun y ↦ m y (t + dt / 2)) x‖ ≤ B_xx) :
    ‖midpointCNLocalTruncation1D m dt h x t‖ ≤
      Real.sqrt 3 * (M_ttt / 24 + M_tt * B_xx / 8 + B_m * M_xxtt / 8) * dt ^ 2 +
        Real.sqrt 3 * B_m * (M_xxxx / 12) * h ^ 2 +
        (3 * M_tt / 8) * dt ^ 2 * ((M_xxxx / 12) * h ^ 2 + (M_xxtt / 8) * dt ^ 2) := by
  have hM_tt_nn : 0 ≤ M_tt := le_trans (abs_nonneg _) (hM_tt 0 t ⟨le_rfl, by linarith⟩)
  have hM_ttt_nn : 0 ≤ M_ttt := le_trans (abs_nonneg _) (hM_ttt 0 t ⟨le_rfl, by linarith⟩)
  have hM_xxxx_nn : 0 ≤ M_xxxx := le_trans (abs_nonneg _) (hM_xxxx0 0 x ⟨by linarith, by linarith⟩)
  have hM_xxtt_nn : 0 ≤ M_xxtt := le_trans (abs_nonneg _) (hM_xxtt 0 t ⟨le_rfl, by linarith⟩)
  have hB_m_nn : 0 ≤ B_m := le_trans (norm_nonneg _) hB_m
  let dT := (1 / dt) • (m x (t + dt) - m x t)
  let mAvg := (1 / 2 : ℝ) • (m x (t + dt) + m x t); let mMid := m x (t + dt / 2)
  let lapAvg := (1 / (2 * h ^ 2)) •
    ((m (x + h) (t + dt) - (2 : ℝ) • m x (t + dt) + m (x - h) (t + dt)) +
      (m (x + h) t - (2 : ℝ) • m x t + m (x - h) t))
  let mxxMid := iteratedDeriv 2 (fun y ↦ m y (t + dt / 2)) x
  let mtMid := deriv (fun s ↦ m x s) (t + dt / 2)
  have hdT_bound : ‖dT - mtMid‖ ≤ Real.sqrt 3 * (M_ttt / 24) * dt ^ 2 := by
    have hnhds : Set.Icc t (t + dt) ∈ nhds (t + dt / 2) := Icc_mem_nhds (by linarith) (by linarith)
    refine (norm_magVec_le_sqrt_three_mul (by positivity : 0 ≤ (M_ttt / 24) * dt ^ 2) fun c ↦ by
      have hcr := NumericalAnalysis.abs_diffQuot_sub_deriv_crankNicolson_le hdt (hm_t c) (hM_ttt c)
      have hmt := deriv_magVec_apply
        (fun c' ↦ ((hm_t c').contDiffAt hnhds).differentiableAt (by simp)) c
      rw [show (dT - mtMid) c = (m x (t + dt) c - m x t c) / dt - deriv (fun s ↦ m x s c)
        (t + dt / 2) by rw [PiLp.sub_apply, hmt]; simp [dT]; ring]; linarith).trans_eq (by ring)
  have hmAvg_bound : ‖mAvg - mMid‖ ≤ Real.sqrt 3 * (M_tt / 8) * dt ^ 2 :=
    (norm_magVec_le_sqrt_three_mul (by positivity : 0 ≤ (M_tt / 8) * dt ^ 2) fun c ↦ by
      have hth := abs_theta_midpoint_le hdt ((hm_t c).of_le (by norm_num)) (hM_tt c)
      rw [show (mAvg - mMid) c = (1 / 2 : ℝ) * (m x t c + m x (t + dt) c) - m x (t + dt / 2) c
        by simp [mAvg, mMid]; ring]; linarith).trans_eq (by ring)
  have hlapAvg_bound :
      ‖lapAvg - mxxMid‖ ≤ Real.sqrt 3 * ((M_xxxx / 12) * h ^ 2 + (M_xxtt / 8) * dt ^ 2) := by
    refine norm_magVec_le_sqrt_three_mul (by positivity) fun c ↦ ?_
    have hs0 := NumericalAnalysis.centeredSecondDiff_sub_iteratedDeriv_two_le
      hh (hm_x0 c) (hM_xxxx0 c)
    have hs1 := NumericalAnalysis.centeredSecondDiff_sub_iteratedDeriv_two_le
      hh (hm_x1 c) (hM_xxxx1 c)
    have hth := abs_theta_midpoint_le hdt (hm_xxt c) (hM_xxtt c)
    let d0 := (m (x + h) t c - 2 * m x t c + m (x - h) t c) / h ^ 2
    let d1 := (m (x + h) (t + dt) c - 2 * m x (t + dt) c + m (x - h) (t + dt) c) / h ^ 2
    let l0 := iteratedDeriv 2 (fun y ↦ m y t c) x
    let l1 := iteratedDeriv 2 (fun y ↦ m y (t + dt) c) x
    have hsplit : (lapAvg - mxxMid) c = ((d1 - l1) + (d0 - l0)) / 2 +
        ((1 / 2 : ℝ) * (l0 + l1) - iteratedDeriv 2 (fun y ↦ m y (t + dt / 2) c) x) := by
      rw [PiLp.sub_apply, iteratedDeriv_two_magVec_apply hm_mid_x c]
      simp only [lapAvg, d0, d1, l0, l1, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
        smul_eq_mul]; field_simp [hh.ne']; ring
    have htri1 : |((d1 - l1) + (d0 - l0)) / 2| ≤ (M_xxxx / 12) * h ^ 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le (d1 - l1) (d0 - l0), hs0, hs1]
    rw [hsplit]; linarith [abs_add_le (((d1 - l1) + (d0 - l0)) / 2)
      ((1 / 2 : ℝ) * (l0 + l1) - iteratedDeriv 2 (fun y ↦ m y (t + dt / 2) c) x)]
  have hdecomp : midpointCNLocalTruncation1D m dt h x t = (dT - mtMid) +
      magCross (mAvg - mMid) mxxMid + magCross mMid (lapAvg - mxxMid) +
      magCross (mAvg - mMid) (lapAvg - mxxMid) := by
    have hp : mtMid = -magCross mMid mxxMid := eq_neg_of_add_eq_zero_left hpde
    change dT + magCross mAvg lapAvg = _
    conv_lhs => rw [show mAvg = mMid + (mAvg - mMid) by abel,
      show lapAvg = mxxMid + (lapAvg - mxxMid) by abel,
      magCross_add_left, magCross_add_right, magCross_add_right]
    rw [hp]; abel
  have htri : ‖midpointCNLocalTruncation1D m dt h x t‖ ≤ ‖dT - mtMid‖ +
      ‖magCross (mAvg - mMid) mxxMid‖ + ‖magCross mMid (lapAvg - mxxMid)‖ +
      ‖magCross (mAvg - mMid) (lapAvg - mxxMid)‖ := by
    rw [hdecomp]
    linarith [norm_add_le ((dT - mtMid) + magCross (mAvg - mMid) mxxMid +
        magCross mMid (lapAvg - mxxMid)) (magCross (mAvg - mMid) (lapAvg - mxxMid)),
      norm_add_le ((dT - mtMid) + magCross (mAvg - mMid) mxxMid) (magCross mMid (lapAvg - mxxMid)),
      norm_add_le (dT - mtMid) (magCross (mAvg - mMid) mxxMid)]
  have hc1 : ‖magCross (mAvg - mMid) mxxMid‖ ≤ Real.sqrt 3 * (M_tt * B_xx / 8) * dt ^ 2 :=
    (norm_magCross_le _ _).trans
      ((mul_le_mul hmAvg_bound hB_xx (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hc2 : ‖magCross mMid (lapAvg - mxxMid)‖ ≤
      B_m * (Real.sqrt 3 * ((M_xxxx / 12) * h ^ 2 + (M_xxtt / 8) * dt ^ 2)) :=
    (norm_magCross_le _ _).trans (mul_le_mul hB_m hlapAvg_bound (norm_nonneg _) hB_m_nn)
  have hc3 : ‖magCross (mAvg - mMid) (lapAvg - mxxMid)‖ ≤
      (3 * M_tt / 8) * dt ^ 2 * ((M_xxxx / 12) * h ^ 2 + (M_xxtt / 8) * dt ^ 2) :=
    (norm_magCross_le _ _).trans ((mul_le_mul hmAvg_bound hlapAvg_bound (norm_nonneg _)
      (by positivity)).trans_eq (by
        calc (Real.sqrt 3 * (M_tt / 8) * dt ^ 2) *
              (Real.sqrt 3 * ((M_xxxx / 12) * h ^ 2 + (M_xxtt / 8) * dt ^ 2))
            = (Real.sqrt 3 * Real.sqrt 3) * (M_tt / 8) * dt ^ 2 *
                ((M_xxxx / 12) * h ^ 2 + (M_xxtt / 8) * dt ^ 2) := by ring
          _ = _ := by rw [Real.mul_self_sqrt (by norm_num)]; ring))
  linarith

/-- Second-order `O(dt^2 + h^2)` local truncation error bound under `0 < dt ≤ 1` and `0 < h`. -/
theorem norm_midpointCNLocalTruncation1D_le
    {m : ℝ → ℝ → MagVec} {dt h x t M_tt M_ttt M_xxxx M_xxtt B_m B_xx : ℝ}
    (hdt : 0 < dt) (hdt_le : dt ≤ 1) (hh : 0 < h)
    (hpde : deriv (fun s ↦ m x s) (t + dt / 2) +
      magCross (m x (t + dt / 2)) (iteratedDeriv 2 (fun y ↦ m y (t + dt / 2)) x) = 0)
    (hm_t : ∀ c : Fin 3, ContDiffOn ℝ 3 (fun s ↦ m x s c) (Set.Icc t (t + dt)))
    (hM_tt : ∀ c : Fin 3, ∀ s ∈ Set.Icc t (t + dt), |iteratedDeriv 2 (fun u ↦ m x u c) s| ≤ M_tt)
    (hM_ttt : ∀ c : Fin 3, ∀ s ∈ Set.Icc t (t + dt),
      |iteratedDeriv 3 (fun u ↦ m x u c) s| ≤ M_ttt)
    (hm_x0 : ∀ c : Fin 3, ContDiffOn ℝ 4 (fun y ↦ m y t c) (Set.Icc (x - h) (x + h)))
    (hm_x1 : ∀ c : Fin 3, ContDiffOn ℝ 4 (fun y ↦ m y (t + dt) c) (Set.Icc (x - h) (x + h)))
    (hM_xxxx0 : ∀ c : Fin 3, ∀ y ∈ Set.Icc (x - h) (x + h),
      |iteratedDeriv 4 (fun z ↦ m z t c) y| ≤ M_xxxx)
    (hM_xxxx1 : ∀ c : Fin 3, ∀ y ∈ Set.Icc (x - h) (x + h),
      |iteratedDeriv 4 (fun z ↦ m z (t + dt) c) y| ≤ M_xxxx)
    (hm_mid_x : ∀ c : Fin 3, ContDiffAt ℝ 2 (fun y ↦ m y (t + dt / 2) c) x)
    (hm_xxt : ∀ c : Fin 3,
      ContDiffOn ℝ 2 (fun s ↦ iteratedDeriv 2 (fun y ↦ m y s c) x) (Set.Icc t (t + dt)))
    (hM_xxtt : ∀ c : Fin 3, ∀ s ∈ Set.Icc t (t + dt),
      |iteratedDeriv 2 (fun u ↦ iteratedDeriv 2 (fun y ↦ m y u c) x) s| ≤ M_xxtt)
    (hB_m : ‖m x (t + dt / 2)‖ ≤ B_m)
    (hB_xx : ‖iteratedDeriv 2 (fun y ↦ m y (t + dt / 2)) x‖ ≤ B_xx) :
    ‖midpointCNLocalTruncation1D m dt h x t‖ ≤
      (Real.sqrt 3 * (M_ttt / 24 + M_tt * B_xx / 8 + B_m * M_xxtt / 8) +
          3 * M_tt * M_xxtt / 64) * dt ^ 2 +
        (Real.sqrt 3 * B_m + 3 * M_tt / 8) * (M_xxxx / 12) * h ^ 2 := by
  have hM_tt_nn : 0 ≤ M_tt := le_trans (abs_nonneg _) (hM_tt 0 t ⟨le_rfl, by linarith⟩)
  have hM_xxxx_nn : 0 ≤ M_xxxx := le_trans (abs_nonneg _) (hM_xxxx0 0 x ⟨by linarith, by linarith⟩)
  have hM_xxtt_nn : 0 ≤ M_xxtt := le_trans (abs_nonneg _) (hM_xxtt 0 t ⟨le_rfl, by linarith⟩)
  have hunc := norm_midpointCNLocalTruncation1D_le_unconditional hdt hh hpde hm_t hM_tt hM_ttt
    hm_x0 hm_x1 hM_xxxx0 hM_xxxx1 hm_mid_x hm_xxt hM_xxtt hB_m hB_xx
  have hcross : (3 * M_tt / 8) * dt ^ 2 * ((M_xxxx / 12) * h ^ 2 + (M_xxtt / 8) * dt ^ 2) ≤
      (3 * M_tt / 8) * 1 * ((M_xxxx / 12) * h ^ 2 + (M_xxtt / 8) * dt ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
      (by positivity)
  linarith

/-- Componentwise second-order `O(dt^2 + h^2)` local truncation error bound for `c : Fin 3`. -/
theorem abs_midpointCNLocalTruncation1D_apply_le
    {m : ℝ → ℝ → MagVec} {dt h x t M_tt M_ttt M_xxxx M_xxtt B_m B_xx : ℝ}
    (hdt : 0 < dt) (hdt_le : dt ≤ 1) (hh : 0 < h)
    (hpde : deriv (fun s ↦ m x s) (t + dt / 2) +
      magCross (m x (t + dt / 2)) (iteratedDeriv 2 (fun y ↦ m y (t + dt / 2)) x) = 0)
    (hm_t : ∀ c : Fin 3, ContDiffOn ℝ 3 (fun s ↦ m x s c) (Set.Icc t (t + dt)))
    (hM_tt : ∀ c : Fin 3, ∀ s ∈ Set.Icc t (t + dt), |iteratedDeriv 2 (fun u ↦ m x u c) s| ≤ M_tt)
    (hM_ttt : ∀ c : Fin 3, ∀ s ∈ Set.Icc t (t + dt),
      |iteratedDeriv 3 (fun u ↦ m x u c) s| ≤ M_ttt)
    (hm_x0 : ∀ c : Fin 3, ContDiffOn ℝ 4 (fun y ↦ m y t c) (Set.Icc (x - h) (x + h)))
    (hm_x1 : ∀ c : Fin 3, ContDiffOn ℝ 4 (fun y ↦ m y (t + dt) c) (Set.Icc (x - h) (x + h)))
    (hM_xxxx0 : ∀ c : Fin 3, ∀ y ∈ Set.Icc (x - h) (x + h),
      |iteratedDeriv 4 (fun z ↦ m z t c) y| ≤ M_xxxx)
    (hM_xxxx1 : ∀ c : Fin 3, ∀ y ∈ Set.Icc (x - h) (x + h),
      |iteratedDeriv 4 (fun z ↦ m z (t + dt) c) y| ≤ M_xxxx)
    (hm_mid_x : ∀ c : Fin 3, ContDiffAt ℝ 2 (fun y ↦ m y (t + dt / 2) c) x)
    (hm_xxt : ∀ c : Fin 3,
      ContDiffOn ℝ 2 (fun s ↦ iteratedDeriv 2 (fun y ↦ m y s c) x) (Set.Icc t (t + dt)))
    (hM_xxtt : ∀ c : Fin 3, ∀ s ∈ Set.Icc t (t + dt),
      |iteratedDeriv 2 (fun u ↦ iteratedDeriv 2 (fun y ↦ m y u c) x) s| ≤ M_xxtt)
    (hB_m : ‖m x (t + dt / 2)‖ ≤ B_m)
    (hB_xx : ‖iteratedDeriv 2 (fun y ↦ m y (t + dt / 2)) x‖ ≤ B_xx) (c : Fin 3) :
    |midpointCNLocalTruncation1D m dt h x t c| ≤
      (Real.sqrt 3 * (M_ttt / 24 + M_tt * B_xx / 8 + B_m * M_xxtt / 8) +
          3 * M_tt * M_xxtt / 64) * dt ^ 2 +
        (Real.sqrt 3 * B_m + 3 * M_tt / 8) * (M_xxxx / 12) * h ^ 2 :=
  (abs_magVec_apply_le _ c).trans (norm_midpointCNLocalTruncation1D_le hdt hdt_le hh hpde
    hm_t hM_tt hM_ttt hm_x0 hm_x1 hM_xxxx0 hM_xxxx1 hm_mid_x hm_xxt hM_xxtt hB_m hB_xx)

/-- Uniform existential `O(dt^2 + h^2)` truncation error bound for smooth exact solutions. -/
theorem exists_midpointCNLocalTruncation1D_order_two_bound
    {M_tt M_ttt M_xxxx M_xxtt B_m B_xx : ℝ}
    (hM_tt_nn : 0 ≤ M_tt) (hM_ttt_nn : 0 ≤ M_ttt) (hM_xxxx_nn : 0 ≤ M_xxxx)
    (hM_xxtt_nn : 0 ≤ M_xxtt) (hB_m_nn : 0 ≤ B_m) (hB_xx_nn : 0 ≤ B_xx) :
    ∃ C_time ≥ 0, ∃ C_space ≥ 0,
      ∀ (m : ℝ → ℝ → MagVec) (dt h x t : ℝ), 0 < dt → dt ≤ 1 → 0 < h →
        (deriv (fun s ↦ m x s) (t + dt / 2) +
          magCross (m x (t + dt / 2)) (iteratedDeriv 2 (fun y ↦ m y (t + dt / 2)) x) = 0) →
        (∀ c : Fin 3, ContDiffOn ℝ 3 (fun s ↦ m x s c) (Set.Icc t (t + dt))) →
        (∀ c : Fin 3, ∀ s ∈ Set.Icc t (t + dt), |iteratedDeriv 2 (fun u ↦ m x u c) s| ≤ M_tt) →
        (∀ c : Fin 3, ∀ s ∈ Set.Icc t (t + dt),
          |iteratedDeriv 3 (fun u ↦ m x u c) s| ≤ M_ttt) →
        (∀ c : Fin 3, ContDiffOn ℝ 4 (fun y ↦ m y t c) (Set.Icc (x - h) (x + h))) →
        (∀ c : Fin 3, ContDiffOn ℝ 4 (fun y ↦ m y (t + dt) c) (Set.Icc (x - h) (x + h))) →
        (∀ c : Fin 3, ∀ y ∈ Set.Icc (x - h) (x + h),
          |iteratedDeriv 4 (fun z ↦ m z t c) y| ≤ M_xxxx) →
        (∀ c : Fin 3, ∀ y ∈ Set.Icc (x - h) (x + h),
          |iteratedDeriv 4 (fun z ↦ m z (t + dt) c) y| ≤ M_xxxx) →
        (∀ c : Fin 3, ContDiffAt ℝ 2 (fun y ↦ m y (t + dt / 2) c) x) →
        (∀ c : Fin 3,
          ContDiffOn ℝ 2 (fun s ↦ iteratedDeriv 2 (fun y ↦ m y s c) x) (Set.Icc t (t + dt))) →
        (∀ c : Fin 3, ∀ s ∈ Set.Icc t (t + dt),
          |iteratedDeriv 2 (fun u ↦ iteratedDeriv 2 (fun y ↦ m y u c) x) s| ≤ M_xxtt) →
        ‖m x (t + dt / 2)‖ ≤ B_m → ‖iteratedDeriv 2 (fun y ↦ m y (t + dt / 2)) x‖ ≤ B_xx →
        ‖midpointCNLocalTruncation1D m dt h x t‖ ≤ C_time * dt ^ 2 + C_space * h ^ 2 :=
  ⟨Real.sqrt 3 * (M_ttt / 24 + M_tt * B_xx / 8 + B_m * M_xxtt / 8) + 3 * M_tt * M_xxtt / 64,
    by positivity, (Real.sqrt 3 * B_m + 3 * M_tt / 8) * (M_xxxx / 12), by positivity,
    fun _ _ _ _ _ hdt hdt_le hh hpde hm_t hM_tt hM_ttt hm_x0 hm_x1 hM_xxxx0 hM_xxxx1 hm_mid_x
      hm_xxt hM_xxtt hB_m hB_xx ↦ norm_midpointCNLocalTruncation1D_le hdt hdt_le hh hpde hm_t
      hM_tt hM_ttt hm_x0 hm_x1 hM_xxxx0 hM_xxxx1 hm_mid_x hm_xxt hM_xxtt hB_m hB_xx⟩

/-! ### Part 4: Trapezoidal CN Error Equation, Erratum Counterexample & Repaired Convergence -/

/-- Squared discrete `L^2_h` norm `h * ∑ i, ‖u i‖ ^ 2` for a periodic grid magnetization field. -/
noncomputable def periodicMagL2Sq (N : ℕ) [NeZero N] (h : ℝ) (u : ZMod N → MagVec) : ℝ :=
  h * ∑ i : ZMod N, ‖u i‖ ^ 2

/-- Definitional unfolding of `periodicMagL2Sq`. -/
theorem periodicMagL2Sq_def (N : ℕ) [NeZero N] (h : ℝ) (u : ZMod N → MagVec) :
    periodicMagL2Sq N h u = h * ∑ i : ZMod N, ‖u i‖ ^ 2 := rfl

/-- Nonnegativity of `periodicMagL2Sq` whenever `0 ≤ h`. -/
theorem periodicMagL2Sq_nonneg (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 ≤ h) (u : ZMod N → MagVec) :
    0 ≤ periodicMagL2Sq N h u := mul_nonneg hh (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Discrete `L^2_h` norm `√(h * ∑ i, ‖u i‖ ^ 2)` for `u : ZMod N → MagVec`. -/
noncomputable def periodicMagL2Norm (N : ℕ) [NeZero N] (h : ℝ) (u : ZMod N → MagVec) : ℝ :=
  Real.sqrt (periodicMagL2Sq N h u)

/-- Definitional unfolding of `periodicMagL2Norm`. -/
theorem periodicMagL2Norm_def (N : ℕ) [NeZero N] (h : ℝ) (u : ZMod N → MagVec) :
    periodicMagL2Norm N h u = Real.sqrt (periodicMagL2Sq N h u) := rfl

/-- Nonnegativity of `periodicMagL2Norm`. -/
theorem periodicMagL2Norm_nonneg (N : ℕ) [NeZero N] (h : ℝ) (u : ZMod N → MagVec) :
    0 ≤ periodicMagL2Norm N h u := Real.sqrt_nonneg _

/-- Squared discrete `H^1_h` norm combining `periodicMagL2Sq` and `discreteDirichletEnergy1D`. -/
noncomputable def periodicMagH1Sq (N : ℕ) [NeZero N] (h : ℝ) (u : ZMod N → MagVec) : ℝ :=
  periodicMagL2Sq N h u + discreteDirichletEnergy1D N h u

/-- Definitional unfolding of `periodicMagH1Sq`. -/
theorem periodicMagH1Sq_def (N : ℕ) [NeZero N] (h : ℝ) (u : ZMod N → MagVec) :
    periodicMagH1Sq N h u = periodicMagL2Sq N h u + discreteDirichletEnergy1D N h u := rfl

/-- Nonnegativity of `periodicMagH1Sq` whenever `0 ≤ h`. -/
theorem periodicMagH1Sq_nonneg (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 ≤ h) (u : ZMod N → MagVec) :
    0 ≤ periodicMagH1Sq N h u :=
  add_nonneg (periodicMagL2Sq_nonneg N hh u) (discreteDirichletEnergy1D_nonneg N hh u)

/-- Domination `periodicMagL2Sq N h u ≤ periodicMagH1Sq N h u` for `0 ≤ h`. -/
theorem periodicMagL2Sq_le_periodicMagH1Sq (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 ≤ h)
    (u : ZMod N → MagVec) : periodicMagL2Sq N h u ≤ periodicMagH1Sq N h u :=
  le_add_of_nonneg_right (discreteDirichletEnergy1D_nonneg N hh u)

/-- Quadratic triangle bound for `periodicMagL2Sq` under addition. -/
theorem periodicMagL2Sq_add_le (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 ≤ h)
    (u v : ZMod N → MagVec) :
    periodicMagL2Sq N h (u + v) ≤ 2 * (periodicMagL2Sq N h u + periodicMagL2Sq N h v) := by
  simp only [periodicMagL2Sq_def, Pi.add_apply]
  have hsum : ∑ i : ZMod N, ‖u i + v i‖ ^ 2 ≤
      2 * (∑ i : ZMod N, ‖u i‖ ^ 2 + ∑ i : ZMod N, ‖v i‖ ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u i) (v i)) 2
    nlinarith [sq_nonneg (‖u i‖ - ‖v i‖)]
  nlinarith

/-- Scaling law for `periodicMagL2Sq`. -/
theorem periodicMagL2Sq_smul (N : ℕ) [NeZero N] (h c : ℝ) (u : ZMod N → MagVec) :
    periodicMagL2Sq N h (c • u) = c ^ 2 * periodicMagL2Sq N h u := by
  simp only [periodicMagL2Sq_def, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum]; ring

/-- Quadratic triangle bound for `discreteDirichletEnergy1D` under addition. -/
theorem discreteDirichletEnergy1D_add_le (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 ≤ h)
    (u v : ZMod N → MagVec) :
    discreteDirichletEnergy1D N h (u + v) ≤
      2 * (discreteDirichletEnergy1D N h u + discreteDirichletEnergy1D N h v) := by
  simp only [discreteDirichletEnergy1D_def, Pi.add_apply]
  have hsum : ∑ i : ZMod N, ‖u (i + 1) + v (i + 1) - (u i + v i)‖ ^ 2 ≤
      2 * (∑ i : ZMod N, ‖u (i + 1) - u i‖ ^ 2 + ∑ i : ZMod N, ‖v (i + 1) - v i‖ ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [show u (i + 1) + v (i + 1) - (u i + v i) = (u (i + 1) - u i) + (v (i + 1) - v i) by abel]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u (i + 1) - u i) (v (i + 1) - v i)) 2
    nlinarith [sq_nonneg (‖u (i + 1) - u i‖ - ‖v (i + 1) - v i‖)]
  have hh1 : 0 ≤ 1 / h := one_div_nonneg.mpr hh; nlinarith

/-- Inverse discrete Laplacian bound in `periodicMagL2Sq`. -/
theorem periodicMagL2Sq_periodicMagLap1D_le (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 ≤ h)
    (u : ZMod N → MagVec) :
    periodicMagL2Sq N h (periodicMagLap1D N h u) ≤ (4 / h ^ 2) ^ 2 * periodicMagL2Sq N h u := by
  simp only [periodicMagL2Sq_def]
  have hl : ∑ i : ZMod N, ‖periodicMagLap1D N h u i‖ ^ 2 = ∑ c : Fin 3,
      dotProduct (periodicFDLaplacian1D N h *ᵥ fun j ↦ u j c)
        (periodicFDLaplacian1D N h *ᵥ fun j ↦ u j c) := by
    simp_rw [norm_sq_magVec, periodicMagLap1D_apply, dotProduct, sq]; rw [Fin.sum_univ_three]
    simp only [Finset.sum_add_distrib]
  have hr : ∑ i : ZMod N, ‖u i‖ ^ 2 = ∑ c : Fin 3, dotProduct (fun j ↦ u j c) (fun j ↦ u j c) := by
    simp_rw [norm_sq_magVec, dotProduct, sq]; rw [Fin.sum_univ_three]
    simp only [Finset.sum_add_distrib]
  have hsum : ∑ i : ZMod N, ‖periodicMagLap1D N h u i‖ ^ 2 ≤ (4 / h ^ 2) ^ 2 * ∑ i, ‖u i‖ ^ 2 := by
    rw [hl, hr, Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ ↦ dotProduct_periodicFDLaplacian1D_mulVec_self_le N h _
  exact (mul_le_mul_of_nonneg_left hsum hh).trans_eq (by ring)

/-- Inverse discrete Laplacian bound in terms of `discreteDirichletEnergy1D`. -/
theorem periodicMagL2Sq_grad_le_inv_sq (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 < h)
    (u : ZMod N → MagVec) :
    periodicMagL2Sq N h (periodicMagLap1D N h u) ≤
      (4 / h ^ 2) * discreteDirichletEnergy1D N h u := by
  have hh_ne : h ≠ 0 := hh.ne'
  have hpt : ∀ i : ZMod N, ‖periodicMagLap1D N h u i‖ ^ 2 ≤
      (2 / h ^ 4) * (‖u (i + 1) - u i‖ ^ 2 + ‖u i - u (i - 1)‖ ^ 2) := fun i ↦ by
    rw [periodicMagLap1D_eq_stencil, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      show u (i + 1) - (2 : ℝ) • u i + u (i - 1) = (u (i + 1) - u i) - (u i - u (i - 1))
        by apply magVec_ext <;> simp <;> ring]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u (i + 1) - u i) (u i - u (i - 1))) 2
    have htri : ‖(u (i + 1) - u i) - (u i - u (i - 1))‖ ^ 2 ≤
        2 * (‖u (i + 1) - u i‖ ^ 2 + ‖u i - u (i - 1)‖ ^ 2) := by
      nlinarith [sq_nonneg (‖u (i + 1) - u i‖ - ‖u i - u (i - 1)‖)]
    exact (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq (by ring)
  have hshift : ∑ i : ZMod N, ‖u i - u (i - 1)‖ ^ 2 = ∑ i : ZMod N, ‖u (i + 1) - u i‖ ^ 2 :=
    (Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun j ↦ by
      change ‖u (j + 1) - u j‖ ^ 2 = ‖u (j + 1) - u ((j + 1) - 1)‖ ^ 2
      rw [add_sub_cancel_right]).symm
  have hsum : ∑ i : ZMod N, ‖periodicMagLap1D N h u i‖ ^ 2 ≤
      (4 / h ^ 4) * ∑ i : ZMod N, ‖u (i + 1) - u i‖ ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq (by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hshift]; ring)
  rw [periodicMagL2Sq_def, discreteDirichletEnergy1D_def]
  exact (mul_le_mul_of_nonneg_left hsum hh.le).trans_eq (by field_simp)

/-- Periodic summation by parts for `-periodicMagLap1D` paired against an arbitrary grid vector. -/
theorem sum_inner_sub_periodicMagLap1D_eq_grad (N : ℕ) [NeZero N] (h : ℝ)
    (w z : ZMod N → MagVec) :
    h * ∑ i : ZMod N, ⟪-periodicMagLap1D N h w i, z i⟫_ℝ =
      h * ∑ i : ZMod N, ⟪(1 / h) • (w (i + 1) - w i), (1 / h) • (z (i + 1) - z i)⟫_ℝ := by
  have h1 : ∀ i : ZMod N, -periodicMagLap1D N h w i =
      (1 / h ^ 2) • ((w i - w (i - 1)) - (w (i + 1) - w i)) := fun i ↦ by
    rw [periodicMagLap1D_eq_stencil]; apply magVec_ext <;> simp <;> ring
  have hshift : ∑ i : ZMod N, ⟪w i - w (i - 1), z i⟫_ℝ =
      ∑ i : ZMod N, ⟪w (i + 1) - w i, z (i + 1)⟫_ℝ :=
    (Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun j ↦ by
      change ⟪w (j + 1) - w j, z (j + 1)⟫_ℝ = ⟪w (j + 1) - w ((j + 1) - 1), z (j + 1)⟫_ℝ
      rw [add_sub_cancel_right]).symm
  have hsum : ∑ i : ZMod N, ⟪-periodicMagLap1D N h w i, z i⟫_ℝ =
      (1 / h ^ 2) * ∑ i : ZMod N, ⟪w (i + 1) - w i, z (i + 1) - z i⟫_ℝ := by
    calc ∑ i : ZMod N, ⟪-periodicMagLap1D N h w i, z i⟫_ℝ
        = (1 / h ^ 2) *
            ∑ i : ZMod N, (⟪w i - w (i - 1), z i⟫_ℝ - ⟪w (i + 1) - w i, z i⟫_ℝ) := by
          simp_rw [h1, real_inner_smul_left, ← Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun i _ ↦ inner_sub_left _ _ _
      _ = (1 / h ^ 2) * ∑ i : ZMod N, ⟪w (i + 1) - w i, z (i + 1) - z i⟫_ℝ := by
          rw [Finset.sum_sub_distrib, hshift, ← Finset.sum_sub_distrib]; congr 1
          exact Finset.sum_congr rfl fun i _ ↦ (inner_sub_right _ _ _).symm
  have hrhs : ∑ i : ZMod N, ⟪(1 / h) • (w (i + 1) - w i), (1 / h) • (z (i + 1) - z i)⟫_ℝ =
      (1 / h ^ 2) * ∑ i : ZMod N, ⟪w (i + 1) - w i, z (i + 1) - z i⟫_ℝ := by
    simp_rw [real_inner_smul_left, real_inner_smul_right, ← Finset.mul_sum]; ring
  rw [hsum, hrhs]

/-- Exact residual (local truncation defect) `τ^n` for 1D periodic trapezoidal Crank–Nicolson. -/
noncomputable def trapezoidalCNResidual1D (N : ℕ) [NeZero N] (h dt : ℝ)
    (mExCurr mExNext : ZMod N → MagVec) (i : ZMod N) : MagVec :=
  mExNext i + (dt / 2) • magCross (mExNext i) (periodicMagLap1D N h mExNext i) -
    (mExCurr i - (dt / 2) • magCross (mExCurr i) (periodicMagLap1D N h mExCurr i))

/-- Definitional unfolding of `trapezoidalCNResidual1D`. -/
theorem trapezoidalCNResidual1D_def (N : ℕ) [NeZero N] (h dt : ℝ)
    (mExCurr mExNext : ZMod N → MagVec) (i : ZMod N) :
    trapezoidalCNResidual1D N h dt mExCurr mExNext i =
      mExNext i + (dt / 2) • magCross (mExNext i) (periodicMagLap1D N h mExNext i) -
        (mExCurr i - (dt / 2) • magCross (mExCurr i) (periodicMagLap1D N h mExCurr i)) := rfl

private lemma bilinear_cross_diff {N : ℕ} [NeZero N] (h : ℝ) (m mEx : ZMod N → MagVec)
    (i : ZMod N) :
    magCross (m i) (periodicMagLap1D N h m i) - magCross (mEx i) (periodicMagLap1D N h mEx i) =
      magCross (m i) (periodicMagLap1D N h (m - mEx) i) +
        magCross ((m - mEx) i) (periodicMagLap1D N h mEx i) := by
  have hlap : periodicMagLap1D N h m i =
      periodicMagLap1D N h (m - mEx) i + periodicMagLap1D N h mEx i := by
    rw [← periodicMagLap1D_add]; congr 2; ext j c; simp
  rw [hlap, magCross_add_right, add_sub_assoc, ← magCross_sub_left]; rfl

/-- Exact bilinear error equation for the 1D periodic trapezoidal Crank–Nicolson scheme. -/
theorem trapezoidalCN_error_eq {N : ℕ} [NeZero N] {h dt : ℝ}
    {mCurr mNext mExCurr mExNext : ZMod N → MagVec}
    (hstep : IsTrapezoidalCNStep1D N h dt mCurr mNext) (i : ZMod N) :
    let eCurr : ZMod N → MagVec := mCurr - mExCurr
    let eNext : ZMod N → MagVec := mNext - mExNext
    eNext i + (dt / 2) • (magCross (mNext i) (periodicMagLap1D N h eNext i) +
        magCross (eNext i) (periodicMagLap1D N h mExNext i)) =
      eCurr i - (dt / 2) • (magCross (mCurr i) (periodicMagLap1D N h eCurr i) +
        magCross (eCurr i) (periodicMagLap1D N h mExCurr i)) -
        trapezoidalCNResidual1D N h dt mExCurr mExNext i := by
  intro eCurr eNext
  rw [← bilinear_cross_diff h mNext mExNext i, ← bilinear_cross_diff h mCurr mExCurr i,
    trapezoidalCNResidual1D_def, smul_sub, smul_sub]
  have hc0 := congrArg (fun v : MagVec ↦ v 0) (hstep i)
  have hc1 := congrArg (fun v : MagVec ↦ v 1) (hstep i)
  have hc2 := congrArg (fun v : MagVec ↦ v 2) (hstep i)
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hc0 hc1 hc2
  apply magVec_ext <;> simp only [eCurr, eNext, Pi.sub_apply, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul] <;> linarith

/-! #### Erratum 2 Counterexample: Failure of Uniform One-Step `L^2_h` Bound -/

private def modFourHom (M : ℕ) : ZMod (4 * M) →+* ZMod 4 :=
  ZMod.castHom (dvd_mul_right 4 M) (ZMod 4)

private def erratumM0Pat (r : ZMod 4) : MagVec :=
  match r with
  | 0 => magVecOf 1 0 0 | 1 => magVecOf 0 1 0 | 2 => magVecOf 0 0 1 | 3 => magVecOf 0 0 1

private noncomputable def erratumM1Pat (r : ZMod 4) : MagVec :=
  match r with
  | 0 => magVecOf (-31 / 147) (146 / 147) (-68 / 147)
  | 1 => magVecOf (2 / 147) (73 / 147) (176 / 147)
  | 2 => magVecOf (94 / 147) (22 / 147) (173 / 147)
  | 3 => magVecOf (82 / 147) (-94 / 147) (13 / 147)

private lemma zmod4_sub_one_eq (r : ZMod 4) :
    r - 1 = match r with | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2 := by fin_cases r <;> decide

private lemma zmod4_add_one_eq (r : ZMod 4) :
    r + 1 = match r with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 := by fin_cases r <;> decide

private def modFourEquiv (M : ℕ) (_hM : 1 ≤ M) [NeZero (4 * M)] :
    Fin M × Fin 4 ≃ ZMod (4 * M) where
  toFun := fun ⟨q, r⟩ ↦ ((4 * q.1 + r.1 : ℕ) : ZMod (4 * M))
  invFun := fun i ↦ ⟨⟨i.val / 4, Nat.div_lt_of_lt_mul (by have := ZMod.val_lt i; omega)⟩,
      ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩⟩
  left_inv := fun ⟨q, r⟩ ↦ by
    have hv : (((4 * q.1 + r.1 : ℕ) : ZMod (4 * M))).val = 4 * q.1 + r.1 :=
      ZMod.val_natCast_of_lt (by have := q.isLt; have := r.isLt; omega)
    ext <;> (simp only [hv]; omega)
  right_inv := fun i ↦ by
    have hv : 4 * (i.val / 4) + i.val % 4 = i.val := by omega
    simp only [hv, ZMod.natCast_zmod_val]

private lemma sum_modFour_pattern (M : ℕ) (hM : 1 ≤ M) [NeZero (4 * M)] (f : ZMod 4 → ℝ) :
    ∑ i : ZMod (4 * M), f (modFourHom M i) = (M : ℝ) * (f 0 + f 1 + f 2 + f 3) := by
  rw [← (modFourEquiv M hM).sum_comp (fun i ↦ f (modFourHom M i)), Fintype.sum_prod_type]
  have hinner : ∀ q : Fin M, ∑ r : Fin 4, f (modFourHom M (modFourEquiv M hM (q, r))) =
      f 0 + f 1 + f 2 + f 3 := fun q ↦ by
    have hm : ∀ r : Fin 4, modFourHom M (modFourEquiv M hM (q, r)) = (r.1 : ZMod 4) := fun r ↦ by
      simp only [modFourHom, modFourEquiv, Equiv.coe_fn_mk, map_natCast]
      have h1 : (4 : ZMod 4) = 0 := rfl; simp [h1]
    simp_rw [hm, Fin.sum_univ_four]; rfl
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma erratum2_witness_family (M : ℕ) (hM : 1 ≤ M) :
    let N : ℕ := 4 * M; let _ : NeZero N := ⟨by omega⟩
    let h : ℝ := 1 / (N : ℝ); let dt : ℝ := 2 * h ^ 2
    let m0 : ZMod N → MagVec := fun i ↦ erratumM0Pat (modFourHom M i)
    let m1 : ZMod N → MagVec := fun i ↦ erratumM1Pat (modFourHom M i)
    let mEx : ZMod N → MagVec := fun _ ↦ magVecOf 0 0 1
    0 < h ∧ 0 < dt ∧ (∀ i, ‖m0 i‖ = 1) ∧ (∀ i, ‖mEx i‖ = 1) ∧
      IsTrapezoidalCNStep1D N h dt m0 m1 ∧ (∀ i, trapezoidalCNResidual1D N h dt mEx mEx i = 0) ∧
      h * ∑ i : ZMod N, ‖m0 i - mEx i‖ ^ 2 = 1 ∧
      h * ∑ i : ZMod N, ‖m1 i - mEx i‖ ^ 2 = 67 / 49 := by
  intro N hN h dt m0 m1 mEx
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hh_pos : 0 < h := div_pos one_pos hN_pos
  have hdt_pos : 0 < dt := mul_pos two_pos (pow_pos hh_pos 2)
  have hm0_norm : ∀ i : ZMod N, ‖m0 i‖ = 1 := fun i ↦ by
    have hsq : ‖m0 i‖ ^ 2 = 1 := by
      dsimp only [m0]; generalize modFourHom M i = r
      fin_cases r <;> simp [erratumM0Pat, norm_sq_magVecOf]
    nlinarith [norm_nonneg (m0 i)]
  have hmEx_norm : ∀ i : ZMod N, ‖mEx i‖ = 1 := fun i ↦ by
    have hsq : ‖mEx i‖ ^ 2 = 1 := by simp [mEx, norm_sq_magVecOf]
    nlinarith [norm_nonneg (mEx i)]
  have hres : ∀ i : ZMod N, trapezoidalCNResidual1D N h dt mEx mEx i = 0 := fun i ↦ by
    simp [trapezoidalCNResidual1D_def, mEx, periodicMagLap1D_const]
  have hstep : IsTrapezoidalCNStep1D N h dt m0 m1 := fun i ↦ by
    rw [cancel_cross_periodicMagLap1D, cancel_cross_periodicMagLap1D, tildeMagLap1D_def,
      tildeMagLap1D_def, magCross_smul_right, magCross_smul_right, smul_smul, smul_smul]
    have hcoeff : (dt / 2) * (1 / h ^ 2) = 1 := by
      have hh_ne : h ≠ 0 := hh_pos.ne'; dsimp only [dt]; field_simp
    rw [hcoeff, one_smul, one_smul, show m0 (i - 1) + m0 (i + 1) =
        erratumM0Pat (modFourHom M i - 1) + erratumM0Pat (modFourHom M i + 1)
        by simp [m0, map_sub, map_add, map_one],
      show m1 (i - 1) + m1 (i + 1) = erratumM1Pat (modFourHom M i - 1) +
        erratumM1Pat (modFourHom M i + 1) by simp [m1, map_sub, map_add, map_one]]
    dsimp only [m0, m1]; generalize modFourHom M i = r
    rw [zmod4_sub_one_eq r, zmod4_add_one_eq r]
    fin_cases r <;> apply magVec_ext <;> simp [erratumM0Pat, erratumM1Pat] <;> norm_num
  have hE0 : h * ∑ i : ZMod N, ‖m0 i - mEx i‖ ^ 2 = 1 := by
    rw [show ∑ i : ZMod N, ‖m0 i - mEx i‖ ^ 2 = _ from rfl,
      @sum_modFour_pattern M hM hN (fun r ↦ ‖erratumM0Pat r - magVecOf 0 0 1‖ ^ 2)]
    have hpat : ‖erratumM0Pat 0 - magVecOf 0 0 1‖ ^ 2 + ‖erratumM0Pat 1 - magVecOf 0 0 1‖ ^ 2 +
        ‖erratumM0Pat 2 - magVecOf 0 0 1‖ ^ 2 + ‖erratumM0Pat 3 - magVecOf 0 0 1‖ ^ 2 = 4 := by
      simp only [erratumM0Pat, norm_sq_magVec, PiLp.sub_apply, magVecOf_apply_zero,
        magVecOf_apply_one, magVecOf_apply_two]; norm_num
    rw [hpat]; dsimp only [h, N]; push_cast; field_simp
  have hE1 : h * ∑ i : ZMod N, ‖m1 i - mEx i‖ ^ 2 = 67 / 49 := by
    rw [show ∑ i : ZMod N, ‖m1 i - mEx i‖ ^ 2 = _ from rfl,
      @sum_modFour_pattern M hM hN (fun r ↦ ‖erratumM1Pat r - magVecOf 0 0 1‖ ^ 2)]
    have hpat : ‖erratumM1Pat 0 - magVecOf 0 0 1‖ ^ 2 + ‖erratumM1Pat 1 - magVecOf 0 0 1‖ ^ 2 +
        ‖erratumM1Pat 2 - magVecOf 0 0 1‖ ^ 2 + ‖erratumM1Pat 3 - magVecOf 0 0 1‖ ^ 2 =
        268 / 49 := by
      simp only [erratumM1Pat, norm_sq_magVec, PiLp.sub_apply, magVecOf_apply_zero,
        magVecOf_apply_one, magVecOf_apply_two]; norm_num
    rw [hpat]; dsimp only [h, N]; push_cast; field_simp; norm_num
  exact ⟨hh_pos, hdt_pos, hm0_norm, hmEx_norm, hstep, hres, hE0, hE1⟩

/-- **Erratum counterexample**: no constant `C : ℝ` independent of `h > 0` and `dt > 0` satisfies
the uniform one-step discrete-`L^2` bound for the 1D periodic trapezoidal Crank–Nicolson scheme. -/
theorem not_uniform_trapezoidalCN_oneStep_l2_bound :
    ∀ C : ℝ, ∃ (N : ℕ) (_ : NeZero N) (h dt : ℝ) (m0 m1 mEx : ZMod N → MagVec),
      4 ≤ N ∧ h = 1 / (N : ℝ) ∧ 0 < h ∧ dt = 2 * h ^ 2 ∧ 0 < dt ∧
      (∀ i, ‖m0 i‖ = 1) ∧ (∀ i, ‖mEx i‖ = 1) ∧ IsTrapezoidalCNStep1D N h dt m0 m1 ∧
      (∀ i, trapezoidalCNResidual1D N h dt mEx mEx i = 0) ∧
      h * ∑ i : ZMod N, ‖m0 i - mEx i‖ ^ 2 = 1 ∧
      h * ∑ i : ZMod N, ‖m1 i - mEx i‖ ^ 2 = 67 / 49 ∧
      h * ∑ i : ZMod N, ‖m1 i - mEx i‖ ^ 2 >
        h * ∑ i : ZMod N, ‖m0 i - mEx i‖ ^ 2 +
          C * dt * ((h * ∑ i : ZMod N, ‖trapezoidalCNResidual1D N h dt mEx mEx i‖ ^ 2) +
            (h * ∑ i : ZMod N, ‖m0 i - mEx i‖ ^ 2)) := by
  intro C; obtain ⟨K, hK⟩ := exists_nat_gt (max C 0)
  let M : ℕ := K + 1; have hM : 1 ≤ M := by omega
  let N : ℕ := 4 * M; have hN : NeZero N := ⟨by omega⟩
  let h : ℝ := 1 / (N : ℝ); let dt : ℝ := 2 * h ^ 2
  obtain ⟨hh_pos, hdt_pos, hm0, hmEx, hstep, hres, hE0, hE1⟩ := erratum2_witness_family M hM
  refine ⟨N, hN, h, dt, _, _, _, by omega, rfl, hh_pos, rfl, hdt_pos,
    hm0, hmEx, hstep, hres, hE0, hE1, ?_⟩
  have htau : h * ∑ i : ZMod N,
      ‖trapezoidalCNResidual1D N h dt (fun _ ↦ magVecOf 0 0 1) (fun _ ↦ magVecOf 0 0 1) i‖ ^ 2 =
      0 := by simp [trapezoidalCNResidual1D_def]
  rw [hE0, hE1, htau, zero_add, mul_one]
  have hM_gt : max C 0 < (M : ℝ) := by dsimp only [M]; push_cast; linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hdt_eq : dt = 1 / (8 * (M : ℝ) ^ 2) := by dsimp only [dt, h, N]; push_cast; field_simp; ring
  have hbound : C * dt < 1 / 8 := by
    rw [hdt_eq]
    have hnum : max C 0 < (M : ℝ) ^ 2 := lt_of_lt_of_le hM_gt (by
      have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      nlinarith)
    calc C * (1 / (8 * (M : ℝ) ^ 2)) ≤ max C 0 / (8 * (M : ℝ) ^ 2) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      _ < (M : ℝ) ^ 2 / (8 * (M : ℝ) ^ 2) := div_lt_div_of_pos_right hnum (by positivity)
      _ = 1 / 8 := by have hm2 : (M : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hM_pos.ne'; field_simp
  linarith

/-! #### Discrete Gronwall Inequality & Repaired CFL Convergence Analysis -/

/-- Discrete Gronwall inequality in squared form. -/
theorem discrete_gronwall_sq {E : ℕ → ℝ} {a b dt T : ℝ} (hE0 : 0 ≤ E 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdt : 0 ≤ dt) (n : ℕ) (hT : (n : ℝ) * dt ≤ T)
    (hrec : ∀ k < n, E (k + 1) ≤ (1 + a * dt) * E k + b * dt) :
    E n ≤ Real.exp (a * T) * (E 0 + T * b) := by
  have hind : ∀ k ≤ n, E k ≤ Real.exp (a * ((k : ℝ) * dt)) * (E 0 + (k : ℝ) * dt * b) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; have ihk := ih (Nat.le_of_succ_le hk)
      have h1 : (1 + a * dt) * E k ≤
          Real.exp (a * dt) * (Real.exp (a * ((k : ℝ) * dt)) * (E 0 + (k : ℝ) * dt * b)) := by
        by_cases hE : 0 ≤ E k
        · exact mul_le_mul (by linarith [Real.add_one_le_exp (a * dt)]) ihk hE (by positivity)
        · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.mp hE).le)
            (by positivity)
      have h2 : b * dt ≤ Real.exp (a * (((k + 1 : ℕ) : ℝ) * dt)) * (b * dt) :=
        le_mul_of_one_le_left (mul_nonneg hb hdt) (Real.one_le_exp (by positivity))
      have hexp : Real.exp (a * dt) * Real.exp (a * ((k : ℝ) * dt)) =
          Real.exp (a * (((k + 1 : ℕ) : ℝ) * dt)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      exact (hrec k hk).trans ((add_le_add h1 h2).trans_eq (by
        rw [← mul_assoc, hexp]; push_cast; ring))
  exact (hind n (le_refl n)).trans (mul_le_mul
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT ha))
    (by linarith [mul_le_mul_of_nonneg_right hT hb]) (by positivity) (by positivity))

/-- Square-root discrete Gronwall inequality. -/
theorem discrete_gronwall_sqrt {E : ℕ → ℝ} {a M_b dt h T : ℝ} (hE0 : 0 ≤ E 0) (ha : 0 ≤ a)
    (hMb : 0 ≤ M_b) (hdt : 0 ≤ dt) (n : ℕ) (hT : (n : ℝ) * dt ≤ T)
    (hrec : ∀ k < n, E (k + 1) ≤ (1 + a * dt) * E k + (M_b * (dt ^ 2 + h ^ 2)) ^ 2 * dt) :
    Real.sqrt (E n) ≤ Real.exp (a * T / 2) *
      (Real.sqrt (E 0) + Real.sqrt T * M_b * (dt ^ 2 + h ^ 2)) := by
  have hT_nn : 0 ≤ T := le_trans (mul_nonneg (Nat.cast_nonneg n) hdt) hT
  have hsq := discrete_gronwall_sq hE0 ha (sq_nonneg _) hdt n hT hrec
  have he : Real.exp (a * T / 2) ^ 2 = Real.exp (a * T) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hrhs_sq : Real.exp (a * T) * (E 0 + T * (M_b * (dt ^ 2 + h ^ 2)) ^ 2) ≤
      (Real.exp (a * T / 2) * (Real.sqrt (E 0) + Real.sqrt T * M_b * (dt ^ 2 + h ^ 2))) ^ 2 := by
    have hE0_sq := Real.sq_sqrt hE0; have hT_sq := Real.sq_sqrt hT_nn
    have hcross : 0 ≤ 2 * Real.sqrt (E 0) * (Real.sqrt T * M_b * (dt ^ 2 + h ^ 2)) := by positivity
    have hm : E 0 + T * (M_b * (dt ^ 2 + h ^ 2)) ^ 2 ≤
        E 0 + 2 * Real.sqrt (E 0) * (Real.sqrt T * M_b * (dt ^ 2 + h ^ 2)) +
          T * (M_b * (dt ^ 2 + h ^ 2)) ^ 2 := by linarith
    exact (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans_eq (by
      conv_rhs => rw [mul_pow, he, add_sq, hE0_sq, mul_pow, mul_pow, hT_sq]
      ring)
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq.trans hrhs_sq⟩

private lemma add_sq_le_weighted (a b dt : ℝ) (hdt : 0 < dt) :
    (a + b) ^ 2 ≤ (1 + dt) * a ^ 2 + (1 + 1 / dt) * b ^ 2 := by
  have h : 0 ≤ (dt * a - b) ^ 2 / dt := div_nonneg (sq_nonneg _) hdt.le
  have h1 : (1 + dt) * a ^ 2 + (1 + 1 / dt) * b ^ 2 - (a + b) ^ 2 = (dt * a - b) ^ 2 / dt := by
    field_simp [hdt.ne']; ring
  linarith

private lemma oneStep_l2_scalar_alg {e0 e1 r A0 A1 dt L : ℝ}
    (hdt : 0 < dt) (hL : 1 ≤ L) (hcfl : dt * L ≤ 1 / 2) (he0 : 0 ≤ e0) (he1 : 0 ≤ e1)
    (hr : 0 ≤ r) (hA0 : A0 ≤ L * e0) (hA1 : A1 ≤ L * e1)
    (hineq : e1 - (dt / 2) * A1 ≤ e0 + (dt / 2) * A0 + dt * r) :
    e1 ^ 2 ≤ (1 + 8 * L * dt) * e0 ^ 2 + 6 * dt * r ^ 2 := by
  have hx_le : (dt / 2) * L ≤ 1 / 4 := by linarith
  have hdt_le : dt ≤ 1 / 2 := by nlinarith
  have hx_nn : 0 ≤ (dt / 2) * L := mul_nonneg (half_pos hdt).le (by linarith)
  have hlin_raw : (1 - (dt / 2) * L) * e1 ≤ (1 + (dt / 2) * L) * e0 + dt * r := by
    nlinarith [mul_le_mul_of_nonneg_left hA1 (half_pos hdt).le,
      mul_le_mul_of_nonneg_left hA0 (half_pos hdt).le]
  have ha : 1 + (dt / 2) * L ≤ (1 + 3 / 2 * dt * L) * (1 - (dt / 2) * L) := by nlinarith
  have hb : dt ≤ (4 / 3 * dt) * (1 - (dt / 2) * L) := by nlinarith
  have hlin : e1 ≤ (1 + 3 / 2 * dt * L) * e0 + 4 / 3 * dt * r :=
    (mul_le_mul_iff_right₀ (by linarith)).mp (hlin_raw.trans (by
      linarith [mul_le_mul_of_nonneg_right ha he0, mul_le_mul_of_nonneg_right hb hr]))
  have hsplit := add_sq_le_weighted ((1 + 3 / 2 * dt * L) * e0) (4 / 3 * dt * r) dt hdt
  have hdt_n : dt ≤ dt * L := le_mul_of_one_le_right hdt.le hL
  have hsqL : (dt * L) ^ 2 ≤ (1 / 2) * (dt * L) := by nlinarith
  have hmid : 1 + 3 * (dt * L) + 9 / 4 * (dt * L) ^ 2 ≤ 49 / 16 := by nlinarith
  have hc1 : (1 + dt) * (1 + 3 / 2 * dt * L) ^ 2 ≤ 1 + 8 * L * dt := by
    nlinarith [mul_le_mul hdt_n hmid (by positivity) (by linarith)]
  have hc2 : (1 + 1 / dt) * (4 / 3 * dt) ^ 2 ≤ 6 * dt := by
    have hdt_ne : dt ≠ 0 := hdt.ne'
    calc (1 + 1 / dt) * (4 / 3 * dt) ^ 2 = 16 / 9 * (dt + 1) * dt := by field_simp; ring
      _ ≤ 6 * dt := by nlinarith
  have ht1 : (1 + dt) * ((1 + 3 / 2 * dt * L) * e0) ^ 2 ≤ (1 + 8 * L * dt) * e0 ^ 2 := by
    rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hc1 (sq_nonneg _)
  have ht2 : (1 + 1 / dt) * (4 / 3 * dt * r) ^ 2 ≤ 6 * dt * r ^ 2 := by
    rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
  exact (pow_le_pow_left₀ he1 hlin 2).trans (hsplit.trans (add_le_add ht1 ht2))

/-- Homogeneity of the discrete `L^2_h` norm under scalar multiplication. -/
theorem periodicMagL2Norm_smul (N : ℕ) [NeZero N] (h c : ℝ) (u : ZMod N → MagVec) :
    periodicMagL2Norm N h (c • u) = |c| * periodicMagL2Norm N h u := by
  rw [periodicMagL2Norm_def, periodicMagL2Sq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, periodicMagL2Norm_def]

/-- Discrete Cauchy–Schwarz inequality in the weighted `L^2_h` inner product. -/
theorem abs_sum_inner_le_l2 (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 ≤ h)
    (u v : ZMod N → MagVec) :
    |h * ∑ i : ZMod N, ⟪u i, v i⟫_ℝ| ≤ periodicMagL2Norm N h u * periodicMagL2Norm N h v := by
  have h1 : |h * ∑ i : ZMod N, ⟪u i, v i⟫_ℝ| ≤ h * ∑ i : ZMod N, ‖u i‖ * ‖v i‖ := by
    rw [abs_mul, abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm (u i) (v i))) hh
  have hcs : (h * ∑ i : ZMod N, ‖u i‖ * ‖v i‖) ^ 2 ≤
      periodicMagL2Sq N h u * periodicMagL2Sq N h v := by
    rw [mul_pow, periodicMagL2Sq_def, periodicMagL2Sq_def]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖)) (sq_nonneg h)).trans_eq (by ring)
  rw [periodicMagL2Norm_def, periodicMagL2Norm_def, ← Real.sqrt_mul (periodicMagL2Sq_nonneg N hh u)]
  exact h1.trans (Real.le_sqrt_of_sq_le hcs)

/-- Triangle inequality for the discrete `L^2_h` norm. -/
theorem periodicMagL2Norm_add_le (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 ≤ h)
    (u v : ZMod N → MagVec) :
    periodicMagL2Norm N h (u + v) ≤ periodicMagL2Norm N h u + periodicMagL2Norm N h v := by
  have hsq : periodicMagL2Sq N h (u + v) ≤
      (periodicMagL2Norm N h u + periodicMagL2Norm N h v) ^ 2 := by
    have hexp : periodicMagL2Sq N h (u + v) =
        periodicMagL2Sq N h u + 2 * (h * ∑ i : ZMod N, ⟪u i, v i⟫_ℝ) + periodicMagL2Sq N h v := by
      simp only [periodicMagL2Sq_def, Pi.add_apply, norm_add_sq_real, Finset.sum_add_distrib,
        ← Finset.mul_sum]; ring
    have hcs := (abs_le.mp (abs_sum_inner_le_l2 N hh u v)).2
    rw [periodicMagL2Norm_def, periodicMagL2Norm_def] at hcs
    rw [hexp, add_sq, periodicMagL2Norm_def, periodicMagL2Norm_def,
      Real.sq_sqrt (periodicMagL2Sq_nonneg N hh u), Real.sq_sqrt (periodicMagL2Sq_nonneg N hh v)]
    linarith
  exact Real.sqrt_le_iff.mpr
    ⟨add_nonneg (periodicMagL2Norm_nonneg _ _ _) (periodicMagL2Norm_nonneg _ _ _), hsq⟩

/-- Inverse inequality bounding `discreteDirichletEnergy1D` by `(4 / h^2) * periodicMagL2Sq`. -/
theorem discreteDirichletEnergy1D_le_inv_sq_l2 (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 < h)
    (u : ZMod N → MagVec) :
    discreteDirichletEnergy1D N h u ≤ (4 / h ^ 2) * periodicMagL2Sq N h u := by
  have hs : ∑ i : ZMod N, ‖u (i + 1)‖ ^ 2 = ∑ i : ZMod N, ‖u i‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun _ ↦ rfl
  have hsum : ∑ i : ZMod N, ‖u (i + 1) - u i‖ ^ 2 ≤ 4 * ∑ i : ZMod N, ‖u i‖ ^ 2 :=
    calc ∑ i : ZMod N, ‖u (i + 1) - u i‖ ^ 2 ≤
          ∑ i : ZMod N, 2 * (‖u (i + 1)‖ ^ 2 + ‖u i‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ by
            have ha := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u (i + 1)) (u i)) 2
            linarith [sq_nonneg (‖u (i + 1)‖ - ‖u i‖), add_sq ‖u (i + 1)‖ ‖u i‖]
      _ = 4 * ∑ i : ZMod N, ‖u i‖ ^ 2 := by rw [← Finset.mul_sum, Finset.sum_add_distrib, hs]; ring
  rw [discreteDirichletEnergy1D_def, periodicMagL2Sq_def]; have hh_ne : h ≠ 0 := hh.ne'
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp)

/-- Discrete product rule for `discreteDirichletEnergy1D` of a pointwise cross product `u × v`. -/
theorem discreteDirichletEnergy1D_magCross_le (N : ℕ) [NeZero N] {h B_v B_gv : ℝ}
    (hh : 0 < h) (u v : ZMod N → MagVec) (hv : ∀ i : ZMod N, ‖v i‖ ≤ B_v)
    (hgv : ∀ i : ZMod N, ‖(1 / h) • (v (i + 1) - v i)‖ ≤ B_gv) :
    discreteDirichletEnergy1D N h (fun i ↦ magCross (u i) (v i)) ≤
      2 * B_v ^ 2 * discreteDirichletEnergy1D N h u + 2 * B_gv ^ 2 * periodicMagL2Sq N h u := by
  have hpt : ∀ i : ZMod N, ‖magCross (u (i + 1)) (v (i + 1)) - magCross (u i) (v i)‖ ^ 2 ≤
      2 * B_v ^ 2 * ‖u (i + 1) - u i‖ ^ 2 + 2 * B_gv ^ 2 * h ^ 2 * ‖u i‖ ^ 2 := fun i ↦ by
    have heq : magCross (u (i + 1)) (v (i + 1)) - magCross (u i) (v i) =
        magCross (u (i + 1) - u i) (v (i + 1)) + magCross (u i) (v (i + 1) - v i) := by
      rw [magCross_sub_left, magCross_sub_right]; abel
    have hgv_i : ‖v (i + 1) - v i‖ ≤ B_gv * h := by
      have h1 := hgv i; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hh)] at h1
      exact (by field_simp [hh.ne'] : ‖v (i + 1) - v i‖ = h * (1 / h * ‖v (i + 1) - v i‖)) ▸
        (mul_le_mul_of_nonneg_left h1 hh.le).trans_eq (by ring)
    have hn : ‖magCross (u (i + 1) - u i) (v (i + 1)) + magCross (u i) (v (i + 1) - v i)‖ ≤
        B_v * ‖u (i + 1) - u i‖ + B_gv * h * ‖u i‖ := by
      linarith [(norm_magCross_le (u (i + 1) - u i) (v (i + 1))).trans
          (mul_le_mul_of_nonneg_left (hv (i + 1)) (norm_nonneg _)),
        (norm_magCross_le (u i) (v (i + 1) - v i)).trans
          (mul_le_mul_of_nonneg_left hgv_i (norm_nonneg _)),
        norm_add_le (magCross (u (i + 1) - u i) (v (i + 1))) (magCross (u i) (v (i + 1) - v i))]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [heq]; linarith [sq_nonneg (B_v * ‖u (i + 1) - u i‖ - B_gv * h * ‖u i‖),
      add_sq (B_v * ‖u (i + 1) - u i‖) (B_gv * h * ‖u i‖),
      sub_sq (B_v * ‖u (i + 1) - u i‖) (B_gv * h * ‖u i‖),
      show 2 * (B_v * ‖u (i + 1) - u i‖) ^ 2 + 2 * (B_gv * h * ‖u i‖) ^ 2 =
        2 * B_v ^ 2 * ‖u (i + 1) - u i‖ ^ 2 + 2 * B_gv ^ 2 * h ^ 2 * ‖u i‖ ^ 2 by ring]
  rw [discreteDirichletEnergy1D_def, discreteDirichletEnergy1D_def, periodicMagL2Sq_def]
  have hsum := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i).trans_eq (by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
  have hh_ne : h ≠ 0 := hh.ne'
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp)

private lemma inner_self_magCross_self_right (a b : MagVec) : ⟪a, magCross b a⟫_ℝ = 0 := by
  simp only [inner_magVec, magCross_apply_zero, magCross_apply_one, magCross_apply_two]; ring

/-- Periodic summation by parts rewriting `⟪u, w × Δ_h u⟫` via forward differences. -/
theorem sum_inner_magCross_lap_eq_grad (N : ℕ) [NeZero N] (h : ℝ)
    (u w : ZMod N → MagVec) :
    h * ∑ i : ZMod N, ⟪u i, magCross (w i) (periodicMagLap1D N h u i)⟫_ℝ =
      h * ∑ i : ZMod N, ⟪u i, magCross ((1 / h) • (w i - w (i + 1)))
        ((1 / h) • (u (i + 1) - u i))⟫_ℝ := by
  have h1 : ∀ i : ZMod N, ⟪u i, magCross (w i) (periodicMagLap1D N h u i)⟫_ℝ =
      (1 / h ^ 2) * (⟪u i, magCross (w i) (u (i + 1))⟫_ℝ +
        ⟪u i, magCross (w i) (u (i - 1))⟫_ℝ) := fun i ↦ by
    rw [periodicMagLap1D_eq_stencil, magCross_smul_right, real_inner_smul_right,
      show u (i + 1) - (2 : ℝ) • u i + u (i - 1) = (u (i + 1) + u (i - 1)) - (2 : ℝ) • u i
        by abel,
      magCross_sub_right, magCross_add_right, magCross_smul_right, inner_sub_right,
      inner_add_right, real_inner_smul_right, inner_self_magCross_self_right, mul_zero, sub_zero]
  have hshift : ∑ i : ZMod N, ⟪u i, magCross (w i) (u (i - 1))⟫_ℝ =
      -∑ i : ZMod N, ⟪u i, magCross (w (i + 1)) (u (i + 1))⟫_ℝ := by
    have hs : ∑ i : ZMod N, ⟪u i, magCross (w i) (u (i - 1))⟫_ℝ =
        ∑ i : ZMod N, ⟪u (i + 1), magCross (w (i + 1)) (u i)⟫_ℝ :=
      (Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun j ↦ by
        change ⟪u (j + 1), magCross (w (j + 1)) (u j)⟫_ℝ =
          ⟪u (j + 1), magCross (w (j + 1)) (u ((j + 1) - 1))⟫_ℝ; rw [add_sub_cancel_right]).symm
    rw [hs, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [inner_magVec, magCross_apply_zero, magCross_apply_one, magCross_apply_two]; ring
  have hsum : ∑ i : ZMod N, ⟪u i, magCross (w i) (periodicMagLap1D N h u i)⟫_ℝ =
      (1 / h ^ 2) * ∑ i : ZMod N, ⟪u i, magCross (w i - w (i + 1)) (u (i + 1) - u i)⟫_ℝ := by
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, hshift, ← sub_eq_add_neg,
      ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [magCross_sub_left, magCross_sub_right, magCross_sub_right, inner_sub_right,
      inner_sub_right, inner_sub_right, inner_self_magCross_self_right,
      inner_self_magCross_self_right, sub_zero, sub_zero]
  have hrhs : ∑ i : ZMod N, ⟪u i, magCross ((1 / h) • (w i - w (i + 1)))
        ((1 / h) • (u (i + 1) - u i))⟫_ℝ =
      (1 / h ^ 2) * ∑ i : ZMod N, ⟪u i, magCross (w i - w (i + 1)) (u (i + 1) - u i)⟫_ℝ := by
    simp_rw [magCross_smul_left, magCross_smul_right, real_inner_smul_right, ← Finset.mul_sum]; ring
  rw [hsum, hrhs]

/-- Discrete 1D periodic Agmon/Sobolev embedding `L^∞_h` bound in terms of `L^2_h` and `H^1_h`. -/
theorem discrete_sobolev_linf_sq_le (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 < h)
    (u : ZMod N → MagVec) (j : ZMod N) :
    ((N : ℝ) * h) * ‖u j‖ ^ 2 ≤ periodicMagL2Sq N h u +
      2 * ((N : ℝ) * h) * Real.sqrt (periodicMagL2Sq N h u * discreteDirichletEnergy1D N h u) := by
  let F : ZMod N → ℝ := fun r ↦ ‖u (r + 1) - u r‖ * (‖u (r + 1)‖ + ‖u r‖)
  have hstep : ∀ i : ZMod N, ‖u j‖ ^ 2 - ‖u i‖ ^ 2 ≤ ∑ r : ZMod N, F r := fun i ↦ by
    let d : ℕ := (j - i).val; have hd_lt : d < N := ZMod.val_lt (j - i)
    let g : ℕ → ZMod N := fun t ↦ i + (t : ZMod N)
    have htel : ‖u j‖ ^ 2 - ‖u i‖ ^ 2 = ∑ t ∈ Finset.range d,
        (‖u (g (t + 1))‖ ^ 2 - ‖u (g t)‖ ^ 2) := by
      rw [← (by simp [g, d] : g d = j), Finset.sum_range_sub (fun t ↦ ‖u (g t)‖ ^ 2) d]
      simp [g]
    have hle : ∑ t ∈ Finset.range d, (‖u (g (t + 1))‖ ^ 2 - ‖u (g t)‖ ^ 2) ≤
        ∑ t ∈ Finset.range d, F (g t) := Finset.sum_le_sum fun t _ ↦ by
      rw [show g (t + 1) = g t + 1 by simp [g, Nat.cast_add, add_assoc]]
      refine (le_abs_self _).trans ?_
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
    have hinj : Set.InjOn g (Finset.range d) := fun a ha b hb hab ↦ by
      rw [Finset.coe_range, Set.mem_Iio] at ha hb
      have hva := congrArg ZMod.val (add_left_cancel hab)
      rwa [ZMod.val_natCast_of_lt (lt_trans ha hd_lt),
        ZMod.val_natCast_of_lt (lt_trans hb hd_lt)] at hva
    have himg : ∑ r ∈ (Finset.range d).image g, F r = ∑ t ∈ Finset.range d, F (g t) :=
      Finset.sum_image (fun a ha b hb ↦ hinj ha hb)
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := F)
      (Finset.subset_univ ((Finset.range d).image g))
      (fun r _ _ ↦ mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    exact htel ▸ hle.trans (himg ▸ hsub)
  have hsum : (N : ℝ) * ‖u j‖ ^ 2 ≤ ∑ i : ZMod N, ‖u i‖ ^ 2 + (N : ℝ) * ∑ r : ZMod N, F r := by
    have h1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hstep i)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul] at h1; linarith
  have hcs : ∑ r : ZMod N, F r ≤
      2 * Real.sqrt (periodicMagL2Sq N h u * discreteDirichletEnergy1D N h u) := by
    have hsq : (∑ r : ZMod N, F r) ^ 2 ≤
        4 * (periodicMagL2Sq N h u * discreteDirichletEnergy1D N h u) := by
      have hsc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod N))
        (fun r ↦ ‖u (r + 1) - u r‖) (fun r ↦ ‖u (r + 1)‖ + ‖u r‖)
      have hs : ∑ r : ZMod N, ‖u (r + 1)‖ ^ 2 = ∑ r : ZMod N, ‖u r‖ ^ 2 :=
        Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun _ ↦ rfl
      have hnorm_sum : ∑ r : ZMod N, (‖u (r + 1)‖ + ‖u r‖) ^ 2 ≤ 4 * ∑ r : ZMod N, ‖u r‖ ^ 2 :=
        calc ∑ r : ZMod N, (‖u (r + 1)‖ + ‖u r‖) ^ 2 ≤
              ∑ r : ZMod N, 2 * (‖u (r + 1)‖ ^ 2 + ‖u r‖ ^ 2) := Finset.sum_le_sum fun r _ ↦ by
                linarith [sq_nonneg (‖u (r + 1)‖ - ‖u r‖), add_sq ‖u (r + 1)‖ ‖u r‖,
                  sub_sq ‖u (r + 1)‖ ‖u r‖]
          _ = 4 * ∑ r : ZMod N, ‖u r‖ ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, hs]; ring
      rw [periodicMagL2Sq_def, discreteDirichletEnergy1D_def]
      exact (hsc.trans (mul_le_mul_of_nonneg_left hnorm_sum
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).trans_eq (by field_simp [hh.ne'])
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)])
  have hmul := mul_le_mul_of_nonneg_left hsum hh.le
  have hm3 := mul_le_mul_of_nonneg_left hcs (mul_nonneg (Nat.cast_nonneg N) hh.le)
  rw [periodicMagL2Sq_def] at hm3 ⊢; linarith

/-- Repaired one-step discrete-`L^2_h` error bound for the 1D periodic trapezoidal Crank–Nicolson
scheme under the mesh-dependent CFL restriction `dt * (4 * B_m / h ^ 2 + B_lap + 1) ≤ 1 / 2`. -/
theorem trapezoidalCN_oneStep_l2_bound_of_cfl {N : ℕ} [NeZero N] {h dt B_m B_lap : ℝ}
    (hh : 0 < h) (hdt : 0 < dt) {mCurr mNext mExCurr mExNext : ZMod N → MagVec}
    (hstep : IsTrapezoidalCNStep1D N h dt mCurr mNext)
    (hmCurr : ∀ i : ZMod N, ‖mCurr i‖ ≤ B_m) (hmNext : ∀ i : ZMod N, ‖mNext i‖ ≤ B_m)
    (hmExCurr : ∀ i : ZMod N, ‖periodicMagLap1D N h mExCurr i‖ ≤ B_lap)
    (hmExNext : ∀ i : ZMod N, ‖periodicMagLap1D N h mExNext i‖ ≤ B_lap)
    (hcfl : dt * (4 * B_m / h ^ 2 + B_lap + 1) ≤ 1 / 2) :
    let L_h : ℝ := 4 * B_m / h ^ 2 + B_lap + 1
    let eCurr : ZMod N → MagVec := mCurr - mExCurr
    let eNext : ZMod N → MagVec := mNext - mExNext
    let τDiv : ZMod N → MagVec :=
      fun i ↦ (1 / dt) • trapezoidalCNResidual1D N h dt mExCurr mExNext i
    periodicMagL2Sq N h eNext ≤
      (1 + 8 * L_h * dt) * periodicMagL2Sq N h eCurr + 6 * dt * periodicMagL2Sq N h τDiv := by
  intro L_h eCurr eNext τDiv
  have hBm : 0 ≤ B_m := le_trans (norm_nonneg _) (hmCurr 0)
  have hBlap : 0 ≤ B_lap := le_trans (norm_nonneg _) (hmExCurr 0)
  have hLh : 1 ≤ L_h := by
    dsimp only [L_h]; have := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hBm) (sq_nonneg h)
    linarith
  have hA : ∀ (m mEx : ZMod N → MagVec), (∀ i, ‖m i‖ ≤ B_m) →
      (∀ i, ‖periodicMagLap1D N h mEx i‖ ≤ B_lap) →
      periodicMagL2Norm N h (fun i ↦ magCross (m i) (periodicMagLap1D N h (m - mEx) i) +
        magCross ((m - mEx) i) (periodicMagLap1D N h mEx i)) ≤
        L_h * periodicMagL2Norm N h (m - mEx) := fun m mEx hm hmEx ↦ by
    let f : ZMod N → MagVec := fun i ↦ magCross (m i) (periodicMagLap1D N h (m - mEx) i)
    let g : ZMod N → MagVec := fun i ↦ magCross ((m - mEx) i) (periodicMagLap1D N h mEx i)
    have hf : periodicMagL2Norm N h f ≤ (4 * B_m / h ^ 2) * periodicMagL2Norm N h (m - mEx) := by
      refine Real.sqrt_le_iff.mpr
        ⟨mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hBm) (sq_nonneg h))
          (periodicMagL2Norm_nonneg _ _ _), ?_⟩
      have h1 : periodicMagL2Sq N h f ≤
          B_m ^ 2 * periodicMagL2Sq N h (periodicMagLap1D N h (m - mEx)) := by
        simp only [periodicMagL2Sq_def, f]; rw [mul_left_comm (B_m ^ 2) h _]
        refine mul_le_mul_of_nonneg_left (by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
          have hb := (norm_magCross_le (m i) (periodicMagLap1D N h (m - mEx) i)).trans
            (mul_le_mul_of_nonneg_right (hm i) (norm_nonneg _))
          have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hBm (norm_nonneg _))).mpr hb
          rwa [mul_pow] at hsq) hh.le
      rw [mul_pow, periodicMagL2Norm_def, Real.sq_sqrt (periodicMagL2Sq_nonneg N hh.le _)]
      exact (h1.trans (mul_le_mul_of_nonneg_left (periodicMagL2Sq_periodicMagLap1D_le N hh.le
        (m - mEx)) (sq_nonneg _))).trans_eq (by ring)
    have hg : periodicMagL2Norm N h g ≤ B_lap * periodicMagL2Norm N h (m - mEx) := by
      refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hBlap (periodicMagL2Norm_nonneg _ _ _), ?_⟩
      rw [mul_pow, periodicMagL2Norm_def, Real.sq_sqrt (periodicMagL2Sq_nonneg N hh.le _),
        periodicMagL2Sq_def, periodicMagL2Sq_def, mul_left_comm (B_lap ^ 2) h _]
      refine mul_le_mul_of_nonneg_left (by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        have hb : ‖magCross ((m - mEx) i) (periodicMagLap1D N h mEx i)‖ ≤
            B_lap * ‖(m - mEx) i‖ := by
          rw [mul_comm]
          exact (norm_magCross_le _ _).trans (mul_le_mul_of_nonneg_left (hmEx i) (norm_nonneg _))
        have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hBlap (norm_nonneg _))).mpr hb
        rwa [mul_pow] at hsq) hh.le
    exact ((periodicMagL2Norm_add_le N hh.le f g).trans (add_le_add hf hg)).trans (by
      have hl : (4 * B_m / h ^ 2 + B_lap) ≤ L_h := by dsimp only [L_h]; linarith
      exact (mul_le_mul_of_nonneg_right hl (periodicMagL2Norm_nonneg _ _ _)).trans_eq' (by ring))
  let A1 : ZMod N → MagVec := fun i ↦ magCross (mNext i) (periodicMagLap1D N h eNext i) +
    magCross (eNext i) (periodicMagLap1D N h mExNext i)
  let A0 : ZMod N → MagVec := fun i ↦ magCross (mCurr i) (periodicMagLap1D N h eCurr i) +
    magCross (eCurr i) (periodicMagLap1D N h mExCurr i)
  have hrel : eNext + (dt / 2) • A1 = eCurr - (dt / 2) • A0 - dt • τDiv := by
    ext i c; have h1 := congrArg (fun v : MagVec ↦ v c)
      (trapezoidalCN_error_eq (mExCurr := mExCurr) (mExNext := mExNext) hstep i)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, A1, A0, τDiv, eCurr, eNext] at h1 ⊢
    have hdt_ne : dt ≠ 0 := hdt.ne'; field_simp at h1 ⊢; linarith
  have hLHS : periodicMagL2Norm N h eNext - (dt / 2) * periodicMagL2Norm N h A1 ≤
      periodicMagL2Norm N h (eNext + (dt / 2) • A1) := by
    have h1 := periodicMagL2Norm_add_le N hh.le (eNext + (dt / 2) • A1) ((-(dt / 2)) • A1)
    rw [show (eNext + (dt / 2) • A1) + (-(dt / 2)) • A1 = eNext by ext i c; simp,
      periodicMagL2Norm_smul, abs_neg, abs_of_pos (half_pos hdt)] at h1; linarith
  have hRHS : periodicMagL2Norm N h (eCurr - (dt / 2) • A0 - dt • τDiv) ≤
      periodicMagL2Norm N h eCurr + (dt / 2) * periodicMagL2Norm N h A0 +
        dt * periodicMagL2Norm N h τDiv := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    have h1 := periodicMagL2Norm_add_le N hh.le (eCurr + -((dt / 2) • A0)) (-(dt • τDiv))
    have h2 := periodicMagL2Norm_add_le N hh.le eCurr (-((dt / 2) • A0))
    have hn1 : periodicMagL2Norm N h (-((dt / 2) • A0)) = (dt / 2) * periodicMagL2Norm N h A0 := by
      rw [show -((dt / 2) • A0) = (-(dt / 2)) • A0 by ext i c; simp,
        periodicMagL2Norm_smul, abs_neg, abs_of_pos (half_pos hdt)]
    have hn2 : periodicMagL2Norm N h (-(dt • τDiv)) = dt * periodicMagL2Norm N h τDiv := by
      rw [show -(dt • τDiv) = (-dt) • τDiv by ext i c; simp,
        periodicMagL2Norm_smul, abs_neg, abs_of_pos hdt]
    linarith
  have hscal := oneStep_l2_scalar_alg hdt hLh hcfl
    (periodicMagL2Norm_nonneg N h eCurr) (periodicMagL2Norm_nonneg N h eNext)
    (periodicMagL2Norm_nonneg N h τDiv)
    (hA mCurr mExCurr hmCurr hmExCurr) (hA mNext mExNext hmNext hmExNext)
    (hLHS.trans (hrel ▸ hRHS))
  rwa [periodicMagL2Norm_def, periodicMagL2Norm_def, periodicMagL2Norm_def,
    Real.sq_sqrt (periodicMagL2Sq_nonneg N hh.le _),
    Real.sq_sqrt (periodicMagL2Sq_nonneg N hh.le _),
    Real.sq_sqrt (periodicMagL2Sq_nonneg N hh.le _)] at hscal

end Papers.arxiv_2603_17477
