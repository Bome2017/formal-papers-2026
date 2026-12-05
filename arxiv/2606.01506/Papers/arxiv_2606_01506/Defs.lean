module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaguang Yang, "An arc-search BFGS algorithm
   for unconstrained nonlinear optimization problems", arXiv:2606.01506,
   https://arxiv.org/abs/2606.01506v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import PaperLib.Optimization.FirstOrder.Zoutendijk
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Core Definitions and Identities for the Arc-Search BFGS Method

Core mathematical definitions, algebraic identities, parameter selection ranges, Wolfe conditions,
algorithmic execution structure, and Section 4 implementation heuristics for the arc-search BFGS
method on `EuclideanSpace ℝ ι` (`arXiv:2606.01506v1`, `arcBFGS.tex`).

## Main declarations

* **Descent direction & arc step**: `IsDescentDirection`, `arcStep` (`arcBFGS.tex:200-202,295`).
* **Convex secant combination & range parameters**: `secantVecZ`, `secantVecZMinus`,
  `gammaCheck`, `gammaQuadDisc`, `gammaQuadDiscStable`, `gammaQuadDisc_eq_stable`,
  `gammaQuadDiscStable_nonneg`, `gammaQuadRootMinus`, `gammaQuadRootPlus`,
  `gammaQuadRootMinusRaw`, `gammaQuadRootMinusRaw_eq`, `InGammaRange`,
  `InGammaRangeOriginal` (`arcBFGS.tex:264,343,349-370,375-377,392`).
* **Curvature bounds, arc-Wolfe & search angles**: `CurvatureLowerCondition`,
  `CurvatureUpperCondition`, `SatisfiesSecantBounds`, `SatisfiesArcWolfe`, `cosSearchAngle`,
  `cosStepAngle`, `cosSearchAngle_sq_mul_norm_grad_sq` (`arcBFGS.tex:416-420,482-489,703`).
* **Algorithm 1 execution trace**: `IsArcBFGSRun` (`arcBFGS.tex:380-400`).
* **Section 4 adaptive heuristics**: `adaptiveLowerGamma`, `adaptiveBoundsM`, `adaptiveGamma`,
  `adjustedDDot`, `adaptiveGamma_mem_Icc`, `adjustedDDot_eq_zero`, `norm_adjustedDDot_le`
  (`arcBFGS.tex:858-936`).

## Source correspondence

Read against `arcBFGS.tex` (`arXiv:2606.01506v1`):
* Definition (`arcBFGS.tex:200-202`): `IsDescentDirection`.
* Eq. `\ref{updateX}` (`arcBFGS.tex:295`): `arcStep`.
* Eq. `\ref{zk}` (`arcBFGS.tex:264`) and Algorithm 1 line 392: `secantVecZ`, `secantVecZMinus`.
* Eq. `\ref{gammak}` (`arcBFGS.tex:343`): `gammaCheck`.
* Eqs. `\ref{gamma4}`, `\ref{gamma}`, and Remark (`arcBFGS.tex:349-377`): `gammaQuadDisc`,
  `gammaQuadDiscStable`, `gammaQuadRootMinus`, `gammaQuadRootPlus`, `InGammaRange`,
  `InGammaRangeOriginal`.
* Algorithm 1 (`\label{newAlgo}`, `arcBFGS.tex:380-400`): `IsArcBFGSRun`.
* Eqs. `\ref{C1}`, `\ref{C2}` (`arcBFGS.tex:416-420`): `SatisfiesArcWolfe`.
* Eqs. `\ref{conditions}`, `\ref{conditionsA}` (`arcBFGS.tex:482-490`):
  `CurvatureLowerCondition`, `CurvatureUpperCondition`, `SatisfiesSecantBounds`.
* Eq. `\ref{cosTheta}` (`arcBFGS.tex:703`): `cosSearchAngle`, `cosStepAngle`.
* Section 4 (`\ref{lowerB}`, Algorithm 2 `\ref{mMAlg}`, `\ref{gamma_adj}`, `\ref{dotdk_adj}`,
  `arcBFGS.tex:858-936`): `adaptiveLowerGamma`, `adaptiveBoundsM`, `adaptiveGamma`,
  `adjustedDDot`.

## Formalization Notes

* Algorithm 1 line 392 prints `z^k = γ_k s^k - (1 - γ_k) y^k` (`secantVecZMinus`) instead of
  `z^k = γ_k s^k + (1 - γ_k) y^k` (`secantVecZ`, Eq. `\ref{zk}`); `IsArcBFGSRun` uses
  `secantVecZ`.
* Eq. `\ref{gamma}` (`InGammaRangeOriginal`) writes `γ_k ∈ [0, 1]` on the middle branch
  `s^T s = y^T s`, whereas `InGammaRange` enforces `max 0 (gammaQuadRootMinus M s y) ≤ γ ≤ 1`.
-/

public section

open scoped Gradient InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2606_01506

/-! ### 1. Descent Direction and Arc-Search Update -/

section DescentAndArcStep

variable {ι : Type*}

/-- A search direction `d` is a **descent direction** for `f` at `x` when `⟪∇ f x, d⟫_ℝ < 0`. -/
def IsDescentDirection [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x d : EuclideanSpace ℝ ι) : Prop :=
  ⟪∇ f x, d⟫_ℝ < 0

/-- Definitional unfolding of `IsDescentDirection`. -/
theorem isDescentDirection_def [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x d : EuclideanSpace ℝ ι) :
    IsDescentDirection f x d = (⟪∇ f x, d⟫_ℝ < 0) := by rfl

@[simp, grind =]
theorem isDescentDirection_iff [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x d : EuclideanSpace ℝ ι) :
    IsDescentDirection f x d ↔ ⟪∇ f x, d⟫_ℝ < 0 := Iff.rfl

/-- Any descent direction `d` is nonzero. -/
theorem IsDescentDirection.ne_zero [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ}
    {x d : EuclideanSpace ℝ ι} (h : IsDescentDirection f x d) : d ≠ 0 := by
  intro hd
  rw [isDescentDirection_iff, hd, inner_zero_right] at h
  exact lt_irrefl 0 h

/-- At a point admitting a descent direction, the gradient `∇ f x` is nonzero. -/
theorem IsDescentDirection.grad_ne_zero [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ}
    {x d : EuclideanSpace ℝ ι} (h : IsDescentDirection f x d) : ∇ f x ≠ 0 := by
  intro hg
  rw [isDescentDirection_iff, hg, inner_zero_left] at h
  exact lt_irrefl 0 h

/-- **Arc-search step** along search direction `d` and curvature approximation `dDot`:
`x + sin α • d - (1 - cos α) • dDot`. -/
noncomputable def arcStep
    (x d dDot : EuclideanSpace ℝ ι) (α : ℝ) : EuclideanSpace ℝ ι :=
  x + Real.sin α • d - (1 - Real.cos α) • dDot

/-- Definitional unfolding of `arcStep`. -/
theorem arcStep_def (x d dDot : EuclideanSpace ℝ ι) (α : ℝ) :
    arcStep x d dDot α = x + Real.sin α • d - (1 - Real.cos α) • dDot := by rfl

@[simp, grind =]
theorem arcStep_apply (x d dDot : EuclideanSpace ℝ ι) (α : ℝ) (i : ι) :
    (arcStep x d dDot α).ofLp i =
      x.ofLp i + Real.sin α * d.ofLp i - (1 - Real.cos α) * dDot.ofLp i := by
  simp [arcStep_def]

@[simp, grind =]
theorem arcStep_zero (x d dDot : EuclideanSpace ℝ ι) :
    arcStep x d dDot 0 = x := by
  simp [arcStep_def]

/-- Increment `arcStep x d dDot α - x` expressed as the trig combination along `d` and `dDot`. -/
theorem arcStep_sub_self (x d dDot : EuclideanSpace ℝ ι) (α : ℝ) :
    arcStep x d dDot α - x = Real.sin α • d - (1 - Real.cos α) • dDot := by
  rw [arcStep_def, add_sub_assoc, add_sub_cancel_left]

end DescentAndArcStep

/-! ### 2. Convex Secant Combination and Adaptive Parameter Bounds -/

section SecantBasic

variable {ι : Type*}

/-- Modified secant vector `z = γ • s + (1 - γ) • y` interpolating between `y` and `s`. -/
def secantVecZ (γ : ℝ) (s y : ι → ℝ) : ι → ℝ :=
  γ • s + (1 - γ) • y

/-- Definitional unfolding of `secantVecZ`. -/
theorem secantVecZ_def (γ : ℝ) (s y : ι → ℝ) :
    secantVecZ γ s y = γ • s + (1 - γ) • y := by rfl

@[simp, grind =]
theorem secantVecZ_apply (γ : ℝ) (s y : ι → ℝ) (i : ι) :
    secantVecZ γ s y i = γ * s i + (1 - γ) * y i := by rfl

@[simp, grind =]
theorem secantVecZ_zero (s y : ι → ℝ) : secantVecZ 0 s y = y := by
  simp [secantVecZ_def]

@[simp, grind =]
theorem secantVecZ_one (s y : ι → ℝ) : secantVecZ 1 s y = s := by
  simp [secantVecZ_def]

/-- Alternative-sign secant expression `γ • s - (1 - γ) • y` contrasting with the convex
combination `secantVecZ γ s y = γ • s + (1 - γ) • y`. -/
def secantVecZMinus (γ : ℝ) (s y : ι → ℝ) : ι → ℝ :=
  γ • s - (1 - γ) • y

/-- Definitional unfolding of `secantVecZMinus`. -/
theorem secantVecZMinus_def (γ : ℝ) (s y : ι → ℝ) :
    secantVecZMinus γ s y = γ • s - (1 - γ) • y := by rfl

@[simp, grind =]
theorem secantVecZMinus_apply (γ : ℝ) (s y : ι → ℝ) (i : ι) :
    secantVecZMinus γ s y i = γ * s i - (1 - γ) * y i := by rfl

end SecantBasic

section SecantAndGamma

variable {ι : Type*} [Fintype ι]

/-- Inner product of `secantVecZ γ s y` with `s`. -/
theorem secantVecZ_dotProduct_right (γ : ℝ) (s y : ι → ℝ) :
    secantVecZ γ s y ⬝ᵥ s = γ * (s ⬝ᵥ s) + (1 - γ) * (y ⬝ᵥ s) := by
  rw [secantVecZ_def, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]

/-- Lower-curvature threshold parameter `\check{γ}_k` for lower bound `m`. -/
noncomputable def gammaCheck (m : ℝ) (s y : ι → ℝ) : ℝ :=
  if s ⬝ᵥ s - y ⬝ᵥ s ≠ 0 then (m * (s ⬝ᵥ s) - y ⬝ᵥ s) / (s ⬝ᵥ s - y ⬝ᵥ s) else 0

/-- Definitional unfolding of `gammaCheck`. -/
theorem gammaCheck_def (m : ℝ) (s y : ι → ℝ) :
    gammaCheck m s y =
      if s ⬝ᵥ s - y ⬝ᵥ s ≠ 0 then (m * (s ⬝ᵥ s) - y ⬝ᵥ s) / (s ⬝ᵥ s - y ⬝ᵥ s) else 0 := by rfl

/-- Evaluation of `gammaCheck` when `s ⬝ᵥ s - y ⬝ᵥ s ≠ 0`. -/
theorem gammaCheck_of_ne {m : ℝ} {s y : ι → ℝ} (h : s ⬝ᵥ s - y ⬝ᵥ s ≠ 0) :
    gammaCheck m s y = (m * (s ⬝ᵥ s) - y ⬝ᵥ s) / (s ⬝ᵥ s - y ⬝ᵥ s) := by
  rw [gammaCheck_def]
  exact ite_eq_left_iff.mpr fun hne ↦ (hne h).elim

/-- Evaluation of `gammaCheck` when `s ⬝ᵥ s = y ⬝ᵥ s`. -/
theorem gammaCheck_of_eq {m : ℝ} {s y : ι → ℝ} (h : s ⬝ᵥ s = y ⬝ᵥ s) :
    gammaCheck m s y = 0 := by
  have hsub : s ⬝ᵥ s - y ⬝ᵥ s = 0 := sub_eq_zero.mpr h
  rw [gammaCheck_def]
  exact ite_eq_right_iff.mpr fun hne ↦ (hne hsub).elim

/-- Raw quadratic discriminant for the upper curvature inequality `‖z‖² ≤ M (z ⬝ᵥ s)`. -/
def gammaQuadDisc (M : ℝ) (s y : ι → ℝ) : ℝ :=
  ((s - y) ⬝ᵥ (M • s - 2 • y)) ^ 2 - 4 * ((s - y) ⬝ᵥ (s - y)) * (y ⬝ᵥ (y - M • s))

/-- Definitional unfolding of `gammaQuadDisc`. -/
theorem gammaQuadDisc_def (M : ℝ) (s y : ι → ℝ) :
    gammaQuadDisc M s y =
      ((s - y) ⬝ᵥ (M • s - 2 • y)) ^ 2 - 4 * ((s - y) ⬝ᵥ (s - y)) * (y ⬝ᵥ (y - M • s)) := by
  rfl

/-- Numerically stable form of the quadratic discriminant for the upper curvature inequality. -/
def gammaQuadDiscStable (M : ℝ) (s y : ι → ℝ) : ℝ :=
  (M * (s ⬝ᵥ (s - y))) ^ 2 + 4 * (M - 1) * ((s ⬝ᵥ s) * (y ⬝ᵥ y) - (y ⬝ᵥ s) ^ 2)

/-- Definitional unfolding of `gammaQuadDiscStable`. -/
theorem gammaQuadDiscStable_def (M : ℝ) (s y : ι → ℝ) :
    gammaQuadDiscStable M s y =
      (M * (s ⬝ᵥ (s - y))) ^ 2 + 4 * (M - 1) * ((s ⬝ᵥ s) * (y ⬝ᵥ y) - (y ⬝ᵥ s) ^ 2) := by
  rfl

/-- Algebraic equivalence between the raw and numerically stable quadratic discriminants. -/
theorem gammaQuadDisc_eq_stable (M : ℝ) (s y : ι → ℝ) :
    gammaQuadDisc M s y = gammaQuadDiscStable M s y := by
  rw [gammaQuadDisc_def, gammaQuadDiscStable_def]
  have h1 : (s - y) ⬝ᵥ (M • s - 2 • y) = M * (s ⬝ᵥ s) - (M + 2) * (y ⬝ᵥ s) + 2 * (y ⬝ᵥ y) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul, nsmul_eq_mul,
      dotProduct_comm s y, Nat.cast_ofNat]
    ring
  have h2 : (s - y) ⬝ᵥ (s - y) = (s ⬝ᵥ s) - 2 * (y ⬝ᵥ s) + (y ⬝ᵥ y) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm s y]
    ring
  have h3 : y ⬝ᵥ (y - M • s) = (y ⬝ᵥ y) - M * (y ⬝ᵥ s) := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have h4 : s ⬝ᵥ (s - y) = (s ⬝ᵥ s) - (y ⬝ᵥ s) := by
    rw [dotProduct_sub, dotProduct_comm s y]
  rw [h1, h2, h3, h4]
  ring

/-- Nonnegativity of `gammaQuadDiscStable` whenever `1 ≤ M`, by Cauchy–Schwarz. -/
theorem gammaQuadDiscStable_nonneg {M : ℝ} (hM : 1 ≤ M) (s y : ι → ℝ) :
    0 ≤ gammaQuadDiscStable M s y := by
  rw [gammaQuadDiscStable_def]
  have hcs : (y ⬝ᵥ s) ^ 2 ≤ (s ⬝ᵥ s) * (y ⬝ᵥ y) := by
    simpa [dotProduct, pow_two, mul_comm] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) y s
  have hsq : 0 ≤ (M * (s ⬝ᵥ (s - y))) ^ 2 := sq_nonneg _
  have hterm : 0 ≤ 4 * (M - 1) * ((s ⬝ᵥ s) * (y ⬝ᵥ y) - (y ⬝ᵥ s) ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hM)) (sub_nonneg.mpr hcs)
  linarith

/-- Smaller quadratic root `\underline{γ}_k` computed via `gammaQuadDiscStable` (or `0` when
`s = y`). -/
noncomputable def gammaQuadRootMinus (M : ℝ) (s y : ι → ℝ) : ℝ := by
  classical
  exact if s = y then 0
  else ((s - y) ⬝ᵥ (M • s - 2 • y) - Real.sqrt (gammaQuadDiscStable M s y)) /
    (2 * ((s - y) ⬝ᵥ (s - y)))

/-- Definitional unfolding of `gammaQuadRootMinus`. -/
theorem gammaQuadRootMinus_def (M : ℝ) (s y : ι → ℝ) :
    gammaQuadRootMinus M s y =
      by classical
         exact if s = y then 0
         else ((s - y) ⬝ᵥ (M • s - 2 • y) - Real.sqrt (gammaQuadDiscStable M s y)) /
           (2 * ((s - y) ⬝ᵥ (s - y))) := by rfl

@[simp, grind =]
theorem gammaQuadRootMinus_self (M : ℝ) (s : ι → ℝ) :
    gammaQuadRootMinus M s s = 0 := by
  classical simp [gammaQuadRootMinus_def]

/-- Evaluation of `gammaQuadRootMinus` when `s ≠ y`. -/
theorem gammaQuadRootMinus_of_ne {M : ℝ} {s y : ι → ℝ} (h : s ≠ y) :
    gammaQuadRootMinus M s y =
      ((s - y) ⬝ᵥ (M • s - 2 • y) - Real.sqrt (gammaQuadDiscStable M s y)) /
        (2 * ((s - y) ⬝ᵥ (s - y))) := by
  rw [gammaQuadRootMinus_def]
  exact ite_eq_right_iff.mpr fun heq ↦ (h heq).elim

/-- Larger quadratic root `\overline{γ}_k` computed via `gammaQuadDiscStable` (or `0` when
`s = y`). -/
noncomputable def gammaQuadRootPlus (M : ℝ) (s y : ι → ℝ) : ℝ := by
  classical
  exact if s = y then 0
  else ((s - y) ⬝ᵥ (M • s - 2 • y) + Real.sqrt (gammaQuadDiscStable M s y)) /
    (2 * ((s - y) ⬝ᵥ (s - y)))

/-- Definitional unfolding of `gammaQuadRootPlus`. -/
theorem gammaQuadRootPlus_def (M : ℝ) (s y : ι → ℝ) :
    gammaQuadRootPlus M s y =
      by classical
         exact if s = y then 0
         else ((s - y) ⬝ᵥ (M • s - 2 • y) + Real.sqrt (gammaQuadDiscStable M s y)) /
           (2 * ((s - y) ⬝ᵥ (s - y))) := by rfl

@[simp, grind =]
theorem gammaQuadRootPlus_self (M : ℝ) (s : ι → ℝ) :
    gammaQuadRootPlus M s s = 0 := by
  classical simp [gammaQuadRootPlus_def]

/-- Evaluation of `gammaQuadRootPlus` when `s ≠ y`. -/
theorem gammaQuadRootPlus_of_ne {M : ℝ} {s y : ι → ℝ} (h : s ≠ y) :
    gammaQuadRootPlus M s y =
      ((s - y) ⬝ᵥ (M • s - 2 • y) + Real.sqrt (gammaQuadDiscStable M s y)) /
        (2 * ((s - y) ⬝ᵥ (s - y))) := by
  rw [gammaQuadRootPlus_def]
  exact ite_eq_right_iff.mpr fun heq ↦ (h heq).elim

/-- Smaller quadratic root computed via the raw discriminant `gammaQuadDisc`. -/
noncomputable def gammaQuadRootMinusRaw (M : ℝ) (s y : ι → ℝ) : ℝ := by
  classical
  exact if s = y then 0
  else ((s - y) ⬝ᵥ (M • s - 2 • y) - Real.sqrt (gammaQuadDisc M s y)) /
    (2 * ((s - y) ⬝ᵥ (s - y)))

/-- Definitional unfolding of `gammaQuadRootMinusRaw`. -/
theorem gammaQuadRootMinusRaw_def (M : ℝ) (s y : ι → ℝ) :
    gammaQuadRootMinusRaw M s y =
      by classical
         exact if s = y then 0
         else ((s - y) ⬝ᵥ (M • s - 2 • y) - Real.sqrt (gammaQuadDisc M s y)) /
           (2 * ((s - y) ⬝ᵥ (s - y))) := by rfl

/-- Equality between the raw and numerically stable lower quadratic roots. -/
theorem gammaQuadRootMinusRaw_eq (M : ℝ) (s y : ι → ℝ) :
    gammaQuadRootMinusRaw M s y = gammaQuadRootMinus M s y := by
  rw [gammaQuadRootMinusRaw_def, gammaQuadRootMinus_def, gammaQuadDisc_eq_stable]

/-- Repaired admissible interval condition for `γ` ensuring both lower and upper secant curvature
bounds. On the middle branch `s ⬝ᵥ s = y ⬝ᵥ s`, this enforces
`max 0 (gammaQuadRootMinus M s y) ≤ γ` (reducing to `0 ≤ γ ≤ 1` when `s = y`). -/
def InGammaRange (m M : ℝ) (s y : ι → ℝ) (γ : ℝ) : Prop :=
  if y ⬝ᵥ s < s ⬝ᵥ s then
    max (max 0 (gammaCheck m s y)) (gammaQuadRootMinus M s y) ≤ γ ∧ γ ≤ 1
  else
    max 0 (gammaQuadRootMinus M s y) ≤ γ ∧ γ ≤ 1

/-- Definitional unfolding of `InGammaRange`. -/
theorem inGammaRange_def (m M : ℝ) (s y : ι → ℝ) (γ : ℝ) :
    InGammaRange m M s y γ =
      if y ⬝ᵥ s < s ⬝ᵥ s then
        max (max 0 (gammaCheck m s y)) (gammaQuadRootMinus M s y) ≤ γ ∧ γ ≤ 1
      else
        max 0 (gammaQuadRootMinus M s y) ≤ γ ∧ γ ≤ 1 := by rfl

@[simp, grind =]
theorem inGammaRange_iff (m M : ℝ) (s y : ι → ℝ) (γ : ℝ) :
    InGammaRange m M s y γ ↔
      (y ⬝ᵥ s < s ⬝ᵥ s →
        max (max 0 (gammaCheck m s y)) (gammaQuadRootMinus M s y) ≤ γ ∧ γ ≤ 1) ∧
      (s ⬝ᵥ s ≤ y ⬝ᵥ s → max 0 (gammaQuadRootMinus M s y) ≤ γ ∧ γ ≤ 1) := by
  rw [inGammaRange_def]
  split_ifs with h
  · constructor
    · intro h1
      exact ⟨fun _ ↦ h1, fun hle ↦ (not_lt_of_ge hle h).elim⟩
    · intro h1
      exact h1.1 h
  · constructor
    · intro h1
      exact ⟨fun hlt ↦ (h hlt).elim, fun _ ↦ h1⟩
    · intro h1
      exact h1.2 (not_lt.mp h)

/-- Every `γ` satisfying `InGammaRange m M s y γ` lies in `[0, 1]`. -/
theorem InGammaRange.mem_Icc {m M : ℝ} {s y : ι → ℝ} {γ : ℝ}
    (h : InGammaRange m M s y γ) : γ ∈ Set.Icc 0 1 := by
  rw [inGammaRange_iff] at h
  rcases lt_or_ge (y ⬝ᵥ s) (s ⬝ᵥ s) with hlt | hle
  · have hbr := h.1 hlt
    exact ⟨le_trans (le_max_of_le_left (le_max_left _ _)) hbr.1, hbr.2⟩
  · have hbr := h.2 hle
    exact ⟨le_trans (le_max_left _ _) hbr.1, hbr.2⟩

/-- Unrepaired three-branch parameter range for `γ` whose middle branch `s ⬝ᵥ s = y ⬝ᵥ s` permits
all `γ ∈ [0, 1]` without enforcing `gammaQuadRootMinus M s y ≤ γ`. -/
def InGammaRangeOriginal (m M : ℝ) (s y : ι → ℝ) (γ : ℝ) : Prop :=
  if y ⬝ᵥ s < s ⬝ᵥ s then
    max (max 0 (gammaCheck m s y)) (gammaQuadRootMinus M s y) ≤ γ ∧ γ ≤ 1
  else if s ⬝ᵥ s = y ⬝ᵥ s then
    0 ≤ γ ∧ γ ≤ 1
  else
    max 0 (gammaQuadRootMinus M s y) ≤ γ ∧ γ ≤ 1

/-- Definitional unfolding of `InGammaRangeOriginal`. -/
theorem inGammaRangeOriginal_def (m M : ℝ) (s y : ι → ℝ) (γ : ℝ) :
    InGammaRangeOriginal m M s y γ =
      if y ⬝ᵥ s < s ⬝ᵥ s then
        max (max 0 (gammaCheck m s y)) (gammaQuadRootMinus M s y) ≤ γ ∧ γ ≤ 1
      else if s ⬝ᵥ s = y ⬝ᵥ s then
        0 ≤ γ ∧ γ ≤ 1
      else
        max 0 (gammaQuadRootMinus M s y) ≤ γ ∧ γ ≤ 1 := by rfl

@[simp, grind =]
theorem inGammaRangeOriginal_iff (m M : ℝ) (s y : ι → ℝ) (γ : ℝ) :
    InGammaRangeOriginal m M s y γ ↔
      (y ⬝ᵥ s < s ⬝ᵥ s →
        max (max 0 (gammaCheck m s y)) (gammaQuadRootMinus M s y) ≤ γ ∧ γ ≤ 1) ∧
      (s ⬝ᵥ s = y ⬝ᵥ s → 0 ≤ γ ∧ γ ≤ 1) ∧
      (s ⬝ᵥ s < y ⬝ᵥ s → max 0 (gammaQuadRootMinus M s y) ≤ γ ∧ γ ≤ 1) := by
  rw [inGammaRangeOriginal_def]
  split_ifs with h1 h2
  · refine ⟨fun h ↦ ⟨fun _ ↦ h, fun heq ↦ by linarith, fun hlt ↦ by linarith⟩,
      fun h ↦ h.1 h1⟩
  · refine ⟨fun h ↦ ⟨fun hlt ↦ by linarith, fun _ ↦ h, fun hlt ↦ by linarith⟩,
      fun h ↦ h.2.1 h2⟩
  · have hlt : s ⬝ᵥ s < y ⬝ᵥ s := lt_of_le_of_ne (not_lt.mp h1) h2
    refine ⟨fun h ↦ ⟨fun hgt ↦ by linarith, fun heq ↦ (h2 heq).elim, fun _ ↦ h⟩,
      fun h ↦ h.2.2 hlt⟩

end SecantAndGamma

/-! ### 3. Curvature Bounds, Arc-Search Wolfe Conditions, and Search Angles -/

section CurvatureWolfeAndAngles

variable {ι : Type*} [Fintype ι]

/-- Lower secant curvature bound `m * (s ⬝ᵥ s) ≤ z ⬝ᵥ s`. -/
def CurvatureLowerCondition (m : ℝ) (s z : ι → ℝ) : Prop :=
  m * (s ⬝ᵥ s) ≤ z ⬝ᵥ s

/-- Definitional unfolding of `CurvatureLowerCondition`. -/
theorem curvatureLowerCondition_def (m : ℝ) (s z : ι → ℝ) :
    CurvatureLowerCondition m s z = (m * (s ⬝ᵥ s) ≤ z ⬝ᵥ s) := by rfl

@[simp, grind =]
theorem curvatureLowerCondition_iff (m : ℝ) (s z : ι → ℝ) :
    CurvatureLowerCondition m s z ↔ m * (s ⬝ᵥ s) ≤ z ⬝ᵥ s := Iff.rfl

/-- Upper secant curvature bound `z ⬝ᵥ z ≤ M * (z ⬝ᵥ s)`. -/
def CurvatureUpperCondition (M : ℝ) (s z : ι → ℝ) : Prop :=
  z ⬝ᵥ z ≤ M * (z ⬝ᵥ s)

/-- Definitional unfolding of `CurvatureUpperCondition`. -/
theorem curvatureUpperCondition_def (M : ℝ) (s z : ι → ℝ) :
    CurvatureUpperCondition M s z = (z ⬝ᵥ z ≤ M * (z ⬝ᵥ s)) := by rfl

@[simp, grind =]
theorem curvatureUpperCondition_iff (M : ℝ) (s z : ι → ℝ) :
    CurvatureUpperCondition M s z ↔ z ⬝ᵥ z ≤ M * (z ⬝ᵥ s) := Iff.rfl

/-- Combined secant curvature bounds `m * (s ⬝ᵥ s) ≤ z ⬝ᵥ s` and `z ⬝ᵥ z ≤ M * (z ⬝ᵥ s)`. -/
def SatisfiesSecantBounds (m M : ℝ) (s z : ι → ℝ) : Prop :=
  CurvatureLowerCondition m s z ∧ CurvatureUpperCondition M s z

/-- Definitional unfolding of `SatisfiesSecantBounds`. -/
theorem satisfiesSecantBounds_def (m M : ℝ) (s z : ι → ℝ) :
    SatisfiesSecantBounds m M s z =
      (CurvatureLowerCondition m s z ∧ CurvatureUpperCondition M s z) := by rfl

@[simp, grind =]
theorem satisfiesSecantBounds_iff (m M : ℝ) (s z : ι → ℝ) :
    SatisfiesSecantBounds m M s z ↔
      m * (s ⬝ᵥ s) ≤ z ⬝ᵥ s ∧ z ⬝ᵥ z ≤ M * (z ⬝ᵥ s) := Iff.rfl

/-- Arc-search Wolfe conditions (`C1` and `C2`): positive step `0 < α`, Armijo decrease along
`arcStep x d dDot α`, and curvature condition
`σ₂ * ⟪∇ f x, d⟫_ℝ ≤ ⟪d, ∇ f (arcStep x d dDot α)⟫_ℝ`. -/
def SatisfiesArcWolfe (f : EuclideanSpace ℝ ι → ℝ) (x d dDot : EuclideanSpace ℝ ι)
    (σ₁ σ₂ α : ℝ) : Prop :=
  0 < α ∧ f (arcStep x d dDot α) ≤ f x + σ₁ * α * ⟪∇ f x, d⟫_ℝ ∧
    σ₂ * ⟪∇ f x, d⟫_ℝ ≤ ⟪d, ∇ f (arcStep x d dDot α)⟫_ℝ

/-- Definitional unfolding of `SatisfiesArcWolfe`. -/
theorem satisfiesArcWolfe_def (f : EuclideanSpace ℝ ι → ℝ) (x d dDot : EuclideanSpace ℝ ι)
    (σ₁ σ₂ α : ℝ) :
    SatisfiesArcWolfe f x d dDot σ₁ σ₂ α =
      (0 < α ∧ f (arcStep x d dDot α) ≤ f x + σ₁ * α * ⟪∇ f x, d⟫_ℝ ∧
        σ₂ * ⟪∇ f x, d⟫_ℝ ≤ ⟪d, ∇ f (arcStep x d dDot α)⟫_ℝ) := by rfl

@[simp, grind =]
theorem satisfiesArcWolfe_iff (f : EuclideanSpace ℝ ι → ℝ) (x d dDot : EuclideanSpace ℝ ι)
    (σ₁ σ₂ α : ℝ) :
    SatisfiesArcWolfe f x d dDot σ₁ σ₂ α ↔
      0 < α ∧ f (arcStep x d dDot α) ≤ f x + σ₁ * α * ⟪∇ f x, d⟫_ℝ ∧
        σ₂ * ⟪∇ f x, d⟫_ℝ ≤ ⟪d, ∇ f (arcStep x d dDot α)⟫_ℝ := Iff.rfl

/-- Cosine of the angle between `-∇ f x` and the search direction `d`. -/
noncomputable def cosSearchAngle
    (f : EuclideanSpace ℝ ι → ℝ) (x d : EuclideanSpace ℝ ι) : ℝ :=
  -(⟪∇ f x, d⟫_ℝ) / (‖∇ f x‖ * ‖d‖)

/-- Definitional unfolding of `cosSearchAngle`. -/
theorem cosSearchAngle_def (f : EuclideanSpace ℝ ι → ℝ) (x d : EuclideanSpace ℝ ι) :
    cosSearchAngle f x d = -(⟪∇ f x, d⟫_ℝ) / (‖∇ f x‖ * ‖d‖) := by rfl

/-- Squared cosine identity `(cos θ_k)² ‖∇ f(x)‖² = ⟪∇ f(x), d⟫² / ‖d‖²` when `∇ f x ≠ 0`
and `d ≠ 0`. -/
theorem cosSearchAngle_sq_mul_norm_grad_sq {f : EuclideanSpace ℝ ι → ℝ} {x d : EuclideanSpace ℝ ι}
    (hg : ∇ f x ≠ 0) (hd : d ≠ 0) :
    (cosSearchAngle f x d) ^ 2 * ‖∇ f x‖ ^ 2 = ⟪∇ f x, d⟫_ℝ ^ 2 / ‖d‖ ^ 2 := by
  have hgn : ‖∇ f x‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have hdn : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  rw [cosSearchAngle_def]
  field_simp [hgn, hdn]

/-- Cosine of the angle between `s` and `E *ᵥ s`. -/
noncomputable def cosStepAngle (E : Matrix ι ι ℝ) (s : ι → ℝ) : ℝ :=
  (s ⬝ᵥ (E *ᵥ s)) / (Real.sqrt (s ⬝ᵥ s) * Real.sqrt ((E *ᵥ s) ⬝ᵥ (E *ᵥ s)))

/-- Definitional unfolding of `cosStepAngle`. -/
theorem cosStepAngle_def (E : Matrix ι ι ℝ) (s : ι → ℝ) :
    cosStepAngle E s =
      (s ⬝ᵥ (E *ᵥ s)) / (Real.sqrt (s ⬝ᵥ s) * Real.sqrt ((E *ᵥ s) ⬝ᵥ (E *ᵥ s))) := by rfl

end CurvatureWolfeAndAngles

/-! ### 4. Algorithm 1 Execution Trace -/

section AlgorithmRun

/-- Execution trace of the **arc-search BFGS algorithm** for objective `f` on
`EuclideanSpace ℝ ι`, recording iterates `x`, search directions `d`, curvature directions `dDot`,
inverse Hessian approximations `Einv`, step sizes `α`, and combination parameters `γ`. -/
structure IsArcBFGSRun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) where
  /-- Lower secant curvature parameter `m ∈ (0, 1)`. -/
  m : ℝ
  /-- Upper secant curvature parameter `M > 1`. -/
  M : ℝ
  /-- Armijo sufficient-decrease parameter `σ₁`. -/
  σ₁ : ℝ
  /-- Wolfe curvature parameter `σ₂`. -/
  σ₂ : ℝ
  /-- Lower-bound positivity `0 < m`. -/
  hm : 0 < m
  /-- Lower-bound upper constraint `m < 1`. -/
  hm1 : m < 1
  /-- Upper-bound constraint `1 < M`. -/
  h1M : 1 < M
  /-- Wolfe parameter ordering `0 < σ₁ < σ₂ < 1`. -/
  hσ : 0 < σ₁ ∧ σ₁ < σ₂ ∧ σ₂ < 1
  /-- Initial iterate `x₀`. -/
  x₀ : EuclideanSpace ℝ ι
  /-- Sequence of iterates `x k`. -/
  x : ℕ → EuclideanSpace ℝ ι
  /-- Sequence of search directions `d k`. -/
  d : ℕ → EuclideanSpace ℝ ι
  /-- Sequence of curvature approximation vectors `dDot k`. -/
  dDot : ℕ → EuclideanSpace ℝ ι
  /-- Sequence of inverse Hessian approximations `(E^k)⁻¹`. -/
  Einv : ℕ → Matrix ι ι ℝ
  /-- Sequence of step sizes `α k`. -/
  α : ℕ → ℝ
  /-- Sequence of secant combination scalars `γ k`. -/
  γ : ℕ → ℝ
  /-- Initial iterate specification `x 0 = x₀`. -/
  x_zero : x 0 = x₀
  /-- Initial inverse Hessian approximation `(E^0)⁻¹ = I`. -/
  Einv_zero : Einv 0 = 1
  /-- Initial curvature direction `dDot 0 = 0`. -/
  dDot_zero : dDot 0 = 0
  /-- Non-termination: gradients remain nonzero at all iterates. -/
  grad_ne_zero : ∀ k, ∇ f (x k) ≠ 0
  /-- Quasi-Newton search direction `d k = -(E^k)⁻¹ ∇ f(x k)`. -/
  d_eq : ∀ k, d k = WithLp.toLp 2 (-(Einv k *ᵥ (∇ f (x k)).ofLp))
  /-- Arc-search Wolfe conditions hold at every step. -/
  wolfe : ∀ k, SatisfiesArcWolfe f (x k) (d k) (dDot k) σ₁ σ₂ (α k)
  /-- Arc-search iterate update `x (k + 1) = arcStep (x k) (d k) (dDot k) (α k)`. -/
  x_succ : ∀ k, x (k + 1) = arcStep (x k) (d k) (dDot k) (α k)
  /-- Selection of `γ k` inside the admissible range `InGammaRange m M s y`. -/
  gamma_in_range : ∀ k,
    InGammaRange m M ((x (k + 1) - x k).ofLp) ((∇ f (x (k + 1)) - ∇ f (x k)).ofLp) (γ k)
  /-- Reset `γ k = 0` whenever `(s, y)` already satisfies `SatisfiesSecantBounds m M`. -/
  gamma_zero_of_secant : ∀ k,
    let s := (x (k + 1) - x k).ofLp
    let y := (∇ f (x (k + 1)) - ∇ f (x k)).ofLp
    SatisfiesSecantBounds m M s y → γ k = 0
  /-- Inverse BFGS update of `Einv` using `s` and `secantVecZ (γ k) s y`. -/
  Einv_succ : ∀ k,
    let s := (x (k + 1) - x k).ofLp
    let y := (∇ f (x (k + 1)) - ∇ f (x k)).ofLp
    Einv (k + 1) = Optimization.bfgsInvUpdate (Einv k) s (secantVecZ (γ k) s y)
  /-- Curvature direction reset `dDot (k + 1) = 0` whenever `γ k = 0`. -/
  dDot_succ_of_gamma_zero : ∀ k, γ k = 0 → dDot (k + 1) = 0

end AlgorithmRun

/-! ### 5. Section 4 Implementation Heuristics -/

section Section4Implementation

variable {ι : Type*} [Fintype ι]

/-- Lower bound `γ_l` of the admissible parameter interval `[γ_l, 1]` before adaptive scaling of
`(m, M)`. -/
noncomputable def adaptiveLowerGamma (m M : ℝ) (s y : ι → ℝ) : ℝ :=
  if y ⬝ᵥ s < s ⬝ᵥ s then max 0 (max (gammaCheck m s y) (gammaQuadRootMinus M s y))
  else if s ⬝ᵥ s = y ⬝ᵥ s then 0
  else max 0 (gammaQuadRootMinus M s y)

/-- Definitional unfolding of `adaptiveLowerGamma`. -/
theorem adaptiveLowerGamma_def (m M : ℝ) (s y : ι → ℝ) :
    adaptiveLowerGamma m M s y =
      if y ⬝ᵥ s < s ⬝ᵥ s then max 0 (max (gammaCheck m s y) (gammaQuadRootMinus M s y))
      else if s ⬝ᵥ s = y ⬝ᵥ s then 0
      else max 0 (gammaQuadRootMinus M s y) := by rfl

/-- Nonnegativity of `adaptiveLowerGamma`. -/
theorem adaptiveLowerGamma_nonneg (m M : ℝ) (s y : ι → ℝ) :
    0 ≤ adaptiveLowerGamma m M s y := by
  rw [adaptiveLowerGamma_def]
  split_ifs <;> simp

/-- Auxiliary 4-step scaling loop scaling `(m, M)` upward by powers of `10` when
`0 < gammaQuadRootMinus M s y` on the branch `s ⬝ᵥ s < y ⬝ᵥ s`. -/
noncomputable def adaptiveScaleUpLoop
    (mBar MBar : ℝ) (s y : ι → ℝ) : ℕ → ℝ → ℝ × ℝ × ℝ
  | 0, γl => (mBar, MBar, γl)
  | n + 1, γl =>
    let p := adaptiveScaleUpLoop mBar MBar s y n γl
    let MPrev := p.2.1
    if gammaQuadRootMinus MPrev s y < 0 ∧ n ≠ 0 then p
    else
      let i : ℕ := n + 1
      let mCur := (10 : ℝ) ^ i * mBar
      let MCur := (10 : ℝ) ^ i * MBar
      (mCur, MCur, max 0 (gammaQuadRootMinus MCur s y))

/-- Definitional unfolding of `adaptiveScaleUpLoop` at `0`. -/
@[simp, grind =]
theorem adaptiveScaleUpLoop_zero (mBar MBar : ℝ) (s y : ι → ℝ) (γl : ℝ) :
    adaptiveScaleUpLoop mBar MBar s y 0 γl = (mBar, MBar, γl) := by rfl

/-- Definitional unfolding of `adaptiveScaleUpLoop` at `n + 1`. -/
theorem adaptiveScaleUpLoop_succ (mBar MBar : ℝ) (s y : ι → ℝ) (n : ℕ) (γl : ℝ) :
    adaptiveScaleUpLoop mBar MBar s y (n + 1) γl =
      let p := adaptiveScaleUpLoop mBar MBar s y n γl
      let MPrev := p.2.1
      if gammaQuadRootMinus MPrev s y < 0 ∧ n ≠ 0 then p
      else
        let i : ℕ := n + 1
        let mCur := (10 : ℝ) ^ i * mBar
        let MCur := (10 : ℝ) ^ i * MBar
        (mCur, MCur, max 0 (gammaQuadRootMinus MCur s y)) := by rfl

/-- Auxiliary 4-step down-scaling loop scaling `(m, M)` downward by negative powers of `10` when
`gammaQuadRootMinus M s y < gammaCheck m s y` on the branch `y ⬝ᵥ s < s ⬝ᵥ s`. -/
noncomputable def adaptiveBranch2Loop
    (mBar MBar : ℝ) (s y : ι → ℝ) : ℕ → ℝ → ℝ × ℝ × ℝ
  | 0, γl => (mBar, MBar, γl)
  | n + 1, γl =>
    let p := adaptiveBranch2Loop mBar MBar s y n γl
    if n ≠ 0 ∧ ¬ (gammaQuadRootMinus p.2.1 s y < gammaCheck p.1 s y) then p
    else
      let i : ℕ := n + 1
      let mCur := (10 : ℝ) ^ (-(i : ℤ)) * mBar
      let MCur := (10 : ℝ) ^ (-(i : ℤ)) * MBar
      let gc := gammaCheck mCur s y
      let gm := gammaQuadRootMinus MCur s y
      if gm < gc then (mCur, MCur, max 0 gc) else (mCur, MCur, max 0 gm)

/-- Definitional unfolding of `adaptiveBranch2Loop` at `0`. -/
@[simp, grind =]
theorem adaptiveBranch2Loop_zero (mBar MBar : ℝ) (s y : ι → ℝ) (γl : ℝ) :
    adaptiveBranch2Loop mBar MBar s y 0 γl = (mBar, MBar, γl) := by rfl

/-- Definitional unfolding of `adaptiveBranch2Loop` at `n + 1`. -/
theorem adaptiveBranch2Loop_succ (mBar MBar : ℝ) (s y : ι → ℝ) (n : ℕ) (γl : ℝ) :
    adaptiveBranch2Loop mBar MBar s y (n + 1) γl =
      let p := adaptiveBranch2Loop mBar MBar s y n γl
      if n ≠ 0 ∧ ¬ (gammaQuadRootMinus p.2.1 s y < gammaCheck p.1 s y) then p
      else
        let i : ℕ := n + 1
        let mCur := (10 : ℝ) ^ (-(i : ℤ)) * mBar
        let MCur := (10 : ℝ) ^ (-(i : ℤ)) * MBar
        let gc := gammaCheck mCur s y
        let gm := gammaQuadRootMinus MCur s y
        if gm < gc then (mCur, MCur, max 0 gc) else (mCur, MCur, max 0 gm) := by rfl

/-- Auxiliary 4-step up-scaling loop scaling `(m, M)` upward by powers of `10` when
`gammaCheck m s y < gammaQuadRootMinus M s y` on the branch `y ⬝ᵥ s < s ⬝ᵥ s`. -/
noncomputable def adaptiveBranch3Loop
    (mBar MBar : ℝ) (s y : ι → ℝ) : ℕ → ℝ → ℝ × ℝ × ℝ
  | 0, γl => (mBar, MBar, γl)
  | n + 1, γl =>
    let p := adaptiveBranch3Loop mBar MBar s y n γl
    if n ≠ 0 ∧ ¬ (gammaCheck p.1 s y < gammaQuadRootMinus p.2.1 s y) then p
    else
      let i : ℕ := n + 1
      let mCur := (10 : ℝ) ^ i * mBar
      let MCur := (10 : ℝ) ^ i * MBar
      let gc := gammaCheck mCur s y
      let gm := gammaQuadRootMinus MCur s y
      if gc < gm then (mCur, MCur, max 0 gm) else (mCur, MCur, max 0 gc)

/-- Definitional unfolding of `adaptiveBranch3Loop` at `0`. -/
@[simp, grind =]
theorem adaptiveBranch3Loop_zero (mBar MBar : ℝ) (s y : ι → ℝ) (γl : ℝ) :
    adaptiveBranch3Loop mBar MBar s y 0 γl = (mBar, MBar, γl) := by rfl

/-- Definitional unfolding of `adaptiveBranch3Loop` at `n + 1`. -/
theorem adaptiveBranch3Loop_succ (mBar MBar : ℝ) (s y : ι → ℝ) (n : ℕ) (γl : ℝ) :
    adaptiveBranch3Loop mBar MBar s y (n + 1) γl =
      let p := adaptiveBranch3Loop mBar MBar s y n γl
      if n ≠ 0 ∧ ¬ (gammaCheck p.1 s y < gammaQuadRootMinus p.2.1 s y) then p
      else
        let i : ℕ := n + 1
        let mCur := (10 : ℝ) ^ i * mBar
        let MCur := (10 : ℝ) ^ i * MBar
        let gc := gammaCheck mCur s y
        let gm := gammaQuadRootMinus MCur s y
        if gc < gm then (mCur, MCur, max 0 gm) else (mCur, MCur, max 0 gc) := by rfl

/-- Dynamic `(m, M, γ_l)` selection heuristic starting from defaults `mBar = 1e-5` and `MBar = 1e5`
and returning `(m, M, γ_l)` after up to four scaling steps. -/
noncomputable def adaptiveBoundsM (s y : ι → ℝ) : ℝ × ℝ × ℝ :=
  let mBar : ℝ := (10 : ℝ) ^ (-5 : ℤ)
  let MBar : ℝ := (10 : ℝ) ^ (5 : ℕ)
  let gc := gammaCheck mBar s y
  let gm := gammaQuadRootMinus MBar s y
  let γl0 := adaptiveLowerGamma mBar MBar s y
  if s ⬝ᵥ s < y ⬝ᵥ s ∧ 0 < gm then
    adaptiveScaleUpLoop mBar MBar s y 4 γl0
  else if y ⬝ᵥ s < s ⬝ᵥ s ∧ gm < gc then
    adaptiveBranch2Loop mBar MBar s y 4 γl0
  else if y ⬝ᵥ s < s ⬝ᵥ s ∧ gc < gm then
    adaptiveBranch3Loop mBar MBar s y 4 γl0
  else if y ⬝ᵥ s < s ⬝ᵥ s ∧ gc = gm then
    (mBar, MBar, max 0 gc)
  else if s ⬝ᵥ s = y ⬝ᵥ s then
    (mBar, MBar, 0)
  else
    (mBar, MBar, γl0)

/-- Definitional unfolding of `adaptiveBoundsM`. -/
theorem adaptiveBoundsM_def (s y : ι → ℝ) :
    adaptiveBoundsM s y =
      let mBar : ℝ := (10 : ℝ) ^ (-5 : ℤ)
      let MBar : ℝ := (10 : ℝ) ^ (5 : ℕ)
      let gc := gammaCheck mBar s y
      let gm := gammaQuadRootMinus MBar s y
      let γl0 := adaptiveLowerGamma mBar MBar s y
      if s ⬝ᵥ s < y ⬝ᵥ s ∧ 0 < gm then
        adaptiveScaleUpLoop mBar MBar s y 4 γl0
      else if y ⬝ᵥ s < s ⬝ᵥ s ∧ gm < gc then
        adaptiveBranch2Loop mBar MBar s y 4 γl0
      else if y ⬝ᵥ s < s ⬝ᵥ s ∧ gc < gm then
        adaptiveBranch3Loop mBar MBar s y 4 γl0
      else if y ⬝ᵥ s < s ⬝ᵥ s ∧ gc = gm then
        (mBar, MBar, max 0 gc)
      else if s ⬝ᵥ s = y ⬝ᵥ s then
        (mBar, MBar, 0)
      else
        (mBar, MBar, γl0) := by rfl

/-- Adaptive selection of `γ ∈ [γl, 1]` interpolating between `γl` and `γu` using gradient norms
`g` and `gMax`. -/
noncomputable def adaptiveGamma (γl γu g gMax : ℝ) : ℝ :=
  if g / gMax ≤ (10 : ℝ) ^ (-2 : ℤ) ∨ g ≤ 100 then γl
  else if g / gMax < 1 then γl + (g / gMax) * (γu - γl)
  else 1

/-- Definitional unfolding of `adaptiveGamma`. -/
theorem adaptiveGamma_def (γl γu g gMax : ℝ) :
    adaptiveGamma γl γu g gMax =
      if g / gMax ≤ (10 : ℝ) ^ (-2 : ℤ) ∨ g ≤ 100 then γl
      else if g / gMax < 1 then γl + (g / gMax) * (γu - γl)
      else 1 := by rfl

/-- Whenever `γl ≤ γu ≤ 1`, `0 ≤ g`, and `0 < gMax`, `adaptiveGamma γl γu g gMax` lies in
`[γl, 1]`. -/
theorem adaptiveGamma_mem_Icc {γl γu g gMax : ℝ}
    (hlu : γl ≤ γu) (hγu : γu ≤ 1) (hg : 0 ≤ g) (hgMax : 0 < gMax) :
    adaptiveGamma γl γu g gMax ∈ Set.Icc γl 1 := by
  rw [adaptiveGamma_def]
  split_ifs with h1 h2
  · exact ⟨le_rfl, hlu.trans hγu⟩
  · have hq0 : 0 ≤ g / gMax := div_nonneg hg hgMax.le
    have hdiff : 0 ≤ γu - γl := sub_nonneg.mpr hlu
    have hlo : γl ≤ γl + (g / gMax) * (γu - γl) := le_add_of_nonneg_right (mul_nonneg hq0 hdiff)
    have hmul : (g / gMax) * (γu - γl) ≤ 1 * (γu - γl) :=
      mul_le_mul_of_nonneg_right h2.le hdiff
    have hhi : γl + (g / gMax) * (γu - γl) ≤ 1 := by linarith
    exact ⟨hlo, hhi⟩
  · exact ⟨hlu.trans hγu, le_rfl⟩

/-- Safeguarded curvature direction resetting `dDot` to `0` when `γ = 0` and rescaling its norm
to `(1 / 5) * ‖d‖` whenever `10 * ‖d‖ < ‖dDot‖`. -/
noncomputable def adjustedDDot
    (γ : ℝ) (d dDot : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  if γ = 0 then 0
  else if 10 * ‖d‖ < ‖dDot‖ then ((1 / 5 : ℝ) * (‖d‖ / ‖dDot‖)) • dDot
  else dDot

/-- Definitional unfolding of `adjustedDDot`. -/
theorem adjustedDDot_def (γ : ℝ) (d dDot : EuclideanSpace ℝ ι) :
    adjustedDDot γ d dDot =
      if γ = 0 then 0
      else if 10 * ‖d‖ < ‖dDot‖ then ((1 / 5 : ℝ) * (‖d‖ / ‖dDot‖)) • dDot
      else dDot := by rfl

@[simp, grind =]
theorem adjustedDDot_eq_zero (d dDot : EuclideanSpace ℝ ι) :
    adjustedDDot 0 d dDot = 0 := by
  simp [adjustedDDot_def]

/-- Norm bound `‖adjustedDDot γ d dDot‖ ≤ 10 * ‖d‖` unconditionally. -/
theorem norm_adjustedDDot_le (γ : ℝ) (d dDot : EuclideanSpace ℝ ι) :
    ‖adjustedDDot γ d dDot‖ ≤ 10 * ‖d‖ := by
  rw [adjustedDDot_def]
  have hd : 0 ≤ ‖d‖ := norm_nonneg d
  split_ifs with hγ hbig
  · rw [norm_zero]; linarith
  · have hdDot : 0 < ‖dDot‖ := lt_of_le_of_lt (by linarith) hbig
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      show ((1 / 5 : ℝ) * (‖d‖ / ‖dDot‖)) * ‖dDot‖ = (1 / 5 : ℝ) * ‖d‖ by
        field_simp [hdDot.ne']]
    linarith
  · exact not_lt.mp hbig

end Section4Implementation

end Papers.arxiv_2606_01506
