module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, "A Refined Parameter Condition
   in the Lyapunov Analysis of IGAHD", arXiv:2608.28088, https://arxiv.org/abs/2608.28088.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Filter.Extr

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Setting, Discrete Lyapunov Energy, and Refined Gradient-Step Estimate for IGAHD

Core definitions and local gradient-step estimates under standard Lean axioms for the Inertial
Gradient Algorithm with Hessian-Driven Damping (IGAHD) on a real Hilbert space, following Samir
Adly, *A Refined Parameter Condition in the Lyapunov Analysis of IGAHD* (`arXiv:2608.28088`).

## Main declarations

* `Papers.arxiv_2608_28088.argminSet`, `Papers.arxiv_2608_28088.minVal`,
  `Papers.arxiv_2608_28088.minVal_eq_of_mem_argminSet`,
  `Papers.arxiv_2608_28088.minVal_le`, `Papers.arxiv_2608_28088.sub_minVal_nonneg`,
  `Papers.arxiv_2608_28088.mem_argminSet_iff_eq_minVal`,
  `Papers.arxiv_2608_28088.gradient_eq_zero_of_mem_argminSet`:
  global minimizer set $X^\star$, optimal value $f^\star$, and first-order Fermat stationarity.
* `Papers.arxiv_2608_28088.igahdQ`, `Papers.arxiv_2608_28088.igahdDelta`,
  `Papers.arxiv_2608_28088.igahdCq`, `Papers.arxiv_2608_28088.igahdCoeffA`,
  `Papers.arxiv_2608_28088.igahdCoeffB`:
  dimensionless parameters $q = sL$, $\delta = \beta L\sqrt{s}$, $C_q = 1 + q(1 - q)$, and exact
  dissipative gradient-step coefficients $a = s(1 - q/2)$ and $b = 1/(2L)$.
* `Papers.arxiv_2608_28088.igahdInertialCoeff`, `Papers.arxiv_2608_28088.igahdExtrapStep`,
  `Papers.arxiv_2608_28088.igahdX`, `Papers.arxiv_2608_28088.igahdY`,
  `Papers.arxiv_2608_28088.IsIgahdTrajectory`,
  `Papers.arxiv_2608_28088.isIgahdTrajectory_igahdX_igahdY`,
  `Papers.arxiv_2608_28088.eq_igahdX_and_eq_igahdY_of_isIgahdTrajectory`:
  IGAHD iteration sequences $(x_k)$, $(y_k)$ and trajectory uniqueness from $(x_0, x_1)$.
* `Papers.arxiv_2608_28088.igahdTau`, `Papers.arxiv_2608_28088.igahdAnchor`,
  `Papers.arxiv_2608_28088.igahdEnergy`, `Papers.arxiv_2608_28088.igahdEnergy_nonneg`:
  scaling weights $\tau_k$, anchor vectors $v_k$, and discrete Lyapunov energy $\mathcal{E}_k$.
* `Papers.arxiv_2608_28088.apply_le_add_inner_gradient_add_half_lip`,
  `Papers.arxiv_2608_28088.apply_sub_smul_gradient_le`,
  `Papers.arxiv_2608_28088.smooth_convex_interpolation`,
  `Papers.arxiv_2608_28088.gradient_step_refined_le`:
  Hilbert-space descent upper bound, smooth convex interpolation inequality, and the refined
  one-step gradient estimate retaining exact dissipative coefficients $a$ and $b$.
* `Papers.arxiv_2608_28088.igahdCoeffA_sub_half`,
  `Papers.arxiv_2608_28088.igahdCoeffB_sub_half`,
  `Papers.arxiv_2608_28088.half_le_igahdCoeffA`,
  `Papers.arxiv_2608_28088.half_le_igahdCoeffB`,
  `Papers.arxiv_2608_28088.half_lt_igahdCoeffA_of_lt`,
  `Papers.arxiv_2608_28088.half_lt_igahdCoeffB_of_lt`,
  `Papers.arxiv_2608_28088.igahdCoeffA_eq_half_iff`,
  `Papers.arxiv_2608_28088.igahdCoeffB_eq_half_iff`,
  `Papers.arxiv_2608_28088.igahdCoeffA_and_igahdCoeffB_eq_half_iff`,
  `Papers.arxiv_2608_28088.gradient_step_weakened_le`,
  `Papers.arxiv_2608_28088.gradient_step_sub_minVal_le`:
  coefficient margins over $s/2$, strict sharpness for $0 < s < 1/L$, simultaneous equality at
  $s = 1/L$, recovery of the weakened $s/2$ estimate, and specialization to $x^\star \in X^\star$.

## Source correspondence

From `refined_parameter_condition_igahd.tex`:

* :
  - Minimizers $X^\star$ and minimum value $f^\star$: `argminSet`, `minVal`,
    `minVal_eq_of_mem_argminSet`, `minVal_le`, `sub_minVal_nonneg`, `mem_argminSet_iff_eq_minVal`,
    `gradient_eq_zero_of_mem_argminSet`.
  - : `igahdInertialCoeff`, `igahdExtrapStep`, `igahdX`, `igahdY`,
    `IsIgahdTrajectory`, `isIgahdTrajectory_igahdX_igahdY`,
    `eq_igahdX_and_eq_igahdY_of_isIgahdTrajectory`.
  - : `igahdQ`, `igahdDelta`, `igahdCq`, `igahdQ_pos`, `igahdQ_le_one`,
    `one_le_igahdCq`, `igahdCq_pos`, `one_lt_igahdCq`, `igahdCq_one`, `igahdCq_zero`.
  - : `igahdTau`.
  - : `igahdAnchor`.
  - : `igahdEnergy`, `igahdEnergy_nonneg`.
* :
  - : `smooth_convex_interpolation`.
  - , , :
    `igahdCoeffA`, `igahdCoeffB`, `apply_le_add_inner_gradient_add_half_lip`,
    `apply_sub_smul_gradient_le`, `gradient_step_refined_le`.
  - : `igahdCoeffA_sub_half`, `igahdCoeffB_sub_half`, `half_le_igahdCoeffA`,
    `half_le_igahdCoeffB`, `half_lt_igahdCoeffA_of_lt`, `half_lt_igahdCoeffB_of_lt`,
    `igahdCoeffA_eq_half_iff`, `igahdCoeffB_eq_half_iff`,
    `igahdCoeffA_and_igahdCoeffB_eq_half_iff`, `gradient_step_weakened_le`.
  - : `gradient_step_sub_minVal_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2608_28088

/-! ### Global minimizer set $X^\star$ and optimal objective value $f^\star$ -/

section Minimizers

variable {H : Type*}

/-- Global minimizer set $X^\star = \mathrm{arg\,min}_{x \in H} f(x)$ of a real-valued objective
`f : H → ℝ`. -/
def argminSet (f : H → ℝ) : Set H :=
  {x : H | IsMinOn f Set.univ x}

/-- Defining equation for `argminSet`. -/
theorem argminSet_def (f : H → ℝ) :
    argminSet f = {x : H | IsMinOn f Set.univ x} := rfl

/-- A point `x` belongs to `argminSet f` if and only if `f x ≤ f z` for all `z : H`. -/
@[simp, grind =]
theorem mem_argminSet_iff {f : H → ℝ} {x : H} :
    x ∈ argminSet f ↔ ∀ z : H, f x ≤ f z := by
  simp [argminSet, IsMinOn, IsMinFilter]

/-- Membership in `argminSet f` as `IsMinOn f Set.univ`. -/
theorem mem_argminSet_iff_isMinOn {f : H → ℝ} {x : H} :
    x ∈ argminSet f ↔ IsMinOn f Set.univ x := Iff.rfl

/-- Greatest lower bound $f^\star = \inf_{x \in H} f(x)$ of `f : H → ℝ`, coinciding with
$\min_{x \in H} f(x)$ whenever `argminSet f` is nonempty. -/
noncomputable def minVal (f : H → ℝ) : ℝ :=
  sInf (Set.range f)

/-- Defining equation for `minVal`. -/
theorem minVal_def (f : H → ℝ) :
    minVal f = sInf (Set.range f) := rfl

/-- At any global minimizer `xStar ∈ argminSet f`, the minimum value `minVal f` equals
`f xStar`. -/
theorem minVal_eq_of_mem_argminSet {f : H → ℝ} {xStar : H} (hx : xStar ∈ argminSet f) :
    minVal f = f xStar := by
  rw [minVal_def]
  apply le_antisymm
  · refine csInf_le ⟨f xStar, ?_⟩ ⟨xStar, rfl⟩
    rintro _ ⟨z, rfl⟩
    exact mem_argminSet_iff.mp hx z
  · refine le_csInf ⟨f xStar, xStar, rfl⟩ ?_
    rintro _ ⟨z, rfl⟩
    exact mem_argminSet_iff.mp hx z

/-- When `argminSet f` is nonempty, `minVal f` bounds `f x` from below at every `x : H`. -/
theorem minVal_le {f : H → ℝ} (hmin : (argminSet f).Nonempty) (x : H) :
    minVal f ≤ f x := by
  obtain ⟨xStar, hx⟩ := hmin
  rw [minVal_eq_of_mem_argminSet hx]
  exact mem_argminSet_iff.mp hx x

/-- Nonnegativity of the objective residual `f x - minVal f` when `argminSet f` is nonempty. -/
theorem sub_minVal_nonneg {f : H → ℝ} (hmin : (argminSet f).Nonempty) (x : H) :
    0 ≤ f x - minVal f :=
  sub_nonneg.mpr (minVal_le hmin x)

/-- When `argminSet f` is nonempty, `x ∈ argminSet f` if and only if `f x = minVal f`. -/
theorem mem_argminSet_iff_eq_minVal {f : H → ℝ} (hmin : (argminSet f).Nonempty) {x : H} :
    x ∈ argminSet f ↔ f x = minVal f := by
  refine ⟨fun hx ↦ (minVal_eq_of_mem_argminSet hx).symm, fun hfx ↦ ?_⟩
  rw [mem_argminSet_iff]
  intro z
  rw [hfx]
  exact minVal_le hmin z

/-- First-order Fermat stationarity on a real Hilbert space: if `f : H → ℝ` is Fréchet
differentiable everywhere and `xStar ∈ argminSet f`, then `gradient f xStar = 0`. -/
theorem gradient_eq_zero_of_mem_argminSet [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} (hf_diff : Differentiable ℝ f) {xStar : H}
    (hx : xStar ∈ argminSet f) :
    gradient f xStar = 0 := by
  have hloc : IsLocalMin f xStar :=
    Filter.Eventually.of_forall fun y ↦ mem_argminSet_iff.mp hx y
  have hf0 := hloc.hasFDerivAt_eq_zero (hf_diff xStar).hasGradientAt.hasFDerivAt
  exact (InnerProductSpace.toDual ℝ H).map_eq_zero_iff.mp hf0

end Minimizers

/-! ### Dimensionless quantities and dissipative gradient-step coefficients -/

section Parameters

/-- Dimensionless normalized step size $q := sL$. -/
def igahdQ (s L : ℝ) : ℝ :=
  s * L

/-- Defining equation for `igahdQ`. -/
theorem igahdQ_def (s L : ℝ) :
    igahdQ s L = s * L := rfl

/-- Dimensionless Hessian-damping parameter $\delta := \beta L \sqrt{s}$. -/
noncomputable def igahdDelta (β L s : ℝ) : ℝ :=
  β * L * √s

/-- Defining equation for `igahdDelta`. -/
theorem igahdDelta_def (β L s : ℝ) :
    igahdDelta β L s = β * L * √s := rfl

/-- Dimensionless quadratic factor $C_q := 1 + q(1 - q)$ governing the refined Lyapunov threshold
$1 + \sqrt{C_q}$. -/
def igahdCq (q : ℝ) : ℝ :=
  1 + q * (1 - q)

/-- Defining equation for `igahdCq`. -/
theorem igahdCq_def (q : ℝ) :
    igahdCq q = 1 + q * (1 - q) := rfl

/-- Exact gradient-norm dissipative coefficient $a := s(1 - q/2)$ from the Hilbert descent step. -/
noncomputable def igahdCoeffA (s q : ℝ) : ℝ :=
  s * (1 - q / 2)

/-- Defining equation for `igahdCoeffA`. -/
theorem igahdCoeffA_def (s q : ℝ) :
    igahdCoeffA s q = s * (1 - q / 2) := rfl

/-- Exact gradient-difference dissipative coefficient $b := 1 / (2L)$ from smooth convex
interpolation. -/
noncomputable def igahdCoeffB (L : ℝ) : ℝ :=
  1 / (2 * L)

/-- Defining equation for `igahdCoeffB`. -/
theorem igahdCoeffB_def (L : ℝ) :
    igahdCoeffB L = 1 / (2 * L) := rfl

/-- Strict positivity $q = sL > 0$ for $s > 0$ and $L > 0$. -/
theorem igahdQ_pos {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    0 < igahdQ s L := by
  rw [igahdQ_def]
  exact mul_pos hs hL

/-- Upper bound $q = sL \le 1$ when $L > 0$ and $s \le 1 / L$. -/
theorem igahdQ_le_one {s L : ℝ} (hL : 0 < L) (hs_le : s ≤ 1 / L) :
    igahdQ s L ≤ 1 := by
  rw [igahdQ_def]
  exact (mul_le_mul_of_nonneg_right hs_le hL.le).trans_eq (one_div_mul_cancel hL.ne')

/-- Strict upper bound $q = sL < 1$ when $L > 0$ and $s < 1 / L$. -/
theorem igahdQ_lt_one {s L : ℝ} (hL : 0 < L) (hs_lt : s < 1 / L) :
    igahdQ s L < 1 := by
  rw [igahdQ_def]
  exact (mul_lt_mul_of_pos_right hs_lt hL).trans_eq (one_div_mul_cancel hL.ne')

/-- For $q \in [0, 1]$, the factor $C_q = 1 + q(1 - q)$ satisfies $1 \le C_q$. -/
theorem one_le_igahdCq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    1 ≤ igahdCq q := by
  rw [igahdCq_def]
  exact le_add_of_nonneg_right (mul_nonneg hq0 (sub_nonneg.mpr hq1))

/-- Strict positivity $0 < C_q$ for $q \in [0, 1]$. -/
theorem igahdCq_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 < igahdCq q :=
  zero_lt_one.trans_le (one_le_igahdCq hq0 hq1)

/-- Strict inequality $1 < C_q$ on the open step-size ratio interval $q \in (0, 1)$. -/
theorem one_lt_igahdCq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    1 < igahdCq q := by
  rw [igahdCq_def]
  exact lt_add_of_pos_right 1 (mul_pos hq0 (sub_pos.mpr hq1))

/-- Evaluation $C_1 = 1$ at the maximal step-size ratio $q = 1$. -/
@[simp, grind =]
theorem igahdCq_one : igahdCq 1 = 1 := by
  norm_num [igahdCq]

/-- Evaluation $C_0 = 1$ at the vanishing step-size ratio $q = 0$. -/
@[simp, grind =]
theorem igahdCq_zero : igahdCq 0 = 1 := by
  norm_num [igahdCq]

end Parameters

/-! ### IGAHD recurrence, trajectory characterization, and Lyapunov energy -/

section RecurrenceAndEnergy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Nesterov-type inertial extrapolation weight $a_k := 1 - \alpha / k$. -/
noncomputable def igahdInertialCoeff (α : ℝ) (k : ℕ) : ℝ :=
  1 - α / (k : ℝ)

/-- Defining equation for `igahdInertialCoeff`. -/
theorem igahdInertialCoeff_def (α : ℝ) (k : ℕ) :
    igahdInertialCoeff α k = 1 - α / (k : ℝ) := rfl

/-- Single-step IGAHD extrapolation map producing $y_k$ from $(x_k, x_{k-1})$ at index $k$:
$$y_k = x_k + a_k(x_k - x_{k-1}) - \beta\sqrt{s}(\nabla f(x_k) - \nabla f(x_{k-1}))
  - \frac{\beta\sqrt{s}}{k}\nabla f(x_{k-1}).$$ -/
noncomputable def igahdExtrapStep (f : H → ℝ) (α s β : ℝ) (k : ℕ) (xk xkm1 : H) : H :=
  xk + igahdInertialCoeff α k • (xk - xkm1) -
    (β * √s) • (gradient f xk - gradient f xkm1) -
    (β * √s / (k : ℝ)) • gradient f xkm1

/-- Defining equation for `igahdExtrapStep`. -/
theorem igahdExtrapStep_def (f : H → ℝ) (α s β : ℝ) (k : ℕ) (xk xkm1 : H) :
    igahdExtrapStep f α s β k xk xkm1 =
      xk + igahdInertialCoeff α k • (xk - xkm1) -
        (β * √s) • (gradient f xk - gradient f xkm1) -
        (β * √s / (k : ℝ)) • gradient f xkm1 := rfl

/-- Primary iterate sequence $(x_k)_{k \ge 0}$ of IGAHD initialized at $(x_0, x_1)$, constructed
by two-step pair recursion so $(x_k, x_{k+1})$ advances via `igahdExtrapStep` and a gradient step
of size $s$. -/
noncomputable def igahdX (f : H → ℝ) (α s β : ℝ) (x₀ x₁ : H) (k : ℕ) : H :=
  ((Nat.rec (motive := fun _ ↦ H × H) (x₀, x₁) fun m p ↦
    let y := igahdExtrapStep f α s β (m + 1) p.2 p.1
    (p.2, y - s • gradient f y)) k).1

/-- Extrapolated iterate sequence $(y_k)_{k \ge 0}$ associated with `igahdX`, satisfying the IGAHD
extrapolation formula for all $k \ge 1$. -/
noncomputable def igahdY (f : H → ℝ) (α s β : ℝ) (x₀ x₁ : H) (k : ℕ) : H :=
  igahdExtrapStep f α s β k (igahdX f α s β x₀ x₁ k) (igahdX f α s β x₀ x₁ (k - 1))

section SequenceEquations

variable {f : H → ℝ} {α s β : ℝ} {x₀ x₁ : H}

/-- Initial condition $x_0$ of `igahdX` at $k = 0$. -/
@[simp, grind =]
theorem igahdX_zero : igahdX f α s β x₀ x₁ 0 = x₀ := rfl

/-- Initial condition $x_1$ of `igahdX` at $k = 1$. -/
@[simp, grind =]
theorem igahdX_one : igahdX f α s β x₀ x₁ 1 = x₁ := rfl

/-- Defining equation expressing `igahdY` via `igahdExtrapStep` applied to `igahdX`. -/
theorem igahdY_def (f : H → ℝ) (α s β : ℝ) (x₀ x₁ : H) (k : ℕ) :
    igahdY f α s β x₀ x₁ k =
      igahdExtrapStep f α s β k (igahdX f α s β x₀ x₁ k) (igahdX f α s β x₀ x₁ (k - 1)) := rfl

/-- Expanded extrapolation formula for $y_k$ in terms of $x_k$ and $x_{k-1}$. -/
theorem igahdY_eq {k : ℕ} :
    igahdY f α s β x₀ x₁ k =
      let x := igahdX f α s β x₀ x₁
      x k + igahdInertialCoeff α k • (x k - x (k - 1)) -
        (β * √s) • (gradient f (x k) - gradient f (x (k - 1))) -
        (β * √s / (k : ℝ)) • gradient f (x (k - 1)) := rfl

/-- Gradient-step recurrence $x_{m+2} = y_{m+1} - s \nabla f(y_{m+1})$ for `igahdX` at index
$k = m + 1 \ge 1$. -/
@[simp, grind =]
theorem igahdX_add_two (m : ℕ) :
    igahdX f α s β x₀ x₁ (m + 2) =
      igahdY f α s β x₀ x₁ (m + 1) - s • gradient f (igahdY f α s β x₀ x₁ (m + 1)) := rfl

/-- For every $k \ge 1$, the primary iterate satisfies $x_{k+1} = y_k - s \nabla f(y_k)$. -/
theorem igahdX_succ_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    igahdX f α s β x₀ x₁ (k + 1) =
      igahdY f α s β x₀ x₁ k - s • gradient f (igahdY f α s β x₀ x₁ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact igahdX_add_two m

end SequenceEquations

/-- Predicate asserting that a pair of sequences $(x, y)$ satisfies the IGAHD system for all
$k \ge 1$. -/
def IsIgahdTrajectory (f : H → ℝ) (α s β : ℝ) (x y : ℕ → H) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    y k = igahdExtrapStep f α s β k (x k) (x (k - 1)) ∧
      x (k + 1) = y k - s • gradient f (y k)

/-- Defining equation for `IsIgahdTrajectory`. -/
theorem isIgahdTrajectory_def (f : H → ℝ) (α s β : ℝ) (x y : ℕ → H) :
    IsIgahdTrajectory f α s β x y =
      (∀ k : ℕ, 1 ≤ k →
        y k = igahdExtrapStep f α s β k (x k) (x (k - 1)) ∧
          x (k + 1) = y k - s • gradient f (y k)) := rfl

/-- Characterization of `IsIgahdTrajectory` by the extrapolation and gradient steps for
$k \ge 1$. -/
@[simp, grind =]
theorem isIgahdTrajectory_iff {f : H → ℝ} {α s β : ℝ} {x y : ℕ → H} :
    IsIgahdTrajectory f α s β x y ↔
      ∀ k : ℕ, 1 ≤ k →
        y k = igahdExtrapStep f α s β k (x k) (x (k - 1)) ∧
          x (k + 1) = y k - s • gradient f (y k) := Iff.rfl

/-- The recursively constructed sequences `(igahdX f α s β x₀ x₁, igahdY f α s β x₀ x₁)` form a
valid IGAHD trajectory. -/
theorem isIgahdTrajectory_igahdX_igahdY (f : H → ℝ) (α s β : ℝ) (x₀ x₁ : H) :
    IsIgahdTrajectory f α s β (igahdX f α s β x₀ x₁) (igahdY f α s β x₀ x₁) :=
  fun k hk ↦ ⟨igahdY_def f α s β x₀ x₁ k, igahdX_succ_of_one_le hk⟩

/-- Uniqueness of IGAHD trajectories: any sequence pair `(x, y)` satisfying `IsIgahdTrajectory` is
uniquely determined by `(x 0, x 1)`, agreeing with `igahdX` for all $k \ge 0$ and with `igahdY` for
all $k \ge 1$. -/
theorem eq_igahdX_and_eq_igahdY_of_isIgahdTrajectory {f : H → ℝ} {α s β : ℝ} {x y : ℕ → H}
    (htraj : IsIgahdTrajectory f α s β x y) :
    (∀ k : ℕ, x k = igahdX f α s β (x 0) (x 1) k) ∧
      (∀ k : ℕ, 1 ≤ k → y k = igahdY f α s β (x 0) (x 1) k) := by
  have hpair : ∀ k : ℕ,
      x k = igahdX f α s β (x 0) (x 1) k ∧
        x (k + 1) = igahdX f α s β (x 0) (x 1) (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨igahdX_zero.symm, igahdX_one.symm⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨hy, hx2⟩ := htraj (m + 1) (Nat.succ_pos m)
      have hy_eq : y (m + 1) = igahdY f α s β (x 0) (x 1) (m + 1) := by
        rw [hy, Nat.add_sub_cancel, ih.2, ih.1]
        rfl
      rw [hx2, hy_eq, igahdX_add_two]
  refine ⟨fun k ↦ (hpair k).1, fun k hk ↦ ?_⟩
  rw [(htraj k hk).1, (hpair k).1, (hpair (k - 1)).1, ← igahdY_def]

/-- Scaling weight $\tau_k := (k - 1) / (\alpha - 1)$ in the discrete Lyapunov analysis. -/
noncomputable def igahdTau (α : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) - 1) / (α - 1)

/-- Defining equation for `igahdTau`. -/
theorem igahdTau_def (α : ℝ) (k : ℕ) :
    igahdTau α k = ((k : ℝ) - 1) / (α - 1) := rfl

/-- Auxiliary anchor vector
$$v_k := x_{k-1} - x^\star + \tau_k\bigl(x_k - x_{k-1} + \beta\sqrt{s}\,\nabla f(x_{k-1})\bigr)$$
associated with a minimizer $x^\star \in X^\star$. -/
noncomputable def igahdAnchor (f : H → ℝ) (xStar : H) (α s β : ℝ) (x₀ x₁ : H) (k : ℕ) : H :=
  let x := igahdX f α s β x₀ x₁
  x (k - 1) - xStar + igahdTau α k • (x k - x (k - 1) + (β * √s) • gradient f (x (k - 1)))

/-- Defining equation for `igahdAnchor`. -/
theorem igahdAnchor_def (f : H → ℝ) (xStar : H) (α s β : ℝ) (x₀ x₁ : H) (k : ℕ) :
    igahdAnchor f xStar α s β x₀ x₁ k =
      let x := igahdX f α s β x₀ x₁
      x (k - 1) - xStar +
        igahdTau α k • (x k - x (k - 1) + (β * √s) • gradient f (x (k - 1))) := rfl

/-- Discrete Lyapunov energy
$$\mathcal{E}_k := \tau_k^2\bigl(f(x_k) - f^\star\bigr) + \frac{1}{2s}\lVert v_k \rVert^2.$$ -/
noncomputable def igahdEnergy (f : H → ℝ) (xStar : H) (α s β : ℝ) (x₀ x₁ : H) (k : ℕ) : ℝ :=
  igahdTau α k ^ 2 * (f (igahdX f α s β x₀ x₁ k) - minVal f) +
    1 / (2 * s) * ‖igahdAnchor f xStar α s β x₀ x₁ k‖ ^ 2

/-- Defining equation for `igahdEnergy`. -/
theorem igahdEnergy_def (f : H → ℝ) (xStar : H) (α s β : ℝ) (x₀ x₁ : H) (k : ℕ) :
    igahdEnergy f xStar α s β x₀ x₁ k =
      igahdTau α k ^ 2 * (f (igahdX f α s β x₀ x₁ k) - minVal f) +
        1 / (2 * s) * ‖igahdAnchor f xStar α s β x₀ x₁ k‖ ^ 2 := rfl

/-- Nonnegativity $\mathcal{E}_k \ge 0$ of the discrete Lyapunov energy whenever
`xStar ∈ argminSet f` and $s > 0$. -/
theorem igahdEnergy_nonneg {f : H → ℝ} {xStar : H} (hx : xStar ∈ argminSet f) {α s β : ℝ}
    (hs : 0 < s) (x₀ x₁ : H) (k : ℕ) :
    0 ≤ igahdEnergy f xStar α s β x₀ x₁ k := by
  have hres : 0 ≤ f (igahdX f α s β x₀ x₁ k) - minVal f := sub_minVal_nonneg ⟨xStar, hx⟩ _
  rw [igahdEnergy_def]
  positivity

end RecurrenceAndEnergy

/-! ### Smooth convex interpolation and refined one-step gradient estimate -/

section LocalEstimate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

open PaperLib.Optimization.FirstOrder in
/-- Standard quadratic upper bound (descent inequality) on a real Hilbert space: if `f : H → ℝ` is
Fréchet differentiable with $L$-Lipschitz gradient (`0 ≤ L`), then
$f(y) \le f(x) + \langle \nabla f(x), y - x \rangle + \frac{L}{2}\lVert y - x \rVert^2$. -/
theorem apply_le_add_inner_gradient_add_half_lip {f : H → ℝ} {L : ℝ}
    (hf_diff : Differentiable ℝ f) (hL : 0 ≤ L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖) (x y : H) :
    f y ≤ f x + ⟪gradient f x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  have hsmooth : TauCeti.HasLipschitzGrad L f (gradient f) :=
    ⟨hL, fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff z).hasGradientAt, hf_lip⟩
  exact hsmooth.apply_le_add_inner_add_div_norm_sq x y

/-- One-step gradient descent upper bound retaining the exact coefficient
$a = s(1 - sL/2) = \mathrm{igahdCoeffA}(s, sL)$:
$f(y - s\nabla f(y)) \le f(y) - s(1 - sL/2)\lVert \nabla f(y) \rVert^2$. -/
theorem apply_sub_smul_gradient_le {f : H → ℝ} {L : ℝ}
    (hf_diff : Differentiable ℝ f) (hL : 0 ≤ L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖) (s : ℝ) (y : H) :
    f (y - s • gradient f y) ≤ f y - igahdCoeffA s (igahdQ s L) * ‖gradient f y‖ ^ 2 := by
  have hdesc := apply_le_add_inner_gradient_add_half_lip hf_diff hL hf_lip y (y - s • gradient f y)
  have hdiff : y - s • gradient f y - y = -(s • gradient f y) := sub_sub_cancel_left y _
  have hinner : ⟪gradient f y, -(s • gradient f y)⟫ = -(s * ‖gradient f y‖ ^ 2) := by
    rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm : ‖-(s • gradient f y)‖ ^ 2 = s ^ 2 * ‖gradient f y‖ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hdiff, hinner, hnorm] at hdesc
  rw [igahdCoeffA_def, igahdQ_def]
  linarith

open PaperLib.Optimization.FirstOrder in
/-- Smooth convex interpolation inequality on a real Hilbert space: for a convex Fréchet
differentiable function `f : H → ℝ` whose gradient is $L$-Lipschitz with $L > 0$,
$$f(y) \le f(x) + \langle \nabla f(y), y - x \rangle
  - \frac{1}{2L}\lVert \nabla f(x) - \nabla f(y) \rVert^2.$$ -/
theorem smooth_convex_interpolation {f : H → ℝ} {L : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖) (x y : H) :
    f y ≤ f x + ⟪gradient f y, y - x⟫ - 1 / (2 * L) * ‖gradient f x - gradient f y‖ ^ 2 := by
  let h : H → ℝ := fun z ↦ f z - ⟪gradient f y, z⟫
  let gh : H → H := fun z ↦ gradient f z - gradient f y
  have hsmooth : TauCeti.HasLipschitzGrad L h gh := by
    refine ⟨hL.le, fun z ↦ ?_, fun u v ↦ ?_⟩
    · rw [show innerSL ℝ (gh z) = innerSL ℝ (gradient f z) - innerSL ℝ (gradient f y) from
        map_sub (innerSL ℝ) _ _]
      exact (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff z).hasGradientAt).fun_sub
        (innerSL ℝ (gradient f y)).hasFDerivAt
    · dsimp only [gh]
      rw [sub_sub_sub_cancel_right]
      exact hf_lip u v
  have hmin_y : IsMinOn h Set.univ y := by
    intro z _
    have htan := hf_conv.add_inner_le_of_hasFDerivAt
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff y).hasGradientAt) z
    rw [inner_sub_right] at htan
    change f y - ⟪gradient f y, y⟫ ≤ f z - ⟪gradient f y, z⟫
    linarith
  have hgrad_sq := hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin_y x
  have hdiv : 1 / (2 * L) * ‖gh x‖ ^ 2 ≤ h x - h y := by
    have hmul := mul_le_mul_of_nonneg_left hgrad_sq (by positivity : 0 ≤ 1 / (2 * L))
    rwa [← mul_assoc, one_div_mul_cancel (by positivity : (2 * L : ℝ) ≠ 0), one_mul] at hmul
  dsimp only [h, gh] at hdiv
  have hinner_yx : ⟪gradient f y, y⟫ - ⟪gradient f y, x⟫ = ⟪gradient f y, y - x⟫ :=
    (inner_sub_right (gradient f y) y x).symm
  linarith

/-- Refined one-step gradient inequality retaining the exact dissipative coefficients
$a = s(1 - q/2)$ and $b = 1/(2L)$ (with $q = sL$):
$$f(y - s\nabla f(y)) \le f(x) + \langle \nabla f(y), y - x \rangle
  - a\lVert \nabla f(y) \rVert^2 - b\lVert \nabla f(x) - \nabla f(y) \rVert^2.$$ -/
theorem gradient_step_refined_le {f : H → ℝ} {L s : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖) (x y : H) :
    f (y - s • gradient f y) ≤
      f x + ⟪gradient f y, y - x⟫ -
        igahdCoeffA s (igahdQ s L) * ‖gradient f y‖ ^ 2 -
        igahdCoeffB L * ‖gradient f x - gradient f y‖ ^ 2 := by
  have hstep := apply_sub_smul_gradient_le hf_diff hL.le hf_lip s y
  have hinterp := smooth_convex_interpolation hf_conv hf_diff hL hf_lip x y
  rw [igahdCoeffB_def]
  linarith

/-! ### Margin identities, strict sharpness, weakened $s/2$ bound, and minimizer specialization -/

/-- Exact margin $a - s/2 = s(1 - q)/2$ of the gradient-norm coefficient over $s/2$. -/
theorem igahdCoeffA_sub_half (s q : ℝ) :
    igahdCoeffA s q - s / 2 = s * (1 - q) / 2 := by
  rw [igahdCoeffA_def]
  ring

/-- Exact margin $b - s/2 = (1 - sL)/(2L)$ of the gradient-difference coefficient over $s/2$ for
any $L \ne 0$. -/
theorem igahdCoeffB_sub_half {L : ℝ} (hL : L ≠ 0) (s : ℝ) :
    igahdCoeffB L - s / 2 = (1 - igahdQ s L) / (2 * L) := by
  rw [igahdCoeffB_def, igahdQ_def]
  field_simp

/-- Lower bound $s/2 \le a = s(1 - sL/2)$ when $L > 0$, $s > 0$, and $s \le 1/L$. -/
theorem half_le_igahdCoeffA {L s : ℝ} (hL : 0 < L) (hs_pos : 0 < s) (hs_le : s ≤ 1 / L) :
    s / 2 ≤ igahdCoeffA s (igahdQ s L) := by
  have hq : igahdQ s L ≤ 1 := igahdQ_le_one hL hs_le
  have hmargin : 0 ≤ igahdCoeffA s (igahdQ s L) - s / 2 := by
    rw [igahdCoeffA_sub_half]
    exact div_nonneg (mul_nonneg hs_pos.le (sub_nonneg.mpr hq)) zero_le_two
  exact sub_nonneg.mp hmargin

/-- Lower bound $s/2 \le b = 1/(2L)$ when $L > 0$ and $s \le 1/L$. -/
theorem half_le_igahdCoeffB {L s : ℝ} (hL : 0 < L) (hs_le : s ≤ 1 / L) :
    s / 2 ≤ igahdCoeffB L := by
  have hq : igahdQ s L ≤ 1 := igahdQ_le_one hL hs_le
  have hmargin : 0 ≤ igahdCoeffB L - s / 2 := by
    rw [igahdCoeffB_sub_half hL.ne']
    exact div_nonneg (sub_nonneg.mpr hq) (mul_nonneg zero_le_two hL.le)
  exact sub_nonneg.mp hmargin

/-- Strict sharpness $s/2 < a = s(1 - sL/2)$ in the sub-maximal step-size regime $0 < s < 1/L$. -/
theorem half_lt_igahdCoeffA_of_lt {L s : ℝ} (hL : 0 < L) (hs_pos : 0 < s) (hs_lt : s < 1 / L) :
    s / 2 < igahdCoeffA s (igahdQ s L) := by
  have hq : igahdQ s L < 1 := igahdQ_lt_one hL hs_lt
  have hmargin : 0 < igahdCoeffA s (igahdQ s L) - s / 2 := by
    rw [igahdCoeffA_sub_half]
    exact div_pos (mul_pos hs_pos (sub_pos.mpr hq)) two_pos
  exact sub_pos.mp hmargin

/-- Strict sharpness $s/2 < b = 1/(2L)$ whenever $L > 0$ and $s < 1/L$. -/
theorem half_lt_igahdCoeffB_of_lt {L s : ℝ} (hL : 0 < L) (hs_lt : s < 1 / L) :
    s / 2 < igahdCoeffB L := by
  have hq : igahdQ s L < 1 := igahdQ_lt_one hL hs_lt
  have hmargin : 0 < igahdCoeffB L - s / 2 := by
    rw [igahdCoeffB_sub_half hL.ne']
    exact div_pos (sub_pos.mpr hq) (mul_pos two_pos hL)
  exact sub_pos.mp hmargin

/-- For $L > 0$ and $s > 0$, the margin $a - s/2$ vanishes if and only if $s = 1/L$. -/
theorem igahdCoeffA_eq_half_iff {L s : ℝ} (hL : 0 < L) (hs_pos : 0 < s) :
    igahdCoeffA s (igahdQ s L) = s / 2 ↔ s = 1 / L := by
  rw [← sub_eq_zero, igahdCoeffA_sub_half, div_eq_zero_iff]
  simp only [two_ne_zero, or_false, mul_eq_zero, hs_pos.ne', false_or, sub_eq_zero, igahdQ_def]
  exact eq_comm.trans (eq_div_iff hL.ne').symm

/-- For $L > 0$, the margin $b - s/2$ vanishes if and only if $s = 1/L$. -/
theorem igahdCoeffB_eq_half_iff {L s : ℝ} (hL : 0 < L) :
    igahdCoeffB L = s / 2 ↔ s = 1 / L := by
  have h2L : (2 * L : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hL.ne'
  rw [← sub_eq_zero, igahdCoeffB_sub_half hL.ne', div_eq_zero_iff]
  simp only [h2L, or_false, sub_eq_zero, igahdQ_def]
  exact eq_comm.trans (eq_div_iff hL.ne').symm

/-- For $L > 0$ and $s > 0$, both dissipative margins vanish simultaneously ($a = s/2$ and
$b = s/2$) if and only if $s = 1/L$. -/
theorem igahdCoeffA_and_igahdCoeffB_eq_half_iff {L s : ℝ} (hL : 0 < L) (hs_pos : 0 < s) :
    (igahdCoeffA s (igahdQ s L) = s / 2 ∧ igahdCoeffB L = s / 2) ↔ s = 1 / L := by
  rw [igahdCoeffA_eq_half_iff hL hs_pos, igahdCoeffB_eq_half_iff hL, and_self]

/-- Weakened one-step gradient inequality replacing both exact coefficients $a$ and $b$ by their
common lower bound $s/2$ when $0 < s \le 1/L$. -/
theorem gradient_step_weakened_le {f : H → ℝ} {L s : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L) (x y : H) :
    f (y - s • gradient f y) ≤
      f x + ⟪gradient f y, y - x⟫ -
        s / 2 * ‖gradient f y‖ ^ 2 -
        s / 2 * ‖gradient f x - gradient f y‖ ^ 2 := by
  have href := gradient_step_refined_le (s := s) hf_conv hf_diff hL hf_lip x y
  have ha := mul_le_mul_of_nonneg_right (half_le_igahdCoeffA hL hs_pos hs_le)
    (sq_nonneg ‖gradient f y‖)
  have hb := mul_le_mul_of_nonneg_right (half_le_igahdCoeffB hL hs_le)
    (sq_nonneg ‖gradient f x - gradient f y‖)
  linarith

/-- Specialization of the refined gradient-step inequality to a global minimizer
`xStar ∈ argminSet f`, yielding
$f(y - s\nabla f(y)) - f^\star \le \langle \nabla f(y), y - x^\star \rangle
  - (a + b)\lVert \nabla f(y) \rVert^2$. -/
theorem gradient_step_sub_minVal_le {f : H → ℝ} {L s : ℝ} {xStar : H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) (hL : 0 < L)
    (hf_lip : ∀ u v : H, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖)
    (hx : xStar ∈ argminSet f) (y : H) :
    f (y - s • gradient f y) - minVal f ≤
      ⟪gradient f y, y - xStar⟫ -
        (igahdCoeffA s (igahdQ s L) + igahdCoeffB L) * ‖gradient f y‖ ^ 2 := by
  have href := gradient_step_refined_le (s := s) hf_conv hf_diff hL hf_lip xStar y
  rw [gradient_eq_zero_of_mem_argminSet hf_diff hx, zero_sub, norm_neg,
    ← minVal_eq_of_mem_argminSet hx] at href
  linarith

end LocalEstimate

end Papers.arxiv_2608_28088
