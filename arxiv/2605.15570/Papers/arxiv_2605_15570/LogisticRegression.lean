module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kabenge Hamiss, Mohammed Alshahrani,
   Mujahid N. Syed, "Spectral conjugate gradient projection methods for large-scale monotone
   equations without Lipschitz continuity", arXiv:2605.15570, https://arxiv.org/abs/2605.15570v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2605_15570.Preliminaries
public import Papers.arxiv_2605_15570.Methods
public import Papers.arxiv_2605_15570.Convergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Application to Regularized Logistic Regression

This module formalizes Section 7 of Kabenge Hamiss, Mohammed Alshahrani, and Mujahid N. Syed,
*Spectral conjugate gradient projection methods for large-scale monotone equations without
Lipschitz continuity* (`arXiv:2605.15570v1`), under standard Lean axioms:

1. **Box constraint set and componentwise clamping projection**: the $\ell_\infty$-ball
   `boxSet C = {x | ∀ j, |x_j| ≤ C}` with nonemptiness, closedness, convexity, and compactness
   for `0 ≤ C`, the componentwise clamping map `boxClamp C`, and exact equality with the
   Euclidean metric projection `projSet_boxSet_eq_boxClamp` (`main.tex`, line 734).
2. **Regularized logistic regression objective and gradient**: the $\ell_2$-regularized empirical
   logistic loss `logregObj` and its gradient mapping `logregGrad`
   (`hasGradientAt_logregObj`).
3. **Strong monotonicity, Lipschitz continuity, and interior solution existence (Assumptions
   A1–A3)**: strong monotonicity `stronglyMonotone_logregGrad`
   (`μ ‖x - y‖^2 ≤ ⟪G(x) - G(y), x - y⟫`), global monotonicity `isMonotoneOperator_logregGrad`,
   strict monotonicity `strictMonotone_logregGrad`, global Lipschitz continuity
   `isLipschitzMapping_logregGrad` with constant `L = (1 / (4 N)) ∑_i ‖a_i‖^2 + μ`,
   nonemptiness of the constrained solution set `hasNonemptySolutionSet_boxSet_logregGrad`
   whenever `2 log 2 / μ < C^2`, parameter verification `table_logreg_params_valid` for
   `μ = 1 / 10` and `C = 10`, and direct instantiation of both global convergence theorems
   (`logreg_gmop_convergence` and `logreg_gcgpm_convergence`).

## Main declarations

- `boxSet`, `boxSet_def`, `mem_boxSet_iff`, `zero_mem_boxSet`, `nonempty_boxSet`,
  `isClosed_boxSet`, `convex_boxSet`, `isCompact_boxSet`
- `boxClamp`, `boxClamp_def`, `boxClamp_apply`, `projSet_boxSet_eq_boxClamp`
- `logregObj`, `logregObj_def`, `logregObj_apply`, `logregGrad`, `logregGrad_def`,
  `logregGrad_apply`, `hasGradientAt_logregObj`, `continuous_logregObj`
- `stronglyMonotone_logregGrad`, `isMonotoneOperator_logregGrad`, `strictMonotone_logregGrad`,
  `isLipschitzMapping_logregGrad`, `continuous_logregGrad`,
  `hasNonemptySolutionSet_boxSet_logregGrad`, `table_logreg_params_valid`,
  `logreg_gmop_convergence`, `logreg_gcgpm_convergence`
-/

@[expose] public section

open Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2605_15570

/-! ### Section 7: Box Constraint Set and Componentwise Clamping Projection -/

/-- Box constraint set `Γ = {x ∈ ℝ^n | ∀ j, |x_j| ≤ C}`. -/
def boxSet {n : ℕ} (C : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ j : Fin n, |x.ofLp j| ≤ C}

/-- Definitional unfolding of `boxSet`. -/
theorem boxSet_def {n : ℕ} (C : ℝ) :
    boxSet C = {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, |x.ofLp j| ≤ C} :=
  rfl

/-- Membership characterization for `boxSet`. -/
@[simp, grind =]
theorem mem_boxSet_iff {n : ℕ} {C : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ boxSet C ↔ ∀ j : Fin n, |x.ofLp j| ≤ C :=
  Iff.rfl

/-- The origin `0` belongs to `boxSet C` whenever `0 ≤ C`. -/
theorem zero_mem_boxSet {n : ℕ} {C : ℝ} (hC : 0 ≤ C) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ boxSet C := by
  intro _
  simpa using hC

/-- `boxSet C` is nonempty whenever `0 ≤ C`. -/
theorem nonempty_boxSet {n : ℕ} {C : ℝ} (hC : 0 ≤ C) :
    (boxSet (n := n) C).Nonempty :=
  ⟨0, zero_mem_boxSet hC⟩

/-- `boxSet C` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_boxSet {n : ℕ} (C : ℝ) : IsClosed (boxSet (n := n) C) := by
  have heq : boxSet (n := n) C = ⋂ j : Fin n, {x : EuclideanSpace ℝ (Fin n) | |x.ofLp j| ≤ C} := by
    ext x
    simp
  rw [heq]
  refine isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
  exact ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).abs

/-- `boxSet C` is convex. -/
theorem convex_boxSet {n : ℕ} (C : ℝ) : Convex ℝ (boxSet (n := n) C) := by
  intro x hx y hy a b ha hb hab j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc
    |a * x.ofLp j + b * y.ofLp j|
        ≤ |a * x.ofLp j| + |b * y.ofLp j| := abs_add_le _ _
    _ = a * |x.ofLp j| + b * |y.ofLp j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * C + b * C :=
        add_le_add (mul_le_mul_of_nonneg_left (hx j) ha) (mul_le_mul_of_nonneg_left (hy j) hb)
    _ = (a + b) * C := by ring
    _ = C := by rw [hab, one_mul]

/-- `boxSet C` is compact whenever `0 ≤ C`. -/
theorem isCompact_boxSet {n : ℕ} {C : ℝ} (hC : 0 ≤ C) :
    IsCompact (boxSet (n := n) C) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ((n : ℝ) * C)).of_isClosed_subset
    (isClosed_boxSet C) fun x hx ↦ ?_
  simp only [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ ((n : ℝ) * C) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ j : Fin n, ‖x.ofLp j‖ ^ 2
          = ∑ j : Fin n, |x.ofLp j| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ ∑ _ : Fin n, C ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact pow_le_pow_left₀ (abs_nonneg _) (hx j) 2
      _ = (n : ℝ) * C ^ 2 := by simp
      _ ≤ ((n : ℝ) * C) ^ 2 := by
          have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
            rcases Nat.eq_zero_or_pos n with rfl | hn_pos
            · simp
            · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
              nlinarith
          nlinarith [sq_nonneg C]
  have hR : 0 ≤ (n : ℝ) * C := mul_nonneg (Nat.cast_nonneg n) hC
  nlinarith [norm_nonneg x]

/-- Componentwise box clamping `max (-C) (min (x_j) C)` (`main.tex`, line 734). -/
noncomputable def boxClamp {n : ℕ} (C : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦ intervalProj (-C) C (x.ofLp j)

/-- Definitional unfolding of `boxClamp`. -/
theorem boxClamp_def {n : ℕ} (C : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    boxClamp C x = WithLp.toLp 2 fun j : Fin n ↦ intervalProj (-C) C (x.ofLp j) :=
  rfl

/-- Coordinate evaluation of `boxClamp`. -/
@[simp, grind =]
theorem boxClamp_apply {n : ℕ} (C : ℝ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (boxClamp C x).ofLp j = intervalProj (-C) C (x.ofLp j) :=
  rfl

/-- `boxClamp C x` lies in `boxSet C` whenever `0 ≤ C`. -/
theorem boxClamp_mem_boxSet {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (x : EuclideanSpace ℝ (Fin n)) :
    boxClamp C x ∈ boxSet C := by
  intro j
  rw [boxClamp_apply, abs_le]
  exact ⟨le_intervalProj (-C) C (x.ofLp j), intervalProj_le (by linarith) (x.ofLp j)⟩

/-- Points already in `boxSet C` are fixed by `boxClamp C`. -/
@[simp]
theorem boxClamp_eq_self {n : ℕ} {C : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boxSet C) :
    boxClamp C x = x := by
  ext j
  rw [boxClamp_apply]
  exact intervalProj_eq_self (abs_le.mp (hx j))

/-- The Euclidean metric projection `projSet (boxSet C)` coincides with componentwise clamping
`boxClamp C` whenever `0 ≤ C` (`main.tex`, Section 7, line 734). -/
theorem projSet_boxSet_eq_boxClamp {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (x : EuclideanSpace ℝ (Fin n)) :
    projSet (boxSet C) (nonempty_boxSet hC) (isClosed_boxSet C) (convex_boxSet C) x =
      boxClamp C x := by
  symm
  rw [eq_projSet_iff]
  refine ⟨boxClamp_mem_boxSet hC x, fun y hy ↦ ?_⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, PiLp.sub_apply, boxClamp_apply]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  have hyj : -C ≤ y.ofLp j ∧ y.ofLp j ≤ C := abs_le.mp (hy j)
  rcases le_total (x.ofLp j) (-C) with hle1 | hge1
  · rw [intervalProj_of_le_left (by linarith) hle1]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hyj.1) (sub_nonpos.mpr hle1)
  · rcases le_total (x.ofLp j) C with hle2 | hge2
    · rw [intervalProj_eq_self ⟨hge1, hle2⟩]
      simp
    · rw [intervalProj_of_right_le (by linarith) hge2]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hyj.2) (sub_nonneg.mpr hge2)

/-! ### Section 7: Regularized Logistic Regression Objective and Gradient -/

/-- $\ell_2$-regularized logistic regression objective
`f(x) = (1 / N) ∑_{i=1}^N log(1 + exp(-b_i ⟪a_i, x⟫)) + (μ / 2) ‖x‖^2`. -/
noncomputable def logregObj {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ)) +
    (μ / 2) * ‖x‖ ^ 2

/-- Definitional unfolding of `logregObj`. -/
theorem logregObj_def {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    logregObj a b μ x =
      (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ)) +
        (μ / 2) * ‖x‖ ^ 2 :=
  rfl

/-- Simp evaluation formula for `logregObj`. -/
@[simp, grind =]
theorem logregObj_apply {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    logregObj a b μ x =
      (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ)) +
        (μ / 2) * ‖x‖ ^ 2 :=
  rfl

/-- Evaluation of `logregObj` at `0` when `1 ≤ N`: `logregObj a b μ 0 = Real.log 2`. -/
theorem logregObj_zero {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (μ : ℝ) (hN : 1 ≤ N) :
    logregObj a b μ 0 = Real.log 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [logregObj_apply, inner_zero_right, mul_zero, Real.exp_zero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num
  field_simp

/-- Quadratic lower bound `(μ / 2) * ‖x‖ ^ 2 ≤ logregObj a b μ x`. -/
theorem mul_norm_sq_le_logregObj {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (μ / 2) * ‖x‖ ^ 2 ≤ logregObj a b μ x := by
  rw [logregObj_apply]
  have hlog : 0 ≤ ∑ i : Fin N, Real.log (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ)) := by
    refine Finset.sum_nonneg fun i _ ↦ Real.log_nonneg ?_
    have hexp : 0 ≤ Real.exp (-b i * ⟪a i, x⟫_ℝ) := (Real.exp_pos _).le
    linarith
  have h1 : 0 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (1 + Real.exp (-b i * ⟪a i, x⟫_ℝ)) :=
    mul_nonneg (by positivity) hlog
  linarith

/-- Gradient mapping `G(x) = ∇ f(x) = -(1 / N) ∑_i (b_i / (1 + exp(b_i ⟪a_i, x⟫))) a_i + μ x`. -/
noncomputable def logregGrad {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -(1 / (N : ℝ)) • ∑ i : Fin N, (b i / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) • a i + μ • x

/-- Definitional unfolding of `logregGrad`. -/
theorem logregGrad_def {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    logregGrad a b μ x =
      -(1 / (N : ℝ)) • ∑ i : Fin N, (b i / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) • a i + μ • x :=
  rfl

/-- Simp evaluation formula for `logregGrad`. -/
@[simp, grind =]
theorem logregGrad_apply {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    logregGrad a b μ x =
      -(1 / (N : ℝ)) • ∑ i : Fin N, (b i / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) • a i + μ • x :=
  rfl

private lemma hasDerivAt_log_one_add_exp_neg_mul (β t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + Real.exp (-β * s)))
      (-(β / (1 + Real.exp (β * t)))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -β * s) (-β) t := by
    simpa using (hasDerivAt_id t).const_mul (-β)
  have hexp : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-β * s))
      (Real.exp (-β * t) * (-β)) t :=
    (hlin.exp).const_add 1
  have hpos : 0 < 1 + Real.exp (-β * t) := by positivity
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + Real.exp (-β * s)))
      ((Real.exp (-β * t) * (-β)) / (1 + Real.exp (-β * t))) t :=
    hexp.log hpos.ne'
  convert hlog using 1
  have hexp_mul : Real.exp (-(β * t)) * Real.exp (β * t) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hden1 : 1 + Real.exp (-β * t) ≠ 0 := hpos.ne'
  have hden2 : 1 + Real.exp (β * t) ≠ 0 := by positivity
  rw [neg_mul] at hden1 ⊢
  field_simp
  linear_combination β * hexp_mul

/-- Exact gradient theorem `HasGradientAt (logregObj a b μ) (logregGrad a b μ x) x`. -/
theorem hasGradientAt_logregObj {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (logregObj a b μ) (logregGrad a b μ x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ i : Fin N,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.log (1 + Real.exp (-b i * ⟪a i, y⟫_ℝ)))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
          (-(b i / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) • a i)) x := by
    intro i
    have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪a i, y⟫_ℝ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (a i)) x :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (a i)).hasFDerivAt
    have hcomp := (hasDerivAt_log_one_add_exp_neg_mul (b i) ⟪a i, x⟫_ℝ).comp_hasFDerivAt x hinner
    simpa only [Function.comp_def, map_smul] using hcomp
  have hsum : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        ∑ i : Fin N, Real.log (1 + Real.exp (-b i * ⟪a i, y⟫_ℝ)))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (∑ i : Fin N, -(b i / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) • a i)) x := by
    have h1 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
    simpa only [map_sum] using h1
  have hloss : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (1 + Real.exp (-b i * ⟪a i, y⟫_ℝ)))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (-(1 / (N : ℝ)) • ∑ i : Fin N, (b i / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) • a i)) x := by
    refine (hsum.const_mul (1 / (N : ℝ))).congr_fderiv ?_
    ext y
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
      neg_smul, Finset.sum_neg_distrib, inner_neg_left, inner_smul_left, starRingEnd_apply,
      star_trivial]
    ring
  have hreg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (μ / 2) * ‖y‖ ^ 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (μ • x)) x := by
    refine ((hasFDerivAt_id x).norm_sq.const_mul (μ / 2)).congr_fderiv ?_
    ext y
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, inner_smul_left,
      starRingEnd_apply, star_trivial, id_eq]
    ring
  refine (hloss.add hreg).congr_fderiv ?_
  ext y
  simp [InnerProductSpace.toDual_apply_apply]

/-- Continuity of `logregObj a b μ`. -/
theorem continuous_logregObj {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (μ : ℝ) :
    Continuous (logregObj a b μ) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasGradientAt_logregObj a b μ x).continuousAt

/-! ### Section 7: Strong Monotonicity, Lipschitz Continuity, and Solution Existence -/

private noncomputable def negSigmoid (t : ℝ) : ℝ :=
  -(1 / (1 + Real.exp t))

private lemma hasDerivAt_negSigmoid (t : ℝ) :
    HasDerivAt negSigmoid (Real.exp t / (1 + Real.exp t) ^ 2) t := by
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp s) (Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_add 1
  have hpos : 0 < 1 + Real.exp t := by positivity
  have hinv := (hden.inv hpos.ne').neg
  convert hinv using 1
  · ext s
    simp [negSigmoid, one_div]
  · ring

private lemma deriv_negSigmoid_pos (t : ℝ) :
    0 < Real.exp t / (1 + Real.exp t) ^ 2 := by
  positivity

private lemma deriv_negSigmoid_le (t : ℝ) :
    Real.exp t / (1 + Real.exp t) ^ 2 ≤ 1 / 4 := by
  have hpos : 0 < (1 + Real.exp t) ^ 2 := by positivity
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
  nlinarith [sq_nonneg (1 - Real.exp t)]

private lemma monotone_negSigmoid : Monotone negSigmoid := by
  refine monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_negSigmoid t).differentiableAt) fun t ↦ ?_
  rw [(hasDerivAt_negSigmoid t).deriv]
  exact (deriv_negSigmoid_pos t).le

private lemma abs_negSigmoid_sub_le (t₁ t₂ : ℝ) :
    |negSigmoid t₁ - negSigmoid t₂| ≤ (1 / 4) * |t₁ - t₂| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := negSigmoid) (f' := fun t ↦ Real.exp t / (1 + Real.exp t) ^ 2) (s := Set.univ)
    (C := 1 / 4) (fun t _ ↦ (hasDerivAt_negSigmoid t).hasDerivWithinAt)
    (fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (deriv_negSigmoid_pos t)]
      exact deriv_negSigmoid_le t)
    convex_univ (Set.mem_univ t₂) (Set.mem_univ t₁)
  simpa only [Real.norm_eq_abs] using h

private lemma logregGrad_sub_eq {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) (μ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    logregGrad a b μ x - logregGrad a b μ y =
      (1 / (N : ℝ)) •
        ∑ i : Fin N, (b i * (negSigmoid (b i * ⟪a i, x⟫_ℝ) -
          negSigmoid (b i * ⟪a i, y⟫_ℝ))) • a i +
      μ • (x - y) := by
  simp only [logregGrad_apply, negSigmoid]
  have hsum :
      -(1 / (N : ℝ)) • ∑ i : Fin N, (b i / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) • a i -
        (-(1 / (N : ℝ)) • ∑ i : Fin N, (b i / (1 + Real.exp (b i * ⟪a i, y⟫_ℝ))) • a i) =
      (1 / (N : ℝ)) •
        ∑ i : Fin N,
          (b i * (-(1 / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) -
            -(1 / (1 + Real.exp (b i * ⟪a i, y⟫_ℝ))))) • a i := by
    rw [neg_smul, neg_smul, sub_neg_eq_add, ← sub_eq_neg_add, ← smul_sub,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul]
    congr 1
    ring
  calc
    (-(1 / (N : ℝ)) • ∑ i : Fin N, (b i / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) • a i + μ • x) -
        (-(1 / (N : ℝ)) • ∑ i : Fin N, (b i / (1 + Real.exp (b i * ⟪a i, y⟫_ℝ))) • a i + μ • y)
        = (-(1 / (N : ℝ)) • ∑ i : Fin N, (b i / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) • a i -
            -(1 / (N : ℝ)) • ∑ i : Fin N, (b i / (1 + Real.exp (b i * ⟪a i, y⟫_ℝ))) • a i) +
          (μ • x - μ • y) := by abel
    _ = (1 / (N : ℝ)) •
          ∑ i : Fin N,
            (b i * (-(1 / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) -
              -(1 / (1 + Real.exp (b i * ⟪a i, y⟫_ℝ))))) • a i +
        μ • (x - y) := by rw [hsum, smul_sub]

/-- Strong monotonicity of `logregGrad a b μ`:
`μ * ‖x - y‖ ^ 2 ≤ ⟪logregGrad a b μ x - logregGrad a b μ y, x - y⟫_ℝ`. -/
theorem stronglyMonotone_logregGrad {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) {μ : ℝ} (x y : EuclideanSpace ℝ (Fin n)) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪logregGrad a b μ x - logregGrad a b μ y, x - y⟫_ℝ := by
  rw [logregGrad_sub_eq, inner_add_left, inner_smul_left, inner_smul_left,
    sum_inner, real_inner_self_eq_norm_sq]
  simp only [starRingEnd_apply, star_trivial, inner_smul_left]
  have hloss : 0 ≤ (1 / (N : ℝ)) * ∑ i : Fin N,
      (b i * (negSigmoid (b i * ⟪a i, x⟫_ℝ) - negSigmoid (b i * ⟪a i, y⟫_ℝ))) *
        ⟪a i, x - y⟫_ℝ := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    have hdiff : b i * ⟪a i, x⟫_ℝ - b i * ⟪a i, y⟫_ℝ = b i * ⟪a i, x - y⟫_ℝ := by
      rw [inner_sub_right]
      ring
    have hrew :
        (b i * (negSigmoid (b i * ⟪a i, x⟫_ℝ) - negSigmoid (b i * ⟪a i, y⟫_ℝ))) *
          ⟪a i, x - y⟫_ℝ =
        (negSigmoid (b i * ⟪a i, x⟫_ℝ) - negSigmoid (b i * ⟪a i, y⟫_ℝ)) *
          (b i * ⟪a i, x⟫_ℝ - b i * ⟪a i, y⟫_ℝ) := by
      rw [hdiff]
      ring
    rw [hrew]
    rcases le_total (b i * ⟪a i, x⟫_ℝ) (b i * ⟪a i, y⟫_ℝ) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (monotone_negSigmoid h)) (sub_nonpos.mpr h)
    · exact mul_nonneg (sub_nonneg.mpr (monotone_negSigmoid h)) (sub_nonneg.mpr h)
  linarith

/-- Global monotonicity (`IsMonotoneOperator`) of `logregGrad a b μ` whenever `0 ≤ μ`
(Assumption A2). -/
theorem isMonotoneOperator_logregGrad {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    IsMonotoneOperator (logregGrad a b μ) := by
  rw [isMonotoneOperator_euclidean_iff]
  intro x y
  have h1 : 0 ≤ μ * ‖x - y‖ ^ 2 := by positivity
  exact h1.trans (stronglyMonotone_logregGrad a b x y)

/-- Strict monotonicity of `logregGrad a b μ` whenever `0 < μ` and `x ≠ y`. -/
theorem strictMonotone_logregGrad {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) {μ : ℝ} (hμ : 0 < μ) {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    0 < ⟪logregGrad a b μ x - logregGrad a b μ y, x - y⟫_ℝ := by
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hpos : 0 < μ * ‖x - y‖ ^ 2 := by positivity
  exact hpos.trans_le (stronglyMonotone_logregGrad a b x y)

/-- Global Lipschitz continuity of `logregGrad a b μ` with Lipschitz constant
`L = (1 / (4 N)) ∑_{i=1}^N ‖a_i‖^2 + μ` whenever `1 ≤ N`, `∀ i, (b i)^2 = 1`, and `0 < μ`
(Assumption A3, `main.tex`, line 734). -/
theorem isLipschitzMapping_logregGrad {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    {b : Fin N → ℝ} (hb : ∀ i : Fin N, (b i) ^ 2 = 1) {μ : ℝ} (hμ : 0 < μ) :
    IsLipschitzMapping ((1 / (4 * (N : ℝ))) * ∑ i : Fin N, ‖a i‖ ^ 2 + μ)
      (logregGrad a b μ) := by
  set L : ℝ := (1 / (4 * (N : ℝ))) * ∑ i : Fin N, ‖a i‖ ^ 2 + μ
  have hasum_nonneg : 0 ≤ ∑ i : Fin N, ‖a i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨by positivity, fun x y ↦ ?_⟩
  rw [logregGrad_sub_eq]
  have hterm : ∀ i : Fin N,
      ‖(b i * (negSigmoid (b i * ⟪a i, x⟫_ℝ) - negSigmoid (b i * ⟪a i, y⟫_ℝ))) • a i‖ ≤
        (1 / 4) * ‖a i‖ ^ 2 * ‖x - y‖ := by
    intro i
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hbi : |b i| = 1 := by
      have hsq : |b i| ^ 2 = 1 ^ 2 := by rw [sq_abs, hb i]; norm_num
      exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp hsq
    have hsig : |negSigmoid (b i * ⟪a i, x⟫_ℝ) - negSigmoid (b i * ⟪a i, y⟫_ℝ)| ≤
        (1 / 4) * (‖a i‖ * ‖x - y‖) := by
      calc
        |negSigmoid (b i * ⟪a i, x⟫_ℝ) - negSigmoid (b i * ⟪a i, y⟫_ℝ)|
            ≤ (1 / 4) * |b i * ⟪a i, x⟫_ℝ - b i * ⟪a i, y⟫_ℝ| := abs_negSigmoid_sub_le _ _
        _ = (1 / 4) * |b i * ⟪a i, x - y⟫_ℝ| := by
            rw [← mul_sub, inner_sub_right]
        _ = (1 / 4) * (|b i| * |⟪a i, x - y⟫_ℝ|) := by rw [abs_mul]
        _ = (1 / 4) * |⟪a i, x - y⟫_ℝ| := by rw [hbi, one_mul]
        _ ≤ (1 / 4) * (‖a i‖ * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
    calc
      |b i| * |negSigmoid (b i * ⟪a i, x⟫_ℝ) - negSigmoid (b i * ⟪a i, y⟫_ℝ)| * ‖a i‖
          = |negSigmoid (b i * ⟪a i, x⟫_ℝ) - negSigmoid (b i * ⟪a i, y⟫_ℝ)| * ‖a i‖ := by
            rw [hbi, one_mul]
      _ ≤ ((1 / 4) * (‖a i‖ * ‖x - y‖)) * ‖a i‖ :=
            mul_le_mul_of_nonneg_right hsig (norm_nonneg _)
      _ = (1 / 4) * ‖a i‖ ^ 2 * ‖x - y‖ := by ring
  calc
    ‖(1 / (N : ℝ)) •
        ∑ i : Fin N, (b i * (negSigmoid (b i * ⟪a i, x⟫_ℝ) -
          negSigmoid (b i * ⟪a i, y⟫_ℝ))) • a i +
      μ • (x - y)‖
        ≤ ‖(1 / (N : ℝ)) •
            ∑ i : Fin N, (b i * (negSigmoid (b i * ⟪a i, x⟫_ℝ) -
              negSigmoid (b i * ⟪a i, y⟫_ℝ))) • a i‖ +
          ‖μ • (x - y)‖ := norm_add_le _ _
    _ = (1 / (N : ℝ)) *
          ‖∑ i : Fin N, (b i * (negSigmoid (b i * ⟪a i, x⟫_ℝ) -
            negSigmoid (b i * ⟪a i, y⟫_ℝ))) • a i‖ +
          μ * ‖x - y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), abs_of_pos hμ]
    _ ≤ (1 / (N : ℝ)) *
          (∑ i : Fin N,
            ‖(b i * (negSigmoid (b i * ⟪a i, x⟫_ℝ) -
              negSigmoid (b i * ⟪a i, y⟫_ℝ))) • a i‖) +
          μ * ‖x - y‖ := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ (1 / (N : ℝ)) * (∑ i : Fin N, (1 / 4) * ‖a i‖ ^ 2 * ‖x - y‖) + μ * ‖x - y‖ := by
        gcongr with i _
        exact hterm i
    _ = ((1 / (4 * (N : ℝ))) * ∑ i : Fin N, ‖a i‖ ^ 2 + μ) * ‖x - y‖ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring

/-- Continuity of `logregGrad a b μ` whenever `∀ i, (b i)^2 = 1` and `0 < μ`. -/
theorem continuous_logregGrad {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    {b : Fin N → ℝ} (hb : ∀ i : Fin N, (b i) ^ 2 = 1) {μ : ℝ} (hμ : 0 < μ) :
    Continuous (logregGrad a b μ) :=
  (isLipschitzMapping_logregGrad a hb hμ).continuous

/-- Existence of a global minimizer of `logregObj a b μ` lying strictly inside `boxSet C` and
satisfying `logregGrad a b μ xStar = 0` whenever `1 ≤ N`, `0 < μ`, `0 < C`, and
`2 * Real.log 2 / μ < C ^ 2`. -/
theorem exists_isMinOn_logregObj_univ {N n : ℕ} (a : Fin N → EuclideanSpace ℝ (Fin n))
    (b : Fin N → ℝ) {μ C : ℝ} (hN : 1 ≤ N) (hμ : 0 < μ) (hC : 0 < C)
    (hbound : 2 * Real.log 2 / μ < C ^ 2) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      (∀ x : EuclideanSpace ℝ (Fin n), logregObj a b μ xStar ≤ logregObj a b μ x) ∧
      ‖xStar‖ ^ 2 ≤ 2 * Real.log 2 / μ ∧
      xStar ∈ boxSet C ∧
      logregGrad a b μ xStar = 0 := by
  have hlog2_lt : Real.log 2 < (μ / 2) * C ^ 2 := by
    rw [div_lt_iff₀ hμ] at hbound
    linarith
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 C := by
    simp [Metric.mem_closedBall, hC.le]
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) C) :=
    isCompact_closedBall 0 C
  obtain ⟨xStar, _, hxStar⟩ :=
    hcomp.exists_isMinOn ⟨0, h0_mem⟩ (continuous_logregObj a b μ).continuousOn
  have hmin : ∀ x : EuclideanSpace ℝ (Fin n), logregObj a b μ xStar ≤ logregObj a b μ x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) C
    · exact hxStar hx
    · simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hCsq : C ^ 2 < ‖x‖ ^ 2 := pow_lt_pow_left₀ hx hC.le (by norm_num)
      have h0_lt : logregObj a b μ 0 < logregObj a b μ x := by
        rw [logregObj_zero a b μ hN]
        have h1 : (μ / 2) * C ^ 2 < (μ / 2) * ‖x‖ ^ 2 :=
          mul_lt_mul_of_pos_left hCsq (by positivity)
        exact hlog2_lt.trans (h1.trans_le (mul_norm_sq_le_logregObj a b μ x))
      exact (hxStar h0_mem).trans h0_lt.le
  have hnorm_sq : ‖xStar‖ ^ 2 ≤ 2 * Real.log 2 / μ := by
    have h1 : (μ / 2) * ‖xStar‖ ^ 2 ≤ Real.log 2 := by
      calc
        (μ / 2) * ‖xStar‖ ^ 2 ≤ logregObj a b μ xStar := mul_norm_sq_le_logregObj a b μ xStar
        _ ≤ logregObj a b μ 0 := hmin 0
        _ = Real.log 2 := logregObj_zero a b μ hN
    rw [le_div_iff₀ hμ]
    linarith
  have hbox : xStar ∈ boxSet C := by
    intro j
    have hj : |xStar.ofLp j| ≤ ‖xStar‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le xStar j
    have hjsq : |xStar.ofLp j| ^ 2 ≤ C ^ 2 := by
      have h1 : |xStar.ofLp j| ^ 2 ≤ ‖xStar‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hj 2
      linarith
    have h3 : |(|xStar.ofLp j|)| ≤ |C| := sq_le_sq.mp hjsq
    rwa [abs_abs, abs_of_pos hC] at h3
  have hgrad : logregGrad a b μ xStar = 0 := by
    have hloc : IsLocalMin (logregObj a b μ) xStar :=
      Filter.Eventually.of_forall hmin
    have hfderiv := hloc.hasFDerivAt_eq_zero (hasGradientAt_logregObj a b μ xStar).hasFDerivAt
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      (hfderiv.trans (map_zero _).symm)
  exact ⟨xStar, hmin, hnorm_sq, hbox, hgrad⟩

/-- Assumption A1 holds for regularized logistic regression on `boxSet C` whenever `1 ≤ N`,
`0 < μ`, `0 < C`, and `2 * Real.log 2 / μ < C ^ 2`:
`HasNonemptySolutionSet (boxSet C) (logregGrad a b μ)`. -/
theorem hasNonemptySolutionSet_boxSet_logregGrad {N n : ℕ}
    (a : Fin N → EuclideanSpace ℝ (Fin n)) (b : Fin N → ℝ) {μ C : ℝ}
    (hN : 1 ≤ N) (hμ : 0 < μ) (hC : 0 < C) (hbound : 2 * Real.log 2 / μ < C ^ 2) :
    HasNonemptySolutionSet (boxSet C) (logregGrad a b μ) := by
  obtain ⟨xStar, _, _, hbox, hgrad⟩ :=
    exists_isMinOn_logregObj_univ a b hN hμ hC hbound
  exact ⟨xStar, hbox, hgrad⟩

/-- Verification that the experimental parameters `μ = 1 / 10` and `C = 10` in Section 7
(`main.tex`, line 736) satisfy the unconstrained-interior condition `2 * Real.log 2 / μ < C ^ 2`. -/
theorem table_logreg_params_valid :
    2 * Real.log 2 / ((1 : ℝ) / 10) < (10 : ℝ) ^ 2 := by
  have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  linarith

/-- Global convergence of `GMOPCGM` applied to box-constrained regularized logistic regression
(`main.tex`, Section 7, line 734). -/
theorem logreg_gmop_convergence {N n : ℕ}
    (a : Fin N → EuclideanSpace ℝ (Fin n)) {b : Fin N → ℝ} (hb : ∀ i : Fin N, (b i) ^ 2 = 1)
    {μ C : ℝ} (hN : 1 ≤ N) (hμ : 0 < μ) (hC : 0 < C) (hbound : 2 * Real.log 2 / μ < C ^ 2)
    {ρ β ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ}
    {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hrun : IsGMOPCGMRun (boxSet C) (nonempty_boxSet hC.le) (isClosed_boxSet C) (convex_boxSet C)
      (logregGrad a b μ) ρ β ζ τ αMin αMax ζ₁ ζ₂ γ x z p α)
    (hp_bdd : ∃ C_p, ∀ k, ‖p k‖ ≤ C_p) :
    Filter.liminf (fun k ↦ ‖logregGrad a b μ (x k)‖) Filter.atTop = 0 :=
  liminf_norm_gmop_eq_zero
    (hasNonemptySolutionSet_boxSet_logregGrad a b hN hμ hC hbound)
    (isMonotoneOperator_logregGrad a b hμ.le)
    (continuous_logregGrad a hb hμ)
    hrun hp_bdd

/-- Global convergence of `GCGPM` applied to box-constrained regularized logistic regression
(`main.tex`, Section 7, line 734). -/
theorem logreg_gcgpm_convergence {N n : ℕ}
    (a : Fin N → EuclideanSpace ℝ (Fin n)) {b : Fin N → ℝ} (hb : ∀ i : Fin N, (b i) ^ 2 = 1)
    {μ C : ℝ} (hN : 1 ≤ N) (hμ : 0 < μ) (hC : 0 < C) (hbound : 2 * Real.log 2 / μ < C ^ 2)
    {ρ η ζ τ αMin αMax ζ₁ ζ₂ γ : ℝ} (hα : (1 + τ) / 2 < αMin)
    {x z p : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hrun : IsGCGPMRun (boxSet C) (nonempty_boxSet hC.le) (isClosed_boxSet C) (convex_boxSet C)
      (logregGrad a b μ) ρ η ζ τ αMin αMax ζ₁ ζ₂ γ x z p α)
    (hp_bdd : ∃ C_p, ∀ k, ‖p k‖ ≤ C_p) :
    Filter.liminf (fun k ↦ ‖logregGrad a b μ (x k)‖) Filter.atTop = 0 :=
  liminf_norm_gcgpm_eq_zero
    (isLipschitzMapping_logregGrad a hb hμ)
    (hasNonemptySolutionSet_boxSet_logregGrad a b hN hμ hC hbound)
    (isMonotoneOperator_logregGrad a b hμ.le)
    hα hrun hp_bdd

end Papers.arxiv_2605_15570
