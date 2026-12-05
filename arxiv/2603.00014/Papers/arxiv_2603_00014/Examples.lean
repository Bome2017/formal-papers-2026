module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad S. Alkousa, Fedor S. Stonyakin,
   "Lipschitz-Free Mirror Descent Methods for Relatively Strongly Convex Functions with/without
   Absolute and Relative Inexactness", arXiv:2603.00014, https://arxiv.org/abs/2603.00014v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00014.ExactMirrorDescent
public import Papers.arxiv_2603_00014.InexactMirrorDescent
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euclidean Examples and Non-Vacuity Witnesses

Formalizes the motivating non-Lipschitz example of Section 1 and the numerical test functions of
Section 5 of Alkousa and Stonyakin (`arXiv:2603.00014v1`), establishing
the strong convexity, relative strong convexity, explicit subgradient selections, and Lipschitz
moduli of the Euclidean test objectives on the closed ball `Q = {x ∈ ℝ^n : ‖x‖₂ ≤ R}`, verifying
the initial point norm, documenting the Lipschitz-constant discrepancy in Example `\ref{ex_1}`,
and providing a joint non-vacuity witness covering exact, relatively inexact, and absolutely
inexact mirror descent convergence rates and iterate bounds.

## Main declarations

- `Papers.arxiv_2603_00014.euclideanBall`, `Papers.arxiv_2603_00014.euclideanInitialPoint`,
  `Papers.arxiv_2603_00014.euclideanInitialPoint_apply`: feasible closed Euclidean ball of
  radius `R` and starting point `(R / sqrt n, ..., R / sqrt n)`.
- `Papers.arxiv_2603_00014.euclideanProxPotential`: standard Euclidean squared-norm
  prox-function `(1 / 2) * ‖x‖ ^ 2`.
- `Papers.arxiv_2603_00014.not_isLipschitzOn_neg_sqrt`: Section 1 counterexample showing
  `x ↦ -sqrt x` is not Lipschitz continuous on `[0, 1]` for any constant `M`.
- `Papers.arxiv_2603_00014.exampleOneObj`, `Papers.arxiv_2603_00014.exampleOneSubgrad`:
  objective `f(x) = ‖x‖₂ + 2 * γ * ‖x‖₂^2` and subgradient selection from Example `\ref{ex_1}`,
  proved `(4 * γ)`- and `(2 * γ)`-strongly convex (`strongConvexOn_exampleOneObj_four_mul`,
  `strongConvexOn_exampleOneObj`), relatively `(2 * γ)`-strongly convex
  (`isRelativelyStronglyConvexOn_exampleOneObj`), minimized at `0` (`isMinOn_exampleOneObj_zero`),
  and `(1 + 4 * γ * R)`-Lipschitz on `euclideanBall n R` (`isLipschitzOn_exampleOneObj`,
  `norm_exampleOneSubgrad_le`), together with `not_isLipschitzOn_exampleOneObj_two_mul_gamma_mul_R`
  refuting the stated constant `1 + 2 * γ * R`.
- `Papers.arxiv_2603_00014.exampleTwoObj`, `Papers.arxiv_2603_00014.exampleTwoSubgrad`:
  finite maximum of squared Euclidean distances `max_{1 ≤ i ≤ m} ‖x - A_i‖₂^2` and active-index
  subgradient selection from Example `\ref{ex_2}`, proved `2`-strongly convex
  (`strongConvexOn_exampleTwoObj`), relatively `2`-strongly convex
  (`isRelativelyStronglyConvexOn_exampleTwoObj`), and `2 * (R + max_i ‖A_i‖₂)`-Lipschitz on
  `euclideanBall n R` (`isLipschitzOn_exampleTwoObj`, `norm_exampleTwoSubgrad_le`).
- `Papers.arxiv_2603_00014.joint_nonvacuity_witness`: non-degenerate concrete Euclidean
  instantiation on the non-smooth objective `exampleOneObj 2 1` verifying joint satisfiability of
  the exact, relative inexact, and absolute inexact convergence rates and iterate bounds.

## Source correspondence

- `main.tex` (`arXiv:2603.00014v1`):
  - Section 1, line 67: `not_isLipschitzOn_neg_sqrt`.
  - Section 5, lines 436–440: `euclideanBall`,
    `euclideanInitialPoint`, `euclideanInitialPoint_apply`, `norm_euclideanInitialPoint`,
    `euclideanInitialPoint_mem_ball`.
  - Section 5, Example `\ref{ex_1}` (lines 441–447): `exampleOneObj`, `exampleOneSubgrad`,
    `strongConvexOn_exampleOneObj_four_mul`, `strongConvexOn_exampleOneObj`,
    `isRelativelyStronglyConvexOn_exampleOneObj`, `isMinOn_exampleOneObj_zero`,
    `norm_exampleOneSubgrad_le`, `isLipschitzOn_exampleOneObj`,
    `not_isLipschitzOn_exampleOneObj_two_mul_gamma_mul_R`.
  - Section 5, Example `\ref{ex_2}` (lines 449–455): `exampleTwoObj`, `exampleTwoSubgrad`,
    `strongConvexOn_exampleTwoObj`, `isRelativelyStronglyConvexOn_exampleTwoObj`,
    `norm_exampleTwoSubgrad_le`, `isLipschitzOn_exampleTwoObj`.

## Formalization notes

- `main.tex:446` (Example `\ref{ex_1}`): claims
  `f(x) = \|x\|_2 + 2\gamma \|x\|_2^2` is Lipschitz continuous on `{x : \|x\|_2 ≤ R}` with
  constant `M_f = 1 + 2\gamma R`; disproved in
  `not_isLipschitzOn_exampleOneObj_two_mul_gamma_mul_R` and repaired in
  `isLipschitzOn_exampleOneObj` with the sharp constant `M_f = 1 + 4\gamma R`.
-/

public section

namespace Papers.arxiv_2603_00014

open Set Finset
open scoped InnerProductSpace BigOperators

section EuclideanSetup

/-- Closed Euclidean ball `Q = {x ∈ ℝ^n : ‖x‖₂ ≤ R}` centered at the origin. -/
noncomputable def euclideanBall (n : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.closedBall 0 R

/-- Definitional unfolding of `euclideanBall`. -/
theorem euclideanBall_def (n : ℕ) (R : ℝ) :
    euclideanBall n R = Metric.closedBall 0 R := by
  rfl

/-- `euclideanBall n R` is compact. -/
theorem isCompact_euclideanBall (n : ℕ) (R : ℝ) :
    IsCompact (euclideanBall n R) :=
  isCompact_closedBall 0 R

/-- `euclideanBall n R` is convex. -/
theorem convex_euclideanBall (n : ℕ) (R : ℝ) :
    Convex ℝ (euclideanBall n R) :=
  convex_closedBall 0 R

/-- `euclideanBall n R` is nonempty whenever `0 ≤ R`. -/
theorem nonempty_euclideanBall (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (euclideanBall n R).Nonempty :=
  ⟨0, by simp [euclideanBall_def, hR]⟩

/-- Initial iterate `x₁ = (R / sqrt n, ..., R / sqrt n) ∈ ℝ^n`. -/
noncomputable def euclideanInitialPoint (n : ℕ) (R : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun _ ↦ R / Real.sqrt (n : ℝ))

/-- Coordinate evaluation of `euclideanInitialPoint n R`. -/
@[simp]
theorem euclideanInitialPoint_apply (n : ℕ) (R : ℝ) (i : Fin n) :
    (euclideanInitialPoint n R).ofLp i = R / Real.sqrt (n : ℝ) := by
  rfl

/-- Euclidean norm of `euclideanInitialPoint n R` equals `R` for `1 ≤ n` and `0 ≤ R`. -/
theorem norm_euclideanInitialPoint {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    ‖euclideanInitialPoint n R‖ = R := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : ‖euclideanInitialPoint n R‖ ^ 2 = R ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin n,
        ‖(euclideanInitialPoint n R).ofLp i‖ ^ 2 = R ^ 2 / (n : ℝ) := fun i ↦ by
      rw [euclideanInitialPoint_apply, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hn_pos.le]
    rw [Finset.sum_congr rfl (fun i _ ↦ hcoord i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hR] at hsqrt

/-- `euclideanInitialPoint n R ∈ euclideanBall n R` for `1 ≤ n` and `0 ≤ R`. -/
theorem euclideanInitialPoint_mem_ball {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    euclideanInitialPoint n R ∈ euclideanBall n R := by
  rw [euclideanBall_def, Metric.mem_closedBall, dist_zero_right,
    norm_euclideanInitialPoint hn hR]

/-- Standard Euclidean prox-function `ψ(x) = (1 / 2) * ‖x‖₂^2`. -/
noncomputable def euclideanProxPotential (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Definitional unfolding of `euclideanProxPotential`. -/
theorem euclideanProxPotential_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanProxPotential n x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  rfl

/-- `euclideanProxPotential n` is `1`-strongly convex on any convex set `Q`. -/
theorem strongConvexOn_euclideanProxPotential {n : ℕ} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : Convex ℝ Q) :
    StrongConvexOn Q 1 (euclideanProxPotential n) :=
  Optimization.strongConvexOn_half_norm_sq hQ

/-- `euclideanProxPotential n` is everywhere Fréchet differentiable. -/
theorem differentiableAt_euclideanProxPotential (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (euclideanProxPotential n) x :=
  (hasFDerivAt_half_norm_sq x).differentiableAt

/-- Bregman divergence of `euclideanProxPotential n` equals `(1 / 2) * ‖x - y‖₂^2`. -/
theorem bregmanDivergence_euclideanProxPotential (n : ℕ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    bregmanDivergence (euclideanProxPotential n) x y = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 :=
  bregmanDivergence_half_norm_sq x y

end EuclideanSetup

section NonLipschitzExample

/-- Motivating non-Lipschitz example: `f(x) = -sqrt x` fails to be Lipschitz continuous on
`[0, 1]` for any constant `M : ℝ`. -/
theorem not_isLipschitzOn_neg_sqrt :
    ¬ ∃ M : ℝ, IsLipschitzOn (Set.Icc (0 : ℝ) 1) M (fun x ↦ -Real.sqrt x) := by
  rintro ⟨M, hM⟩
  rw [isLipschitzOn_iff] at hM
  set c : ℝ := max M 0 + 1
  have hc_pos : 0 < c := by positivity
  have hc_ge_one : 1 ≤ c := by
    have : 0 ≤ max M 0 := le_max_right M 0
    linarith
  set y : ℝ := 1 / (2 * c) ^ 2
  have hy_pos : 0 < y := by positivity
  have hy_le_one : y ≤ 1 := by
    dsimp [y]
    rw [div_le_one (by positivity)]
    nlinarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy_pos.le, hy_le_one⟩
  have hsqrt_y : Real.sqrt y = 1 / (2 * c) := by
    dsimp [y]
    rw [one_div, Real.sqrt_inv, Real.sqrt_sq (by positivity), one_div]
  have hineq := hM y hy_mem 0 h0_mem
  rw [sub_zero, Real.norm_eq_abs, abs_of_pos hy_pos, Real.sqrt_zero, neg_zero, sub_zero,
    abs_neg, abs_of_pos (Real.sqrt_pos.mpr hy_pos), hsqrt_y] at hineq
  have hM_le : M ≤ max M 0 := le_max_left M 0
  have hMy : M * y ≤ max M 0 * y := mul_le_mul_of_nonneg_right hM_le hy_pos.le
  have hlt1 : max M 0 * y < c * y := mul_lt_mul_of_pos_right (by linarith) hy_pos
  have hcy : c * y = 1 / (4 * c) := by
    dsimp [y]
    field_simp [hc_pos.ne']
    ring
  have hlt2 : 1 / (4 * c) < 1 / (2 * c) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

end NonLipschitzExample

section ExampleOne

/-- Objective function `f₁(x) = ‖x‖₂ + 2 * γ * ‖x‖₂^2` from the first Euclidean test problem. -/
noncomputable def exampleOneObj (n : ℕ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ + 2 * γ * ‖x‖ ^ 2

/-- Definitional unfolding of `exampleOneObj`. -/
theorem exampleOneObj_def (n : ℕ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    exampleOneObj n γ x = ‖x‖ + 2 * γ * ‖x‖ ^ 2 := by
  rfl

/-- Explicit subgradient selection `g₁(x) = (if x = 0 then 0 else ‖x‖⁻¹ • ⟨x, ·⟩) + 4γ ⟨x, ·⟩`
for `exampleOneObj n γ`. -/
noncomputable def exampleOneSubgrad (n : ℕ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
  (if x = 0 then 0 else ‖x‖⁻¹ • innerSL ℝ x) + (4 * γ) • innerSL ℝ x

/-- Definitional unfolding of `exampleOneSubgrad`. -/
theorem exampleOneSubgrad_def (n : ℕ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    exampleOneSubgrad n γ x =
      (if x = 0 then 0 else ‖x‖⁻¹ • innerSL ℝ x) + (4 * γ) • innerSL ℝ x := by
  rfl

/-- `exampleOneObj n γ` is `(4 * γ)`-strongly convex on any convex set `Q` for `0 ≤ γ`. -/
theorem strongConvexOn_exampleOneObj_four_mul {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex ℝ Q) :
    StrongConvexOn Q (4 * γ) (exampleOneObj n γ) := by
  have hnorm_sc : StrongConvexOn Q 0 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) :=
    strongConvexOn_zero.mpr (convexOn_univ_norm.subset (subset_univ Q) hQ)
  have hhalf_sc : StrongConvexOn Q 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) :=
    Optimization.strongConvexOn_half_norm_sq hQ
  have hquad_sc : StrongConvexOn Q (4 * γ)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ 2 * γ * ‖x‖ ^ 2) := by
    refine ⟨hQ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h2 := hhalf_sc.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h2 ⊢
    nlinarith
  refine ⟨hQ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hnorm_sc.2 hx hy ha hb hab
  have h2 := hquad_sc.2 hx hy ha hb hab
  simp only [smul_eq_mul, exampleOneObj_def] at h1 h2 ⊢
  linarith

/-- `exampleOneObj n γ` is `(2 * γ)`-strongly convex on any convex set `Q` for `0 ≤ γ`. -/
theorem strongConvexOn_exampleOneObj {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex ℝ Q) :
    StrongConvexOn Q (2 * γ) (exampleOneObj n γ) :=
  (strongConvexOn_exampleOneObj_four_mul hγ hQ).mono (by linarith)

/-- `exampleOneObj n γ` is relatively `(2 * γ)`-strongly convex with respect to
`euclideanProxPotential n` and subgradient selection `exampleOneSubgrad n γ` on any set `Q`
for `0 ≤ γ`. -/
theorem isRelativelyStronglyConvexOn_exampleOneObj {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (Q : Set (EuclideanSpace ℝ (Fin n))) :
    IsRelativelyStronglyConvexOn Q (2 * γ) (euclideanProxPotential n)
      (exampleOneObj n γ) (exampleOneSubgrad n γ) := by
  rw [isRelativelyStronglyConvexOn_iff]
  intro x _ y _
  rw [exampleOneObj_def, exampleOneObj_def, exampleOneSubgrad_def,
    bregmanDivergence_euclideanProxPotential]
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hquad : 2 * γ * ‖x‖ ^ 2 + 4 * γ * ⟪x, y - x⟫_ℝ +
      2 * γ * ((1 / 2 : ℝ) * ‖y - x‖ ^ 2) ≤ 2 * γ * ‖y‖ ^ 2 := by
    have hv : y = x + (y - x) := by abel
    have hnorm_sq : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
      conv_lhs => rw [hv]
      rw [norm_add_sq_real]
    have hrem : 0 ≤ γ * ‖y - x‖ ^ 2 := by positivity
    nlinarith
  have hnorm_part : ‖x‖ + (if x = 0 then (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin n)))
      else ‖x‖⁻¹ • innerSL ℝ x) (y - x) ≤ ‖y‖ := by
    split_ifs with hx0
    · simp [hx0]
    · simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hinner_sub : ⟪x, y - x⟫_ℝ = ⟪x, y⟫_ℝ - ‖x‖ ^ 2 := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
      have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      have hmul_cs : ‖x‖⁻¹ * ⟪x, y⟫_ℝ ≤ ‖y‖ := by
        calc
          ‖x‖⁻¹ * ⟪x, y⟫_ℝ ≤ ‖x‖⁻¹ * (‖x‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hx_pos.le)
          _ = ‖y‖ := by field_simp [hx_pos.ne']
      have hid : ‖x‖ + ‖x‖⁻¹ * (⟪x, y⟫_ℝ - ‖x‖ ^ 2) = ‖x‖⁻¹ * ⟪x, y⟫_ℝ := by
        field_simp [hx_pos.ne']
        ring
      rw [hinner_sub]
      linarith
  linarith

/-- Dual norm bound `‖exampleOneSubgrad n γ x‖ ≤ 1 + 4 * γ * R` on `euclideanBall n R` for
`0 ≤ γ`. -/
theorem norm_exampleOneSubgrad_le {n : ℕ} {γ R : ℝ} (hγ : 0 ≤ γ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ euclideanBall n R) :
    ‖exampleOneSubgrad n γ x‖ ≤ 1 + 4 * γ * R := by
  rw [euclideanBall_def, Metric.mem_closedBall, dist_zero_right] at hx
  rw [exampleOneSubgrad_def]
  have hfirst : ‖if x = 0 then (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin n)))
      else ‖x‖⁻¹ • innerSL ℝ x‖ ≤ 1 := by
    split_ifs with hx0
    · simp
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx0)),
        innerSL_apply_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
  have hsecond : ‖(4 * γ) • innerSL ℝ x‖ ≤ 4 * γ * R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), innerSL_apply_norm]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  exact (norm_add_le _ _).trans (add_le_add hfirst hsecond)

/-- `0` is a global (hence constrained on any `Q`) minimizer of `exampleOneObj n γ` for
`0 ≤ γ`. -/
theorem isMinOn_exampleOneObj_zero {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (Q : Set (EuclideanSpace ℝ (Fin n))) :
    IsMinOn (exampleOneObj n γ) Q 0 := by
  rw [isMinOn_iff]
  intro y _
  rw [exampleOneObj_def, exampleOneObj_def]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero]
  positivity

/-- `exampleOneObj n γ` is Lipschitz continuous on `euclideanBall n R` with sharp constant
`M_f = 1 + 4 * γ * R` for `0 ≤ γ`. -/
theorem isLipschitzOn_exampleOneObj {n : ℕ} {γ R : ℝ} (hγ : 0 ≤ γ) :
    IsLipschitzOn (euclideanBall n R) (1 + 4 * γ * R) (exampleOneObj n γ) := by
  rw [isLipschitzOn_iff]
  intro x hx y hy
  rw [euclideanBall_def, Metric.mem_closedBall, dist_zero_right] at hx hy
  have hdiff : exampleOneObj n γ x - exampleOneObj n γ y =
      (‖x‖ - ‖y‖) * (1 + 2 * γ * (‖x‖ + ‖y‖)) := by
    simp only [exampleOneObj_def]
    ring
  have hfac_nn : 0 ≤ 1 + 2 * γ * (‖x‖ + ‖y‖) := by
    have hn1 : 0 ≤ ‖x‖ := norm_nonneg x
    have hn2 : 0 ≤ ‖y‖ := norm_nonneg y
    positivity
  have hfac_le : 1 + 2 * γ * (‖x‖ + ‖y‖) ≤ 1 + 4 * γ * R := by nlinarith
  rw [hdiff, abs_mul, abs_of_nonneg hfac_nn]
  have hrev : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
  calc
    |‖x‖ - ‖y‖| * (1 + 2 * γ * (‖x‖ + ‖y‖))
      ≤ ‖x - y‖ * (1 + 4 * γ * R) :=
        mul_le_mul hrev hfac_le hfac_nn (norm_nonneg _)
    _ = (1 + 4 * γ * R) * ‖x - y‖ := mul_comm _ _

/-- Counterexample refuting the Lipschitz modulus `M_f = 1 + 2 * γ * R` for `exampleOneObj n γ`:
for `1 ≤ n`, `0 < γ`, and `0 < R`, `exampleOneObj n γ` fails to be `(1 + 2 * γ * R)`-Lipschitz on
`euclideanBall n R`. -/
theorem not_isLipschitzOn_exampleOneObj_two_mul_gamma_mul_R {n : ℕ} (hn : 1 ≤ n)
    {γ R : ℝ} (hγ : 0 < γ) (hR : 0 < R) :
    ¬ IsLipschitzOn (euclideanBall n R) (1 + 2 * γ * R) (exampleOneObj n γ) := by
  intro hlip
  rw [isLipschitzOn_iff] at hlip
  set x : EuclideanSpace ℝ (Fin n) := euclideanInitialPoint n R
  set y : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • x
  have hx_norm : ‖x‖ = R := norm_euclideanInitialPoint hn hR.le
  have hy_norm : ‖y‖ = R / 2 := by
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hx_norm]
    ring
  have hx_mem : x ∈ euclideanBall n R := euclideanInitialPoint_mem_ball hn hR.le
  have hy_mem : y ∈ euclideanBall n R := by
    rw [euclideanBall_def, Metric.mem_closedBall, dist_zero_right, hy_norm]
    linarith
  have hxy_norm : ‖x - y‖ = R / 2 := by
    have hsub : x - y = (1 / 2 : ℝ) • x := by
      dsimp [y]
      conv_lhs => arg 1; rw [← one_smul ℝ x]
      rw [← sub_smul]
      norm_num
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hx_norm]
    ring
  have hineq := hlip x hx_mem y hy_mem
  rw [exampleOneObj_def, exampleOneObj_def, hx_norm, hy_norm, hxy_norm] at hineq
  have hval : R + 2 * γ * R ^ 2 - (R / 2 + 2 * γ * (R / 2) ^ 2) =
      (R / 2) * (1 + 3 * γ * R) := by ring
  rw [hval, abs_of_pos (by positivity)] at hineq
  have hcubic : 0 < γ * R ^ 2 := mul_pos hγ (sq_pos_of_pos hR)
  nlinarith

end ExampleOne

section ExampleTwo

/-- Objective function `f₂(x) = max_{i : Fin m} ‖x - A_i‖₂^2` from the second Euclidean test
problem. -/
noncomputable def exampleTwoObj {n m : ℕ} (A : Fin m → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup (Set.range fun i : Fin m ↦ ‖x - A i‖ ^ 2)

/-- Evaluation formula for `exampleTwoObj` as a finite `Finset.sup'` on `Finset.univ`. -/
theorem exampleTwoObj_eq_sup' {n m : ℕ} [NeZero m]
    (A : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    exampleTwoObj A x =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ‖x - A i‖ ^ 2) := by
  rw [exampleTwoObj, ← Set.image_univ, ← Finset.coe_univ, ← Finset.sup'_eq_csSup_image]

/-- Active-index subgradient selection `2 ⟨x - A i₀, ·⟩` for `exampleTwoObj A` at `x`, where
`i₀ : Fin m` attains `max_i ‖x - A i‖ ^ 2`. -/
noncomputable def exampleTwoSubgrad {n m : ℕ} [NeZero m]
    (A : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
  let i₀ : Fin m := Classical.choose
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin m ↦ ‖x - A i‖ ^ 2))
  (2 : ℝ) • innerSL ℝ (x - A i₀)

/-- Definitional unfolding of `exampleTwoSubgrad`. -/
theorem exampleTwoSubgrad_def {n m : ℕ} [NeZero m]
    (A : Fin m → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    exampleTwoSubgrad A x =
      let i₀ : Fin m := Classical.choose
        (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin m ↦ ‖x - A i‖ ^ 2))
      (2 : ℝ) • innerSL ℝ (x - A i₀) := by
  rfl

private lemma convexOn_sub_norm_sq_shift {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex ℝ Q) :
    ConvexOn ℝ Q (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - a‖ ^ 2 - (2 / 2 : ℝ) * ‖x‖ ^ 2) := by
  have hid : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - a‖ ^ 2 - (2 / 2 : ℝ) * ‖x‖ ^ 2) =
      fun x ↦ ‖a‖ ^ 2 - 2 * ⟪x, a⟫_ℝ := by
    ext x
    rw [norm_sub_sq_real]
    ring
  rw [hid]
  refine ⟨hQ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  refine le_of_eq ?_
  calc
    ‖a‖ ^ 2 - 2 * (u * ⟪x, a⟫_ℝ + v * ⟪y, a⟫_ℝ)
      = (u + v) * ‖a‖ ^ 2 - 2 * (u * ⟪x, a⟫_ℝ + v * ⟪y, a⟫_ℝ) := by rw [huv, one_mul]
    _ = u * (‖a‖ ^ 2 - 2 * ⟪x, a⟫_ℝ) + v * (‖a‖ ^ 2 - 2 * ⟪y, a⟫_ℝ) := by ring

/-- `exampleTwoObj A` is `2`-strongly convex on any convex set `Q` for `[NeZero m]`. -/
theorem strongConvexOn_exampleTwoObj {n m : ℕ} [NeZero m]
    (A : Fin m → EuclideanSpace ℝ (Fin n))
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : Convex ℝ Q) :
    StrongConvexOn Q 2 (exampleTwoObj A) := by
  rw [strongConvexOn_iff_convex]
  have hconv_i : ∀ i : Fin m,
      ConvexOn ℝ Q (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - A i‖ ^ 2 - (2 / 2 : ℝ) * ‖x‖ ^ 2) :=
    fun i ↦ convexOn_sub_norm_sq_shift (A i) hQ
  have hsup_conv : ConvexOn ℝ Q
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin m ↦ ‖x - A i‖ ^ 2 - (2 / 2 : ℝ) * ‖x‖ ^ 2)) := by
    refine ⟨hQ, fun x hx y hy u v hu hv huv ↦ ?_⟩
    rw [Finset.sup'_le_iff]
    intro i _
    have hi := (hconv_i i).2 hx hy hu hv huv
    have hle_x : ‖x - A i‖ ^ 2 - (2 / 2 : ℝ) * ‖x‖ ^ 2 ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin m ↦ ‖x - A j‖ ^ 2 - (2 / 2 : ℝ) * ‖x‖ ^ 2) :=
      Finset.le_sup' (f := fun j : Fin m ↦ ‖x - A j‖ ^ 2 - (2 / 2 : ℝ) * ‖x‖ ^ 2)
        (Finset.mem_univ i)
    have hle_y : ‖y - A i‖ ^ 2 - (2 / 2 : ℝ) * ‖y‖ ^ 2 ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin m ↦ ‖y - A j‖ ^ 2 - (2 / 2 : ℝ) * ‖y‖ ^ 2) :=
      Finset.le_sup' (f := fun j : Fin m ↦ ‖y - A j‖ ^ 2 - (2 / 2 : ℝ) * ‖y‖ ^ 2)
        (Finset.mem_univ i)
    simp only [smul_eq_mul] at hi ⊢
    nlinarith
  have heq_fun : (fun x : EuclideanSpace ℝ (Fin n) ↦ exampleTwoObj A x - (2 / 2 : ℝ) * ‖x‖ ^ 2) =
      fun x ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin m ↦ ‖x - A i‖ ^ 2 - (2 / 2 : ℝ) * ‖x‖ ^ 2) := by
    ext x
    rw [exampleTwoObj_eq_sup']
    refine le_antisymm ?_ ?_
    · rw [sub_le_iff_le_add, Finset.sup'_le_iff]
      intro i _
      have hle := Finset.le_sup'
        (f := fun j : Fin m ↦ ‖x - A j‖ ^ 2 - (2 / 2 : ℝ) * ‖x‖ ^ 2) (Finset.mem_univ i)
      linarith
    · rw [Finset.sup'_le_iff]
      intro i _
      have hle := Finset.le_sup' (f := fun j : Fin m ↦ ‖x - A j‖ ^ 2) (Finset.mem_univ i)
      linarith
  rwa [heq_fun]

/-- `exampleTwoObj A` is relatively `2`-strongly convex with respect to `euclideanProxPotential n`
and active-index subgradient selection `exampleTwoSubgrad A` on any set `Q` for `[NeZero m]`. -/
theorem isRelativelyStronglyConvexOn_exampleTwoObj {n m : ℕ} [NeZero m]
    (A : Fin m → EuclideanSpace ℝ (Fin n)) (Q : Set (EuclideanSpace ℝ (Fin n))) :
    IsRelativelyStronglyConvexOn Q 2 (euclideanProxPotential n)
      (exampleTwoObj A) (exampleTwoSubgrad A) := by
  rw [isRelativelyStronglyConvexOn_iff]
  intro x _ y _
  set h_ex := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin m ↦ ‖x - A i‖ ^ 2)
  set i₀ : Fin m := Classical.choose h_ex
  have hx_eq : exampleTwoObj A x = ‖x - A i₀‖ ^ 2 := by
    rw [exampleTwoObj_eq_sup']
    exact (Classical.choose_spec h_ex).2
  have hy_ge : ‖y - A i₀‖ ^ 2 ≤ exampleTwoObj A y := by
    rw [exampleTwoObj_eq_sup']
    exact Finset.le_sup' (f := fun i : Fin m ↦ ‖y - A i‖ ^ 2) (Finset.mem_univ i₀)
  rw [hx_eq, exampleTwoSubgrad_def, bregmanDivergence_euclideanProxPotential]
  dsimp only
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hy_decomp : y - A i₀ = (x - A i₀) + (y - x) := by abel
  have hquad : ‖y - A i₀‖ ^ 2 =
      ‖x - A i₀‖ ^ 2 + 2 * ⟪x - A i₀, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    conv_lhs => rw [hy_decomp]
    rw [norm_add_sq_real]
  linarith

/-- Dual norm bound `‖exampleTwoSubgrad A x‖ ≤ 2 * (R + max_{i} ‖A i‖₂)` on `euclideanBall n R`
for `[NeZero m]`. -/
theorem norm_exampleTwoSubgrad_le {n m : ℕ} [NeZero m]
    (A : Fin m → EuclideanSpace ℝ (Fin n)) {R : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ euclideanBall n R) :
    ‖exampleTwoSubgrad A x‖ ≤
      2 * (R + Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ‖A i‖)) := by
  rw [euclideanBall_def, Metric.mem_closedBall, dist_zero_right] at hx
  rw [exampleTwoSubgrad_def]
  dsimp only
  set i₀ : Fin m := Classical.choose
    (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin m ↦ ‖x - A i‖ ^ 2))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2), innerSL_apply_norm]
  have hsub : ‖x - A i₀‖ ≤ ‖x‖ + ‖A i₀‖ := norm_sub_le x (A i₀)
  have hAi₀ : ‖A i₀‖ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ‖A i‖) :=
    Finset.le_sup' (f := fun i : Fin m ↦ ‖A i‖) (Finset.mem_univ i₀)
  linarith

/-- `exampleTwoObj A` is Lipschitz continuous on `euclideanBall n R` with constant
`M_f = 2 * (R + max_{i} ‖A i‖₂)` for `[NeZero m]` and `0 ≤ R`. -/
theorem isLipschitzOn_exampleTwoObj {n m : ℕ} [NeZero m]
    (A : Fin m → EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R) :
    IsLipschitzOn (euclideanBall n R)
      (2 * (R + Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ‖A i‖)))
      (exampleTwoObj A) := by
  rw [isLipschitzOn_iff]
  intro x hx y hy
  rw [euclideanBall_def, Metric.mem_closedBall, dist_zero_right] at hx hy
  set M_A : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ‖A i‖)
  have hMA_nn : 0 ≤ M_A :=
    (norm_nonneg (A 0)).trans
      (Finset.le_sup' (f := fun i : Fin m ↦ ‖A i‖) (Finset.mem_univ 0))
  have hM_nn : 0 ≤ 2 * (R + M_A) := by positivity
  have hpoint : ∀ i : Fin m, |‖x - A i‖ ^ 2 - ‖y - A i‖ ^ 2| ≤ 2 * (R + M_A) * ‖x - y‖ := by
    intro i
    have hAi : ‖A i‖ ≤ M_A :=
      Finset.le_sup' (f := fun j : Fin m ↦ ‖A j‖) (Finset.mem_univ i)
    have h1 : ‖x - A i‖ ≤ R + M_A := by
      calc
        ‖x - A i‖ ≤ ‖x‖ + ‖A i‖ := norm_sub_le x (A i)
        _ ≤ R + M_A := add_le_add hx hAi
    have h2 : ‖y - A i‖ ≤ R + M_A := by
      calc
        ‖y - A i‖ ≤ ‖y‖ + ‖A i‖ := norm_sub_le y (A i)
        _ ≤ R + M_A := add_le_add hy hAi
    have hdiff_eq : ‖x - A i‖ ^ 2 - ‖y - A i‖ ^ 2 =
        (‖x - A i‖ - ‖y - A i‖) * (‖x - A i‖ + ‖y - A i‖) := by ring
    have hsum_nn : 0 ≤ ‖x - A i‖ + ‖y - A i‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsub_le : |‖x - A i‖ - ‖y - A i‖| ≤ ‖x - y‖ := by
      have hvec : (x - A i) - (y - A i) = x - y := by abel
      calc
        |‖x - A i‖ - ‖y - A i‖| ≤ ‖(x - A i) - (y - A i)‖ := abs_norm_sub_norm_le _ _
        _ = ‖x - y‖ := by rw [hvec]
    rw [hdiff_eq, abs_mul, abs_of_nonneg hsum_nn]
    calc
      |‖x - A i‖ - ‖y - A i‖| * (‖x - A i‖ + ‖y - A i‖)
        ≤ ‖x - y‖ * (2 * (R + M_A)) :=
          mul_le_mul hsub_le (by linarith) hsum_nn (norm_nonneg _)
      _ = 2 * (R + M_A) * ‖x - y‖ := mul_comm _ _
  rw [exampleTwoObj_eq_sup', exampleTwoObj_eq_sup', abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, Finset.sup'_le_iff]
    intro i _
    have h1 := Finset.le_sup' (f := fun j : Fin m ↦ ‖x - A j‖ ^ 2) (Finset.mem_univ i)
    have h2 := (abs_le.mp (hpoint i)).1
    linarith
  · rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro i _
    have h1 := Finset.le_sup' (f := fun j : Fin m ↦ ‖y - A j‖ ^ 2) (Finset.mem_univ i)
    have h2 := (abs_le.mp (hpoint i)).2
    linarith

end ExampleTwo

section NonVacuity

/-- **Joint non-vacuity witness**: on the closed unit ball `Q = euclideanBall 2 1 ⊂ ℝ²` with
Euclidean prox-potential `ψ(x) = (1 / 2) * ‖x‖₂^2` and non-smooth objective
`f(x) = exampleOneObj 2 1 x = ‖x‖₂ + 2 * ‖x‖₂^2` (`μ = 2`), all hypotheses and conclusions of
exact, relatively inexact (`α = 1 / 2`, `gRel ≠ g`), and absolutely inexact (`Δ = 1`, `gAbs ≠ g`)
mirror descent convergence rates and iterate bounds hold jointly at a non-degenerate starting
point `x₁ = euclideanInitialPoint 2 1 ≠ 0` with `IsMinOn f Q 0` and `f(0) < f(x₁)`. -/
theorem joint_nonvacuity_witness :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin 2))) (μ α Δ : ℝ) (ψ f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g gRel gAbs : EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (xExact xRel xAbs : ℕ → EuclideanSpace ℝ (Fin 2))
      (xStar : EuclideanSpace ℝ (Fin 2)),
      Convex ℝ Q ∧ 0 < μ ∧ IsCompact Q ∧ Q.Nonempty ∧ 0 < α ∧ 0 < Δ ∧
      StrongConvexOn Q 1 ψ ∧
      (∀ z ∈ Q, DifferentiableAt ℝ ψ z) ∧
      IsRelativelyStronglyConvexOn Q μ ψ f g ∧
      xStar ∈ Q ∧ IsMinOn f Q xStar ∧
      IsMirrorDescentStep Q ψ g (exactStepSize μ) xExact ∧
      IsRelativelyInexactSubgradOn Q α g gRel ∧ gRel ≠ g ∧
      IsMirrorDescentStep Q ψ gRel (inexactStepSize μ) xRel ∧
      IsAbsolutelyInexactSubgradOn Q Δ g gAbs ∧ gAbs ≠ g ∧
      IsMirrorDescentStep Q ψ gAbs (inexactStepSize μ) xAbs ∧
      xExact 1 ≠ xStar ∧ f xStar < f (xExact 1) ∧
      ∀ N : ℕ, 1 ≤ N →
        (f (weightedIterateAverage xExact N) - f xStar ≤
          (2 / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
            ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖g (xExact k)‖ ^ 2) / ((k : ℝ) + 1)) ∧
        (‖weightedIterateAverage xExact N - xStar‖ ≤
          (2 / (μ * Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)))) *
            Real.sqrt (∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * ‖g (xExact k)‖ ^ 2) / ((k : ℝ) + 1))) ∧
        (f (weightedIterateAverage xRel N) - f xStar ≤
          ((4 * (1 + α) ^ 2) / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
            ∑ k ∈ Finset.Icc 1 N, ‖g (xRel k)‖ ^ 2 +
          ((2 * α ^ 2) / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
            ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * ‖g (xRel k)‖ ^ 2) ∧
        (‖weightedIterateAverage xRel N - xStar‖ ≤
          ((2 * Real.sqrt 2 * (1 + α)) / (μ * Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)))) *
            Real.sqrt (∑ k ∈ Finset.Icc 1 N, ‖g (xRel k)‖ ^ 2) +
          ((2 * α) / (μ * Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)))) *
            Real.sqrt (∑ k ∈ Finset.Icc 1 N, (k : ℝ) * ‖g (xRel k)‖ ^ 2)) ∧
        (f (weightedIterateAverage xAbs N) - f xStar ≤
          (4 / (μ * (N : ℝ) * ((N : ℝ) + 1))) *
            ∑ k ∈ Finset.Icc 1 N, (Δ + ‖g (xAbs k)‖) ^ 2 +
          Δ ^ 2 / μ) ∧
        (‖weightedIterateAverage xAbs N - xStar‖ ≤
          ((2 * Real.sqrt 2) / (μ * Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)))) *
            Real.sqrt (∑ k ∈ Finset.Icc 1 N, (Δ + ‖g (xAbs k)‖) ^ 2) +
          (Real.sqrt 2 * Δ) / μ) := by
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := euclideanBall 2 1
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := euclideanProxPotential 2
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := exampleOneObj 2 1
  let g : EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    exampleOneSubgrad 2 1
  let x₁ : EuclideanSpace ℝ (Fin 2) := euclideanInitialPoint 2 1
  let gRel : EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun z ↦ (1 / 2 : ℝ) • g z
  let gAbs : EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun z ↦ g z + innerSL ℝ x₁
  let xExact : ℕ → EuclideanSpace ℝ (Fin 2) := mirrorDescentSeq Q ψ g (exactStepSize 2) x₁
  let xRel : ℕ → EuclideanSpace ℝ (Fin 2) := mirrorDescentSeq Q ψ gRel (inexactStepSize 2) x₁
  let xAbs : ℕ → EuclideanSpace ℝ (Fin 2) := mirrorDescentSeq Q ψ gAbs (inexactStepSize 2) x₁
  have hQ : Convex ℝ Q := convex_euclideanBall 2 1
  have hμ : (0 : ℝ) < 2 := zero_lt_two
  have hψ_sc : StrongConvexOn Q 1 ψ := strongConvexOn_euclideanProxPotential hQ
  have hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z :=
    fun z _ ↦ differentiableAt_euclideanProxPotential 2 z
  have hf : IsRelativelyStronglyConvexOn Q 2 ψ f g := by
    simpa only [mul_one] using isRelativelyStronglyConvexOn_exampleOneObj zero_le_one Q
  have hxStar_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Q := by simp [Q, euclideanBall_def]
  have hmin : IsMinOn f Q 0 := isMinOn_exampleOneObj_zero zero_le_one Q
  have hx₁_norm : ‖x₁‖ = 1 := norm_euclideanInitialPoint (by omega : 1 ≤ 2) zero_le_one
  have hx₁_ne : x₁ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx₁_norm
    norm_num at hx₁_norm
  have hx₁_mem : x₁ ∈ Q := euclideanInitialPoint_mem_ball (by omega : 1 ≤ 2) zero_le_one
  have hQ_comp : IsCompact Q := isCompact_euclideanBall 2 1
  have hψ_cont : ContinuousOn ψ Q :=
    (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  have hxExact : IsMirrorDescentStep Q ψ g (exactStepSize 2) xExact :=
    mirrorDescentSeq_isMirrorDescentStep g (exactStepSize 2) hx₁_mem hQ_comp hψ_cont
  have hxRel : IsMirrorDescentStep Q ψ gRel (inexactStepSize 2) xRel :=
    mirrorDescentSeq_isMirrorDescentStep gRel (inexactStepSize 2) hx₁_mem hQ_comp hψ_cont
  have hxAbs : IsMirrorDescentStep Q ψ gAbs (inexactStepSize 2) xAbs :=
    mirrorDescentSeq_isMirrorDescentStep gAbs (inexactStepSize 2) hx₁_mem hQ_comp hψ_cont
  have hRel : IsRelativelyInexactSubgradOn Q (1 / 2) g gRel := by
    rw [isRelativelyInexactSubgradOn_iff]
    refine ⟨by norm_num, by norm_num, fun z _ ↦ ?_⟩
    have hdiff : gRel z - g z = (-(1 / 2 : ℝ)) • g z := by
      ext v
      dsimp [gRel]
      simp only [sub_apply, smul_apply, smul_eq_mul]
      ring
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    norm_num
  have hgRel_ne : gRel ≠ g := by
    intro heq
    have hval := DFunLike.congr_fun (congrFun heq x₁) x₁
    dsimp [gRel] at hval
    simp only [smul_apply, smul_eq_mul] at hval
    have hg_val : g x₁ x₁ = 5 := by
      dsimp [g]
      rw [exampleOneSubgrad_def]
      split_ifs
      · contradiction
      · simp only [add_apply, smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
          hx₁_norm, smul_eq_mul]
        norm_num
    linarith
  have hAbs : IsAbsolutelyInexactSubgradOn Q 1 g gAbs := by
    rw [isAbsolutelyInexactSubgradOn_iff]
    refine ⟨zero_le_one, fun z _ ↦ ?_⟩
    have hdiff : gAbs z - g z = innerSL ℝ x₁ := add_sub_cancel_left (g z) (innerSL ℝ x₁)
    rw [hdiff, innerSL_apply_norm, hx₁_norm]
  have hgAbs_ne : gAbs ≠ g := by
    intro heq
    have hval := DFunLike.congr_fun (congrFun heq 0) x₁
    dsimp [gAbs] at hval
    simp only [add_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, hx₁_norm] at hval
    linarith
  have hx1_ne_star : xExact 1 ≠ 0 := by
    dsimp [xExact]
    rw [mirrorDescentSeq_one]
    exact hx₁_ne
  have hf_strict : f 0 < f (xExact 1) := by
    dsimp [f, xExact]
    rw [mirrorDescentSeq_one, exampleOneObj_def, exampleOneObj_def, norm_zero, hx₁_norm]
    norm_num
  refine ⟨Q, 2, 1 / 2, 1, ψ, f, g, gRel, gAbs, xExact, xRel, xAbs, 0,
    hQ, hμ, isCompact_euclideanBall 2 1, nonempty_euclideanBall 2 zero_le_one,
    by norm_num, zero_lt_one, hψ_sc, hψ_diff, hf, hxStar_mem, hmin, hxExact, hRel, hgRel_ne,
    hxRel, hAbs, hgAbs_ne, hxAbs, hx1_ne_star, hf_strict, fun N hN ↦ ?_⟩
  exact ⟨mirror_descent_strongly_convex_rate hQ hμ hψ_sc hψ_diff hf hxStar_mem hxExact hN,
    mirror_descent_strongly_convex_iterate_bound hQ hμ hψ_sc hψ_diff hf hxStar_mem hxExact hN
      hmin,
    mirror_descent_relative_inexact_rate hQ hμ hψ_sc hψ_diff hf hRel hxStar_mem hxRel hN,
    mirror_descent_relative_inexact_iterate_bound hQ hμ hψ_sc hψ_diff hf hRel hxStar_mem hxRel
      hN hmin,
    mirror_descent_absolute_inexact_rate hQ hμ hψ_sc hψ_diff hf hAbs hxStar_mem hxAbs hN,
    mirror_descent_absolute_inexact_iterate_bound hQ hμ hψ_sc hψ_diff hf hAbs hxStar_mem hxAbs
      hN hmin⟩

end NonVacuity

end Papers.arxiv_2603_00014
