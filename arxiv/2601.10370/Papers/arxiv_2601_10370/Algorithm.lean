module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Wen Peng, Jun-Jie Luo, Abubakar Adamu,
   "A two-step inertial method with a new step-size rule for variational inequalities in hilbert
   spaces", arXiv:2601.10370, https://arxiv.org/abs/2601.10370. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10370.Preliminaries

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Tactic

/-!
# Algorithm 3, Assumptions, and Step-Size Analysis

Formalization of Section 3 (`Assumption 1`, `Assumption 2`, `Algorithm 3`) and the step-size
bounds of Section 4 (`Lemma 4.1`, eq. `\label{minlambda}`) of
`A_TWO-STEP_INERTIAL_METHOD-VI.tex` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_10370.Assumption1`: the five operator and feasibility hypotheses (i)–(v)
  of Section 3 (`S_D ≠ ∅`, `A` Lipschitz on `H`, weak-to-norm-liminf condition on `C`, `A`
  quasimonotone on `H`, and finiteness of `{v ∈ C | A v = 0} \ dualVISolSet C A`).
- `Papers.arxiv_2601_10370.Assumption2`: the inertial parameter constraints (a)–(c) on
  `(α, β, μ)` with `μ ∈ (0, 1)`.
- `Papers.arxiv_2601_10370.AlgParams`: step-size and inertial parameter bundle for Algorithm 3.
- `Papers.arxiv_2601_10370.IsAlg3Step`, `Papers.arxiv_2601_10370.IsAlg3Trajectory`: the
  two-step inertial Tseng extragradient iteration with dual self-adaptive / Armijo-like step size.
- `Papers.arxiv_2601_10370.IsExplicitAlg3Step`,
  `Papers.arxiv_2601_10370.exists_explicitAlg3Step`,
  `Papers.arxiv_2601_10370.exists_explicitAlg3Trajectory`: explicit backtracking-plus-monotone
  step-size realization whose iterates satisfy all inequalities needed for weak convergence.
- `Papers.arxiv_2601_10370.Assumption2.alpha_lt_one_third`,
  `Papers.arxiv_2601_10370.Assumption2.one_sub_alpha_sub_beta_pos`,
  `Papers.arxiv_2601_10370.Assumption2.k1_pos`,
  `Papers.arxiv_2601_10370.Assumption2.k2_pos`,
  `Papers.arxiv_2601_10370.Assumption2.lyapunovCoeff_pos`: analytic consequences of
  `Assumption2` used in the Lyapunov energy and convergence proofs.
- `Papers.arxiv_2601_10370.IsAlg3Trajectory.lambda_le_lambda0`,
  `Papers.arxiv_2601_10370.IsAlg3Trajectory.lambda_ge_min`,
  `Papers.arxiv_2601_10370.IsAlg3Trajectory.lambda_mul_norm_sub_le`,
  `Papers.arxiv_2601_10370.IsAlg3Step.isVariationalInequalitySol_of_eq`,
  `Papers.arxiv_2601_10370.IsExplicitAlg3Step.isVariationalInequalitySol_of_eq`: sharp step-size
  bounds repairing `\label{minlambda}` and Algorithm 3 stopping criterion (`y_k = w_k`).
- `Papers.arxiv_2601_10370.not_exists_alg3Step_counterexample`,
  `Papers.arxiv_2601_10370.lambda_lt_min_l_mu_div_L_counterexample`: Lean counterexamples
  refuting well-definedness of the coupled step-size system in Algorithm 3 and the unguarded
  lower bound `min (l * μ / L) λ₀ ≤ λ_k` when `γ < min (l * μ / L) λ₀`.

## Source correspondence

Anchored to Section 3 and Lemma 4.1 of `A_TWO-STEP_INERTIAL_METHOD-VI.tex`:

- `Assumption 1`: `Assumption1`.
- `Assumption 2`: `Assumption2`, `Assumption2.k1`, `Assumption2.k2`, `Assumption2.lyapunovCoeff`.
- `Algorithm 3`: `AlgParams`, `IsAlg3Step`, `IsAlg3Trajectory`, plus the repaired explicit
  realization `IsExplicitAlg3Step` / `exists_explicitAlg3Trajectory`, the stopping criterion
  `IsAlg3Step.isVariationalInequalitySol_of_eq` and
  `IsExplicitAlg3Step.isVariationalInequalitySol_of_eq`, and the non-degenerate witness
  `exists_nontrivial_alg3Trajectory`.
- `Lemma 4.1`: `IsAlg3Trajectory.lambda_le_lambda0` and
  `IsAlg3Trajectory.lambda_ge_min` (with `min (min γ (l * μ / L)) λ₀ ≤ λ_k ≤ λ₀`), alongside
  `lambda_lt_min_l_mu_div_L_counterexample`.

## Formalization Notes

1. Algorithm 3 defines `y_k = P_C(w_k - λ_k A w_k)` while defining both `λ_k^{(1)}` and
   `λ_k^{(2)}` in terms of `y_k`. On `H = ℝ`, `C = [9/20, 1]`, and the monotone `10`-Lipschitz
   operator `A x = if 1/2 ≤ x then 1 else 10 * x - 4`, all of Assumption 1(i)–(v), Assumption 2,
   and `∀ x ∈ C, A x ≠ 0` hold, yet `not_exists_alg3Step_counterexample` shows that no
   `(y₁, λ₁, m₁)` satisfies the coupled equations at `k = 1`.
2. The first lemma of Section 4 omits `γ` in the lower bound, claiming
   `min (l * μ / L) λ₀ ≤ λ_k ≤ λ₀`. When `m_k = 0`, `λ_k^{(2)} = γ` need not satisfy
   `(λ_k^{(2)} / l) * ‖A w_k - A y_k‖ ≥ μ * ‖w_k - y_k‖`, as witnessed by
   `lambda_lt_min_l_mu_div_L_counterexample`. The sharp lower bound is `min (min γ (l * μ / L)) λ₀`.
-/

@[expose] public section

open Filter Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2601_10370

section Assumptions

/-- Standing operator and feasibility hypotheses on a subset `C : Set H` and operator `A : H → H`
in a real inner product space `H`. -/
structure Assumption1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (C : Set H) (A : H → H) : Prop where
  /-- The dual variational inequality solution set `dualVISolSet C A` is nonempty. -/
  dual_nonempty : (dualVISolSet C A).Nonempty
  /-- `A` is Lipschitz continuous on `H` with some positive constant `L > 0`. -/
  lipschitz : IsLipschitzOperator A
  /-- Weak-to-norm-liminf condition: whenever `x : ℕ → H` lies in `C` and converges weakly
  to `v`, `‖A v‖ ≤ Filter.liminf (fun k ↦ ‖A (x k)‖) atTop`. -/
  weak_liminf :
    ∀ (x : ℕ → H) (v : H), (∀ k, x k ∈ C) →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H v)) →
        ‖A v‖ ≤ Filter.liminf (fun k ↦ ‖A (x k)‖) atTop
  /-- `A` is quasimonotone on `H`. -/
  quasimonotone : GameTheory.IsQuasiMonotoneOperatorOn Set.univ A
  /-- The set `{v ∈ C | A v = 0} \ dualVISolSet C A` is finite. -/
  zero_diff_dual_finite : ({v ∈ C | A v = 0} \ dualVISolSet C A).Finite

/-- Inertial and step-size admissibility constraints on `(α, β, μ)` with `0 < μ < 1`. -/
structure Assumption2 (α β μ : ℝ) : Prop where
  /-- `0 < μ` from algorithm initialization. -/
  mu_pos : 0 < μ
  /-- `μ < 1` from algorithm initialization. -/
  mu_lt_one : μ < 1
  /-- (a) `0 ≤ α ≤ (1 - μ) / (3 + μ)`. -/
  alpha_nonneg : 0 ≤ α
  /-- (a) upper bound `α ≤ (1 - μ) / (3 + μ)`. -/
  alpha_le : α ≤ (1 - μ) / (3 + μ)
  /-- (b) first lower bound `2 * α * ((1 - μ) / (3 + μ)) - (1 - α) < β`. -/
  beta_gt_first : 2 * α * ((1 - μ) / (3 + μ)) - (1 - α) < β
  /-- (b) second lower bound `(α * (1 + μ) - (1 - μ) * (1 - α) ^ 2 / (1 + α)) / 2 < β`. -/
  beta_gt_second : (1 / 2 : ℝ) * (α * (1 + μ) - ((1 - μ) * (1 - α) ^ 2) / (1 + α)) < β
  /-- (b) nonpositivity `β ≤ 0`. -/
  beta_nonpos : β ≤ 0
  /-- (c) `2 * α ^ 2 * μ - (1 - 3 * α) + μ * (1 - α) - β * (4 * α + 3 - μ) + 2 * μ * β ^ 2 < 0`. -/
  cond_c :
    2 * α ^ 2 * μ - (1 - 3 * α) + μ * (1 - α) - β * (4 * α + 3 - μ) + 2 * μ * β ^ 2 < 0

namespace Assumption2

/-- The coefficient `k₁` appearing in the Lyapunov energy `Γ'_k`. -/
noncomputable def k1 (α β μ : ℝ) : ℝ :=
  -((1 + α) * (α - β) -
    ((1 - μ) / (1 + μ)) * (α ^ 2 - 2 * α + β * α + β + 1))

/-- Definitional unfolding of `Assumption2.k1`. -/
lemma k1_def (α β μ : ℝ) :
    k1 α β μ = -((1 + α) * (α - β) -
      ((1 - μ) / (1 + μ)) * (α ^ 2 - 2 * α + β * α + β + 1)) :=
  rfl

/-- The coefficient `k₂` of `‖x_{k-1} - x_{k-2}‖ ^ 2` in the Lyapunov descent inequality. -/
noncomputable def k2 (α β μ : ℝ) : ℝ :=
  -((1 + α) * (α - β) -
    ((1 - μ) / (1 + μ)) * (α ^ 2 - 2 * α + β * α + β + 1) -
    β * (α - β) - ((1 - μ) / (1 + μ)) * (β ^ 2 + β + β * α))

/-- Definitional unfolding of `Assumption2.k2`. -/
lemma k2_def (α β μ : ℝ) :
    k2 α β μ = -((1 + α) * (α - β) -
      ((1 - μ) / (1 + μ)) * (α ^ 2 - 2 * α + β * α + β + 1) -
      β * (α - β) - ((1 - μ) / (1 + μ)) * (β ^ 2 + β + β * α)) :=
  rfl

/-- Sharp completing-the-square coefficient `((1 - μ)/(1 + μ)) * (1 + β - α) - α / (1 - α)`
controlling `‖x_k - x_{k-1}‖ ^ 2` inside `Γ_k`. -/
noncomputable def lyapunovCoeff (α β μ : ℝ) : ℝ :=
  ((1 - μ) / (1 + μ)) * (1 + β - α) - α / (1 - α)

/-- Definitional unfolding of `Assumption2.lyapunovCoeff`. -/
lemma lyapunovCoeff_def (α β μ : ℝ) :
    lyapunovCoeff α β μ = ((1 - μ) / (1 + μ)) * (1 + β - α) - α / (1 - α) :=
  rfl

/-- Positivity of `1 + μ` under `Assumption2 α β μ`. -/
lemma one_add_mu_pos {α β μ : ℝ} (h : Assumption2 α β μ) : 0 < 1 + μ := by
  linarith [h.mu_pos]

/-- Positivity of `1 - μ` under `Assumption2 α β μ`. -/
lemma one_sub_mu_pos {α β μ : ℝ} (h : Assumption2 α β μ) : 0 < 1 - μ := by
  linarith [h.mu_lt_one]

/-- Positivity of `3 + μ` under `Assumption2 α β μ`. -/
lemma three_add_mu_pos {α β μ : ℝ} (h : Assumption2 α β μ) : 0 < 3 + μ := by
  linarith [h.mu_pos]

/-- Upper bound `α < 1 / 3` implied by `Assumption2 α β μ`. -/
lemma alpha_lt_one_third {α β μ : ℝ} (h : Assumption2 α β μ) : α < 1 / 3 := by
  have h1 : (1 - μ) / (3 + μ) < 1 / 3 := by
    rw [div_lt_div_iff₀ (three_add_mu_pos h) (by norm_num)]
    linarith [h.mu_pos]
  exact lt_of_le_of_lt h.alpha_le h1

/-- Upper bound `α < 1 / 2` implied by `Assumption2 α β μ`. -/
lemma alpha_lt_half {α β μ : ℝ} (h : Assumption2 α β μ) : α < 1 / 2 :=
  lt_trans h.alpha_lt_one_third (by norm_num)

/-- Upper bound `α < 1` implied by `Assumption2 α β μ`. -/
lemma alpha_lt_one {α β μ : ℝ} (h : Assumption2 α β μ) : α < 1 :=
  lt_trans h.alpha_lt_one_third (by norm_num)

/-- Positivity of `1 - α` under `Assumption2 α β μ`. -/
lemma one_sub_alpha_pos {α β μ : ℝ} (h : Assumption2 α β μ) : 0 < 1 - α := by
  linarith [h.alpha_lt_one]

/-- Positivity of `1 + α` under `Assumption2 α β μ`. -/
lemma one_add_alpha_pos {α β μ : ℝ} (h : Assumption2 α β μ) : 0 < 1 + α := by
  linarith [h.alpha_nonneg]

/-- Positivity of `1 - α - β` under `Assumption2 α β μ`. -/
lemma one_sub_alpha_sub_beta_pos {α β μ : ℝ} (h : Assumption2 α β μ) : 0 < 1 - α - β := by
  linarith [h.alpha_lt_one, h.beta_nonpos]

/-- Cleared-denominator form `α * (3 + μ) ≤ 1 - μ` of `Assumption2.alpha_le`. -/
lemma mul_alpha_add_le {α β μ : ℝ} (h : Assumption2 α β μ) :
    α * (3 + μ) ≤ 1 - μ :=
  (le_div_iff₀ (three_add_mu_pos h)).mp h.alpha_le

/-- Cleared-denominator polynomial identity for `(1 + μ) * Assumption2.k1 α β μ`. -/
lemma k1_mul_one_add_mu (α β μ : ℝ) (hμ : 1 + μ ≠ 0) :
    (1 + μ) * k1 α β μ = (1 + α) * (2 * β - α * (1 + μ)) + (1 - μ) * (1 - α) ^ 2 := by
  rw [k1_def]
  field_simp [hμ]
  ring

/-- Strict positivity `0 < Assumption2.k1 α β μ` under `Assumption2 α β μ`. -/
lemma k1_pos {α β μ : ℝ} (h : Assumption2 α β μ) : 0 < k1 α β μ := by
  have h1mu : 0 < 1 + μ := one_add_mu_pos h
  have h1a : 0 < 1 + α := one_add_alpha_pos h
  have hmul : (1 + α) * (2 * β) > (1 + α) * (α * (1 + μ)) - (1 - μ) * (1 - α) ^ 2 := by
    have hb := h.beta_gt_second
    have hb2 : α * (1 + μ) - ((1 - μ) * (1 - α) ^ 2) / (1 + α) < 2 * β := by linarith
    have hb3 := mul_lt_mul_of_pos_left hb2 h1a
    have hdiv : (1 + α) * (α * (1 + μ) - ((1 - μ) * (1 - α) ^ 2) / (1 + α)) =
        (1 + α) * (α * (1 + μ)) - (1 - μ) * (1 - α) ^ 2 := by
      field_simp [h1a.ne']
    linarith
  have hprod : 0 < (1 + μ) * k1 α β μ := by
    rw [k1_mul_one_add_mu α β μ h1mu.ne']
    linarith
  exact (mul_pos_iff_of_pos_left h1mu).mp hprod

/-- Cleared-denominator polynomial identity for `(1 + μ) * Assumption2.k2 α β μ`. -/
lemma k2_mul_one_add_mu (α β μ : ℝ) (hμ : 1 + μ ≠ 0) :
    (1 + μ) * k2 α β μ =
      -(2 * α ^ 2 * μ - (1 - 3 * α) + μ * (1 - α) - β * (4 * α + 3 - μ) + 2 * μ * β ^ 2) := by
  rw [k2_def]
  field_simp [hμ]
  ring

/-- Strict positivity `0 < Assumption2.k2 α β μ` under `Assumption2 α β μ`. -/
lemma k2_pos {α β μ : ℝ} (h : Assumption2 α β μ) : 0 < k2 α β μ := by
  have h1mu : 0 < 1 + μ := one_add_mu_pos h
  have hprod : 0 < (1 + μ) * k2 α β μ := by
    rw [k2_mul_one_add_mu α β μ h1mu.ne']
    linarith [h.cond_c]
  exact (mul_pos_iff_of_pos_left h1mu).mp hprod

private lemma lyapunovCoeff_poly_pos {α μ : ℝ} (hα0 : 0 ≤ α) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hbound : α * (3 + μ) ≤ 1 - μ) :
    0 < (3 + μ) * (1 - α) ^ 2 * (1 + 3 * α + μ * (1 - α)) - 2 * (1 + α) * (1 + μ) +
      (1 - μ ^ 2) * (1 - α ^ 2) := by
  have h3a : μ * (1 + α) ≤ 1 - 3 * α := by linarith
  have hα_third : α ≤ 1 / 3 := by nlinarith
  have hα_one : α ≤ 1 := by linarith
  have h1a_pos : 0 < 1 + α := by linarith
  have hpoly1 : 0 ≤ (1 - 3 * α) * (1 + 4 * α - 3 * α ^ 2) := by
    have hf1 : 0 ≤ 1 - 3 * α := by linarith
    have hf2 : 0 ≤ 1 + 4 * α - 3 * α ^ 2 := by nlinarith
    exact mul_nonneg hf1 hf2
  have hid :
      (3 + μ) * (1 - α) ^ 2 * (1 + 3 * α + μ * (1 - α)) - 2 * (1 + α) * (1 + μ) =
        (1 - 3 * α) * (1 + 4 * α - 3 * α ^ 2) +
          μ * (2 - 10 * α + 4 * α ^ 2) + μ ^ 2 * (1 - α) ^ 3 := by
    ring
  have hcore :
      0 ≤ (3 + μ) * (1 - α) ^ 2 * (1 + 3 * α + μ * (1 - α)) - 2 * (1 + α) * (1 + μ) := by
    rw [hid]
    by_cases hsign : 0 ≤ 2 - 10 * α + 4 * α ^ 2
    · have h2 : 0 ≤ μ * (2 - 10 * α + 4 * α ^ 2) := mul_nonneg hμ0 hsign
      have h3 : 0 ≤ μ ^ 2 * (1 - α) ^ 3 := by positivity
      linarith
    · push Not at hsign
      have hm_mul : (1 - 3 * α) * (2 - 10 * α + 4 * α ^ 2) ≤
          μ * (1 + α) * (2 - 10 * α + 4 * α ^ 2) :=
        mul_le_mul_of_nonpos_right h3a hsign.le
      have hcomb :
          (1 + α) * ((1 - 3 * α) * (1 + 4 * α - 3 * α ^ 2) +
            μ * (2 - 10 * α + 4 * α ^ 2) + μ ^ 2 * (1 - α) ^ 3) ≥
          (1 - 3 * α) * ((1 - α) * (3 - 2 * α + 3 * α ^ 2)) +
            μ ^ 2 * (1 + α) * (1 - α) ^ 3 := by
        have hlin : (1 + α) * (1 + 4 * α - 3 * α ^ 2) + (2 - 10 * α + 4 * α ^ 2) =
            (1 - α) * (3 - 2 * α + 3 * α ^ 2) := by ring
        nlinarith
      have hquad : 0 ≤ (1 - α) * (3 - 2 * α + 3 * α ^ 2) := by
        have hq : 0 ≤ 3 - 2 * α + 3 * α ^ 2 := by nlinarith [sq_nonneg (3 * α - 1)]
        exact mul_nonneg (by linarith) hq
      have ht1 : 0 ≤ (1 - 3 * α) * ((1 - α) * (3 - 2 * α + 3 * α ^ 2)) :=
        mul_nonneg (by linarith) hquad
      have ht2 : 0 ≤ μ ^ 2 * (1 + α) * (1 - α) ^ 3 := by positivity
      have hprod_nonneg :
          0 ≤ (1 + α) * ((1 - 3 * α) * (1 + 4 * α - 3 * α ^ 2) +
            μ * (2 - 10 * α + 4 * α ^ 2) + μ ^ 2 * (1 - α) ^ 3) := by linarith
      exact nonneg_of_mul_nonneg_right hprod_nonneg h1a_pos
  have hstrict :
      0 < (3 + μ) * (1 - α) ^ 2 * (1 + 3 * α + μ * (1 - α)) - 2 * (1 + α) * (1 + μ) +
        (1 - μ ^ 2) * (1 - α ^ 2) := by
    by_cases hμ_strict : μ < 1
    · have hrem : 0 < (1 - μ ^ 2) * (1 - α ^ 2) := by
        have h1 : 0 < 1 - μ ^ 2 := by nlinarith
        have h2 : 0 < 1 - α ^ 2 := by nlinarith
        exact mul_pos h1 h2
      linarith
    · have hμ_eq : μ = 1 := le_antisymm hμ1 (not_lt.mp hμ_strict)
      subst hμ_eq
      have hα_eq : α = 0 := by linarith
      subst hα_eq
      norm_num
  exact hstrict

/-- Strict positivity `0 < Assumption2.lyapunovCoeff α β μ` under `Assumption2 α β μ`. -/
lemma lyapunovCoeff_pos {α β μ : ℝ} (h : Assumption2 α β μ) :
    0 < lyapunovCoeff α β μ := by
  have h1mu : 0 < 1 + μ := one_add_mu_pos h
  have h1a : 0 < 1 + α := one_add_alpha_pos h
  have h1ma : 0 < 1 - α := one_sub_alpha_pos h
  have h1mm : 0 < 1 - μ := one_sub_mu_pos h
  have hb2 : α * (1 + μ) - ((1 - μ) * (1 - α) ^ 2) / (1 + α) < 2 * β := by
    linarith [h.beta_gt_second]
  have hb_mul : (1 + α) * (α * (1 + μ)) - (1 - μ) * (1 - α) ^ 2 < 2 * (1 + α) * β := by
    have hlt := mul_lt_mul_of_pos_left hb2 h1a
    have hdiv : (1 + α) * (α * (1 + μ) - ((1 - μ) * (1 - α) ^ 2) / (1 + α)) =
        (1 + α) * (α * (1 + μ)) - (1 - μ) * (1 - α) ^ 2 := by
      field_simp [h1a.ne']
    linarith
  have h2b_lt :
      (1 - μ) * (1 - α) * (2 * (1 + α) * (1 - α) + α * (1 + α) * (1 + μ) -
        (1 - μ) * (1 - α) ^ 2) <
      2 * (1 + α) * (1 - μ) * (1 - α) * (1 + β - α) := by
    have hcoef : 0 < (1 - μ) * (1 - α) := mul_pos h1mm h1ma
    nlinarith
  have hden_pos : 0 < 2 * (1 + α) * (1 + μ) * (1 - α) := by positivity
  have hnum_ident :
      (1 - μ) * (1 - α) * (2 * (1 + α) * (1 - α) + α * (1 + α) * (1 + μ) -
        (1 - μ) * (1 - α) ^ 2) - 2 * α * (1 + α) * (1 + μ) =
      (1 - μ) * (1 - α) ^ 2 * (1 + 3 * α + μ * (1 - α)) +
        (1 - μ ^ 2) * α * (1 - α ^ 2) - 2 * α * (1 + α) * (1 + μ) := by
    ring
  have hpoly_nonneg :
      0 ≤ (1 - μ) * (1 - α) ^ 2 * (1 + 3 * α + μ * (1 - α)) +
        (1 - μ ^ 2) * α * (1 - α ^ 2) - 2 * α * (1 + α) * (1 + μ) := by
    by_cases hα0 : α = 0
    · subst hα0
      have hpos : 0 < (1 - μ) * (1 + μ) := mul_pos h1mm h1mu
      nlinarith
    · have hα_pos : 0 < α := lt_of_le_of_ne h.alpha_nonneg (Ne.symm hα0)
      have hpoly := lyapunovCoeff_poly_pos h.alpha_nonneg h.mu_pos.le h.mu_lt_one.le
        (mul_alpha_add_le h)
      have hm_le := mul_alpha_add_le h
      have hsq_nonneg : 0 ≤ (1 - α) ^ 2 * (1 + 3 * α + μ * (1 - α)) := by
        have h1 : 0 ≤ 1 + 3 * α + μ * (1 - α) := by nlinarith [h.alpha_nonneg, h.mu_pos, h1ma]
        positivity
      have hstep1 : α * (3 + μ) * (1 - α) ^ 2 * (1 + 3 * α + μ * (1 - α)) ≤
          (1 - μ) * (1 - α) ^ 2 * (1 + 3 * α + μ * (1 - α)) := by
        nlinarith [mul_le_mul_of_nonneg_right hm_le hsq_nonneg]
      have hmain :
          α * ((3 + μ) * (1 - α) ^ 2 * (1 + 3 * α + μ * (1 - α)) - 2 * (1 + α) * (1 + μ) +
            (1 - μ ^ 2) * (1 - α ^ 2)) ≤
          (1 - μ) * (1 - α) ^ 2 * (1 + 3 * α + μ * (1 - α)) +
            (1 - μ ^ 2) * α * (1 - α ^ 2) - 2 * α * (1 + α) * (1 + μ) := by
        linarith
      exact le_trans (mul_pos hα_pos hpoly).le hmain
  have hprod_pos : 0 < 2 * (1 + α) * (1 + μ) * (1 - α) * lyapunovCoeff α β μ := by
    have hmul :
        2 * (1 + α) * (1 + μ) * (1 - α) * lyapunovCoeff α β μ =
          2 * (1 + α) * (1 - μ) * (1 - α) * (1 + β - α) - 2 * α * (1 + α) * (1 + μ) := by
      rw [lyapunovCoeff_def]
      field_simp [h1mu.ne', h1ma.ne']
    linarith
  exact (mul_pos_iff_of_pos_left hden_pos).mp hprod_pos

end Assumption2

end Assumptions

section Algorithm3

/-- Inertial and step-size parameter bundle (`γ > 0`, `l ∈ (0, 1)`, `μ ∈ (0, 1)`, `λ₀ > 0`, and
inertial weights `α, β`). -/
@[ext]
structure AlgParams where
  /-- Initial Armijo trial step size `γ > 0`. -/
  gamma : ℝ
  /-- Armijo backtracking ratio `l ∈ (0, 1)`. -/
  l : ℝ
  /-- Step-size admissibility constant `μ ∈ (0, 1)`. -/
  mu : ℝ
  /-- First inertial parameter `α`. -/
  alpha : ℝ
  /-- Second inertial parameter `β`. -/
  beta : ℝ
  /-- Initial self-adaptive step size `λ₀ > 0`. -/
  lambda0 : ℝ
  /-- Positivity of the initial Armijo trial step size `γ`. -/
  gamma_pos : 0 < gamma
  /-- Positivity of the backtracking ratio `l`. -/
  l_pos : 0 < l
  /-- Strict upper bound `l < 1` on the backtracking ratio. -/
  l_lt_one : l < 1
  /-- Admissibility of `(α, β, μ)` under `Assumption2`. -/
  assump2 : Assumption2 alpha beta mu
  /-- Positivity of the initial self-adaptive step size `λ₀`. -/
  lambda0_pos : 0 < lambda0

/-- Single-step relation of the two-step inertial Tseng extragradient method connecting
`(x_{k-2}, x_{k-1}, x_k)` and `λ_{k-1}` to `(w_k, y_k, λ_k, λ_k^{(1)}, λ_k^{(2)}, m_k, x_{k+1})`. -/
structure IsAlg3Step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (C : Set H) (A : H → H) (p : AlgParams)
    (xPrev2 xPrev1 xCurr : H) (lamPrev : ℝ)
    (w y xNext : H) (lam lam1 lam2 : ℝ) (m : ℕ) : Prop where
  /-- Two-step inertial extrapolation `w = xCurr + α (xCurr - xPrev1) + β (xPrev1 - xPrev2)`. -/
  w_eq : w = xCurr + p.alpha • (xCurr - xPrev1) + p.beta • (xPrev1 - xPrev2)
  /-- Metric projection `y = P_C(w - lam • A w)`. -/
  y_eq : y = Metric.nearestPointProj C (w - lam • A w)
  /-- Minimum rule `lam = min lam1 lam2`. -/
  lam_eq : lam = min lam1 lam2
  /-- Self-adaptive candidate `lam1` guarded against zero denominator `A w - A y = 0`. -/
  lam1_eq :
    lam1 = by
      classical
      exact if A w - A y ≠ 0 then min (p.mu * ‖w - y‖ / ‖A w - A y‖) lamPrev else lamPrev
  /-- Minimality of the Armijo exponent `m` with respect to `(w, y)`. -/
  m_min :
    (p.gamma * p.l ^ m) * ‖A w - A y‖ ≤ p.mu * ‖w - y‖ ∧
      ∀ j < m, p.mu * ‖w - y‖ < (p.gamma * p.l ^ j) * ‖A w - A y‖
  /-- Armijo step-size component `lam2 = γ * l ^ m`. -/
  lam2_eq : lam2 = p.gamma * p.l ^ m
  /-- Tseng extragradient correction step `xNext = y - lam • (A y - A w)`. -/
  xNext_eq : xNext = y - lam • (A y - A w)

/-- Trajectory generated by the two-step inertial Tseng extragradient method starting from
`(u 0, u 1, u 2)` (corresponding to `x_{-1}, x_0, x_1`) and `lam 0 = p.lambda0`. For every `k : ℕ`,
`(w k, y k, lam (k + 1), u (k + 3))` satisfies `IsAlg3Step` from `(u k, u (k + 1), u (k + 2))` and
`lam k`. -/
structure IsAlg3Trajectory {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (C : Set H) (A : H → H) (p : AlgParams)
    (u w y : ℕ → H) (lam lam1 lam2 : ℕ → ℝ) (m : ℕ → ℕ) : Prop where
  /-- Initial step-size assignment `lam 0 = p.lambda0`. -/
  lam_zero : lam 0 = p.lambda0
  /-- One-step `IsAlg3Step` transition at every iteration index `k : ℕ`. -/
  step : ∀ k : ℕ,
    IsAlg3Step C A p (u k) (u (k + 1)) (u (k + 2)) (lam k)
      (w k) (y k) (u (k + 3)) (lam (k + 1)) (lam1 k) (lam2 k) (m k)

/-- Explicit Armijo-plus-adaptive step relation, where `λ_k = min (λ_{k-1}, γ l^{m_k})` and `m_k`
is the least `m : ℕ` whose trial projection `y_trial(m) = P_C(w_k - min(λ_{k-1}, γ l^m) A w_k)`
satisfies `min(λ_{k-1}, γ l^m) ‖A w_k - A y_trial(m)‖ ≤ μ ‖w_k - y_trial(m)‖`. Unlike the
coupled system in `IsAlg3Step`, this explicit rule admits a solution for every Lipschitz operator
`A` and nonempty closed convex set `C`, and satisfies every step-size property used in the Lyapunov
and weak-convergence proofs. -/
structure IsExplicitAlg3Step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (C : Set H) (A : H → H) (p : AlgParams)
    (xPrev2 xPrev1 xCurr : H) (lamPrev : ℝ)
    (w y xNext : H) (lam : ℝ) (m : ℕ) : Prop where
  /-- Two-step inertial extrapolation `w = xCurr + α (xCurr - xPrev1) + β (xPrev1 - xPrev2)`. -/
  w_eq : w = xCurr + p.alpha • (xCurr - xPrev1) + p.beta • (xPrev1 - xPrev2)
  /-- Minimality of the decoupled Armijo trial index `m` along `trialLam` and `trialY`. -/
  m_min :
    let trialLam := fun j : ℕ ↦ min lamPrev (p.gamma * p.l ^ j)
    let trialY := fun j : ℕ ↦ Metric.nearestPointProj C (w - trialLam j • A w)
    trialLam m * ‖A w - A (trialY m)‖ ≤ p.mu * ‖w - trialY m‖ ∧
      ∀ j < m, p.mu * ‖w - trialY j‖ < trialLam j * ‖A w - A (trialY j)‖
  /-- Selected step size `lam = min lamPrev (γ * l ^ m)`. -/
  lam_eq : lam = min lamPrev (p.gamma * p.l ^ m)
  /-- Metric projection `y = P_C(w - lam • A w)`. -/
  y_eq : y = Metric.nearestPointProj C (w - lam • A w)
  /-- Tseng extragradient correction step `xNext = y - lam • (A y - A w)`. -/
  xNext_eq : xNext = y - lam • (A y - A w)

/-- Explicit trajectory generated by `IsExplicitAlg3Step` starting from `(u 0, u 1, u 2)` and
`lam 0 = p.lambda0`. -/
structure IsExplicitAlg3Trajectory {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (C : Set H) (A : H → H) (p : AlgParams)
    (u w y : ℕ → H) (lam : ℕ → ℝ) (m : ℕ → ℕ) : Prop where
  /-- Initial step-size assignment `lam 0 = p.lambda0`. -/
  lam_zero : lam 0 = p.lambda0
  /-- One-step `IsExplicitAlg3Step` transition at every iteration index `k : ℕ`. -/
  step : ∀ k : ℕ,
    IsExplicitAlg3Step C A p (u k) (u (k + 1)) (u (k + 2)) (lam k)
      (w k) (y k) (u (k + 3)) (lam (k + 1)) (m k)

/-- Existence of a one-step `IsExplicitAlg3Step` transition for any Lipschitz operator `A` and
positive previous step size `lamPrev > 0`. -/
theorem exists_explicitAlg3Step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (C : Set H) {A : H → H} (hLip : IsLipschitzOperator A)
    (p : AlgParams) (xPrev2 xPrev1 xCurr : H) {lamPrev : ℝ} (hlamPrev : 0 < lamPrev) :
    ∃ w y xNext lam m,
      IsExplicitAlg3Step C A p xPrev2 xPrev1 xCurr lamPrev w y xNext lam m := by
  classical
  obtain ⟨L, hL_pos, hL⟩ := hLip
  let w : H := xCurr + p.alpha • (xCurr - xPrev1) + p.beta • (xPrev1 - xPrev2)
  let trialLam : ℕ → ℝ := fun j ↦ min lamPrev (p.gamma * p.l ^ j)
  let trialY : ℕ → H := fun j ↦ Metric.nearestPointProj C (w - trialLam j • A w)
  have hex : ∃ j : ℕ, trialLam j * ‖A w - A (trialY j)‖ ≤ p.mu * ‖w - trialY j‖ := by
    have htend : Tendsto (fun j : ℕ ↦ p.gamma * p.l ^ j) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one p.l_pos.le p.l_lt_one).const_mul p.gamma
    have hthr : 0 < p.mu / L := div_pos p.assump2.mu_pos hL_pos
    obtain ⟨j, hj⟩ := (htend.eventually (gt_mem_nhds hthr)).exists
    refine ⟨j, ?_⟩
    have hlam_le : trialLam j ≤ p.mu / L := (min_le_right _ _).trans hj.le
    have hlam_nonneg : 0 ≤ trialLam j :=
      le_min hlamPrev.le (mul_nonneg p.gamma_pos.le (pow_nonneg p.l_pos.le j))
    calc trialLam j * ‖A w - A (trialY j)‖
        ≤ trialLam j * (L * ‖w - trialY j‖) :=
          mul_le_mul_of_nonneg_left (hL w (trialY j)) hlam_nonneg
      _ = (trialLam j * L) * ‖w - trialY j‖ := by ring
      _ ≤ (p.mu / L * L) * ‖w - trialY j‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlam_le hL_pos.le)
            (norm_nonneg _)
      _ = p.mu * ‖w - trialY j‖ := by field_simp [hL_pos.ne']
  let m : ℕ := Nat.find hex
  have hm_spec : trialLam m * ‖A w - A (trialY m)‖ ≤ p.mu * ‖w - trialY m‖ := Nat.find_spec hex
  have hm_min : ∀ j < m, p.mu * ‖w - trialY j‖ < trialLam j * ‖A w - A (trialY j)‖ :=
    fun j hj ↦ not_le.mp (Nat.find_min hex hj)
  let lam : ℝ := trialLam m
  let y : H := trialY m
  let xNext : H := y - lam • (A y - A w)
  exact ⟨w, y, xNext, lam, m, rfl, ⟨hm_spec, hm_min⟩, rfl, rfl, rfl⟩

/-- Positivity of the step size `lam` produced by `IsExplicitAlg3Step` when `lamPrev > 0`. -/
theorem IsExplicitAlg3Step.lam_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} {A : H → H} {p : AlgParams}
    {xPrev2 xPrev1 xCurr : H} {lamPrev : ℝ} {w y xNext : H} {lam : ℝ} {m : ℕ}
    (hstep : IsExplicitAlg3Step C A p xPrev2 xPrev1 xCurr lamPrev w y xNext lam m)
    (hlamPrev : 0 < lamPrev) : 0 < lam := by
  rw [hstep.lam_eq]
  exact lt_min hlamPrev (mul_pos p.gamma_pos (pow_pos p.l_pos m))

/-- Unconditional existence of an `IsExplicitAlg3Trajectory` from arbitrary initial points
`(u₀, u₁, u₂)` for any Lipschitz operator `A` and parameter bundle `p`. -/
theorem exists_explicitAlg3Trajectory {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (C : Set H) {A : H → H}
    (hLip : IsLipschitzOperator A) (p : AlgParams) (u₀ u₁ u₂ : H) :
    ∃ u w y lam m,
      u 0 = u₀ ∧ u 1 = u₁ ∧ u 2 = u₂ ∧ IsExplicitAlg3Trajectory C A p u w y lam m := by
  classical
  let State := {s : H × H × H × ℝ // 0 < s.2.2.2}
  let stepFn : State → H × H × {r : H × ℝ × ℕ // 0 < r.2.1} := fun s ↦
    let h := exists_explicitAlg3Step C hLip p s.1.1 s.1.2.1 s.1.2.2.1 s.2
    let w := h.choose
    let y := h.choose_spec.choose
    let xNext := h.choose_spec.choose_spec.choose
    let lam := h.choose_spec.choose_spec.choose_spec.choose
    let m := h.choose_spec.choose_spec.choose_spec.choose_spec.choose
    let hstep := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    ⟨w, y, ⟨(xNext, lam, m), hstep.lam_pos s.2⟩⟩
  let seq : ℕ → State := Nat.rec ⟨(u₀, u₁, u₂, p.lambda0), p.lambda0_pos⟩
    fun _ s ↦ ⟨(s.1.2.1, s.1.2.2.1, (stepFn s).2.2.1.1, (stepFn s).2.2.1.2.1),
      (stepFn s).2.2.2⟩
  let u : ℕ → H := fun k ↦
    match k with
    | 0 => u₀
    | 1 => u₁
    | 2 => u₂
    | n + 3 => (stepFn (seq n)).2.2.1.1
  let w : ℕ → H := fun k ↦ (stepFn (seq k)).1
  let y : ℕ → H := fun k ↦ (stepFn (seq k)).2.1
  let lam : ℕ → ℝ := fun k ↦ (seq k).1.2.2.2
  let m : ℕ → ℕ := fun k ↦ (stepFn (seq k)).2.2.1.2.2
  have hseq_tri : ∀ k : ℕ,
      (seq k).1.1 = u k ∧ (seq k).1.2.1 = u (k + 1) ∧ (seq k).1.2.2.1 = u (k + 2) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ k ih =>
      refine ⟨ih.2.1, ih.2.2, rfl⟩
  refine ⟨u, w, y, lam, m, rfl, rfl, rfl, rfl, fun k ↦ ?_⟩
  have hstep_raw :=
    (exists_explicitAlg3Step C hLip p (seq k).1.1 (seq k).1.2.1 (seq k).1.2.2.1
      (seq k).2).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨h0, h1, h2⟩ := hseq_tri k
  simpa only [u, w, y, lam, m, stepFn, seq, h0, h1, h2] using hstep_raw

end Algorithm3

section StepSizeBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every `IsAlg3Step` enforces positivity of `λ_k^{(1)}` when `λ_{k-1} > 0`. -/
theorem IsAlg3Step.lam1_pos {C : Set H} {A : H → H} {p : AlgParams}
    {xPrev2 xPrev1 xCurr : H} {lamPrev : ℝ} {w y xNext : H} {lam lam1 lam2 : ℝ} {m : ℕ}
    (hstep : IsAlg3Step C A p xPrev2 xPrev1 xCurr lamPrev w y xNext lam lam1 lam2 m)
    {L : ℝ} (hL_pos : 0 < L) (hL : ∀ u v : H, ‖A u - A v‖ ≤ L * ‖u - v‖)
    (hlamPrev : 0 < lamPrev) :
    min (p.mu / L) lamPrev ≤ lam1 ∧ 0 < lam1 := by
  classical
  rw [hstep.lam1_eq]
  split_ifs with hne
  · have hpos_num : 0 < ‖A w - A y‖ := norm_pos_iff.mpr hne
    have hle : ‖A w - A y‖ ≤ L * ‖w - y‖ := hL w y
    have hdiv : p.mu / L ≤ p.mu * ‖w - y‖ / ‖A w - A y‖ := by
      rw [div_le_div_iff₀ hL_pos hpos_num]
      nlinarith [p.assump2.mu_pos]
    have hmin_le : min (p.mu / L) lamPrev ≤ min (p.mu * ‖w - y‖ / ‖A w - A y‖) lamPrev :=
      min_le_min hdiv le_rfl
    have hmin_pos : 0 < min (p.mu / L) lamPrev := lt_min (div_pos p.assump2.mu_pos hL_pos) hlamPrev
    exact ⟨hmin_le, lt_of_lt_of_le hmin_pos hmin_le⟩
  · exact ⟨min_le_right _ _, hlamPrev⟩

/-- Along any `IsAlg3Step` with `λ_{k-1} > 0`, `λ_k` is positive. -/
theorem IsAlg3Step.lam_pos {C : Set H} {A : H → H} {p : AlgParams}
    {xPrev2 xPrev1 xCurr : H} {lamPrev : ℝ} {w y xNext : H} {lam lam1 lam2 : ℝ} {m : ℕ}
    (hstep : IsAlg3Step C A p xPrev2 xPrev1 xCurr lamPrev w y xNext lam lam1 lam2 m)
    {L : ℝ} (hL_pos : 0 < L) (hL : ∀ u v : H, ‖A u - A v‖ ≤ L * ‖u - v‖)
    (hlamPrev : 0 < lamPrev) : 0 < lam := by
  have h1 := (hstep.lam1_pos hL_pos hL hlamPrev).2
  have h2 : 0 < lam2 := by
    rw [hstep.lam2_eq]
    exact mul_pos p.gamma_pos (pow_pos p.l_pos m)
  rw [hstep.lam_eq]
  exact lt_min h1 h2

/-- Monotonicity of `λ_k` relative to `λ_{k-1}` along an `IsAlg3Step`. -/
theorem IsAlg3Step.lam_le_lamPrev {C : Set H} {A : H → H} {p : AlgParams}
    {xPrev2 xPrev1 xCurr : H} {lamPrev : ℝ} {w y xNext : H} {lam lam1 lam2 : ℝ} {m : ℕ}
    (hstep : IsAlg3Step C A p xPrev2 xPrev1 xCurr lamPrev w y xNext lam lam1 lam2 m) :
    lam ≤ lamPrev := by
  classical
  have h1 : lam1 ≤ lamPrev := by
    rw [hstep.lam1_eq]
    split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  exact (hstep.lam_eq ▸ min_le_left lam1 lam2).trans h1

/-- Upper bound `lam ≤ p.gamma` along an `IsAlg3Step`. -/
theorem IsAlg3Step.lam_le_gamma {C : Set H} {A : H → H} {p : AlgParams}
    {xPrev2 xPrev1 xCurr : H} {lamPrev : ℝ} {w y xNext : H} {lam lam1 lam2 : ℝ} {m : ℕ}
    (hstep : IsAlg3Step C A p xPrev2 xPrev1 xCurr lamPrev w y xNext lam lam1 lam2 m) :
    lam ≤ p.gamma := by
  have h2 : lam2 ≤ p.gamma := by
    rw [hstep.lam2_eq]
    exact mul_le_of_le_one_right p.gamma_pos.le (pow_le_one₀ p.l_pos.le p.l_lt_one.le)
  exact (hstep.lam_eq ▸ min_le_right lam1 lam2).trans h2

/-- Sharp lower bound `min γ (l * μ / L) ≤ λ_k^{(2)}` along an `IsAlg3Step` for an
`L`-Lipschitz operator `A` (`0 < L`). -/
theorem IsAlg3Step.lam2_ge_min {C : Set H} {A : H → H} {p : AlgParams}
    {xPrev2 xPrev1 xCurr : H} {lamPrev : ℝ} {w y xNext : H} {lam lam1 lam2 : ℝ} {m : ℕ}
    (hstep : IsAlg3Step C A p xPrev2 xPrev1 xCurr lamPrev w y xNext lam lam1 lam2 m)
    {L : ℝ} (hL_pos : 0 < L) (hL : ∀ u v : H, ‖A u - A v‖ ≤ L * ‖u - v‖) :
    min p.gamma (p.l * p.mu / L) ≤ lam2 := by
  rw [hstep.lam2_eq]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [pow_zero, mul_one]
    exact min_le_left _ _
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    have hlt := hstep.m_min.2 m' (Nat.lt_succ_self m')
    have hlip : (p.gamma * p.l ^ m') * ‖A w - A y‖ ≤ (p.gamma * p.l ^ m') * (L * ‖w - y‖) :=
      mul_le_mul_of_nonneg_left (hL w y) (mul_nonneg p.gamma_pos.le (pow_nonneg p.l_pos.le m'))
    have hcomb : p.mu * ‖w - y‖ < (p.gamma * p.l ^ m' * L) * ‖w - y‖ := by
      linarith
    have hwy_pos : 0 < ‖w - y‖ := by
      by_contra hle
      push Not at hle
      have hwy0 : ‖w - y‖ = 0 := le_antisymm hle (norm_nonneg _)
      rw [hwy0, mul_zero, mul_zero] at hcomb
      exact lt_irrefl 0 hcomb
    have hcoeff : p.mu < p.gamma * p.l ^ m' * L := by
      by_contra hle
      push Not at hle
      have := mul_le_mul_of_nonneg_right hle hwy_pos.le
      linarith
    have hge : p.l * p.mu / L ≤ p.gamma * p.l ^ (m' + 1) := by
      rw [pow_succ, ← mul_assoc, div_le_iff₀ hL_pos]
      nlinarith [p.l_pos]
    exact (min_le_right _ _).trans hge

/-- Step-size admissibility bound `lam * ‖A w - A y‖ ≤ μ * ‖w - y‖` for an `IsAlg3Step`. -/
theorem IsAlg3Step.lam_mul_norm_sub_le {C : Set H} {A : H → H} {p : AlgParams}
    {xPrev2 xPrev1 xCurr : H} {lamPrev : ℝ} {w y xNext : H} {lam lam1 lam2 : ℝ} {m : ℕ}
    (hstep : IsAlg3Step C A p xPrev2 xPrev1 xCurr lamPrev w y xNext lam lam1 lam2 m) :
    lam * ‖A w - A y‖ ≤ p.mu * ‖w - y‖ := by
  have hle : lam ≤ lam2 := hstep.lam_eq ▸ min_le_right lam1 lam2
  have h2 : lam2 * ‖A w - A y‖ ≤ p.mu * ‖w - y‖ := hstep.lam2_eq ▸ hstep.m_min.1
  exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans h2

/-- Upper bound `λ_k ≤ λ₀` along any two-step inertial step-size trajectory. -/
theorem IsAlg3Trajectory.lambda_le_lambda0 {C : Set H} {A : H → H} {p : AlgParams}
    {u w y : ℕ → H} {lam lam1 lam2 : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsAlg3Trajectory C A p u w y lam lam1 lam2 m) (k : ℕ) :
    lam k ≤ p.lambda0 := by
  induction k with
  | zero => exact htraj.lam_zero.le
  | succ k ih => exact ((htraj.step k).lam_le_lamPrev).trans ih

/-- Sharp lower bound `min (min γ (l * μ / L)) λ₀ ≤ λ_k` along any two-step inertial step-size
trajectory whenever `A` is `L`-Lipschitz (`0 < L`). -/
theorem IsAlg3Trajectory.lambda_ge_min {C : Set H} {A : H → H} {p : AlgParams}
    {u w y : ℕ → H} {lam lam1 lam2 : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsAlg3Trajectory C A p u w y lam lam1 lam2 m)
    {L : ℝ} (hL_pos : 0 < L) (hL : ∀ x z : H, ‖A x - A z‖ ≤ L * ‖x - z‖) (k : ℕ) :
    min (min p.gamma (p.l * p.mu / L)) p.lambda0 ≤ lam k ∧ 0 < lam k := by
  have hmin_pos : 0 < min (min p.gamma (p.l * p.mu / L)) p.lambda0 :=
    lt_min (lt_min p.gamma_pos (div_pos (mul_pos p.l_pos p.assump2.mu_pos) hL_pos)) p.lambda0_pos
  induction k with
  | zero =>
    rw [htraj.lam_zero]
    exact ⟨min_le_right _ _, p.lambda0_pos⟩
  | succ k ih =>
    have hstep := htraj.step k
    have h1 := (hstep.lam1_pos hL_pos hL ih.2).1
    have h2 := hstep.lam2_ge_min hL_pos hL
    have h_lmu : p.l * p.mu / L ≤ p.mu / L := by
      rw [div_le_div_iff₀ hL_pos hL_pos]
      have hmul : p.l * p.mu ≤ 1 * p.mu :=
        mul_le_mul_of_nonneg_right p.l_lt_one.le p.assump2.mu_pos.le
      nlinarith
    have h1' : min (min p.gamma (p.l * p.mu / L)) p.lambda0 ≤ lam1 k := by
      refine le_trans ?_ h1
      exact le_min (le_trans (min_le_left _ _) ((min_le_right _ _).trans h_lmu))
        ih.1
    have h2' : min (min p.gamma (p.l * p.mu / L)) p.lambda0 ≤ lam2 k :=
      le_trans (min_le_left _ _) h2
    have hlam_ge : min (min p.gamma (p.l * p.mu / L)) p.lambda0 ≤ lam (k + 1) := by
      rw [hstep.lam_eq]
      exact le_min h1' h2'
    exact ⟨hlam_ge, lt_of_lt_of_le hmin_pos hlam_ge⟩

/-- Step-size admissibility bound `lam (k + 1) * ‖A (w k) - A (y k)‖ ≤ μ * ‖w k - y k‖` along an
`IsAlg3Trajectory`. -/
theorem IsAlg3Trajectory.lambda_mul_norm_sub_le {C : Set H} {A : H → H} {p : AlgParams}
    {u w y : ℕ → H} {lam lam1 lam2 : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsAlg3Trajectory C A p u w y lam lam1 lam2 m) (k : ℕ) :
    lam (k + 1) * ‖A (w k) - A (y k)‖ ≤ p.mu * ‖w k - y k‖ :=
  (htraj.step k).lam_mul_norm_sub_le

/-- Upper bound `λ_k ≤ λ₀` along an `IsExplicitAlg3Trajectory`. -/
theorem IsExplicitAlg3Trajectory.lambda_le_lambda0 {C : Set H} {A : H → H} {p : AlgParams}
    {u w y : ℕ → H} {lam : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsExplicitAlg3Trajectory C A p u w y lam m) (k : ℕ) :
    lam k ≤ p.lambda0 := by
  induction k with
  | zero => exact htraj.lam_zero.le
  | succ k ih => exact ((htraj.step k).lam_eq ▸ min_le_left _ _).trans ih

/-- Sharp lower bound `min (min γ (l * μ / L)) λ₀ ≤ λ_k` along an `IsExplicitAlg3Trajectory`
whenever `A` is `L`-Lipschitz (`0 < L`). -/
theorem IsExplicitAlg3Trajectory.lambda_ge_min {C : Set H} {A : H → H} {p : AlgParams}
    {u w y : ℕ → H} {lam : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsExplicitAlg3Trajectory C A p u w y lam m)
    {L : ℝ} (hL_pos : 0 < L) (hL : ∀ x z : H, ‖A x - A z‖ ≤ L * ‖x - z‖) (k : ℕ) :
    min (min p.gamma (p.l * p.mu / L)) p.lambda0 ≤ lam k ∧ 0 < lam k := by
  have hmin_pos : 0 < min (min p.gamma (p.l * p.mu / L)) p.lambda0 :=
    lt_min (lt_min p.gamma_pos (div_pos (mul_pos p.l_pos p.assump2.mu_pos) hL_pos)) p.lambda0_pos
  induction k with
  | zero =>
    rw [htraj.lam_zero]
    exact ⟨min_le_right _ _, p.lambda0_pos⟩
  | succ k ih =>
    have hstep := htraj.step k
    have hlam_ge : min (min p.gamma (p.l * p.mu / L)) p.lambda0 ≤ lam (k + 1) := by
      rw [hstep.lam_eq]
      rcases Nat.eq_zero_or_pos (m k) with hm0 | hm_pos
      · rw [hm0, pow_zero, mul_one]
        exact le_min ih.1 (le_trans (min_le_left _ _) (min_le_left _ _))
      · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
        have hlt := hstep.m_min.2 m' (hm' ▸ Nat.lt_succ_self m')
        set tlam := min (lam k) (p.gamma * p.l ^ m')
        set ty := Metric.nearestPointProj C (w k - tlam • A (w k))
        have htlam_nonneg : 0 ≤ tlam :=
          le_min ih.2.le (mul_nonneg p.gamma_pos.le (pow_nonneg p.l_pos.le m'))
        have hlip : tlam * ‖A (w k) - A ty‖ ≤ tlam * (L * ‖w k - ty‖) :=
          mul_le_mul_of_nonneg_left (hL (w k) ty) htlam_nonneg
        have hcomb : p.mu * ‖w k - ty‖ < (tlam * L) * ‖w k - ty‖ := by linarith
        have hwy_pos : 0 < ‖w k - ty‖ := by
          by_contra hle
          push Not at hle
          have hwy0 : ‖w k - ty‖ = 0 := le_antisymm hle (norm_nonneg _)
          rw [hwy0, mul_zero, mul_zero] at hcomb
          exact lt_irrefl 0 hcomb
        have hcoeff : p.mu < tlam * L := by
          by_contra hle
          push Not at hle
          have := mul_le_mul_of_nonneg_right hle hwy_pos.le
          linarith
        have htlam_le : tlam ≤ p.gamma * p.l ^ m' := min_le_right _ _
        have hprod_lt : p.mu < p.gamma * p.l ^ m' * L :=
          lt_of_lt_of_le hcoeff (mul_le_mul_of_nonneg_right htlam_le hL_pos.le)
        have hge : p.l * p.mu / L ≤ p.gamma * p.l ^ m k := by
          rw [hm', pow_succ, ← mul_assoc, div_le_iff₀ hL_pos]
          nlinarith [p.l_pos]
        exact le_min ih.1 (le_trans (min_le_left _ _) ((min_le_right _ _).trans hge))
    exact ⟨hlam_ge, lt_of_lt_of_le hmin_pos hlam_ge⟩

/-- Step-size admissibility bound `lam (k + 1) * ‖A (w k) - A (y k)‖ ≤ μ * ‖w k - y k‖` along an
`IsExplicitAlg3Trajectory`. -/
theorem IsExplicitAlg3Trajectory.lambda_mul_norm_sub_le {C : Set H} {A : H → H} {p : AlgParams}
    {u w y : ℕ → H} {lam : ℕ → ℝ} {m : ℕ → ℕ}
    (htraj : IsExplicitAlg3Trajectory C A p u w y lam m) (k : ℕ) :
    lam (k + 1) * ‖A (w k) - A (y k)‖ ≤ p.mu * ‖w k - y k‖ := by
  have hstep := htraj.step k
  have hm := hstep.m_min.1
  dsimp only at hm
  rwa [← hstep.lam_eq, ← hstep.y_eq] at hm

private lemma isVariationalInequalitySol_of_proj_eq {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H} {w y : H} {lam : ℝ}
    (hlam : 0 < lam) (hy : y = Metric.nearestPointProj C (w - lam • A w)) (heq : y = w) :
    GameTheory.IsVariationalInequalitySol C A y := by
  subst heq
  rw [eq_nearestPointProj_iff hC_ne hC_closed hC_conv] at hy
  refine ⟨hy.1, fun z hzC ↦ ?_⟩
  have hinner := hy.2 z hzC
  have hvec : (y - lam • A y) - y = -(lam • A y) := by abel
  have hzvec : y - z = -(z - y) := by abel
  rw [hvec, hzvec, inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_left] at hinner
  exact (mul_nonneg_iff_of_pos_left hlam).mp hinner

/-- Stopping criterion for `IsAlg3Step`: if `y = w` and `lam > 0`, then `y` solves the
Stampacchia variational inequality `VI(C, A)`. -/
theorem IsAlg3Step.isVariationalInequalitySol_of_eq {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H} {p : AlgParams}
    {xPrev2 xPrev1 xCurr : H} {lamPrev : ℝ} {w y xNext : H} {lam lam1 lam2 : ℝ} {m : ℕ}
    (hstep : IsAlg3Step C A p xPrev2 xPrev1 xCurr lamPrev w y xNext lam lam1 lam2 m)
    (hlam : 0 < lam) (heq : y = w) :
    GameTheory.IsVariationalInequalitySol C A y :=
  isVariationalInequalitySol_of_proj_eq hC_ne hC_closed hC_conv hlam hstep.y_eq heq

/-- Stopping criterion for `IsExplicitAlg3Step`: if `y = w` and `lam > 0`, then `y` solves the
Stampacchia variational inequality `VI(C, A)`. -/
theorem IsExplicitAlg3Step.isVariationalInequalitySol_of_eq {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {A : H → H} {p : AlgParams}
    {xPrev2 xPrev1 xCurr : H} {lamPrev : ℝ} {w y xNext : H} {lam : ℝ} {m : ℕ}
    (hstep : IsExplicitAlg3Step C A p xPrev2 xPrev1 xCurr lamPrev w y xNext lam m)
    (hlam : 0 < lam) (heq : y = w) :
    GameTheory.IsVariationalInequalitySol C A y :=
  isVariationalInequalitySol_of_proj_eq hC_ne hC_closed hC_conv hlam hstep.y_eq heq

end StepSizeBounds

section NonVacuityAndErrataWitnesses

private lemma assumption2_zero_zero_half : Assumption2 (0 : ℝ) (0 : ℝ) (1 / 2 : ℝ) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

private noncomputable abbrev mkTestParamsHalf {α β : ℝ} (γ lam0 : ℝ) (hγ : 0 < γ)
    (hlam0 : 0 < lam0) (hA2 : Assumption2 α β (1 / 2)) : AlgParams :=
  { gamma := γ
    l := 1 / 2
    mu := 1 / 2
    alpha := α
    beta := β
    lambda0 := lam0
    gamma_pos := hγ
    l_pos := by norm_num
    l_lt_one := by norm_num
    assump2 := hA2
    lambda0_pos := hlam0 }

/-- Non-degenerate intended-domain non-vacuity witness: on any `[Nontrivial H]` complete real inner
product space, the half-space `C = {v | 1 ≤ ⟪e, v⟫_ℝ}` (for a unit vector `e`) and `A = id`
satisfy `Assumption1 C A` and `∀ x ∈ C, A x ≠ 0`, and there exists a non-stationary two-step
inertial `IsAlg3Trajectory` with `α > 0`, `β < 0`, and `w k ≠ y k` for all `k`. -/
theorem exists_nontrivial_alg3Trajectory (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (C : Set H) (A : H → H) (p : AlgParams) (u w y : ℕ → H) (lam lam1 lam2 : ℕ → ℝ)
      (m : ℕ → ℕ),
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ Assumption1 C A ∧ (∀ x ∈ C, A x ≠ 0) ∧
        0 < p.alpha ∧ p.beta < 0 ∧
        IsAlg3Trajectory C A p u w y lam lam1 lam2 m ∧
        ∀ k : ℕ, w k ≠ y k := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  let e : H := (‖v₀‖⁻¹) • v₀
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  have he_inner : ⟪e, e⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he_norm]
    norm_num
  let C : Set H := {x : H | 1 ≤ ⟪e, x⟫_ℝ}
  let A : H → H := id
  have he_mem : e ∈ C := by
    change 1 ≤ ⟪e, e⟫_ℝ
    linarith
  have hC_ne : C.Nonempty := ⟨e, he_mem⟩
  have hC_closed : IsClosed C :=
    isClosed_le continuous_const (continuous_const.inner continuous_id)
  have hC_conv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    change 1 ≤ ⟪e, a • x + b • y⟫_ℝ
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    nlinarith [show 1 ≤ ⟪e, x⟫_ℝ from hx, show 1 ≤ ⟪e, y⟫_ℝ from hy]
  have he_dual : e ∈ dualVISolSet C A := by
    refine ⟨he_mem, fun z hz ↦ ?_⟩
    change 0 ≤ ⟪z, z - e⟫_ℝ
    have hz1 : 1 ≤ ⟪e, z⟫_ℝ := hz
    have hnorm_sq : 0 ≤ ⟪z - e, z - e⟫_ℝ := real_inner_self_nonneg
    rw [inner_sub_left, inner_sub_right, inner_sub_right, he_inner] at hnorm_sq
    rw [inner_sub_right]
    have hcomm : ⟪z, e⟫_ℝ = ⟪e, z⟫_ℝ := real_inner_comm e z
    linarith
  have hA_lip : IsLipschitzOperator A :=
    ⟨1, one_pos, fun x y ↦ by simp [A]⟩
  have hA_wlim : ∀ (xs : ℕ → H) (v : H), (∀ k, xs k ∈ C) →
      Tendsto (fun k ↦ toWeakSpace ℝ H (xs k)) atTop (𝓝 (toWeakSpace ℝ H v)) →
        ‖A v‖ ≤ Filter.liminf (fun k ↦ ‖A (xs k)‖) atTop := by
    intro xs v _ hweak
    have hinner : Tendsto (fun k ↦ ⟪v, xs k⟫_ℝ) atTop (𝓝 ⟪v, v⟫_ℝ) :=
      tendsto_inner_of_tendsto_toWeakSpace hweak v
    have hbdd_norm : ∃ M : ℝ, ∀ k, ‖xs k‖ ≤ M := by
      have hpt : ∀ z : H, ∃ C0 : ℝ, ∀ k, ‖(InnerProductSpace.toDual ℝ H (xs k)) z‖ ≤ C0 := by
        intro z
        have hz_lim : Tendsto (fun k ↦ ‖⟪xs k, z⟫_ℝ‖) atTop (𝓝 ‖⟪v, z⟫_ℝ‖) := by
          have hz_in : Tendsto (fun k ↦ ⟪xs k, z⟫_ℝ) atTop (𝓝 ⟪v, z⟫_ℝ) := by
            simpa only [real_inner_comm] using tendsto_inner_of_tendsto_toWeakSpace hweak z
          exact hz_in.norm
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz_lim 1 one_pos
        let M₀ := Finset.sup' (Finset.range (N + 1))
          ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun k ↦ ‖⟪xs k, z⟫_ℝ‖
        refine ⟨max (‖⟪v, z⟫_ℝ‖ + 1) M₀, fun k ↦ ?_⟩
        change ‖⟪xs k, z⟫_ℝ‖ ≤ _
        rcases le_or_gt N k with hk | hk
        · have hdist := hN k hk
          rw [Real.dist_eq, abs_lt] at hdist
          exact le_max_of_le_left (by linarith)
        · exact le_max_of_le_right
            (Finset.le_sup' (fun j ↦ ‖⟪xs j, z⟫_ℝ‖) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk)))
      obtain ⟨M, hM⟩ := banach_steinhaus hpt
      refine ⟨M, fun k ↦ ?_⟩
      simpa only [LinearIsometryEquiv.norm_map] using hM k
    obtain ⟨M, hM⟩ := hbdd_norm
    have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ‖A (xs k)‖) :=
      Filter.isCoboundedUnder_ge_of_le atTop (x := M) fun k ↦ hM k
    by_cases hv0 : v = 0
    · simp only [A, id, hv0, norm_zero]
      exact Filter.le_liminf_of_le hcobdd (Eventually.of_forall fun k ↦ norm_nonneg (A (xs k)))
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      by_contra! hlt
      obtain ⟨b, hb1, hb2⟩ := exists_between hlt
      have hb2' : b < ‖v‖ := hb2
      have hfreq : ∃ᶠ k in atTop, ‖A (xs k)‖ < b := by
        by_contra hnot
        rw [Filter.not_frequently] at hnot
        have hle : b ≤ Filter.liminf (fun k ↦ ‖A (xs k)‖) atTop :=
          Filter.le_liminf_of_le hcobdd (hnot.mono fun _ hk ↦ not_lt.mp hk)
        linarith
      have hev_inner : ∀ᶠ k in atTop, ‖v‖ * b < ⟪v, xs k⟫_ℝ := by
        have hlim : ‖v‖ * b < ‖v‖ * ‖v‖ := mul_lt_mul_of_pos_left hb2' hv_pos
        rw [← sq, ← real_inner_self_eq_norm_sq] at hlim
        exact hinner.eventually (lt_mem_nhds hlim)
      obtain ⟨k, hk_inner, hk_norm⟩ := (hev_inner.and_frequently hfreq).exists
      have hcs : ⟪v, xs k⟫_ℝ ≤ ‖v‖ * ‖xs k‖ := real_inner_le_norm v (xs k)
      have hk_norm' : ‖xs k‖ < b := hk_norm
      have hlt_mul : ‖v‖ * ‖xs k‖ < ‖v‖ * b := mul_lt_mul_of_pos_left hk_norm' hv_pos
      linarith
  have hA_quasi : GameTheory.IsQuasiMonotoneOperatorOn Set.univ A := by
    intro x _ y _ hxy
    have hself : 0 ≤ ⟪y - x, y - x⟫_ℝ := real_inner_self_nonneg
    rw [inner_sub_left] at hself
    change 0 ≤ ⟪y, y - x⟫_ℝ
    have hxy' : 0 < ⟪x, y - x⟫_ℝ := hxy
    linarith
  have hA_zero : ({v ∈ C | A v = 0} \ dualVISolSet C A).Finite := by
    have heq : {v ∈ C | A v = 0} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, A, id, Set.mem_empty_iff_false, iff_false, not_and]
      intro hvC hv0
      have hv1 : 1 ≤ ⟪e, v⟫_ℝ := hvC
      rw [hv0, inner_zero_right] at hv1
      norm_num at hv1
    rw [heq, Set.empty_sdiff]
    exact Set.finite_empty
  have hAssump1 : Assumption1 C A :=
    ⟨⟨e, he_dual⟩, hA_lip, hA_wlim, hA_quasi, hA_zero⟩
  have hAssump2 : Assumption2 (1 / 10 : ℝ) (-1 / 20 : ℝ) (1 / 2 : ℝ) := by
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩
  let p : AlgParams := mkTestParamsHalf (1 / 2) (1 / 2) (by norm_num) (by norm_num) hAssump2
  let u : ℕ → H := fun k ↦ (1 + (1 / 2 : ℝ) ^ k) • e
  let w : ℕ → H := fun k ↦ (1 + (1 / 2 : ℝ) ^ (k + 2)) • e
  let y : ℕ → H := fun _ ↦ e
  let lam : ℕ → ℝ := fun _ ↦ 1 / 2
  let lam1 : ℕ → ℝ := fun _ ↦ 1 / 2
  let lam2 : ℕ → ℝ := fun _ ↦ 1 / 2
  let m : ℕ → ℕ := fun _ ↦ 0
  have htraj : IsAlg3Trajectory C A p u w y lam lam1 lam2 m := by
    refine ⟨rfl, fun k ↦ ?_⟩
    have hpow2 : (1 / 2 : ℝ) ^ (k + 2) > 0 := by positivity
    have hpow2_le : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 4 := by
      rw [pow_add]
      have hle : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have hw_eq : w k = u (k + 2) + p.alpha • (u (k + 2) - u (k + 1)) +
        p.beta • (u (k + 1) - u k) := by
      simp only [w, u, p, pow_succ]
      module
    have hy_eq : y k = Metric.nearestPointProj C (w k - lam (k + 1) • A (w k)) := by
      refine (eq_nearestPointProj_iff hC_ne hC_closed hC_conv).mpr ⟨he_mem, fun z hz ↦ ?_⟩
      change 0 ≤ ⟪((w k - (1 / 2 : ℝ) • w k) - e), e - z⟫_ℝ
      have hvec : (w k - (1 / 2 : ℝ) • w k) - e = (((1 / 2 : ℝ) ^ (k + 2) - 1) / 2) • e := by
        dsimp only [w]
        module
      have hcoeff : ((1 / 2 : ℝ) ^ (k + 2) - 1) / 2 ≤ 0 := by linarith
      have hz1 : 1 ≤ ⟪e, z⟫_ℝ := hz
      have hsub_le : ⟪e, e - z⟫_ℝ ≤ 0 := by
        rw [inner_sub_right, he_inner]
        linarith
      rw [hvec, real_inner_smul_left]
      exact mul_nonneg_of_nonpos_of_nonpos hcoeff hsub_le
    have hwy_sub : w k - y k = ((1 / 2 : ℝ) ^ (k + 2)) • e := by
      dsimp only [w, y]
      module
    have hwy_norm : ‖w k - y k‖ = (1 / 2 : ℝ) ^ (k + 2) := by
      rw [hwy_sub, norm_smul, Real.norm_of_nonneg hpow2.le, he_norm, mul_one]
    have hA_ne : A (w k) - A (y k) ≠ 0 := by
      intro h0
      have hnorm0 : ‖w k - y k‖ = 0 := by
        simpa [A, h0] using congrArg norm h0
      linarith
    have hlam1_eq : lam1 k = by
        classical
        exact if A (w k) - A (y k) ≠ 0 then
          min (p.mu * ‖w k - y k‖ / ‖A (w k) - A (y k)‖) (lam k) else lam k := by
      rw [ite_eq_left hA_ne]
      have hnormA : ‖A (w k) - A (y k)‖ = ‖w k - y k‖ := rfl
      rw [hnormA, hwy_norm]
      have hdiv : p.mu * ((1 / 2 : ℝ) ^ (k + 2)) / ((1 / 2 : ℝ) ^ (k + 2)) = 1 / 2 := by
        dsimp only [p]
        field_simp [hpow2.ne']
      rw [hdiv]
      norm_num [lam, lam1]
    have hm_min :
        (p.gamma * p.l ^ m k) * ‖A (w k) - A (y k)‖ ≤ p.mu * ‖w k - y k‖ ∧
          ∀ j < m k, p.mu * ‖w k - y k‖ < (p.gamma * p.l ^ j) * ‖A (w k) - A (y k)‖ := by
      refine ⟨?_, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
      simp only [m, pow_zero, mul_one, p, A, id]
      exact le_rfl
    have hlam2_eq : lam2 k = p.gamma * p.l ^ m k := by
      simp [lam2, m, p]
    have hlam_eq : lam (k + 1) = min (lam1 k) (lam2 k) := by
      simp [lam, lam1, lam2]
    have hxNext_eq : u (k + 3) = y k - lam (k + 1) • (A (y k) - A (w k)) := by
      simp only [u, y, w, lam, A, id, pow_succ]
      module
    exact ⟨hw_eq, hy_eq, hlam_eq, hlam1_eq, hm_min, hlam2_eq, hxNext_eq⟩
  refine ⟨C, A, p, u, w, y, lam, lam1, lam2, m, hC_ne, hC_closed, hC_conv, hAssump1, ?_,
    by norm_num, by norm_num, htraj, fun k ↦ ?_⟩
  · intro x hx hx0
    have hx1 : 1 ≤ ⟪e, x⟫_ℝ := hx
    have hx0' : x = 0 := hx0
    rw [hx0', inner_zero_right] at hx1
    norm_num at hx1
  · intro heq
    have hsub : w k - y k = 0 := sub_eq_zero.mpr heq
    have hnorm0 : ‖w k - y k‖ = 0 := by rw [hsub, norm_zero]
    have hvec : w k - y k = ((1 / 2 : ℝ) ^ (k + 2)) • e := by
      dsimp only [w, y]
      module
    rw [hvec, norm_smul, Real.norm_of_nonneg (by positivity), he_norm, mul_one] at hnorm0
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
    linarith

/-- **Erratum 1 witness (non-existence of solutions to the coupled step-size system)**: on
`H = ℝ`, `C = [9/20, 1]`, and the monotone `10`-Lipschitz operator
`A x = if 1/2 ≤ x then 1 else 10 * x - 4`, every hypothesis of `Assumption1 C A`, `Assumption2`,
and `∀ x ∈ C, A x ≠ 0` is satisfied, yet starting from `(1, 1, 1)` with `λ₀ = 10`, `γ = 3/5`,
`l = 1/2`, `μ = 1/2`, `α = 0`, `β = 0`, no `(y₁, λ₁, λ₁^{(1)}, λ₁^{(2)}, m₁, x₂)` satisfies
`IsAlg3Step`. -/
theorem not_exists_alg3Step_counterexample :
    ∃ (C : Set ℝ) (A : ℝ → ℝ) (p : AlgParams),
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ Assumption1 C A ∧ (∀ x ∈ C, A x ≠ 0) ∧
        ¬ ∃ y xNext lam lam1 lam2 m,
          IsAlg3Step C A p 1 1 1 p.lambda0 (1 + p.alpha • (1 - 1) + p.beta • (1 - 1))
            y xNext lam lam1 lam2 m := by
  classical
  let C : Set ℝ := Set.Icc (9 / 20 : ℝ) 1
  let A : ℝ → ℝ := fun x ↦ if (1 / 2 : ℝ) ≤ x then 1 else 10 * x - 4
  have hC_ne : C.Nonempty := ⟨1, by norm_num [C]⟩
  have hC_closed : IsClosed C := isClosed_Icc
  have hC_conv : Convex ℝ C := convex_Icc (9 / 20 : ℝ) 1
  have hA_mono : ∀ x y : ℝ, x ≤ y → A x ≤ A y := by
    intro x y hxy
    dsimp only [A]
    split_ifs with hx hy hy
    · exact le_rfl
    · linarith
    · linarith
    · linarith
  have hA_lip_bound : ∀ x y : ℝ, ‖A x - A y‖ ≤ 10 * ‖x - y‖ := by
    intro x y
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only [A]
    split_ifs with hx hy hy <;> rw [abs_le] <;> constructor <;>
      cases abs_cases (x - y) <;> linarith
  have hA_cont : Continuous A := by
    rw [continuous_iff_continuousAt]
    intro x
    exact Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε / 10, div_pos hε (by norm_num), fun {z} hz ↦ by
      change |z - x| < ε / 10 at hz
      change |A z - A x| < ε
      have h := hA_lip_bound z x
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
      linarith⟩
  have hA_dual : (9 / 20 : ℝ) ∈ dualVISolSet C A := by
    refine ⟨by norm_num [C], fun z hz ↦ ?_⟩
    have hz1 : (9 / 20 : ℝ) ≤ z := hz.1
    have hAz : (1 / 2 : ℝ) ≤ A z := by
      have hm := hA_mono (9 / 20 : ℝ) z hz1
      have hval : A (9 / 20 : ℝ) = 1 / 2 := by norm_num [A]
      linarith
    rw [RCLike.inner_apply, conj_trivial]
    exact mul_nonneg (by linarith) (by linarith)
  have hA_wlim : ∀ (xs : ℕ → ℝ) (v : ℝ), (∀ k, xs k ∈ C) →
      Tendsto (fun k ↦ toWeakSpace ℝ ℝ (xs k)) atTop (𝓝 (toWeakSpace ℝ ℝ v)) →
        ‖A v‖ ≤ Filter.liminf (fun k ↦ ‖A (xs k)‖) atTop := by
    intro xs v _ hweak
    have hlim_v : Tendsto xs atTop (𝓝 v) := by
      simpa using tendsto_inner_of_tendsto_toWeakSpace hweak (1 : ℝ)
    have hlim_A : Tendsto (fun k ↦ ‖A (xs k)‖) atTop (𝓝 ‖A v‖) :=
      (hA_cont.norm.tendsto v).comp hlim_v
    exact hlim_A.liminf_eq.symm.le
  have hA_quasi : GameTheory.IsQuasiMonotoneOperatorOn Set.univ A := by
    intro x _ y _ hxy
    have hprod : 0 < A x * (y - x) := by
      rw [RCLike.inner_apply, conj_trivial] at hxy
      linarith
    rw [RCLike.inner_apply, conj_trivial]
    rcases le_or_gt x y with hle | hlt
    · have hAx_pos : 0 < A x := by
        by_contra hle0
        push Not at hle0
        have := mul_nonpos_of_nonpos_of_nonneg hle0 (sub_nonneg.mpr hle)
        linarith
      exact mul_nonneg (sub_nonneg.mpr hle) (le_trans hAx_pos.le (hA_mono x y hle))
    · have hAx_neg : A x < 0 := by
        by_contra hge0
        push Not at hge0
        have := mul_nonpos_of_nonneg_of_nonpos hge0 (sub_nonpos.mpr hlt.le)
        linarith
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le)
        (le_trans (hA_mono y x hlt.le) hAx_neg.le)
  have hA_zero : ({v ∈ C | A v = 0} \ dualVISolSet C A).Finite := by
    have heq : {v ∈ C | A v = 0} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hvC hv0
      have hv1 : (9 / 20 : ℝ) ≤ v := hvC.1
      have hle : A (9 / 20 : ℝ) ≤ A v := hA_mono (9 / 20 : ℝ) v hv1
      have hval : A (9 / 20 : ℝ) = 1 / 2 := by norm_num [A]
      linarith
    rw [heq, Set.empty_sdiff]
    exact Set.finite_empty
  have hAssump1 : Assumption1 C A :=
    ⟨⟨9 / 20, hA_dual⟩, ⟨10, by norm_num, hA_lip_bound⟩, hA_wlim, hA_quasi, hA_zero⟩
  let p : AlgParams :=
    mkTestParamsHalf (3 / 5) 10 (by norm_num) (by norm_num) assumption2_zero_zero_half
  refine ⟨C, A, p, hC_ne, hC_closed, hC_conv, hAssump1, ?_, ?_⟩
  · intro x hx hx0
    have hle : A (9 / 20 : ℝ) ≤ A x := hA_mono (9 / 20 : ℝ) x hx.1
    have hval : A (9 / 20 : ℝ) = 1 / 2 := by norm_num [A]
    linarith
  · rintro ⟨y, xNext, lam, lam1, lam2, m, hstep⟩
    have hw_val : (1 + p.alpha • (1 - 1) + p.beta • (1 - 1) : ℝ) = 1 := by simp [p]
    rw [hw_val] at hstep
    have hlam_pos : 0 < lam := hstep.lam_pos (by norm_num) hA_lip_bound (by norm_num)
    have hlam_le_gamma : lam ≤ 3 / 5 := by
      simpa [p] using hstep.lam_le_gamma
    have hA1 : A 1 = 1 := by norm_num [A]
    have hy_val : y = max (9 / 20 : ℝ) (1 - lam) := by
      rw [hstep.y_eq, hA1, smul_eq_mul, mul_one]
      symm
      refine (eq_nearestPointProj_iff hC_ne hC_closed hC_conv).mpr ⟨?_, fun z hz ↦ ?_⟩
      · constructor
        · exact le_max_left _ _
        · exact max_le (by norm_num) (by linarith)
      · rw [RCLike.inner_apply, conj_trivial]
        rcases le_or_gt (9 / 20 : ℝ) (1 - lam) with hle | hlt
        · rw [max_eq_right hle, sub_self, mul_zero]
        · rw [max_eq_left hlt.le]
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hz.1]) (by linarith)
    have hlam_le_lam2 : lam ≤ lam2 := hstep.lam_eq ▸ min_le_right lam1 lam2
    rcases le_or_gt lam (1 / 2 : ℝ) with h1 | h1
    · have hy_ge : (1 / 2 : ℝ) ≤ y := by
        rw [hy_val]
        exact le_trans (by linarith) (le_max_right _ _)
      have hAy : A y = 1 := ite_eq_left hy_ge
      have hdiffA : A 1 - A y = 0 := by rw [hA1, hAy, sub_self]
      have hm0 : m = 0 := by
        by_contra hm_ne
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
        have hlt := hstep.m_min.2 0 hm_pos
        rw [hdiffA, norm_zero, mul_zero] at hlt
        have hnonneg : 0 ≤ p.mu * ‖1 - y‖ := mul_nonneg p.assump2.mu_pos.le (norm_nonneg _)
        linarith
      have hlam2_val : lam2 = 3 / 5 := by
        rw [hstep.lam2_eq, hm0, pow_zero, mul_one]
      have hlam1_val : lam1 = 10 := by
        rw [hstep.lam1_eq, ite_eq_right fun hne ↦ hne hdiffA]
      have hlam_val : lam = 3 / 5 := by
        rw [hstep.lam_eq, hlam1_val, hlam2_val]
        norm_num
      linarith
    · rcases le_or_gt lam (6 / 11 : ℝ) with h2 | h2
      · have hy_eq : y = 1 - lam := by
          rw [hy_val]
          exact max_eq_right (by linarith)
        have hy_lt : y < 1 / 2 := by linarith
        have hAy : A y = 10 * y - 4 := ite_eq_right (not_le.mpr hy_lt)
        have hdiffA : A 1 - A y = 10 * lam - 5 := by
          rw [hA1, hAy, hy_eq]
          ring
        have hdiff_norm : ‖A 1 - A y‖ = 10 * lam - 5 := by
          rw [hdiffA, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have hwy_norm : ‖1 - y‖ = lam := by
          rw [hy_eq, show (1 : ℝ) - (1 - lam) = lam by ring, Real.norm_eq_abs,
            abs_of_pos hlam_pos]
        have hm0 : m = 0 := by
          by_contra hm_ne
          have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
          have hlt := hstep.m_min.2 0 hm_pos
          rw [pow_zero, mul_one, hdiff_norm, hwy_norm] at hlt
          change (1 / 2 : ℝ) * lam < (3 / 5 : ℝ) * (10 * lam - 5) at hlt
          linarith
        have hlam2_val : lam2 = 3 / 5 := by
          rw [hstep.lam2_eq, hm0, pow_zero, mul_one]
        have hdiff_ne : A 1 - A y ≠ 0 := by
          intro h0
          linarith
        have hlam1_val : lam1 = min ((1 / 2 : ℝ) * lam / (10 * lam - 5)) 10 := by
          rw [hstep.lam1_eq, ite_eq_left hdiff_ne, hdiff_norm, hwy_norm]
        have hle_ratio : 3 / 5 ≤ (1 / 2 : ℝ) * lam / (10 * lam - 5) := by
          rw [le_div_iff₀ (by linarith)]
          linarith
        have hlam_val : lam = 3 / 5 := by
          rw [hstep.lam_eq, hlam1_val, hlam2_val,
            min_eq_right (le_min hle_ratio (by norm_num))]
        linarith
      · rcases le_or_gt lam (11 / 20 : ℝ) with h3 | h3
        · have hy_eq : y = 1 - lam := by
            rw [hy_val]
            exact max_eq_right (by linarith)
          have hy_lt : y < 1 / 2 := by linarith
          have hAy : A y = 10 * y - 4 := ite_eq_right (not_le.mpr hy_lt)
          have hdiffA : A 1 - A y = 10 * lam - 5 := by
            rw [hA1, hAy, hy_eq]
            ring
          have hdiff_norm : ‖A 1 - A y‖ = 10 * lam - 5 := by
            rw [hdiffA, Real.norm_eq_abs, abs_of_pos (by linarith)]
          have hwy_norm : ‖1 - y‖ = lam := by
            rw [hy_eq, show (1 : ℝ) - (1 - lam) = lam by ring, Real.norm_eq_abs,
              abs_of_pos hlam_pos]
          have hm_ge : 1 ≤ m := by
            by_contra hm_lt
            have hm0 : m = 0 := Nat.lt_one_iff.mp (not_le.mp hm_lt)
            have hm1 := hstep.m_min.1
            rw [hm0, pow_zero, mul_one, hdiff_norm, hwy_norm] at hm1
            change (3 / 5 : ℝ) * (10 * lam - 5) ≤ (1 / 2 : ℝ) * lam at hm1
            linarith
          have hlam2_le : lam2 ≤ 3 / 10 := by
            rw [hstep.lam2_eq]
            have hpow : p.l ^ m ≤ p.l ^ 1 :=
              pow_le_pow_of_le_one p.l_pos.le p.l_lt_one.le hm_ge
            have hmul := mul_le_mul_of_nonneg_left hpow p.gamma_pos.le
            norm_num [p] at hmul ⊢
            exact hmul
          linarith
        · have hy_eq : y = 9 / 20 := by
            rw [hy_val]
            exact max_eq_left (by linarith)
          have hAy : A y = 1 / 2 := by
            rw [hy_eq]
            norm_num [A]
          have hdiffA : A 1 - A y = 1 / 2 := by
            rw [hA1, hAy]
            norm_num
          have hdiff_norm : ‖A 1 - A y‖ = 1 / 2 := by
            rw [hdiffA]
            norm_num
          have hwy_norm : ‖1 - y‖ = 11 / 20 := by
            rw [hy_eq]
            norm_num
          have hm_ge : 1 ≤ m := by
            by_contra hm_lt
            have hm0 : m = 0 := Nat.lt_one_iff.mp (not_le.mp hm_lt)
            have hm1 := hstep.m_min.1
            rw [hm0, pow_zero, mul_one, hdiff_norm, hwy_norm] at hm1
            change (3 / 5 : ℝ) * (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * (11 / 20 : ℝ) at hm1
            norm_num at hm1
          have hlam2_le : lam2 ≤ 3 / 10 := by
            rw [hstep.lam2_eq]
            have hpow : p.l ^ m ≤ p.l ^ 1 :=
              pow_le_pow_of_le_one p.l_pos.le p.l_lt_one.le hm_ge
            have hmul := mul_le_mul_of_nonneg_left hpow p.gamma_pos.le
            norm_num [p] at hmul ⊢
            exact hmul
          linarith

/-- **Erratum 2 witness (failure of the step-size lower bound `min (l * μ / L) λ₀ ≤ λ_k`)**:
with `γ = 1/100`, `l = 1/2`, `μ = 1/2`, `λ₀ = 1`, `α = 0`, `β = 0`, `C = Set.univ`, and `A = id`
(`L = 1`), there is an `IsAlg3Trajectory` for which `λ₁ = 1/100 < 1/4 = min (l * μ / L) λ₀`. -/
theorem lambda_lt_min_l_mu_div_L_counterexample :
    ∃ (C : Set ℝ) (A : ℝ → ℝ) (p : AlgParams) (u w y : ℕ → ℝ) (lam lam1 lam2 : ℕ → ℝ)
      (m : ℕ → ℕ),
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ Assumption1 C A ∧
        (∀ x z : ℝ, ‖A x - A z‖ ≤ 1 * ‖x - z‖) ∧
        IsAlg3Trajectory C A p u w y lam lam1 lam2 m ∧
        lam 1 < min (p.l * p.mu / 1) p.lambda0 := by
  classical
  let C : Set ℝ := Set.univ
  let A : ℝ → ℝ := id
  have hC_ne : C.Nonempty := ⟨0, Set.mem_univ 0⟩
  have hC_closed : IsClosed C := isClosed_univ
  have hC_conv : Convex ℝ C := convex_univ
  have hA_dual : (0 : ℝ) ∈ dualVISolSet C A := by
    refine ⟨Set.mem_univ 0, fun z _ ↦ ?_⟩
    rw [RCLike.inner_apply, conj_trivial, sub_zero]
    exact mul_self_nonneg z
  have hA_lip : IsLipschitzOperator A := ⟨1, one_pos, fun x z ↦ by simp [A]⟩
  have hA_wlim : ∀ (xs : ℕ → ℝ) (v : ℝ), (∀ k, xs k ∈ C) →
      Tendsto (fun k ↦ toWeakSpace ℝ ℝ (xs k)) atTop (𝓝 (toWeakSpace ℝ ℝ v)) →
        ‖A v‖ ≤ Filter.liminf (fun k ↦ ‖A (xs k)‖) atTop := by
    intro xs v _ hweak
    have hlim_v : Tendsto xs atTop (𝓝 v) := by
      simpa using tendsto_inner_of_tendsto_toWeakSpace hweak (1 : ℝ)
    have hlim_A : Tendsto (fun k ↦ ‖A (xs k)‖) atTop (𝓝 ‖A v‖) :=
      (continuous_id.norm.tendsto v).comp hlim_v
    exact hlim_A.liminf_eq.symm.le
  have hA_quasi : GameTheory.IsQuasiMonotoneOperatorOn Set.univ A := by
    intro x _ y _ hxy
    rw [RCLike.inner_apply, conj_trivial] at hxy ⊢
    change 0 ≤ (y - x) * y
    change 0 < (y - x) * x at hxy
    nlinarith [sq_nonneg (y - x)]
  have hA_zero : ({v ∈ C | A v = 0} \ dualVISolSet C A).Finite := by
    have hsub : {v ∈ C | A v = 0} ⊆ ({0} : Set ℝ) := by
      intro v hv
      simpa [A] using hv.2
    exact (Set.finite_singleton 0).subset (Set.sdiff_subset.trans hsub)
  have hAssump1 : Assumption1 C A :=
    ⟨⟨0, hA_dual⟩, hA_lip, hA_wlim, hA_quasi, hA_zero⟩
  let p : AlgParams :=
    mkTestParamsHalf (1 / 100) 1 (by norm_num) (by norm_num) assumption2_zero_zero_half
  let r : ℝ := 9901 / 10000
  let u' : ℕ → ℝ := fun k ↦ match k with | 0 => 1 | 1 => 1 | n + 2 => r ^ n
  let w' : ℕ → ℝ := fun k ↦ r ^ k
  let y' : ℕ → ℝ := fun k ↦ (99 / 100 : ℝ) * r ^ k
  let lam' : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 1 / 100
  let lam1' : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 2 else 1 / 100
  let lam2' : ℕ → ℝ := fun _ ↦ 1 / 100
  let m' : ℕ → ℕ := fun _ ↦ 0
  have htraj : IsAlg3Trajectory C A p u' w' y' lam' lam1' lam2' m' := by
    refine ⟨rfl, fun k ↦ ?_⟩
    have hr_pos : 0 < r := by norm_num [r]
    have hpow_pos : 0 < r ^ k := pow_pos hr_pos k
    have hw_eq : w' k = u' (k + 2) + p.alpha • (u' (k + 2) - u' (k + 1)) +
        p.beta • (u' (k + 1) - u' k) := by
      simp [w', u', p]
    have hy_eq : y' k = Metric.nearestPointProj C (w' k - lam' (k + 1) • A (w' k)) := by
      have hmem : w' k - lam' (k + 1) • A (w' k) ∈ C := Set.mem_univ _
      rw [Metric.nearestPointProj_of_mem hmem]
      dsimp only [y', w', lam', A, id]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, smul_eq_mul]
      ring
    have hlam_eq : lam' (k + 1) = min (lam1' k) (lam2' k) := by
      rcases k with _ | k <;> norm_num [lam', lam1', lam2']
    have hwy_sub : w' k - y' k = (1 / 100 : ℝ) * r ^ k := by
      dsimp only [w', y']
      ring
    have hA_ne : A (w' k) - A (y' k) ≠ 0 := by
      dsimp only [A, id]
      rw [hwy_sub]
      positivity
    have hlam1_eq : lam1' k = by
        classical
        exact if A (w' k) - A (y' k) ≠ 0 then
          min (p.mu * ‖w' k - y' k‖ / ‖A (w' k) - A (y' k)‖) (lam' k) else lam' k := by
      rw [ite_eq_left hA_ne]
      have hnormA : ‖A (w' k) - A (y' k)‖ = ‖w' k - y' k‖ := rfl
      have hwy_pos : 0 < ‖w' k - y' k‖ := by
        rw [hwy_sub, Real.norm_eq_abs, abs_of_pos (by positivity)]
        positivity
      rw [hnormA]
      have hdiv : p.mu * ‖w' k - y' k‖ / ‖w' k - y' k‖ = 1 / 2 := by
        dsimp only [p]
        field_simp [hwy_pos.ne']
      rw [hdiv]
      rcases k with _ | k <;> norm_num [lam', lam1']
    have hm_min :
        (p.gamma * p.l ^ m' k) * ‖A (w' k) - A (y' k)‖ ≤ p.mu * ‖w' k - y' k‖ ∧
          ∀ j < m' k, p.mu * ‖w' k - y' k‖ < (p.gamma * p.l ^ j) * ‖A (w' k) - A (y' k)‖ := by
      refine ⟨?_, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
      simp only [m', pow_zero, mul_one, p, A, id]
      nlinarith [norm_nonneg (w' k - y' k)]
    have hlam2_eq : lam2' k = p.gamma * p.l ^ m' k := by
      simp [lam2', m', p]
    have hxNext_eq : u' (k + 3) = y' k - lam' (k + 1) • (A (y' k) - A (w' k)) := by
      dsimp only [u', y', w', lam', A, id]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, smul_eq_mul, pow_succ]
      dsimp only [r]
      ring
    exact ⟨hw_eq, hy_eq, hlam_eq, hlam1_eq, hm_min, hlam2_eq, hxNext_eq⟩
  refine ⟨C, A, p, u', w', y', lam', lam1', lam2', m', hC_ne, hC_closed, hC_conv, hAssump1,
    fun x z ↦ by simp [A], htraj, ?_⟩
  norm_num [lam', p]

end NonVacuityAndErrataWitnesses

end Papers.arxiv_2601_10370
